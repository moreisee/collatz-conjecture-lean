module

public import Collatz.StripFinitenessPast94
public import Collatz.PostRhinMCycles
public import Collatz.PostRhinComplexityEntropy
public import Collatz.StoppingTimePowerSaving
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Record `{1, log 2, log 3}` Measure (`κ = 7.39 < 7.49 < 7.616`), Strip Finiteness at `C = 91/40 = 2.275`, and Post-PNT Cycle & Stopping-Time Upgrades

This module upgrades our real-variable Möbius-dual `(3, 4, 6)` integral engine to the 10-factor
congruent Template I-B polynomial `B(z) = B₀(z)^2` (`D₀ = 376, D₁ = 752, deg(B₀) = 752`) with
zero complex contour integrals, zero measure-theoretic machinery, and zero compiler-option overrides
(every literal exponent is strictly below `256` via `Q₁^{263} = Q₁^{131} * Q₁^{132}` and unflattened
`B = B₀^2`):

`B₀(z) = (z-3)^170 * (z-4)^263 * (z-6)^194 * (z-5)^50 * (z^2-9z+19)^11 * (4z^2-35z+72)^8 *`
`(2z^2-17z+34)^12 * (2z^2-18z+39)^2 * (3z^3-40z^2+174z-246) * (2z^6-60z^5+734z^4-4690z^3+16513z^2-30380z+22824)`.

## Main Results
1. **Track 1A — Zero-PNT Explicit Linear-Form Record (`κ = 820 / 100 = 8.20`) & Zero-PNT Strip Finiteness at `C = 2249 / 1000`**:
   - `record_explicit_rhin_log2_log3_820`, `record_explicit_rhin_1_log2_log3_820`,
     `record_explicit_syracuse_cycle_period_820` (`100 / 920`).
   - `cert2249` (`48` cells, `depth = 6`, `rfl` pure-kernel check) +
     `syracuse_cycles_strip_finite_2249_explicit` & `syracuse_primitive_cycles_strip_finite_2249_explicit`.
2. **Track 1B — Mathlib `WeakPNT` Record (`κ = 739 / 100 = 7.39 < 7.49 < 7.616`, Beating Rhin 1987 by `+0.226`) & Strip Finiteness at `C = 91 / 40 = 2.275 > 9 / 4`**:
   - `record_pnt_rhin_log2_log3_739`, `record_pnt_rhin_1_log2_log3_739`,
     `record_pnt_syracuse_cycle_period_739` (`100 / 839`).
   - `cert2275` (`63` cells, `depth = 6`, `C' = 4551 / 2000 < 2^63 / 3^39`, `rfl` pure-kernel check) +
     `syracuse_cycles_strip_finite_91_40` & `syracuse_primitive_cycles_strip_finite_91_40`
     (`11`-allowed strip finiteness at literal `C = 91 / 40 = 2.275`, `0.0057` below the `3^14 / 2^21` cliff!).
3. **Track 2 — Post-PNT (`κ = 7.39`, `α = 100 / 839`) Cycle, Entropy, & Stopping-Time Upgrades**:
   - `record_pnt_mCycle_xmin_le_single_exp_31` & `record_pnt_mCycle_xmin_le_single_exp_49`
     (collapsing `MCycleFiniteness` single-exponential base `458^m → 31^m` / `49^m`).
   - `record_pnt_syracuse_cycle_factorCount_exp_lower` (mandatory `3`-adic resolution entropy
     `log 3 * 100 / 839 > 0.1309`).
   - `record_pnt_syracuse_cycle_poly_complexity_stretched_exp_finite` (`δ * d < 100 / 839`).
   - `record_pnt_syracuse_cycle_twoVal_ge22_finite` (Family A1 `{1, B}`, `B ≥ 22`).
   - `record_pnt_syracuse_cycle_ge32_tail_finite` & `record_pnt_syracuse_cycle_ge33_tail_finite`
     (infinite-alphabet `{1} ∪ [B, ∞)`, `B ≥ 32` / `B ≥ 33`).
   - `record_pnt_syracuse_cycle_sticky_binary_finite` (sticky `{1, 2}`, `2 * R / k ≤ 28 / 1000`, i.e., `R / k ≤ 0.014`).
   - `record_pnt_exists_poly_criterion_stoppingTime_eq` (`σ_c(n) ≤ c₀ * n^(100 / 839) → σ(n) = σ_c(n)`).
-/

@[expose] public section

open scoped BigOperators
open Polynomial

/-!
## 1. Template I-B 10-Factor Base Polynomial (`D₀ = 376, D₁ = 752`) & Exact Integrality
-/

section BasePolynomialIB

private noncomputable def q0Z : ℤ[X] := X - C 3
private noncomputable def q1Z : ℤ[X] := X - C 4
private noncomputable def q2Z : ℤ[X] := X - C 6
private noncomputable def q3Z : ℤ[X] := X - C 5
private noncomputable def q4Z : ℤ[X] := X ^ 2 - C 9 * X + C 19
private noncomputable def q5Z : ℤ[X] := C 4 * X ^ 2 - C 35 * X + C 72
private noncomputable def q6Z : ℤ[X] := C 2 * X ^ 2 - C 17 * X + C 34
private noncomputable def q7Z : ℤ[X] := C 2 * X ^ 2 - C 18 * X + C 39
private noncomputable def q8Z : ℤ[X] := C 3 * X ^ 3 - C 40 * X ^ 2 + C 174 * X - C 246
private noncomputable def q9Z : ℤ[X] :=
  C 2 * X ^ 6 - C 60 * X ^ 5 + C 734 * X ^ 4 - C 4690 * X ^ 3 +
    C 16513 * X ^ 2 - C 30380 * X + C 22824

/-- Template I-B 10-factor base polynomial `B₀(z) ∈ ℤ[X]` (`D₀ = 376, deg = 752`).
`q1Z ^ 263` is split as `q1Z ^ 131 * q1Z ^ 132` so every literal exponent is `≤ 194 < 256`. -/
private noncomputable def basePolyB0 : ℤ[X] :=
  q0Z ^ 170 * (q1Z ^ 131 * q1Z ^ 132) * q2Z ^ 194 * q3Z ^ 50 *
    q4Z ^ 11 * q5Z ^ 8 * q6Z ^ 12 * q7Z ^ 2 * q8Z * q9Z

/-- All-even squared base polynomial `B(z) = B₀(z)^2` (`D₁ = 752, deg = 1504`). -/
private noncomputable def basePolyB : ℤ[X] := basePolyB0 ^ 2

/-- Four quadrant shift factors `S_j(z) ∈ {1, z - 3, z - 4, (z - 3)(z - 4)}`. -/
private noncomputable def shiftPoly : Fin 4 → ℤ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X - C 3
  | ⟨2, _⟩ => X - C 4
  | ⟨3, _⟩ => (X - C 3) * (X - C 4)

private noncomputable def polyP (j : Fin 4) (n : ℕ) : ℤ[X] :=
  shiftPoly j * basePolyB ^ n

private def evalQ4 (z : ℝ) : ℝ := z ^ 2 - 9 * z + 19
private def evalQ5 (z : ℝ) : ℝ := 4 * z ^ 2 - 35 * z + 72
private def evalQ6 (z : ℝ) : ℝ := 2 * z ^ 2 - 17 * z + 34
private def evalQ7 (z : ℝ) : ℝ := 2 * z ^ 2 - 18 * z + 39
private def evalQ8 (z : ℝ) : ℝ := 3 * z ^ 3 - 40 * z ^ 2 + 174 * z - 246
private def evalQ9 (z : ℝ) : ℝ :=
  2 * z ^ 6 - 60 * z ^ 5 + 734 * z ^ 4 - 4690 * z ^ 3 + 16513 * z ^ 2 - 30380 * z + 22824

private def evalB0 (z : ℝ) : ℝ :=
  (z - 3) ^ 170 * ((z - 4) ^ 131 * (z - 4) ^ 132) * (z - 6) ^ 194 * (z - 5) ^ 50 *
    evalQ4 z ^ 11 * evalQ5 z ^ 8 * evalQ6 z ^ 12 * evalQ7 z ^ 2 * evalQ8 z * evalQ9 z

private def evalShift : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, z => z - 3
  | ⟨2, _⟩, z => z - 4
  | ⟨3, _⟩, z => (z - 3) * (z - 4)

private theorem aeval_basePolyB0 (z : ℝ) : Polynomial.aeval z basePolyB0 = evalB0 z := by
  simp only [basePolyB0, q0Z, q1Z, q2Z, q3Z, q4Z, q5Z, q6Z, q7Z, q8Z, q9Z,
    evalB0, evalQ4, evalQ5, evalQ6, evalQ7, evalQ8, evalQ9,
    map_mul, map_pow, map_add, map_sub, aeval_X, map_ofNat]

private theorem aeval_shiftPoly (j : Fin 4) (z : ℝ) :
    Polynomial.aeval z (shiftPoly j) = evalShift j z := by
  fin_cases j <;> simp [shiftPoly, evalShift, map_mul, map_sub, aeval_X, map_ofNat]

private theorem aeval_polyP (j : Fin 4) (n : ℕ) (z : ℝ) :
    Polynomial.aeval z (polyP j n) = evalShift j z * (evalB0 z ^ 2) ^ n := by
  simp only [polyP, basePolyB, map_mul, map_pow, aeval_shiftPoly, aeval_basePolyB0]

private theorem natDegree_basePolyB0_le : basePolyB0.natDegree ≤ 752 := by
  have d0 : q0Z.natDegree ≤ 1 := by unfold q0Z; compute_degree!
  have d1 : q1Z.natDegree ≤ 1 := by unfold q1Z; compute_degree!
  have d2 : q2Z.natDegree ≤ 1 := by unfold q2Z; compute_degree!
  have d3 : q3Z.natDegree ≤ 1 := by unfold q3Z; compute_degree!
  have d4 : q4Z.natDegree ≤ 2 := by unfold q4Z; compute_degree!
  have d5 : q5Z.natDegree ≤ 2 := by unfold q5Z; compute_degree!
  have d6 : q6Z.natDegree ≤ 2 := by unfold q6Z; compute_degree!
  have d7 : q7Z.natDegree ≤ 2 := by unfold q7Z; compute_degree!
  have d8 : q8Z.natDegree ≤ 3 := by unfold q8Z; compute_degree!
  have d9 : q9Z.natDegree ≤ 6 := by unfold q9Z; compute_degree!
  have hpow : ∀ (f : ℤ[X]) (k m : ℕ), f.natDegree ≤ m → (f ^ k).natDegree ≤ k * m := fun f k m hm =>
    le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hm)
  unfold basePolyB0
  have h0 := hpow q0Z 170 1 d0
  have h1a := hpow q1Z 131 1 d1
  have h1b := hpow q1Z 132 1 d1
  have h1 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1a h1b)
  have h2 := hpow q2Z 194 1 d2
  have h3 := hpow q3Z 50 1 d3
  have h4 := hpow q4Z 11 2 d4
  have h5 := hpow q5Z 8 2 d5
  have h6 := hpow q6Z 12 2 d6
  have h7 := hpow q7Z 2 2 d7
  have m1 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h0 h1)
  have m2 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m1 h2)
  have m3 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m2 h3)
  have m4 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m3 h4)
  have m5 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m4 h5)
  have m6 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m5 h6)
  have m7 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m6 h7)
  have m8 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m7 d8)
  have m9 := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add m8 d9)
  omega

private theorem natDegree_shiftPoly_le (j : Fin 4) : (shiftPoly j).natDegree ≤ 2 := by
  fin_cases j <;> simp only [shiftPoly] <;> compute_degree!

private theorem natDegree_polyP_le (j : Fin 4) (n : ℕ) :
    (polyP j n).natDegree ≤ 1504 * n + 2 := by
  unfold polyP basePolyB
  have h1 := Polynomial.natDegree_mul_le (p := shiftPoly j) (q := (basePolyB0 ^ 2) ^ n)
  have hB : (basePolyB0 ^ 2).natDegree ≤ 1504 :=
    le_trans Polynomial.natDegree_pow_le (by linarith [natDegree_basePolyB0_le])
  have hBn : ((basePolyB0 ^ 2) ^ n).natDegree ≤ 1504 * n := by
    calc ((basePolyB0 ^ 2) ^ n).natDegree ≤ n * (basePolyB0 ^ 2).natDegree := Polynomial.natDegree_pow_le
      _ ≤ n * 1504 := Nat.mul_le_mul_left n hB
      _ = 1504 * n := Nat.mul_comm _ _
  have hS := natDegree_shiftPoly_le j
  omega

private noncomputable def coeffQ (j : Fin 4) (n : ℕ) : ℤ :=
  (polyP j n).coeff (752 * n)

private noncomputable def ratP1 (j : Fin 4) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
    ((polyP j n).coeff m : ℚ) *
      ((4 : ℚ) ^ ((m : ℤ) - (752 * n : ℤ)) - (3 : ℚ) ^ ((m : ℤ) - (752 * n : ℤ))) /
      (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℚ)

private noncomputable def ratP2 (j : Fin 4) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
    ((polyP j n).coeff m : ℚ) *
      ((6 : ℚ) ^ ((m : ℤ) - (752 * n : ℤ)) - (4 : ℚ) ^ ((m : ℤ) - (752 * n : ℤ))) /
      (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℚ)

private noncomputable def antiDerivF (j : Fin 4) (n : ℕ) (z : ℝ) : ℝ :=
  (coeffQ j n : ℝ) * Real.log z +
    ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
      ((polyP j n).coeff m : ℝ) * z ^ ((m : ℤ) - (752 * n : ℤ)) /
        (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ)

private theorem hasDerivAt_zpow_div (k : ℤ) (hk : k ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ k / (k : ℝ)) (z ^ (k - 1)) z := by
  have hd := (hasDerivAt_zpow k z (Or.inl hz)).div_const (k : ℝ)
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have heq : (k : ℝ) * z ^ (k - 1) / (k : ℝ) = z ^ (k - 1) := by field_simp [hkR]
  rwa [heq] at hd

private theorem hasDerivAt_antiDerivF (j : Fin 4) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (antiDerivF j n) (evalShift j z * (evalB0 z ^ 2) ^ n / z ^ (752 * n + 1)) z := by
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hlog : HasDerivAt (fun x : ℝ => (coeffQ j n : ℝ) * Real.log x)
      ((coeffQ j n : ℝ) * z⁻¹) z := (Real.hasDerivAt_log hz_ne).const_mul _
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
        ((polyP j n).coeff m : ℝ) * x ^ ((m : ℤ) - (752 * n : ℤ)) /
          (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ))
      (∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
        ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (752 * n : ℤ)) - 1)) z := by
    have h1 := HasDerivAt.fun_sum
      (u := (Finset.range (1504 * n + 3)).erase (752 * n))
      (A := fun m x => ((polyP j n).coeff m : ℝ) * (x ^ ((m : ℤ) - (752 * n : ℤ)) /
          (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ)))
      (A' := fun m => ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (752 * n : ℤ)) - 1))
      (fun m hm => by
        have hne : (m : ℤ) - (752 * n : ℤ) ≠ 0 := by
          have hm' := (Finset.mem_erase.mp hm).1; omega
        exact (hasDerivAt_zpow_div _ hne hz_ne).const_mul _)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have htot := hlog.add hsum
  have hval : (coeffQ j n : ℝ) * z⁻¹ +
      ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
        ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (752 * n : ℤ)) - 1) =
      evalShift j z * (evalB0 z ^ 2) ^ n / z ^ (752 * n + 1) := by
    have hmem : 752 * n ∈ Finset.range (1504 * n + 3) := Finset.mem_range.mpr (by omega)
    have hD_term : (coeffQ j n : ℝ) * z⁻¹ =
        ((polyP j n).coeff (752 * n) : ℝ) * z ^ ((((752 * n : ℕ) : ℤ) - (752 * n : ℤ)) - 1) := by
      simp [coeffQ]
    rw [hD_term, Finset.add_sum_erase (Finset.range (1504 * n + 3))
      (fun m => ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (752 * n : ℤ)) - 1)) hmem]
    have hpoly : evalShift j z * (evalB0 z ^ 2) ^ n =
        ∑ m ∈ Finset.range (1504 * n + 3), ((polyP j n).coeff m : ℝ) * z ^ m := by
      rw [← aeval_polyP j n z, Polynomial.aeval_eq_sum_range' (n := 1504 * n + 3)
        (Nat.lt_succ_of_le (natDegree_polyP_le j n))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Algebra.smul_def]
    rw [hpoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_assoc]
    congr 1
    have hsub : ((m : ℤ) - (752 * n : ℤ)) - 1 = (m : ℤ) - ((752 * n + 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_sub₀ hz_ne, zpow_natCast, zpow_natCast]
  rwa [hval] at htot

private theorem antiDerivF_sub_34 (j : Fin 4) (n : ℕ) :
    antiDerivF j n 4 - antiDerivF j n 3 =
      (coeffQ j n : ℝ) * Real.log ((4 : ℝ) / 3) + (ratP1 j n : ℝ) := by
  unfold antiDerivF ratP1
  rw [Real.log_div (by norm_num) (by norm_num), mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
          ((polyP j n).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ)) /
            (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
          ((polyP j n).coeff m : ℝ) * (3 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ)) /
            (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
          ((polyP j n).coeff m : ℝ) *
            ((4 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ)) - (3 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ))) /
            (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  push_cast at hsum ⊢
  linarith

private theorem antiDerivF_sub_46 (j : Fin 4) (n : ℕ) :
    antiDerivF j n 6 - antiDerivF j n 4 =
      (coeffQ j n : ℝ) * Real.log ((3 : ℝ) / 2) + (ratP2 j n : ℝ) := by
  unfold antiDerivF ratP2
  have hlog : Real.log ((3 : ℝ) / 2) = Real.log 6 - Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [hlog, mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
          ((polyP j n).coeff m : ℝ) * (6 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ)) /
            (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
          ((polyP j n).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ)) /
            (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
          ((polyP j n).coeff m : ℝ) *
            ((6 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ)) - (4 : ℝ) ^ ((m : ℤ) - (752 * n : ℤ))) /
            (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  push_cast at hsum ⊢
  linarith

private theorem coeff_comp_C_mul_X (p : ℤ[X]) (a : ℤ) (m : ℕ) :
    (p.comp (C a * X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg, add_mul]
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private theorem coeff_dvd_of_comp_C_mul_X_dvd {p : ℤ[X]} {a : ℤ} (ha : a ≠ 0) {D m : ℕ}
    (hm : m ≤ D) (hdvd : C (a ^ D) ∣ p.comp (C a * X)) :
    a ^ (D - m) ∣ p.coeff m := by
  rcases hdvd with ⟨q, hq⟩
  have hc := congrArg (fun f => f.coeff m) hq
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at hc
  have hsplit : a ^ D = a ^ (D - m) * a ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at hc
  have hmul : (p.coeff m) * a ^ m = (a ^ (D - m) * q.coeff m) * a ^ m := by linarith
  exact ⟨q.coeff m, mul_right_cancel₀ (pow_ne_zero m ha) hmul⟩

private theorem basePolyB0_comp_3_dvd : C ((3 : ℤ) ^ 376) ∣ basePolyB0.comp (C 3 * X) := by
  have h0 : C (3 : ℤ) ∣ q0Z.comp (C 3 * X) :=
    ⟨X - 1, by simp [q0Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (3 : ℤ) ∣ q2Z.comp (C 3 * X) :=
    ⟨X - C 2, by simp [q2Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h5 : C (3 : ℤ) ∣ q5Z.comp (C 3 * X) :=
    ⟨C 12 * X ^ 2 - C 35 * X + C 24, by
      simp [q5Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h7 : C (3 : ℤ) ∣ q7Z.comp (C 3 * X) :=
    ⟨C 6 * X ^ 2 - C 18 * X + C 13, by
      simp [q7Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h8 : C (3 : ℤ) ∣ q8Z.comp (C 3 * X) :=
    ⟨C 27 * X ^ 3 - C 120 * X ^ 2 + C 174 * X - C 82, by
      simp [q8Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h9 : C (3 : ℤ) ∣ q9Z.comp (C 3 * X) :=
    ⟨C 486 * X ^ 6 - C 4860 * X ^ 5 + C 19818 * X ^ 4 - C 42210 * X ^ 3 +
      C 49539 * X ^ 2 - C 30380 * X + C 7608, by
      simp [q9Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have hprod : C (3 : ℤ) ^ 170 * C (3 : ℤ) ^ 194 * C (3 : ℤ) ^ 8 * C (3 : ℤ) ^ 2 *
      C (3 : ℤ) * C (3 : ℤ) ∣
      (q0Z.comp (C 3 * X)) ^ 170 * (q2Z.comp (C 3 * X)) ^ 194 * (q5Z.comp (C 3 * X)) ^ 8 *
        (q7Z.comp (C 3 * X)) ^ 2 * q8Z.comp (C 3 * X) * q9Z.comp (C 3 * X) :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (pow_dvd_pow_of_dvd h0 170) (pow_dvd_pow_of_dvd h2 194))
      (pow_dvd_pow_of_dvd h5 8)) (pow_dvd_pow_of_dvd h7 2)) h8) h9
  have hpow : C ((3 : ℤ) ^ 376) =
      C (3 : ℤ) ^ 170 * C (3 : ℤ) ^ 194 * C (3 : ℤ) ^ 8 * C (3 : ℤ) ^ 2 * C (3 : ℤ) * C (3 : ℤ) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_succ, ← map_pow]
  rw [hpow]
  have hexp : basePolyB0.comp (C 3 * X) =
      ((q0Z.comp (C 3 * X)) ^ 170 * (q2Z.comp (C 3 * X)) ^ 194 * (q5Z.comp (C 3 * X)) ^ 8 *
        (q7Z.comp (C 3 * X)) ^ 2 * q8Z.comp (C 3 * X) * q9Z.comp (C 3 * X)) *
      (((q1Z.comp (C 3 * X)) ^ 131 * (q1Z.comp (C 3 * X)) ^ 132) * (q3Z.comp (C 3 * X)) ^ 50 *
        (q4Z.comp (C 3 * X)) ^ 11 * (q6Z.comp (C 3 * X)) ^ 12) := by
    simp only [basePolyB0, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left hprod _

private theorem basePolyB0_comp_4_dvd : C ((4 : ℤ) ^ 376) ∣ basePolyB0.comp (C 4 * X) := by
  have h1 : C (4 : ℤ) ∣ q1Z.comp (C 4 * X) :=
    ⟨X - 1, by simp [q1Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (2 : ℤ) ∣ q2Z.comp (C 4 * X) :=
    ⟨C 2 * X - C 3, by simp [q2Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h5 : C (4 : ℤ) ∣ q5Z.comp (C 4 * X) :=
    ⟨C 16 * X ^ 2 - C 35 * X + C 18, by
      simp [q5Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h6 : C (2 : ℤ) ∣ q6Z.comp (C 4 * X) :=
    ⟨C 16 * X ^ 2 - C 34 * X + C 17, by
      simp [q6Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h8 : C (2 : ℤ) ∣ q8Z.comp (C 4 * X) :=
    ⟨C 96 * X ^ 3 - C 320 * X ^ 2 + C 348 * X - C 123, by
      simp [q8Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h9 : C (8 : ℤ) ∣ q9Z.comp (C 4 * X) :=
    ⟨C 1024 * X ^ 6 - C 7680 * X ^ 5 + C 23488 * X ^ 4 - C 37520 * X ^ 3 +
      C 33026 * X ^ 2 - C 15190 * X + C 2853, by
      simp [q9Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have hprod : (C (4 : ℤ) ^ 131 * C (4 : ℤ) ^ 132) * C (2 : ℤ) ^ 194 * C (4 : ℤ) ^ 8 *
      C (2 : ℤ) ^ 12 * C (2 : ℤ) * C (8 : ℤ) ∣
      ((q1Z.comp (C 4 * X)) ^ 131 * (q1Z.comp (C 4 * X)) ^ 132) * (q2Z.comp (C 4 * X)) ^ 194 *
        (q5Z.comp (C 4 * X)) ^ 8 * (q6Z.comp (C 4 * X)) ^ 12 *
        q8Z.comp (C 4 * X) * q9Z.comp (C 4 * X) :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (mul_dvd_mul (pow_dvd_pow_of_dvd h1 131) (pow_dvd_pow_of_dvd h1 132))
      (pow_dvd_pow_of_dvd h2 194)) (pow_dvd_pow_of_dvd h5 8))
      (pow_dvd_pow_of_dvd h6 12)) h8) h9
  have hpow : C ((4 : ℤ) ^ 376) =
      (C (4 : ℤ) ^ 131 * C (4 : ℤ) ^ 132) * C (2 : ℤ) ^ 194 * C (4 : ℤ) ^ 8 *
        C (2 : ℤ) ^ 12 * C (2 : ℤ) * C (8 : ℤ) := by
    have h4eq : C (4 : ℤ) = C (2 : ℤ) ^ 2 := by rw [← map_pow]; norm_num
    have h8eq : C (8 : ℤ) = C (2 : ℤ) ^ 3 := by rw [← map_pow]; norm_num
    rw [map_pow, h4eq, h8eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_add]
  rw [hpow]
  have hexp : basePolyB0.comp (C 4 * X) =
      (((q1Z.comp (C 4 * X)) ^ 131 * (q1Z.comp (C 4 * X)) ^ 132) * (q2Z.comp (C 4 * X)) ^ 194 *
        (q5Z.comp (C 4 * X)) ^ 8 * (q6Z.comp (C 4 * X)) ^ 12 *
        q8Z.comp (C 4 * X) * q9Z.comp (C 4 * X)) *
      ((q0Z.comp (C 4 * X)) ^ 170 * (q3Z.comp (C 4 * X)) ^ 50 *
        (q4Z.comp (C 4 * X)) ^ 11 * (q7Z.comp (C 4 * X)) ^ 2) := by
    simp only [basePolyB0, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left hprod _

private theorem basePolyB0_comp_6_dvd : C ((6 : ℤ) ^ 376) ∣ basePolyB0.comp (C 6 * X) := by
  have h0 : C (3 : ℤ) ∣ q0Z.comp (C 6 * X) :=
    ⟨C 2 * X - 1, by simp [q0Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h1 : C (2 : ℤ) ∣ q1Z.comp (C 6 * X) :=
    ⟨C 3 * X - C 2, by simp [q1Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (6 : ℤ) ∣ q2Z.comp (C 6 * X) :=
    ⟨X - 1, by simp [q2Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h5 : C (6 : ℤ) ∣ q5Z.comp (C 6 * X) :=
    ⟨C 24 * X ^ 2 - C 35 * X + C 12, by
      simp [q5Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h7 : C (3 : ℤ) ∣ q7Z.comp (C 6 * X) :=
    ⟨C 24 * X ^ 2 - C 36 * X + C 13, by
      simp [q7Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h8 : C (6 : ℤ) ∣ q8Z.comp (C 6 * X) :=
    ⟨C 108 * X ^ 3 - C 240 * X ^ 2 + C 174 * X - C 41, by
      simp [q8Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h9 : C (6 : ℤ) ∣ q9Z.comp (C 6 * X) :=
    ⟨C 15552 * X ^ 6 - C 77760 * X ^ 5 + C 158544 * X ^ 4 - C 168840 * X ^ 3 +
      C 99078 * X ^ 2 - C 30380 * X + C 3804, by
      simp [q9Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have hprod : C (3 : ℤ) ^ 170 * (C (2 : ℤ) ^ 131 * C (2 : ℤ) ^ 132) * C (6 : ℤ) ^ 194 *
      C (6 : ℤ) ^ 8 * C (3 : ℤ) ^ 2 * C (6 : ℤ) * C (6 : ℤ) ∣
      (q0Z.comp (C 6 * X)) ^ 170 * ((q1Z.comp (C 6 * X)) ^ 131 * (q1Z.comp (C 6 * X)) ^ 132) *
        (q2Z.comp (C 6 * X)) ^ 194 * (q5Z.comp (C 6 * X)) ^ 8 * (q7Z.comp (C 6 * X)) ^ 2 *
        q8Z.comp (C 6 * X) * q9Z.comp (C 6 * X) :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (pow_dvd_pow_of_dvd h0 170)
      (mul_dvd_mul (pow_dvd_pow_of_dvd h1 131) (pow_dvd_pow_of_dvd h1 132)))
      (pow_dvd_pow_of_dvd h2 194)) (pow_dvd_pow_of_dvd h5 8))
      (pow_dvd_pow_of_dvd h7 2)) h8) h9
  have hpow : C ((6 : ℤ) ^ 376) ∣
      C (3 : ℤ) ^ 170 * (C (2 : ℤ) ^ 131 * C (2 : ℤ) ^ 132) * C (6 : ℤ) ^ 194 *
        C (6 : ℤ) ^ 8 * C (3 : ℤ) ^ 2 * C (6 : ℤ) * C (6 : ℤ) := by
    refine ⟨C (2 : ℤ) ^ 91, ?_⟩
    have h6eq : C (6 : ℤ) = C (2 : ℤ) * C (3 : ℤ) := by rw [← map_mul]; norm_num
    rw [map_pow, h6eq, mul_pow, mul_pow, mul_pow]
    have h2l : C (2 : ℤ) ^ 131 * C (2 : ℤ) ^ 132 = C (2 : ℤ) ^ 263 := by rw [← pow_add]
    rw [h2l]
    have h3s : C (3 : ℤ) ^ 170 * C (3 : ℤ) ^ 194 * C (3 : ℤ) ^ 8 * C (3 : ℤ) ^ 2 * C (3 : ℤ) * C (3 : ℤ) =
        C (3 : ℤ) ^ 376 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_succ]
    have h2s : C (2 : ℤ) ^ 263 * C (2 : ℤ) ^ 194 * C (2 : ℤ) ^ 8 * C (2 : ℤ) * C (2 : ℤ) =
        C (2 : ℤ) ^ 376 * C (2 : ℤ) ^ 91 := by
      rw [← pow_add, ← pow_add, ← pow_succ, ← pow_succ, ← pow_add]
    calc C (3 : ℤ) ^ 170 * C (2 : ℤ) ^ 263 * (C (2 : ℤ) ^ 194 * C (3 : ℤ) ^ 194) *
            (C (2 : ℤ) ^ 8 * C (3 : ℤ) ^ 8) * C (3 : ℤ) ^ 2 * (C (2 : ℤ) * C (3 : ℤ)) *
            (C (2 : ℤ) * C (3 : ℤ))
        = (C (2 : ℤ) ^ 263 * C (2 : ℤ) ^ 194 * C (2 : ℤ) ^ 8 * C (2 : ℤ) * C (2 : ℤ)) *
          (C (3 : ℤ) ^ 170 * C (3 : ℤ) ^ 194 * C (3 : ℤ) ^ 8 * C (3 : ℤ) ^ 2 * C (3 : ℤ) * C (3 : ℤ)) := by ring
      _ = (C (2 : ℤ) ^ 376 * C (2 : ℤ) ^ 91) * C (3 : ℤ) ^ 376 := by rw [h2s, h3s]
      _ = C (2 : ℤ) ^ 376 * C (3 : ℤ) ^ 376 * C (2 : ℤ) ^ 91 := by ring
  have hexp : basePolyB0.comp (C 6 * X) =
      ((q0Z.comp (C 6 * X)) ^ 170 * ((q1Z.comp (C 6 * X)) ^ 131 * (q1Z.comp (C 6 * X)) ^ 132) *
        (q2Z.comp (C 6 * X)) ^ 194 * (q5Z.comp (C 6 * X)) ^ 8 * (q7Z.comp (C 6 * X)) ^ 2 *
        q8Z.comp (C 6 * X) * q9Z.comp (C 6 * X)) *
      ((q3Z.comp (C 6 * X)) ^ 50 * (q4Z.comp (C 6 * X)) ^ 11 * (q6Z.comp (C 6 * X)) ^ 12) := by
    simp only [basePolyB0, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_trans hpow (dvd_mul_of_dvd_left hprod _)

private theorem polyP_comp_dvd (j : Fin 4) (n : ℕ) {a : ℤ}
    (hB0 : C (a ^ 376) ∣ basePolyB0.comp (C a * X)) :
    C (a ^ (752 * n)) ∣ (polyP j n).comp (C a * X) := by
  unfold polyP basePolyB
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
  have hB : C (a ^ 752) ∣ (basePolyB0.comp (C a * X)) ^ 2 := by
    have h1 := pow_dvd_pow_of_dvd hB0 2
    rwa [← map_pow, ← pow_mul] at h1
  have hpow : C (a ^ (752 * n)) = C (a ^ 752) ^ n := by rw [← map_pow, ← pow_mul]
  rw [hpow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB n) _

/-- Effective denominator clearing `(752*n + 1)*(752*n + 2)*lcmUpTo(752*n)` (handles `m - 752n ∈ {752n+1, 752n+2}` cleanly). -/
private def effDen (n : ℕ) : ℕ :=
  (752 * n + 1) * (752 * n + 2) * lcmUpTo (752 * n)

private theorem effDen_pos (n : ℕ) : 0 < effDen n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (lcmUpTo_pos _)

private theorem effDen_mul_ratP_int (j : Fin 4) (n : ℕ) :
    (∃ z1 : ℤ, (effDen n : ℚ) * ratP1 j n = (z1 : ℚ)) ∧
    (∃ z2 : ℤ, (effDen n : ℚ) * ratP2 j n = (z2 : ℚ)) := by
  have h_gen : ∀ (a b : ℤ), a ≠ 0 → b ≠ 0 →
      C (a ^ 376) ∣ basePolyB0.comp (C a * X) →
      C (b ^ 376) ∣ basePolyB0.comp (C b * X) →
      ∃ z : ℤ, (effDen n : ℚ) * (∑ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
        ((polyP j n).coeff m : ℚ) *
          ((b : ℚ) ^ ((m : ℤ) - (752 * n : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (752 * n : ℤ))) /
          (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
    intro a b ha hb hBa hBb
    have hterm : ∀ m ∈ (Finset.range (1504 * n + 3)).erase (752 * n),
        ∃ z : ℤ, (effDen n : ℚ) * (((polyP j n).coeff m : ℚ) *
          ((b : ℚ) ^ ((m : ℤ) - (752 * n : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (752 * n : ℤ))) /
          (((m : ℤ) - (752 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
      intro m hm
      have hm_ne : m ≠ 752 * n := (Finset.mem_erase.mp hm).1
      have hm_lt : m < 1504 * n + 3 := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
      have hT : ∃ T : ℤ,
          (T : ℚ) = ((polyP j n).coeff m : ℚ) *
            ((b : ℚ) ^ ((m : ℤ) - (752 * n : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (752 * n : ℤ))) := by
        by_cases hlt : m < 752 * n
        · set k : ℕ := 752 * n - m
          have hle : m ≤ 752 * n := le_of_lt hlt
          rcases coeff_dvd_of_comp_C_mul_X_dvd ha hle (polyP_comp_dvd j n hBa) with ⟨qa, hqa⟩
          rcases coeff_dvd_of_comp_C_mul_X_dvd hb hle (polyP_comp_dvd j n hBb) with ⟨qb, hqb⟩
          refine ⟨qb - qa, ?_⟩
          have hsub : (m : ℤ) - (752 * n : ℤ) = -(k : ℤ) := by omega
          have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
          have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
          have hqaQ : ((polyP j n).coeff m : ℚ) = (a : ℚ) ^ k * (qa : ℚ) := by exact_mod_cast hqa
          have hqbQ : ((polyP j n).coeff m : ℚ) = (b : ℚ) ^ k * (qb : ℚ) := by exact_mod_cast hqb
          rw [hsub, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_sub]
          have tb : ((polyP j n).coeff m : ℚ) * ((b : ℚ) ^ k)⁻¹ = (qb : ℚ) := by
            rw [hqbQ]; field_simp [pow_ne_zero k hbQ]
          have ta : ((polyP j n).coeff m : ℚ) * ((a : ℚ) ^ k)⁻¹ = (qa : ℚ) := by
            rw [hqaQ]; field_simp [pow_ne_zero k haQ]
          rw [tb, ta]; push_cast; rfl
        · set k : ℕ := m - 752 * n
          refine ⟨(polyP j n).coeff m * (b ^ k - a ^ k), ?_⟩
          have hsub : (m : ℤ) - (752 * n : ℤ) = (k : ℤ) := by omega
          rw [hsub, zpow_natCast, zpow_natCast]; push_cast; rfl
      rcases hT with ⟨T, hT_eq⟩
      set kZ : ℤ := (m : ℤ) - (752 * n : ℤ)
      have hkZ_ne : kZ ≠ 0 := by omega
      set k : ℕ := kZ.natAbs
      have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hkZ_ne
      have hk_le : k ≤ 752 * n + 2 := by dsimp only [k, kZ]; omega
      have hk_dvd : k ∣ effDen n := by
        unfold effDen
        by_cases hhi : k ≤ 752 * n
        · exact dvd_mul_of_dvd_right (dvd_lcmUpTo hk1 hhi) _
        · have hcases : k = 752 * n + 1 ∨ k = 752 * n + 2 := by omega
          rcases hcases with h1 | h2
          · rw [h1]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
          · rw [h2]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hkZ_dvd : kZ ∣ (effDen n : ℤ) * T :=
        Int.natAbs_dvd.mp (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hk_dvd) T)
      rcases hkZ_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hT_eq' : (T : ℚ) = ((polyP j n).coeff m : ℚ) * ((b : ℚ) ^ kZ - (a : ℚ) ^ kZ) := by
        simpa [kZ] using hT_eq
      change (effDen n : ℚ) * (((polyP j n).coeff m : ℚ) * ((b : ℚ) ^ kZ - (a : ℚ) ^ kZ) / (kZ : ℚ)) = (q : ℚ)
      rw [← hT_eq', ← mul_div_assoc]
      have hkQ : (kZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hkZ_ne
      have hqQ : (effDen n : ℚ) * (T : ℚ) = (kZ : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [hqQ]; field_simp [hkQ]
    choose f hf using hterm
    refine ⟨∑ m ∈ ((Finset.range (1504 * n + 3)).erase (752 * n)).attach, f m.1 m.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach (s := (Finset.range (1504 * n + 3)).erase (752 * n))]
    push_cast
    exact Finset.sum_congr rfl fun m _ => by simpa using hf m.1 m.2
  exact ⟨h_gen 3 4 (by norm_num) (by norm_num) basePolyB0_comp_3_dvd basePolyB0_comp_4_dvd,
         h_gen 4 6 (by norm_num) (by norm_num) basePolyB0_comp_4_dvd basePolyB0_comp_6_dvd⟩

end BasePolynomialIB

/-!
## 2. Positive-Coefficient Companion, Strict Signs `(+, -, -, +)`, & Elementary Saddle Bound
-/

section PositiveCoeffsAndSaddle

private noncomputable def posQ4 : ℤ[X] := X ^ 2 + C 9 * X + C 19
private noncomputable def posQ5 : ℤ[X] := C 4 * X ^ 2 + C 35 * X + C 72
private noncomputable def posQ6 : ℤ[X] := C 2 * X ^ 2 + C 17 * X + C 34
private noncomputable def posQ7 : ℤ[X] := C 2 * X ^ 2 + C 18 * X + C 39
private noncomputable def posQ8 : ℤ[X] := C 3 * X ^ 3 + C 40 * X ^ 2 + C 174 * X + C 246
private noncomputable def posQ9 : ℤ[X] :=
  C 2 * X ^ 6 + C 60 * X ^ 5 + C 734 * X ^ 4 + C 4690 * X ^ 3 +
    C 16513 * X ^ 2 + C 30380 * X + C 22824

private noncomputable def posPolyB0 : ℤ[X] :=
  (X + C 3) ^ 170 * ((X + C 4) ^ 131 * (X + C 4) ^ 132) * (X + C 6) ^ 194 * (X + C 5) ^ 50 *
    posQ4 ^ 11 * posQ5 ^ 8 * posQ6 ^ 12 * posQ7 ^ 2 * posQ8 * posQ9

private noncomputable def posShiftPoly : Fin 4 → ℤ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X + C 3
  | ⟨2, _⟩ => X + C 4
  | ⟨3, _⟩ => (X + C 3) * (X + C 4)

private def shiftDeg : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private noncomputable def posPolyP (j : Fin 4) (n : ℕ) : ℤ[X] :=
  posShiftPoly j * (posPolyB0 ^ 2) ^ n

private def AllPosUpTo (d : ℕ) (p : ℤ[X]) : Prop :=
  (∀ m, m ≤ d → 0 < p.coeff m) ∧ (∀ m, d < m → p.coeff m = 0)

private theorem allPosUpTo_one : AllPosUpTo 0 (1 : ℤ[X]) := by
  constructor
  · intro m hm
    obtain rfl : m = 0 := by omega
    simp
  · intro m hm; simp [Polynomial.coeff_one, Nat.ne_of_gt hm]

private theorem allPosUpTo_X_add_C {c : ℤ} (hc : 0 < c) : AllPosUpTo 1 (X + C c) := by
  constructor
  · intro m hm
    rcases m with _ | _ | m
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simpa using hc
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simp
    · omega
  · intro m hm
    rcases m with _ | _ | m
    · omega
    · omega
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simp

private theorem allPosUpTo_quad {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    AllPosUpTo 2 (C a * X ^ 2 + C b * X + C c) := by
  constructor
  · intro m hm
    rcases m with _ | _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; simpa using hc
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; simpa using hb
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; simpa using ha
    · omega
  · intro m hm
    rcases m with _ | _ | _ | m
    · omega
    · omega
    · omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp

private theorem allPosUpTo_posQ8 : AllPosUpTo 3 posQ8 := by
  unfold posQ8
  constructor
  · intro m hm
    rcases m with _ | _ | _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · omega
  · intro m hm
    rcases m with _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp

private theorem allPosUpTo_posQ9 : AllPosUpTo 6 posQ9 := by
  unfold posQ9
  constructor
  · intro m hm
    rcases m with _ | _ | _ | _ | _ | _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · omega
  · intro m hm
    rcases m with _ | _ | _ | _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp

private theorem allPosUpTo_mul {d₁ d₂ : ℕ} {p q : ℤ[X]}
    (hp : AllPosUpTo d₁ p) (hq : AllPosUpTo d₂ q) :
    AllPosUpTo (d₁ + d₂) (p * q) := by
  constructor
  · intro m hm
    rw [Polynomial.coeff_mul]
    have hnn : ∀ x ∈ Finset.antidiagonal m, 0 ≤ p.coeff x.1 * q.coeff x.2 := by
      intro x _
      have hp0 : 0 ≤ p.coeff x.1 := by
        by_cases h1 : x.1 ≤ d₁
        · exact le_of_lt (hp.1 x.1 h1)
        · rw [hp.2 x.1 (by omega)]
      have hq0 : 0 ≤ q.coeff x.2 := by
        by_cases h2 : x.2 ≤ d₂
        · exact le_of_lt (hq.1 x.2 h2)
        · rw [hq.2 x.2 (by omega)]
      exact mul_nonneg hp0 hq0
    set a : ℕ := min m d₁
    have hmem : (a, m - a) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (by dsimp only [a]; omega)
    have hpos : 0 < p.coeff a * q.coeff (m - a) :=
      mul_pos (hp.1 a (min_le_right m d₁)) (hq.1 (m - a) (by dsimp only [a]; omega))
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)
  · intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · rw [hp.2 x.1 h1, zero_mul]
    · rw [hq.2 x.2 (by omega), mul_zero]

private theorem allPosUpTo_pow {d : ℕ} {p : ℤ[X]} (hp : AllPosUpTo d p) (k : ℕ) :
    AllPosUpTo (k * d) (p ^ k) := by
  induction k with
  | zero => simpa using allPosUpTo_one
  | succ k ih =>
    have heq : (k + 1) * d = k * d + d := by ring
    rw [heq, pow_succ]
    exact allPosUpTo_mul ih hp

private theorem allPosUpTo_posPolyB0 : AllPosUpTo 752 posPolyB0 := by
  unfold posPolyB0
  have h0 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 3) (by norm_num)) 170
  have h1a := allPosUpTo_pow (allPosUpTo_X_add_C (c := 4) (by norm_num)) 131
  have h1b := allPosUpTo_pow (allPosUpTo_X_add_C (c := 4) (by norm_num)) 132
  have h1 := allPosUpTo_mul h1a h1b
  have h2 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 6) (by norm_num)) 194
  have h3 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 5) (by norm_num)) 50
  have h4 := allPosUpTo_pow (show AllPosUpTo 2 posQ4 by
    have h := allPosUpTo_quad (a := 1) (b := 9) (c := 19) (by norm_num) (by norm_num) (by norm_num)
    simpa [posQ4] using h) 11
  have h5 := allPosUpTo_pow (allPosUpTo_quad (a := 4) (b := 35) (c := 72) (by norm_num) (by norm_num) (by norm_num)) 8
  have h6 := allPosUpTo_pow (allPosUpTo_quad (a := 2) (b := 17) (c := 34) (by norm_num) (by norm_num) (by norm_num)) 12
  have h7 := allPosUpTo_pow (allPosUpTo_quad (a := 2) (b := 18) (c := 39) (by norm_num) (by norm_num) (by norm_num)) 2
  have h8 := allPosUpTo_posQ8
  have h9 := allPosUpTo_posQ9
  simpa [posQ5, posQ6, posQ7] using
    allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul
      (allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul h0 h1) h2) h3) h4) h5) h6) h7) h8) h9

private theorem allPosUpTo_posShiftPoly (j : Fin 4) : AllPosUpTo (shiftDeg j) (posShiftPoly j) := by
  fin_cases j
  · exact allPosUpTo_one
  · exact allPosUpTo_X_add_C (by norm_num)
  · exact allPosUpTo_X_add_C (by norm_num)
  · exact allPosUpTo_mul (allPosUpTo_X_add_C (by norm_num)) (allPosUpTo_X_add_C (by norm_num))

private theorem allPosUpTo_posPolyP (j : Fin 4) (n : ℕ) :
    AllPosUpTo (shiftDeg j + 1504 * n) (posPolyP j n) := by
  unfold posPolyP
  have hB2 := allPosUpTo_pow allPosUpTo_posPolyB0 2
  have hBn := allPosUpTo_pow hB2 n
  rw [show n * (2 * 752) = 1504 * n by omega] at hBn
  exact allPosUpTo_mul (allPosUpTo_posShiftPoly j) hBn

private theorem basePolyB0_comp_neg_X : basePolyB0.comp (-X) = posPolyB0 := by
  have flin : ∀ c : ℤ, (X - C c).comp (-X) = -(X + C c) := fun c => by
    simp [Polynomial.sub_comp]; ring
  have f4 : q4Z.comp (-X) = posQ4 := by
    simp [q4Z, posQ4, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]
  have f5 : q5Z.comp (-X) = posQ5 := by
    simp [q5Z, posQ5, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]
  have f6 : q6Z.comp (-X) = posQ6 := by
    simp [q6Z, posQ6, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]
  have f7 : q7Z.comp (-X) = posQ7 := by
    simp [q7Z, posQ7, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]
  have f8 : q8Z.comp (-X) = -posQ8 := by
    simp [q8Z, posQ8, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]; ring
  have f9 : q9Z.comp (-X) = posQ9 := by
    simp [q9Z, posQ9, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]; ring
  unfold basePolyB0 posPolyB0
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, q0Z, q1Z, q2Z, q3Z,
    flin, f4, f5, f6, f7, f8, f9]
  have e170 : (-(X + C (3 : ℤ))) ^ 170 = (X + C 3) ^ 170 := by rw [neg_pow]; norm_num
  have e131 : (-(X + C (4 : ℤ))) ^ 131 = -((X + C 4) ^ 131) := by rw [neg_pow]; norm_num
  have e132 : (-(X + C (4 : ℤ))) ^ 132 = (X + C 4) ^ 132 := by rw [neg_pow]; norm_num
  have e194 : (-(X + C (6 : ℤ))) ^ 194 = (X + C 6) ^ 194 := by rw [neg_pow]; norm_num
  have e50 : (-(X + C (5 : ℤ))) ^ 50 = (X + C 5) ^ 50 := by rw [neg_pow]; norm_num
  rw [e170, e131, e132, e194, e50]
  generalize (X + C (3 : ℤ)) ^ 170 = a0, (X + C (4 : ℤ)) ^ 131 = a1a, (X + C (4 : ℤ)) ^ 132 = a1b,
    (X + C (6 : ℤ)) ^ 194 = a2, (X + C (5 : ℤ)) ^ 50 = a3, posQ4 ^ 11 = a4, posQ5 ^ 8 = a5,
    posQ6 ^ 12 = a6, posQ7 ^ 2 = a7, posQ8 = a8, posQ9 = a9
  ring

private theorem shiftPoly_comp_neg_X (j : Fin 4) :
    (shiftPoly j).comp (-X) = (-1 : ℤ[X]) ^ shiftDeg j * posShiftPoly j := by
  have flin : ∀ c : ℤ, (X - C c).comp (-X) = -(X + C c) := fun c => by
    simp [Polynomial.sub_comp]; ring
  fin_cases j
  · simp [shiftPoly, shiftDeg, posShiftPoly]
  · simp only [shiftPoly, shiftDeg, posShiftPoly, flin]; ring
  · simp only [shiftPoly, shiftDeg, posShiftPoly, flin]; ring
  · simp only [shiftPoly, shiftDeg, posShiftPoly, Polynomial.mul_comp, flin]; ring

private theorem polyP_comp_neg_X (j : Fin 4) (n : ℕ) :
    (polyP j n).comp (-X) = (-1 : ℤ[X]) ^ shiftDeg j * posPolyP j n := by
  have hB : basePolyB.comp (-X) = posPolyB0 ^ 2 := by
    simp [basePolyB, Polynomial.pow_comp, basePolyB0_comp_neg_X]
  simp only [polyP, posPolyP, Polynomial.mul_comp, Polynomial.pow_comp,
    shiftPoly_comp_neg_X, hB, mul_assoc]

private theorem coeffQ_eq_sign_mul_pos (j : Fin 4) (n : ℕ) :
    coeffQ j n = (-1 : ℤ) ^ shiftDeg j * (posPolyP j n).coeff (752 * n) := by
  have hcomp := congrArg (fun f => f.coeff (752 * n)) (polyP_comp_neg_X j n)
  have hlhs : ((polyP j n).comp (-X)).coeff (752 * n) = (polyP j n).coeff (752 * n) := by
    have h1 : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
    rw [h1, coeff_comp_C_mul_X]
    have hev : (-1 : ℤ) ^ (752 * n) = 1 := by
      rw [show 752 * n = 2 * (376 * n) by omega, pow_mul]; norm_num
    rw [hev, mul_one]
  have hrhs : ((-1 : ℤ[X]) ^ shiftDeg j * posPolyP j n).coeff (752 * n) =
      (-1 : ℤ) ^ shiftDeg j * (posPolyP j n).coeff (752 * n) := by
    rw [show (-1 : ℤ[X]) ^ shiftDeg j = C ((-1 : ℤ) ^ shiftDeg j) by simp, Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hcomp
  exact hcomp

private theorem posPolyP_coeff_752n_pos (j : Fin 4) (n : ℕ) :
    0 < (posPolyP j n).coeff (752 * n) :=
  (allPosUpTo_posPolyP j n).1 (752 * n) (by omega)

private theorem coeffQ_sign_0 (n : ℕ) : 0 < coeffQ ⟨0, by decide⟩ n := by
  rw [coeffQ_eq_sign_mul_pos]; simpa [shiftDeg] using posPolyP_coeff_752n_pos ⟨0, by decide⟩ n
private theorem coeffQ_sign_1 (n : ℕ) : coeffQ ⟨1, by decide⟩ n < 0 := by
  rw [coeffQ_eq_sign_mul_pos]
  have h := posPolyP_coeff_752n_pos ⟨1, by decide⟩ n
  simp only [shiftDeg, pow_one, neg_mul, one_mul]; linarith
private theorem coeffQ_sign_2 (n : ℕ) : coeffQ ⟨2, by decide⟩ n < 0 := by
  rw [coeffQ_eq_sign_mul_pos]
  have h := posPolyP_coeff_752n_pos ⟨2, by decide⟩ n
  simp only [shiftDeg, pow_one, neg_mul, one_mul]; linarith
private theorem coeffQ_sign_3 (n : ℕ) : 0 < coeffQ ⟨3, by decide⟩ n := by
  rw [coeffQ_eq_sign_mul_pos]
  have h := posPolyP_coeff_752n_pos ⟨3, by decide⟩ n
  simp only [shiftDeg]; norm_num; exact h

private theorem aeval_posPolyB0 (r : ℝ) :
    Polynomial.aeval r posPolyB0 =
      (r + 3) ^ 170 * ((r + 4) ^ 131 * (r + 4) ^ 132) * (r + 6) ^ 194 * (r + 5) ^ 50 *
        (r ^ 2 + 9 * r + 19) ^ 11 * (4 * r ^ 2 + 35 * r + 72) ^ 8 *
        (2 * r ^ 2 + 17 * r + 34) ^ 12 * (2 * r ^ 2 + 18 * r + 39) ^ 2 *
        (3 * r ^ 3 + 40 * r ^ 2 + 174 * r + 246) *
        (2 * r ^ 6 + 60 * r ^ 5 + 734 * r ^ 4 + 4690 * r ^ 3 + 16513 * r ^ 2 + 30380 * r + 22824) := by
  simp only [posPolyB0, posQ4, posQ5, posQ6, posQ7, posQ8, posQ9,
    map_mul, map_pow, map_add, aeval_X, map_ofNat]

/-- Pure-`ℕ` kernel verification of `posPolyB0(17/4) / (17/4)^376 ≤ (91863 / 5000)^376`
(every literal exponent `≤ 194 < 256`). -/
private def qSaddleLHS : ℕ :=
  29 ^ 170 * (33 ^ 131 * 33 ^ 132) * 41 ^ 194 * 37 ^ 50 *
    1205 ^ 11 * 293 ^ 8 * 1139 ^ 12 * 1213 ^ 2 * 124051 * 2344318729 *
    (5000 ^ 188 * 5000 ^ 188)

private def qSaddleRHS : ℕ :=
  (91863 ^ 188 * 91863 ^ 188) * (17 ^ 188 * 17 ^ 188) * (16 ^ 176 * 2)

private theorem qSaddle_nat_le : qSaddleLHS ≤ qSaddleRHS :=
  Nat.le_of_ble_eq_true rfl

private theorem posPolyB0_at_17_4_le :
    Polynomial.aeval ((17 : ℝ) / 4) posPolyB0 / (((17 : ℝ) / 4) ^ 188 * ((17 : ℝ) / 4) ^ 188) ≤
      ((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188 := by
  rw [aeval_posPolyB0]
  have h0 : (17 : ℝ) / 4 + 3 = 29 / 4 := by norm_num
  have h1 : (17 : ℝ) / 4 + 4 = 33 / 4 := by norm_num
  have h2 : (17 : ℝ) / 4 + 6 = 41 / 4 := by norm_num
  have h3 : (17 : ℝ) / 4 + 5 = 37 / 4 := by norm_num
  have h4 : ((17 : ℝ) / 4) ^ 2 + 9 * (17 / 4) + 19 = 1205 / 16 := by norm_num
  have h5 : 4 * ((17 : ℝ) / 4) ^ 2 + 35 * (17 / 4) + 72 = 293 := by norm_num
  have h6 : 2 * ((17 : ℝ) / 4) ^ 2 + 17 * (17 / 4) + 34 = 1139 / 8 := by norm_num
  have h7 : 2 * ((17 : ℝ) / 4) ^ 2 + 18 * (17 / 4) + 39 = 1213 / 8 := by norm_num
  have h8 : 3 * ((17 : ℝ) / 4) ^ 3 + 40 * ((17 : ℝ) / 4) ^ 2 + 174 * (17 / 4) + 246 = 124051 / 64 := by
    norm_num
  have h9 : 2 * ((17 : ℝ) / 4) ^ 6 + 60 * ((17 : ℝ) / 4) ^ 5 + 734 * ((17 : ℝ) / 4) ^ 4 +
      4690 * ((17 : ℝ) / 4) ^ 3 + 16513 * ((17 : ℝ) / 4) ^ 2 + 30380 * (17 / 4) + 22824 =
      2344318729 / 2048 := by norm_num
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hnatR : (qSaddleLHS : ℝ) ≤ (qSaddleRHS : ℝ) := Nat.cast_le.mpr qSaddle_nat_le
  simp only [qSaddleLHS, qSaddleRHS, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  have hden_eq :
      (4 : ℝ) ^ 170 * ((4 : ℝ) ^ 131 * (4 : ℝ) ^ 132) * (4 : ℝ) ^ 194 * (4 : ℝ) ^ 50 *
        (16 : ℝ) ^ 11 * (8 : ℝ) ^ 12 * (8 : ℝ) ^ 2 * 64 * 2048 =
      ((4 : ℝ) ^ 188 * (4 : ℝ) ^ 188) * ((16 : ℝ) ^ 176 * 2) := by
    have p4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have p8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    have p16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    have p64 : (64 : ℝ) = 2 ^ 6 := by norm_num
    have p2048 : (2048 : ℝ) = 2 ^ 11 := by norm_num
    rw [p4, p8, p16, p64, p2048]
    simp only [← pow_mul, ← pow_succ, ← pow_add]
  have hlhs_eq :
      (29 / 4 : ℝ) ^ 170 * ((33 / 4) ^ 131 * (33 / 4) ^ 132) * (41 / 4) ^ 194 * (37 / 4) ^ 50 *
        (1205 / 16) ^ 11 * 293 ^ 8 * (1139 / 8) ^ 12 * (1213 / 8) ^ 2 * (124051 / 64) *
        (2344318729 / 2048) / ((17 / 4) ^ 188 * (17 / 4) ^ 188) =
      ((29 : ℝ) ^ 170 * ((33 : ℝ) ^ 131 * (33 : ℝ) ^ 132) * (41 : ℝ) ^ 194 * (37 : ℝ) ^ 50 *
        (1205 : ℝ) ^ 11 * (293 : ℝ) ^ 8 * (1139 : ℝ) ^ 12 * (1213 : ℝ) ^ 2 * 124051 * 2344318729) /
      (((17 : ℝ) ^ 188 * (17 : ℝ) ^ 188) * ((16 : ℝ) ^ 176 * 2)) := by
    simp only [div_pow]
    have h4_170 : (4 : ℝ) ^ 170 ≠ 0 := by positivity
    have h4_131 : (4 : ℝ) ^ 131 ≠ 0 := by positivity
    have h4_132 : (4 : ℝ) ^ 132 ≠ 0 := by positivity
    have h4_194 : (4 : ℝ) ^ 194 ≠ 0 := by positivity
    have h4_50 : (4 : ℝ) ^ 50 ≠ 0 := by positivity
    have h4_188 : (4 : ℝ) ^ 188 ≠ 0 := by positivity
    have h17_188 : (17 : ℝ) ^ 188 ≠ 0 := by positivity
    have h16_11 : (16 : ℝ) ^ 11 ≠ 0 := by positivity
    have h16_176 : (16 : ℝ) ^ 176 ≠ 0 := by positivity
    have h8_12 : (8 : ℝ) ^ 12 ≠ 0 := by positivity
    have h8_2 : (8 : ℝ) ^ 2 ≠ 0 := by positivity
    generalize (29 : ℝ) ^ 170 = n0, (33 : ℝ) ^ 131 = n1a, (33 : ℝ) ^ 132 = n1b,
      (41 : ℝ) ^ 194 = n2, (37 : ℝ) ^ 50 = n3, (1205 : ℝ) ^ 11 = n4, (293 : ℝ) ^ 8 = n5,
      (1139 : ℝ) ^ 12 = n6, (1213 : ℝ) ^ 2 = n7
    generalize (17 : ℝ) ^ 188 = d17 at h17_188 ⊢
    generalize (4 : ℝ) ^ 170 = c0, (4 : ℝ) ^ 131 = c1a, (4 : ℝ) ^ 132 = c1b,
      (4 : ℝ) ^ 194 = c2, (4 : ℝ) ^ 50 = c3, (4 : ℝ) ^ 188 = c188,
      (16 : ℝ) ^ 11 = d16, (16 : ℝ) ^ 176 = d16b, (8 : ℝ) ^ 12 = d8a, (8 : ℝ) ^ 2 = d8b
      at hden_eq h4_170 h4_131 h4_132 h4_194 h4_50 h4_188 h16_11 h16_176 h8_12 h8_2 ⊢
    field_simp
    calc n0 * n1a * n1b * n2 * n3 * n4 * n5 * n6 * n7 * c188 ^ 2 * d16b * 2
        = n0 * n1a * n1b * n2 * n3 * n4 * n5 * n6 * n7 * (c188 * c188 * (d16b * 2)) := by ring
      _ = n0 * n1a * n1b * n2 * n3 * n4 * n5 * n6 * n7 *
            (c0 * (c1a * c1b) * c2 * c3 * d16 * d8a * d8b * 64 * 2048) := by rw [← hden_eq]
      _ = _ := by ring
  rw [hlhs_eq, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Elementary real saddle bound on `|q_n^{(j)}|` (zero complex analysis!). -/
private theorem abs_coeffQ_le (j : Fin 4) (n : ℕ) :
    |(coeffQ j n : ℝ)| ≤ 60 * ((((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188) ^ 2) ^ n := by
  have habs : |(coeffQ j n : ℝ)| = ((posPolyP j n).coeff (752 * n) : ℝ) := by
    rw [coeffQ_eq_sign_mul_pos]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Int.cast_pos.mpr (posPolyP_coeff_752n_pos j n))]
  rw [habs]
  set r : ℝ := 17 / 4
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  have hdeg : (posPolyP j n).natDegree < 1504 * n + 3 := by
    have hle : (posPolyP j n).natDegree ≤ shiftDeg j + 1504 * n :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => (allPosUpTo_posPolyP j n).2 m hm
    have hs : shiftDeg j ≤ 2 := by fin_cases j <;> decide
    omega
  have hsingle : ((posPolyP j n).coeff (752 * n) : ℝ) * r ^ (752 * n) ≤
      Polynomial.aeval r (posPolyP j n) := by
    rw [Polynomial.aeval_eq_sum_range' hdeg]
    have hnn : ∀ m ∈ Finset.range (1504 * n + 3),
        0 ≤ ((posPolyP j n).coeff m : ℝ) * r ^ m := by
      intro m _
      have hc : 0 ≤ ((posPolyP j n).coeff m : ℝ) := by
        by_cases hm : m ≤ shiftDeg j + 1504 * n
        · exact le_of_lt (Int.cast_pos.mpr ((allPosUpTo_posPolyP j n).1 m hm))
        · rw [(allPosUpTo_posPolyP j n).2 m (by omega)]; simp
      exact mul_nonneg hc (pow_nonneg hr_pos.le m)
    have hmem : 752 * n ∈ Finset.range (1504 * n + 3) := Finset.mem_range.mpr (by omega)
    simpa [Algebra.smul_def] using Finset.single_le_sum hnn hmem
  have hsh : Polynomial.aeval r (posShiftPoly j) ≤ 60 := by
    fin_cases j <;> simp [posShiftPoly, r, map_ofNat] <;> norm_num
  have hB0_nn : 0 ≤ Polynomial.aeval r posPolyB0 := by
    rw [aeval_posPolyB0]; dsimp only [r]; positivity
  have hr376 : r ^ 188 * r ^ 188 = r ^ 376 := by rw [← pow_add]
  have hdiv : ((posPolyP j n).coeff (752 * n) : ℝ) ≤
      Polynomial.aeval r (posShiftPoly j) *
        ((Polynomial.aeval r posPolyB0 / (r ^ 188 * r ^ 188)) ^ 2) ^ n := by
    have hrpow : ((r ^ 188 * r ^ 188) ^ 2) ^ n = r ^ (752 * n) := by
      rw [hr376, ← pow_mul, ← pow_mul]; congr 1; omega
    have haev : Polynomial.aeval r (posPolyP j n) =
        Polynomial.aeval r (posShiftPoly j) * (Polynomial.aeval r posPolyB0 ^ 2) ^ n := by
      simp only [posPolyP, map_mul, map_pow]
    rw [div_pow, div_pow, hrpow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [hsingle, haev]
  have hpow2 : (Polynomial.aeval r posPolyB0 / (r ^ 188 * r ^ 188)) ^ 2 ≤
      (((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188) ^ 2 :=
    pow_le_pow_left₀ (by positivity) posPolyB0_at_17_4_le 2
  have hpow := pow_le_pow_left₀ (by positivity) hpow2 n
  exact le_trans hdiv (mul_le_mul hsh hpow (by positivity) (by norm_num))

end PositiveCoeffsAndSaddle

/-!
## 3. Universal All-Real-Roots Log-Concavity Engine & 19-Lobe Supremum Bound
-/

section NineteenLobeConcavity

/-- Elementary IVT root extractor: if a polynomial `P : ℝ[X]` changes sign on `(a, b)`,
there exists a root `r ∈ (a, b)`. -/
private theorem exists_root_Ioo_of_sign_change (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hsign : (P.eval a < 0 ∧ 0 < P.eval b) ∨ (0 < P.eval a ∧ P.eval b < 0)) :
    ∃ r : ℝ, a < r ∧ r < b ∧ P.eval r = 0 := by
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (P.eval a) (P.eval b) := ⟨ha, hb⟩
    rcases intermediate_value_Ioo (le_of_lt hab) hcont hmem with ⟨r, hr, h0⟩
    exact ⟨r, hr.1, hr.2, h0⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (P.eval b) (P.eval a) := ⟨hb, ha⟩
    rcases intermediate_value_Ioo' (le_of_lt hab) hcont hmem with ⟨r, hr, h0⟩
    exact ⟨r, hr.1, hr.2, h0⟩

/-- **Universal All-Real-Roots Factorization Theorem**: if `P : ℝ[X]` has `natDegree ≤ d`,
`coeff d = a ≠ 0`, and `d` strictly increasing real roots `r : Fin d → ℝ`, then
`P = C a * ∏ i : Fin d, (X - C (r i))`! -/
private theorem poly_eq_C_mul_prod_of_roots {d : ℕ} (P : ℝ[X]) (a : ℝ) (_ha : a ≠ 0)
    (hdeg : P.natDegree ≤ d) (hlead : P.coeff d = a)
    (r : Fin d → ℝ) (hmono : StrictMono r) (hroots : ∀ i, P.eval (r i) = 0) :
    P = C a * ∏ i : Fin d, (X - C (r i)) := by
  set prodP : ℝ[X] := ∏ i : Fin d, (X - C (r i))
  let Q : ℝ[X] := C a * prodP
  have hprod_monic : prodP.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
  have hprod_deg : prodP.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  have hQ_deg : Q.natDegree ≤ d := by
    have h := Polynomial.natDegree_C_mul_le a prodP
    dsimp only [Q]; omega
  have hQ_coeff : Q.coeff d = a := by
    dsimp only [Q]
    rw [Polynomial.coeff_C_mul, ← hprod_deg, ← Polynomial.leadingCoeff, hprod_monic.leadingCoeff, mul_one]
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg_lt : (P - Q).natDegree < d := by
    have hle : (P - Q).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le P Q) (max_le hdeg hQ_deg)
    have hcd : (P - Q).coeff d = 0 := by rw [Polynomial.coeff_sub, hlead, hQ_coeff, sub_self]
    by_contra hge
    have heq : (P - Q).natDegree = d := by omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    rw [Polynomial.leadingCoeff, heq] at hlc
    exact hlc hcd
  have hsub_root : ∀ i : Fin d, (P - Q).eval (r i) = 0 := by
    intro i
    rw [Polynomial.eval_sub, hroots i]
    have hQi : Q.eval (r i) = 0 := by
      dsimp only [Q, prodP]
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : ∏ j : Fin d, (X - C (r j)).eval (r i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [h0, mul_zero]
    rw [hQi, sub_zero]
  have hcard_le : (Finset.univ.image r).card ≤ (P - Q).roots.card := by
    have hsub : (Finset.univ.image r) ⊆ (P - Q).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr (hsub_root i))
    exact le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
  have himg_card : (Finset.univ.image r).card = d := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  have hroots_le := Polynomial.card_roots' (P - Q)
  omega

private theorem hasDerivAt_log_abs_comp {f : ℝ → ℝ} {f' z : ℝ}
    (hf : HasDerivAt f f' z) (hne : f z ≠ 0) :
    HasDerivAt (fun x => Real.log |f x|) (f' / f z) z := by
  have h1 := (Real.hasDerivAt_log hne).comp z hf
  have h2 : (Real.log ∘ f) = (fun x => Real.log |f x|) := by
    ext x; exact (Real.log_abs (f x)).symm
  rw [h2] at h1
  simpa [div_eq_mul_inv, mul_comm] using h1

/-- **Universal All-Real-Roots Second-Log-Derivative Nonpositivity Theorem**:
if `P = C a * ∏ i : Fin d, (X - C (r i))` (`a ≠ 0`) and `z ≠ r i` for all `i`, then
1. `P.eval z ≠ 0`,
2. `HasDerivAt (fun x => Real.log |P.eval x|) (P.derivative.eval z / P.eval z) z`,
3. `HasDerivAt (fun x => P.derivative.eval x / P.eval x) (-(∑ i : Fin d, 1 / (z - r i) ^ 2)) z`
   with `-(∑ i : Fin d, 1 / (z - r i) ^ 2) ≤ 0`! -/
private theorem hasDerivAt_logDeriv_of_prod {d : ℕ} {P : ℝ[X]} {a : ℝ} (ha : a ≠ 0)
    {r : Fin d → ℝ} (hfac : P = C a * ∏ i : Fin d, (X - C (r i)))
    {z : ℝ} (hz : ∀ i, z ≠ r i) :
    P.eval z ≠ 0 ∧
    HasDerivAt (fun x => Real.log |P.eval x|) (P.derivative.eval z / P.eval z) z ∧
    ∃ d2 : ℝ, d2 ≤ 0 ∧ HasDerivAt (fun x => P.derivative.eval x / P.eval x) d2 z := by
  have heval : ∀ x : ℝ, P.eval x = a * ∏ i : Fin d, (x - r i) := by
    intro x; rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ => by simp
  have hPz : P.eval z ≠ 0 := by
    rw [heval]
    exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i))
  have hd_poly : HasDerivAt (fun x => Real.log |P.eval x|) (P.derivative.eval z / P.eval z) z :=
    hasDerivAt_log_abs_comp (Polynomial.hasDerivAt P z) hPz
  -- Prove `P.derivative.eval x / P.eval x = ∑ i, 1 / (x - r i)` on a neighborhood of `z`!
  have heq_nbhd : ∀ᶠ x in nhds z, P.derivative.eval x / P.eval x = ∑ i : Fin d, 1 / (x - r i) := by
    have hev : ∀ᶠ x in nhds z, ∀ i : Fin d, x ≠ r i := by
      have hfin : ∀ i : Fin d, ∀ᶠ x in nhds z, x ≠ r i := fun i =>
        continuous_id.continuousAt.eventually_ne (hz i)
      exact Filter.eventually_all.mpr hfin
    filter_upwards [hev] with x hx
    have hPx : P.eval x ≠ 0 := by
      rw [heval]
      exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i))
    have hd1 : HasDerivAt (fun t => Real.log |P.eval t|) (P.derivative.eval x / P.eval x) x :=
      hasDerivAt_log_abs_comp (Polynomial.hasDerivAt P x) hPx
    have hd2 : HasDerivAt (fun t => Real.log |a| + ∑ i : Fin d, Real.log |t - r i|)
        (∑ i : Fin d, 1 / (x - r i)) x := by
      have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
        (A := fun i t => Real.log |t - r i|) (A' := fun i => 1 / (x - r i))
        (fun i _ => hasDerivAt_log_abs_comp ((hasDerivAt_id x).sub_const (r i)) (sub_ne_zero.mpr (hx i)))
      have hadd := (hasDerivAt_const x (Real.log |a|)).add hs
      convert hadd using 1
      rw [zero_add]
    have hd2' : HasDerivAt (fun t => Real.log |P.eval t|) (∑ i : Fin d, 1 / (x - r i)) x := by
      refine hd2.congr_of_eventuallyEq ?_
      have hev_t : ∀ᶠ t in nhds x, ∀ i : Fin d, t ≠ r i :=
        Filter.eventually_all.mpr fun i => continuous_id.continuousAt.eventually_ne (hx i)
      filter_upwards [hev_t] with t ht
      rw [heval, abs_mul, Real.log_mul (abs_ne_zero.mpr ha)
        (abs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i)))]
      congr 1
      rw [Finset.abs_prod, Real.log_prod fun i _ => abs_ne_zero.mpr (sub_ne_zero.mpr (ht i))]
    exact hd1.unique hd2'
  have hd_sum : HasDerivAt (fun x => ∑ i : Fin d, 1 / (x - r i))
      (∑ i : Fin d, -(1 / (z - r i) ^ 2)) z := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
      (A := fun i x => (1 : ℝ) / (x - r i)) (A' := fun i => -((1 : ℝ) / (z - r i) ^ 2))
      (fun i _ => by
        have h := (hasDerivAt_const z (1 : ℝ)).div ((hasDerivAt_id z).sub_const (r i))
          (sub_ne_zero.mpr (hz i))
        convert h using 1
        · ext x; simp
        · simp; ring)
    exact hs
  have hd_final : HasDerivAt (fun x => P.derivative.eval x / P.eval x)
      (∑ i : Fin d, -(1 / (z - r i) ^ 2)) z :=
    hd_sum.congr_of_eventuallyEq heq_nbhd
  have hd2_le : ∑ i : Fin d, -((1 : ℝ) / (z - r i) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by
      have : 0 ≤ (1 : ℝ) / (z - r i) ^ 2 := by positivity
      linarith
  exact ⟨hPz, hd_poly, _, hd2_le, hd_final⟩

-- Real versions of `Q4..Q9` for root extraction & exact rational derivative evaluation
private noncomputable def q4R : ℝ[X] := X ^ 2 - C 9 * X + C 19
private noncomputable def q5R : ℝ[X] := C 4 * X ^ 2 - C 35 * X + C 72
private noncomputable def q6R : ℝ[X] := C 2 * X ^ 2 - C 17 * X + C 34
private noncomputable def q7R : ℝ[X] := C 2 * X ^ 2 - C 18 * X + C 39
private noncomputable def q8R : ℝ[X] := C 3 * X ^ 3 - C 40 * X ^ 2 + C 174 * X - C 246
private noncomputable def q9R : ℝ[X] :=
  C 2 * X ^ 6 - C 60 * X ^ 5 + C 734 * X ^ 4 - C 4690 * X ^ 3 +
    C 16513 * X ^ 2 - C 30380 * X + C 22824

private theorem eval_q4R (x : ℝ) : q4R.eval x = evalQ4 x := by simp [q4R, evalQ4]
private theorem eval_q5R (x : ℝ) : q5R.eval x = evalQ5 x := by simp [q5R, evalQ5]
private theorem eval_q6R (x : ℝ) : q6R.eval x = evalQ6 x := by simp [q6R, evalQ6]
private theorem eval_q7R (x : ℝ) : q7R.eval x = evalQ7 x := by simp [q7R, evalQ7]
private theorem eval_q8R (x : ℝ) : q8R.eval x = evalQ8 x := by simp [q8R, evalQ8]
private theorem eval_q9R (x : ℝ) : q9R.eval x = evalQ9 x := by simp [q9R, evalQ9]

private theorem eval_deriv_q4R (x : ℝ) : q4R.derivative.eval x = 2 * x - 9 := by
  simp [q4R, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]
private theorem eval_deriv_q5R (x : ℝ) : q5R.derivative.eval x = 8 * x - 35 := by
  simp [q5R, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]; ring
private theorem eval_deriv_q6R (x : ℝ) : q6R.derivative.eval x = 4 * x - 17 := by
  simp [q6R, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]; ring
private theorem eval_deriv_q7R (x : ℝ) : q7R.derivative.eval x = 4 * x - 18 := by
  simp [q7R, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]; ring
private theorem eval_deriv_q8R (x : ℝ) : q8R.derivative.eval x = 9 * x ^ 2 - 80 * x + 174 := by
  simp [q8R, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]; ring
private theorem eval_deriv_q9R (x : ℝ) :
    q9R.derivative.eval x =
      12 * x ^ 5 - 300 * x ^ 4 + 2936 * x ^ 3 - 14070 * x ^ 2 + 33026 * x - 30380 := by
  simp [q9R, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]; ring

/-- Package of all 17 non-integer real roots of `Q4..Q9` with tight `1/10000` IVT brackets and
exact linear factorizations. -/
private structure IBRealRoots where
  r4 : Fin 2 → ℝ
  r5 : Fin 2 → ℝ
  r6 : Fin 2 → ℝ
  r7 : Fin 2 → ℝ
  r8 : Fin 3 → ℝ
  r9 : Fin 6 → ℝ
  h4_lo : (33819 / 10000 : ℝ) < r4 0 ∧ r4 0 < 33820 / 10000
  h4_hi : (56180 / 10000 : ℝ) < r4 1 ∧ r4 1 < 56181 / 10000
  h5_lo : (33069 / 10000 : ℝ) < r5 0 ∧ r5 0 < 33070 / 10000
  h5_hi : (54430 / 10000 : ℝ) < r5 1 ∧ r5 1 < 54431 / 10000
  h6_lo : (32192 / 10000 : ℝ) < r6 0 ∧ r6 0 < 32193 / 10000
  h6_hi : (52807 / 10000 : ℝ) < r6 1 ∧ r6 1 < 52808 / 10000
  h7_lo : (36339 / 10000 : ℝ) < r7 0 ∧ r7 0 < 36340 / 10000
  h7_hi : (53660 / 10000 : ℝ) < r7 1 ∧ r7 1 < 53661 / 10000
  h8_0 : (32517 / 10000 : ℝ) < r8 0 ∧ r8 0 < 32518 / 10000
  h8_1 : (46022 / 10000 : ℝ) < r8 1 ∧ r8 1 < 46023 / 10000
  h8_2 : (54793 / 10000 : ℝ) < r8 2 ∧ r8 2 < 54794 / 10000
  h9_0 : (31064 / 10000 : ℝ) < r9 0 ∧ r9 0 < 31065 / 10000
  h9_1 : (32715 / 10000 : ℝ) < r9 1 ∧ r9 1 < 32716 / 10000
  h9_2 : (47376 / 10000 : ℝ) < r9 2 ∧ r9 2 < 47377 / 10000
  h9_3 : (53795 / 10000 : ℝ) < r9 3 ∧ r9 3 < 53796 / 10000
  h9_4 : (55128 / 10000 : ℝ) < r9 4 ∧ r9 4 < 55129 / 10000
  h9_5 : (79918 / 10000 : ℝ) < r9 5 ∧ r9 5 < 79919 / 10000
  fac4 : q4R = C 1 * ∏ i : Fin 2, (X - C (r4 i))
  fac5 : q5R = C 4 * ∏ i : Fin 2, (X - C (r5 i))
  fac6 : q6R = C 2 * ∏ i : Fin 2, (X - C (r6 i))
  fac7 : q7R = C 2 * ∏ i : Fin 2, (X - C (r7 i))
  fac8 : q8R = C 3 * ∏ i : Fin 3, (X - C (r8 i))
  fac9 : q9R = C 2 * ∏ i : Fin 6, (X - C (r9 i))

private theorem exists_roots_q4 :
    ∃ r : Fin 2 → ℝ,
      ((33819 / 10000 : ℝ) < r 0 ∧ r 0 < 33820 / 10000) ∧
      ((56180 / 10000 : ℝ) < r 1 ∧ r 1 < 56181 / 10000) ∧
      q4R = C 1 * ∏ i : Fin 2, (X - C (r i)) := by
  have ⟨r0, h0a, h0b, h0z⟩ := exists_root_Ioo_of_sign_change q4R (a := 33819 / 10000) (b := 33820 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q4R]; unfold evalQ4; norm_num, by rw [eval_q4R]; unfold evalQ4; norm_num⟩)
  have ⟨r1, h1a, h1b, h1z⟩ := exists_root_Ioo_of_sign_change q4R (a := 56180 / 10000) (b := 56181 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q4R]; unfold evalQ4; norm_num, by rw [eval_q4R]; unfold evalQ4; norm_num⟩)
  refine ⟨![r0, r1], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩,
    poly_eq_C_mul_prod_of_roots q4R 1 (by norm_num) (by unfold q4R; compute_degree!)
      (by simp [q4R]) ![r0, r1]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all; linarith)
      (fun i => by fin_cases i <;> simpa)⟩

private theorem exists_roots_q5 :
    ∃ r : Fin 2 → ℝ,
      ((33069 / 10000 : ℝ) < r 0 ∧ r 0 < 33070 / 10000) ∧
      ((54430 / 10000 : ℝ) < r 1 ∧ r 1 < 54431 / 10000) ∧
      q5R = C 4 * ∏ i : Fin 2, (X - C (r i)) := by
  have ⟨r0, h0a, h0b, h0z⟩ := exists_root_Ioo_of_sign_change q5R (a := 33069 / 10000) (b := 33070 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q5R]; unfold evalQ5; norm_num, by rw [eval_q5R]; unfold evalQ5; norm_num⟩)
  have ⟨r1, h1a, h1b, h1z⟩ := exists_root_Ioo_of_sign_change q5R (a := 54430 / 10000) (b := 54431 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q5R]; unfold evalQ5; norm_num, by rw [eval_q5R]; unfold evalQ5; norm_num⟩)
  refine ⟨![r0, r1], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩,
    poly_eq_C_mul_prod_of_roots q5R 4 (by norm_num) (by unfold q5R; compute_degree!)
      (by simp [q5R]) ![r0, r1]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all; linarith)
      (fun i => by fin_cases i <;> simpa)⟩

private theorem exists_roots_q6 :
    ∃ r : Fin 2 → ℝ,
      ((32192 / 10000 : ℝ) < r 0 ∧ r 0 < 32193 / 10000) ∧
      ((52807 / 10000 : ℝ) < r 1 ∧ r 1 < 52808 / 10000) ∧
      q6R = C 2 * ∏ i : Fin 2, (X - C (r i)) := by
  have ⟨r0, h0a, h0b, h0z⟩ := exists_root_Ioo_of_sign_change q6R (a := 32192 / 10000) (b := 32193 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q6R]; unfold evalQ6; norm_num, by rw [eval_q6R]; unfold evalQ6; norm_num⟩)
  have ⟨r1, h1a, h1b, h1z⟩ := exists_root_Ioo_of_sign_change q6R (a := 52807 / 10000) (b := 52808 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q6R]; unfold evalQ6; norm_num, by rw [eval_q6R]; unfold evalQ6; norm_num⟩)
  refine ⟨![r0, r1], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩,
    poly_eq_C_mul_prod_of_roots q6R 2 (by norm_num) (by unfold q6R; compute_degree!)
      (by simp [q6R]) ![r0, r1]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all; linarith)
      (fun i => by fin_cases i <;> simpa)⟩

private theorem exists_roots_q7 :
    ∃ r : Fin 2 → ℝ,
      ((36339 / 10000 : ℝ) < r 0 ∧ r 0 < 36340 / 10000) ∧
      ((53660 / 10000 : ℝ) < r 1 ∧ r 1 < 53661 / 10000) ∧
      q7R = C 2 * ∏ i : Fin 2, (X - C (r i)) := by
  have ⟨r0, h0a, h0b, h0z⟩ := exists_root_Ioo_of_sign_change q7R (a := 36339 / 10000) (b := 36340 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q7R]; unfold evalQ7; norm_num, by rw [eval_q7R]; unfold evalQ7; norm_num⟩)
  have ⟨r1, h1a, h1b, h1z⟩ := exists_root_Ioo_of_sign_change q7R (a := 53660 / 10000) (b := 53661 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q7R]; unfold evalQ7; norm_num, by rw [eval_q7R]; unfold evalQ7; norm_num⟩)
  refine ⟨![r0, r1], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩,
    poly_eq_C_mul_prod_of_roots q7R 2 (by norm_num) (by unfold q7R; compute_degree!)
      (by simp [q7R]) ![r0, r1]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all; linarith)
      (fun i => by fin_cases i <;> simpa)⟩

private theorem exists_roots_q8 :
    ∃ r : Fin 3 → ℝ,
      ((32517 / 10000 : ℝ) < r 0 ∧ r 0 < 32518 / 10000) ∧
      ((46022 / 10000 : ℝ) < r 1 ∧ r 1 < 46023 / 10000) ∧
      ((54793 / 10000 : ℝ) < r 2 ∧ r 2 < 54794 / 10000) ∧
      q8R = C 3 * ∏ i : Fin 3, (X - C (r i)) := by
  have ⟨r0, h0a, h0b, h0z⟩ := exists_root_Ioo_of_sign_change q8R (a := 32517 / 10000) (b := 32518 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q8R]; unfold evalQ8; norm_num, by rw [eval_q8R]; unfold evalQ8; norm_num⟩)
  have ⟨r1, h1a, h1b, h1z⟩ := exists_root_Ioo_of_sign_change q8R (a := 46022 / 10000) (b := 46023 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q8R]; unfold evalQ8; norm_num, by rw [eval_q8R]; unfold evalQ8; norm_num⟩)
  have ⟨r2, h2a, h2b, h2z⟩ := exists_root_Ioo_of_sign_change q8R (a := 54793 / 10000) (b := 54794 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q8R]; unfold evalQ8; norm_num, by rw [eval_q8R]; unfold evalQ8; norm_num⟩)
  refine ⟨![r0, r1, r2], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩,
    poly_eq_C_mul_prod_of_roots q8R 3 (by norm_num) (by unfold q8R; compute_degree!)
      (by simp [q8R]) ![r0, r1, r2]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> linarith)
      (fun i => by fin_cases i <;> simpa)⟩

private theorem exists_roots_q9 :
    ∃ r : Fin 6 → ℝ,
      ((31064 / 10000 : ℝ) < r 0 ∧ r 0 < 31065 / 10000) ∧
      ((32715 / 10000 : ℝ) < r 1 ∧ r 1 < 32716 / 10000) ∧
      ((47376 / 10000 : ℝ) < r 2 ∧ r 2 < 47377 / 10000) ∧
      ((53795 / 10000 : ℝ) < r 3 ∧ r 3 < 53796 / 10000) ∧
      ((55128 / 10000 : ℝ) < r 4 ∧ r 4 < 55129 / 10000) ∧
      ((79918 / 10000 : ℝ) < r 5 ∧ r 5 < 79919 / 10000) ∧
      q9R = C 2 * ∏ i : Fin 6, (X - C (r i)) := by
  have ⟨r0, h0a, h0b, h0z⟩ := exists_root_Ioo_of_sign_change q9R (a := 31064 / 10000) (b := 31065 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q9R]; unfold evalQ9; norm_num, by rw [eval_q9R]; unfold evalQ9; norm_num⟩)
  have ⟨r1, h1a, h1b, h1z⟩ := exists_root_Ioo_of_sign_change q9R (a := 32715 / 10000) (b := 32716 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q9R]; unfold evalQ9; norm_num, by rw [eval_q9R]; unfold evalQ9; norm_num⟩)
  have ⟨r2, h2a, h2b, h2z⟩ := exists_root_Ioo_of_sign_change q9R (a := 47376 / 10000) (b := 47377 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q9R]; unfold evalQ9; norm_num, by rw [eval_q9R]; unfold evalQ9; norm_num⟩)
  have ⟨r3, h3a, h3b, h3z⟩ := exists_root_Ioo_of_sign_change q9R (a := 53795 / 10000) (b := 53796 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q9R]; unfold evalQ9; norm_num, by rw [eval_q9R]; unfold evalQ9; norm_num⟩)
  have ⟨r4, h4a, h4b, h4z⟩ := exists_root_Ioo_of_sign_change q9R (a := 55128 / 10000) (b := 55129 / 10000)
    (by norm_num) (Or.inr ⟨by rw [eval_q9R]; unfold evalQ9; norm_num, by rw [eval_q9R]; unfold evalQ9; norm_num⟩)
  have ⟨r5, h5a, h5b, h5z⟩ := exists_root_Ioo_of_sign_change q9R (a := 79918 / 10000) (b := 79919 / 10000)
    (by norm_num) (Or.inl ⟨by rw [eval_q9R]; unfold evalQ9; norm_num, by rw [eval_q9R]; unfold evalQ9; norm_num⟩)
  refine ⟨![r0, r1, r2, r3, r4, r5], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩,
    poly_eq_C_mul_prod_of_roots q9R 2 (by norm_num) (by unfold q9R; compute_degree!)
      (by simp [q9R]) ![r0, r1, r2, r3, r4, r5]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> linarith)
      (fun i => by fin_cases i <;> simpa)⟩

private theorem exists_ibRealRoots : Nonempty IBRealRoots := by
  rcases exists_roots_q4 with ⟨f4, h4_lo, h4_hi, fac4⟩
  rcases exists_roots_q5 with ⟨f5, h5_lo, h5_hi, fac5⟩
  rcases exists_roots_q6 with ⟨f6, h6_lo, h6_hi, fac6⟩
  rcases exists_roots_q7 with ⟨f7, h7_lo, h7_hi, fac7⟩
  rcases exists_roots_q8 with ⟨f8, h8_0, h8_1, h8_2, fac8⟩
  rcases exists_roots_q9 with ⟨f9, h9_0, h9_1, h9_2, h9_3, h9_4, h9_5, fac9⟩
  exact ⟨{
    r4 := f4, r5 := f5, r6 := f6, r7 := f7, r8 := f8, r9 := f9,
    h4_lo := h4_lo, h4_hi := h4_hi, h5_lo := h5_lo, h5_hi := h5_hi,
    h6_lo := h6_lo, h6_hi := h6_hi, h7_lo := h7_lo, h7_hi := h7_hi,
    h8_0 := h8_0, h8_1 := h8_1, h8_2 := h8_2,
    h9_0 := h9_0, h9_1 := h9_1, h9_2 := h9_2, h9_3 := h9_3, h9_4 := h9_4, h9_5 := h9_5,
    fac4 := fac4, fac5 := fac5, fac6 := fac6, fac7 := fac7, fac8 := fac8, fac9 := fac9 }⟩

/-- Explicit rational logarithmic derivative `g'(z) = B₀'(z) / B₀(z) - 376 / z` (NO roots in def!). -/
private noncomputable def logDerivB0 (z : ℝ) : ℝ :=
  170 / (z - 3) + 263 / (z - 4) + 194 / (z - 6) + 50 / (z - 5) +
    11 * ((2 * z - 9) / evalQ4 z) +
    8 * ((8 * z - 35) / evalQ5 z) +
    12 * ((4 * z - 17) / evalQ6 z) +
    2 * ((4 * z - 18) / evalQ7 z) +
    (9 * z ^ 2 - 80 * z + 174) / evalQ8 z +
    (12 * z ^ 5 - 300 * z ^ 4 + 2936 * z ^ 3 - 14070 * z ^ 2 + 33026 * z - 30380) / evalQ9 z -
    376 / z

/-- Universal strict concavity of `log (|evalB0 z| / z^376)` on any root-free point `z ∈ (3, 6)`. -/
private theorem hasDerivAt_log_and_neg_deriv2 (R : IBRealRoots) {z : ℝ}
    (hz3 : 3 < z) (hz6 : z < 6) (h4 : z ≠ 4) (h5 : z ≠ 5)
    (hr4 : ∀ i, z ≠ R.r4 i) (hr5 : ∀ i, z ≠ R.r5 i) (hr6 : ∀ i, z ≠ R.r6 i)
    (hr7 : ∀ i, z ≠ R.r7 i) (hr8 : ∀ i, z ≠ R.r8 i) (hr9 : ∀ i, z ≠ R.r9 i) :
    evalB0 z ≠ 0 ∧
    HasDerivAt (fun x => Real.log (|evalB0 x| / (x ^ 188 * x ^ 188))) (logDerivB0 z) z ∧
    ∃ d2 : ℝ, d2 < 0 ∧ HasDerivAt logDerivB0 d2 z := by
  have hz_pos : 0 < z := by linarith
  have hz_ne : z ≠ 0 := ne_of_gt hz_pos
  have hz3_ne : z - 3 ≠ 0 := by linarith
  have hz4_ne : z - 4 ≠ 0 := sub_ne_zero.mpr h4
  have hz6_ne : z - 6 ≠ 0 := by linarith
  have hz5_ne : z - 5 ≠ 0 := sub_ne_zero.mpr h5
  obtain ⟨hQ4, hdQ4, d2_4, hd2_4_le, hddQ4⟩ := hasDerivAt_logDeriv_of_prod (by norm_num) R.fac4 hr4
  obtain ⟨hQ5, hdQ5, d2_5, hd2_5_le, hddQ5⟩ := hasDerivAt_logDeriv_of_prod (by norm_num) R.fac5 hr5
  obtain ⟨hQ6, hdQ6, d2_6, hd2_6_le, hddQ6⟩ := hasDerivAt_logDeriv_of_prod (by norm_num) R.fac6 hr6
  obtain ⟨hQ7, hdQ7, d2_7, hd2_7_le, hddQ7⟩ := hasDerivAt_logDeriv_of_prod (by norm_num) R.fac7 hr7
  obtain ⟨hQ8, hdQ8, d2_8, hd2_8_le, hddQ8⟩ := hasDerivAt_logDeriv_of_prod (by norm_num) R.fac8 hr8
  obtain ⟨hQ9, hdQ9, d2_9, hd2_9_le, hddQ9⟩ := hasDerivAt_logDeriv_of_prod (by norm_num) R.fac9 hr9
  rw [eval_q4R] at hQ4; rw [eval_q5R] at hQ5; rw [eval_q6R] at hQ6
  rw [eval_q7R] at hQ7; rw [eval_q8R] at hQ8; rw [eval_q9R] at hQ9
  have hB0_ne : evalB0 z ≠ 0 := by
    unfold evalB0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz3_ne)
        (mul_ne_zero (pow_ne_zero _ hz4_ne) (pow_ne_zero _ hz4_ne)))
        (pow_ne_zero _ hz6_ne)) (pow_ne_zero _ hz5_ne))
      (pow_ne_zero _ hQ4)) (pow_ne_zero _ hQ5)) (pow_ne_zero _ hQ6))
      (pow_ne_zero _ hQ7)) hQ8) hQ9
  -- Part 1: `HasDerivAt` of `log (|evalB0 x| / (x^188 * x^188))`
  have hd_log : HasDerivAt (fun x => Real.log (|evalB0 x| / (x ^ 188 * x ^ 188))) (logDerivB0 z) z := by
    have d0 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 3) hz3_ne).const_mul 170
    have d1 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 4) hz4_ne).const_mul 263
    have d2 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 6) hz6_ne).const_mul 194
    have d3 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 5) hz5_ne).const_mul 50
    have d4 := hdQ4.const_mul 11
    have d5 := hdQ5.const_mul 8
    have d6 := hdQ6.const_mul 12
    have d7 := hdQ7.const_mul 2
    have dz := (Real.hasDerivAt_log hz_ne).const_mul 376
    have hsum := (((((((((d0.add d1).add d2).add d3).add d4).add d5).add d6).add d7).add hdQ8).add hdQ9).sub dz
    simp only [id_eq, eval_q4R, eval_q5R, eval_q6R, eval_q7R, eval_q8R, eval_q9R,
      eval_deriv_q4R, eval_deriv_q5R, eval_deriv_q6R, eval_deriv_q7R, eval_deriv_q8R, eval_deriv_q9R] at hsum
    have hval : 170 * (1 / (z - 3)) + 263 * (1 / (z - 4)) + 194 * (1 / (z - 6)) +
        50 * (1 / (z - 5)) + 11 * ((2 * z - 9) / evalQ4 z) + 8 * ((8 * z - 35) / evalQ5 z) +
        12 * ((4 * z - 17) / evalQ6 z) + 2 * ((4 * z - 18) / evalQ7 z) +
        (9 * z ^ 2 - 80 * z + 174) / evalQ8 z +
        (12 * z ^ 5 - 300 * z ^ 4 + 2936 * z ^ 3 - 14070 * z ^ 2 + 33026 * z - 30380) / evalQ9 z -
        376 * z⁻¹ = logDerivB0 z := by
      unfold logDerivB0; ring
    rw [hval] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    have hev_pos : ∀ᶠ x in nhds z, 0 < x := IsOpen.eventually_mem isOpen_Ioi hz_pos
    have hev0 : ∀ᶠ x in nhds z, x - 3 ≠ 0 := (continuous_id.sub continuous_const).continuousAt.eventually_ne hz3_ne
    have hev1 : ∀ᶠ x in nhds z, x - 4 ≠ 0 := (continuous_id.sub continuous_const).continuousAt.eventually_ne hz4_ne
    have hev2 : ∀ᶠ x in nhds z, x - 6 ≠ 0 := (continuous_id.sub continuous_const).continuousAt.eventually_ne hz6_ne
    have hev3 : ∀ᶠ x in nhds z, x - 5 ≠ 0 := (continuous_id.sub continuous_const).continuousAt.eventually_ne hz5_ne
    have hev4 : ∀ᶠ x in nhds z, evalQ4 x ≠ 0 := (by simpa [eval_q4R] using q4R.continuous.continuousAt.eventually_ne (by simpa [eval_q4R] using hQ4))
    have hev5 : ∀ᶠ x in nhds z, evalQ5 x ≠ 0 := (by simpa [eval_q5R] using q5R.continuous.continuousAt.eventually_ne (by simpa [eval_q5R] using hQ5))
    have hev6 : ∀ᶠ x in nhds z, evalQ6 x ≠ 0 := (by simpa [eval_q6R] using q6R.continuous.continuousAt.eventually_ne (by simpa [eval_q6R] using hQ6))
    have hev7 : ∀ᶠ x in nhds z, evalQ7 x ≠ 0 := (by simpa [eval_q7R] using q7R.continuous.continuousAt.eventually_ne (by simpa [eval_q7R] using hQ7))
    have hev8 : ∀ᶠ x in nhds z, evalQ8 x ≠ 0 := (by simpa [eval_q8R] using q8R.continuous.continuousAt.eventually_ne (by simpa [eval_q8R] using hQ8))
    have hev9 : ∀ᶠ x in nhds z, evalQ9 x ≠ 0 := (by simpa [eval_q9R] using q9R.continuous.continuousAt.eventually_ne (by simpa [eval_q9R] using hQ9))
    filter_upwards [hev_pos, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
      with x hx hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
    have ha0 : |x - 3| ≠ 0 := abs_ne_zero.mpr hx0
    have ha1 : |x - 4| ≠ 0 := abs_ne_zero.mpr hx1
    have ha2 : |x - 6| ≠ 0 := abs_ne_zero.mpr hx2
    have ha3 : |x - 5| ≠ 0 := abs_ne_zero.mpr hx3
    have ha4 : |evalQ4 x| ≠ 0 := abs_ne_zero.mpr hx4
    have ha5 : |evalQ5 x| ≠ 0 := abs_ne_zero.mpr hx5
    have ha6 : |evalQ6 x| ≠ 0 := abs_ne_zero.mpr hx6
    have ha7 : |evalQ7 x| ≠ 0 := abs_ne_zero.mpr hx7
    have ha8 : |evalQ8 x| ≠ 0 := abs_ne_zero.mpr hx8
    have ha9 : |evalQ9 x| ≠ 0 := abs_ne_zero.mpr hx9
    have hBx : |evalB0 x| ≠ 0 := by
      unfold evalB0; simp only [abs_mul, abs_pow]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0)
          (mul_ne_zero (pow_ne_zero _ ha1) (pow_ne_zero _ ha1)))
          (pow_ne_zero _ ha2)) (pow_ne_zero _ ha3)) (pow_ne_zero _ ha4))
        (pow_ne_zero _ ha5)) (pow_ne_zero _ ha6)) (pow_ne_zero _ ha7)) ha8) ha9
    rw [Real.log_div hBx (mul_ne_zero (pow_ne_zero 188 (ne_of_gt hx)) (pow_ne_zero 188 (ne_of_gt hx))),
      Real.log_mul (pow_ne_zero 188 (ne_of_gt hx)) (pow_ne_zero 188 (ne_of_gt hx)),
      Real.log_pow]
    unfold evalB0
    simp only [abs_mul, abs_pow]
    rw [Real.log_mul (by positivity) ha9, Real.log_mul (by positivity) ha8,
      Real.log_mul (by positivity) (pow_ne_zero _ ha7),
      Real.log_mul (by positivity) (pow_ne_zero _ ha6),
      Real.log_mul (by positivity) (pow_ne_zero _ ha5),
      Real.log_mul (by positivity) (pow_ne_zero _ ha4),
      Real.log_mul (by positivity) (pow_ne_zero _ ha3),
      Real.log_mul (by positivity) (pow_ne_zero _ ha2),
      Real.log_mul (pow_ne_zero _ ha0) (mul_ne_zero (pow_ne_zero _ ha1) (pow_ne_zero _ ha1)),
      Real.log_mul (pow_ne_zero _ ha1) (pow_ne_zero _ ha1),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast; ring
  -- Part 2: `HasDerivAt logDerivB0 d2 z` with `d2 < 0`!
  have hd_lin : ∀ (c a : ℝ), z - a ≠ 0 →
      HasDerivAt (fun x : ℝ => c / (x - a)) (-(c / (z - a) ^ 2)) z := by
    intro c a hne
    have h := (hasDerivAt_const z c).div ((hasDerivAt_id z).sub_const a) hne
    convert h using 1
    · ext x; simp
    · simp; ring
  have dd0 := hd_lin 170 3 hz3_ne
  have dd1 := hd_lin 263 4 hz4_ne
  have dd2 := hd_lin 194 6 hz6_ne
  have dd3 := hd_lin 50 5 hz5_ne
  have dd4' : HasDerivAt (fun x => (2 * x - 9) / evalQ4 x) d2_4 z := by
    simpa [eval_q4R, eval_deriv_q4R] using hddQ4
  have dd5' : HasDerivAt (fun x => (8 * x - 35) / evalQ5 x) d2_5 z := by
    simpa [eval_q5R, eval_deriv_q5R] using hddQ5
  have dd6' : HasDerivAt (fun x => (4 * x - 17) / evalQ6 x) d2_6 z := by
    simpa [eval_q6R, eval_deriv_q6R] using hddQ6
  have dd7' : HasDerivAt (fun x => (4 * x - 18) / evalQ7 x) d2_7 z := by
    simpa [eval_q7R, eval_deriv_q7R] using hddQ7
  have dd4 := dd4'.const_mul 11
  have dd5 := dd5'.const_mul 8
  have dd6 := dd6'.const_mul 12
  have dd7 := dd7'.const_mul 2
  have dd8 : HasDerivAt (fun x => (9 * x ^ 2 - 80 * x + 174) / evalQ8 x) d2_8 z := by
    simpa [eval_q8R, eval_deriv_q8R] using hddQ8
  have dd9 : HasDerivAt (fun x => (12 * x ^ 5 - 300 * x ^ 4 + 2936 * x ^ 3 - 14070 * x ^ 2 +
      33026 * x - 30380) / evalQ9 x) d2_9 z := by
    simpa [eval_q9R, eval_deriv_q9R] using hddQ9
  have ddz : HasDerivAt (fun x : ℝ => 376 / x) (-(376 / z ^ 2)) z := by
    have h := (hasDerivAt_const z (376 : ℝ)).div (hasDerivAt_id z) hz_ne
    convert h using 1
    · ext x; simp
    · simp [neg_div]
  have hdd_tot := (((((((((dd0.add dd1).add dd2).add dd3).add dd4).add dd5).add dd6).add dd7).add dd8).add dd9).sub ddz
  have hdd_fn : HasDerivAt logDerivB0
      (-(170 / (z - 3) ^ 2) + -(263 / (z - 4) ^ 2) + -(194 / (z - 6) ^ 2) + -(50 / (z - 5) ^ 2) +
        11 * d2_4 + 8 * d2_5 + 12 * d2_6 + 2 * d2_7 + d2_8 + d2_9 - -(376 / z ^ 2)) z := by
    convert hdd_tot using 1
    ext x; unfold logDerivB0; rfl
  have hd2_neg :
      -(170 / (z - 3) ^ 2) + -(263 / (z - 4) ^ 2) + -(194 / (z - 6) ^ 2) + -(50 / (z - 5) ^ 2) +
        11 * d2_4 + 8 * d2_5 + 12 * d2_6 + 2 * d2_7 + d2_8 + d2_9 - -(376 / z ^ 2) < 0 := by
    have h3_nn : 0 ≤ 170 / (z - 3) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have h4_nn : 0 ≤ 263 / (z - 4) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have h6_nn : 0 ≤ 194 / (z - 6) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have h5_nn : 0 ≤ 50 / (z - 5) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have hdom : 376 / z ^ 2 < 170 / (z - 3) ^ 2 + 263 / (z - 4) ^ 2 := by
      by_cases hlt4 : z < 4
      · have hz2 : (9 : ℝ) < z ^ 2 := by nlinarith
        have h376 : 376 / z ^ 2 < 42 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hsq1 : (z - 3) ^ 2 < 1 := by nlinarith
        have h170 : (170 : ℝ) < 170 / (z - 3) ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
        linarith
      · have hgt4 : 4 < z := lt_of_le_of_ne (le_of_not_gt hlt4) (Ne.symm h4)
        have hz2 : (16 : ℝ) < z ^ 2 := by nlinarith
        have h376 : 376 / z ^ 2 < 24 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hsq2 : (z - 4) ^ 2 < 4 := by nlinarith
        have h263 : (65 : ℝ) < 263 / (z - 4) ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
        linarith
    linarith
  exact ⟨hB0_ne, hd_log, _, hd2_neg, hdd_fn⟩

/-- Single-lobe concavity tangent-bracket lemma for Template I-B. -/
private theorem lobe_bound_of_concave (R : IBRealRoots) {a b u v M : ℝ}
    (ha3 : 3 ≤ a) (hb6 : b ≤ 6)
    (hno4 : ∀ z, a < z → z < b → z ≠ 4) (hno5 : ∀ z, a < z → z < b → z ≠ 5)
    (hnoR4 : ∀ z, a < z → z < b → ∀ i, z ≠ R.r4 i)
    (hnoR5 : ∀ z, a < z → z < b → ∀ i, z ≠ R.r5 i)
    (hnoR6 : ∀ z, a < z → z < b → ∀ i, z ≠ R.r6 i)
    (hnoR7 : ∀ z, a < z → z < b → ∀ i, z ≠ R.r7 i)
    (hnoR8 : ∀ z, a < z → z < b → ∀ i, z ≠ R.r8 i)
    (hnoR9 : ∀ z, a < z → z < b → ∀ i, z ≠ R.r9 i)
    (hu_lo : a < u) (huv : u < v) (hv_hi : v < b)
    (hgpu : 0 < logDerivB0 u) (hgpv : logDerivB0 v < 0)
    (ht : logDerivB0 u * (v - u) < 1)
    (hM : |evalB0 u| / (u ^ 188 * u ^ 188) / (1 - logDerivB0 u * (v - u)) ≤ M) :
    ∀ z, a < z → z < b → |evalB0 z| / (z ^ 188 * z ^ 188) ≤ M := by
  let g : ℝ → ℝ := fun x => Real.log (|evalB0 x| / (x ^ 188 * x ^ 188))
  have hall : ∀ x ∈ Set.Ioo a b, evalB0 x ≠ 0 ∧ HasDerivAt g (logDerivB0 x) x ∧
      ∃ d2 : ℝ, d2 < 0 ∧ HasDerivAt logDerivB0 d2 x := fun x hx =>
    hasDerivAt_log_and_neg_deriv2 R (lt_of_le_of_lt ha3 hx.1) (lt_of_lt_of_le hx.2 hb6)
      (hno4 x hx.1 hx.2) (hno5 x hx.1 hx.2) (hnoR4 x hx.1 hx.2) (hnoR5 x hx.1 hx.2)
      (hnoR6 x hx.1 hx.2) (hnoR7 x hx.1 hx.2) (hnoR8 x hx.1 hx.2) (hnoR9 x hx.1 hx.2)
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (logDerivB0 x) x := fun x hx => (hall x hx).2.1
  have hgp_anti : StrictAntiOn logDerivB0 (Set.Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun x hx => by rcases (hall x hx).2.2 with ⟨_, _, hd⟩; exact hd.continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        rcases (hall x hx).2.2 with ⟨d2, hd2, hd⟩
        rw [hd.deriv]; exact hd2)
  have hg_le : ∀ z, a < z → z < b → g z ≤ g u + logDerivB0 u * (v - u) := by
    intro z hza hzb
    have hu_mem : u ∈ Set.Ioo a b := ⟨hu_lo, lt_trans huv hv_hi⟩
    have hv_mem : v ∈ Set.Ioo a b := ⟨lt_trans hu_lo huv, hv_hi⟩
    have hzu_le : ∀ w, u < w → w < b → w ≤ v → g w ≤ g u + logDerivB0 u * (v - u) := by
      intro w huw hwb hwv
      have hsub : Set.Icc u w ⊆ Set.Ioo a b := fun x hx =>
        ⟨lt_of_lt_of_le hu_lo hx.1, lt_of_le_of_lt hx.2 hwb⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB0 huw
        (fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx)))
      have hgp_c : logDerivB0 c ≤ logDerivB0 u :=
        le_of_lt (hgp_anti hu_mem (hsub (Set.Ioo_subset_Icc_self hc)) hc.1)
      have hdiff_eq : g w - g u = logDerivB0 c * (w - u) := by
        have hne : w - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huw)
        field_simp [hne] at hslope; linarith
      nlinarith [sub_pos.mpr huw]
    by_cases h1 : z < u
    · have hsub : Set.Icc z u ⊆ Set.Ioo a b := fun x hx =>
        ⟨lt_of_lt_of_le hza hx.1, lt_of_le_of_lt hx.2 (lt_trans huv hv_hi)⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB0 h1
        (fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx)))
      have hgp_c : 0 < logDerivB0 c :=
        lt_trans hgpu (hgp_anti (hsub (Set.Ioo_subset_Icc_self hc)) hu_mem hc.2)
      have hdiff_eq : g u - g z = logDerivB0 c * (u - z) := by
        have hne : u - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
        field_simp [hne] at hslope; linarith
      nlinarith [mul_pos hgpu (sub_pos.mpr huv)]
    · by_cases h2 : z = u
      · subst h2; linarith [mul_pos hgpu (sub_pos.mpr huv)]
      · have huz : u < z := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        by_cases h3 : z ≤ v
        · exact hzu_le z huz hzb h3
        · have hvz : v < z := lt_of_not_ge h3
          have hsub : Set.Icc v z ⊆ Set.Ioo a b := fun x hx =>
            ⟨lt_of_lt_of_le (lt_trans hu_lo huv) hx.1, lt_of_le_of_lt hx.2 hzb⟩
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB0 hvz
            (fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt)
            (fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx)))
          have hgp_c : logDerivB0 c < 0 :=
            lt_trans (hgp_anti hv_mem (hsub (Set.Ioo_subset_Icc_self hc)) hc.1) hgpv
          have hdiff_eq : g z - g v = logDerivB0 c * (z - v) := by
            have hne : z - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hvz)
            field_simp [hne] at hslope; linarith
          have hgv := hzu_le v huv hv_hi le_rfl
          nlinarith
  intro z hza hzb
  have hz_pos : 0 < z := by linarith
  have hu_pos : 0 < u := by linarith
  have hBz_pos : 0 < |evalB0 z| / (z ^ 188 * z ^ 188) :=
    div_pos (abs_pos.mpr (hall z ⟨hza, hzb⟩).1) (by positivity)
  have hBu_pos : 0 < |evalB0 u| / (u ^ 188 * u ^ 188) :=
    div_pos (abs_pos.mpr (hall u ⟨hu_lo, lt_trans huv hv_hi⟩).1) (by positivity)
  have hexp := Real.exp_le_exp.mpr (hg_le z hza hzb)
  rw [Real.exp_log hBz_pos, Real.exp_add, Real.exp_log hBu_pos] at hexp
  have ht_pos : 0 < 1 - logDerivB0 u * (v - u) := by linarith
  have hexp_t : Real.exp (logDerivB0 u * (v - u)) ≤ 1 / (1 - logDerivB0 u * (v - u)) := by
    have h1 := Real.add_one_le_exp (-(logDerivB0 u * (v - u)))
    have h2 : (1 - logDerivB0 u * (v - u)) * Real.exp (logDerivB0 u * (v - u)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (logDerivB0 u * (v - u))))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
    rw [le_div_iff₀' ht_pos]; exact h2
  calc |evalB0 z| / (z ^ 188 * z ^ 188)
      ≤ |evalB0 u| / (u ^ 188 * u ^ 188) * Real.exp (logDerivB0 u * (v - u)) := hexp
    _ ≤ |evalB0 u| / (u ^ 188 * u ^ 188) * (1 / (1 - logDerivB0 u * (v - u))) :=
        mul_le_mul_of_nonneg_left hexp_t hBu_pos.le
    _ = |evalB0 u| / (u ^ 188 * u ^ 188) / (1 - logDerivB0 u * (v - u)) := by ring
    _ ≤ M := hM

/-- Pure-`ℕ` evaluator for `N(p, q)` where `|evalB0 (p / q)| = N(p, q) / q ^ 752`.
Every literal exponent is `≤ 194 < 256`! -/
private def evalB0NatNum (p q : ℕ) : ℕ :=
  ((p : ℤ) - 3 * q).natAbs ^ 170 *
  (((p : ℤ) - 4 * q).natAbs ^ 131 * ((p : ℤ) - 4 * q).natAbs ^ 132) *
  ((p : ℤ) - 6 * q).natAbs ^ 194 *
  ((p : ℤ) - 5 * q).natAbs ^ 50 *
  ((p : ℤ) ^ 2 - 9 * p * q + 19 * q ^ 2).natAbs ^ 11 *
  (4 * (p : ℤ) ^ 2 - 35 * p * q + 72 * q ^ 2).natAbs ^ 8 *
  (2 * (p : ℤ) ^ 2 - 17 * p * q + 34 * q ^ 2).natAbs ^ 12 *
  (2 * (p : ℤ) ^ 2 - 18 * p * q + 39 * q ^ 2).natAbs ^ 2 *
  (3 * (p : ℤ) ^ 3 - 40 * p ^ 2 * q + 174 * p * q ^ 2 - 246 * q ^ 3).natAbs *
  (2 * (p : ℤ) ^ 6 - 60 * p ^ 5 * q + 734 * p ^ 4 * q ^ 2 - 4690 * p ^ 3 * q ^ 3 +
    16513 * p ^ 2 * q ^ 4 - 30380 * p * q ^ 5 + 22824 * q ^ 6).natAbs

private theorem evalB0_ratio_le_of_nat (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hnat : evalB0NatNum p q * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (p ^ 188 * p ^ 188) * (q ^ 188 * q ^ 188) * 9999) :
    |evalB0 ((p : ℝ) / q)| / (((p : ℝ) / q) ^ 188 * ((p : ℝ) / q) ^ 188) / (1 - (1 : ℝ) / 10000) ≤
      ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hf_lin : ∀ c : ℤ, |(p : ℝ) / q - (c : ℝ)| = (((p : ℤ) - c * q).natAbs : ℝ) / q := by
    intro c
    rw [show (p : ℝ) / q - (c : ℝ) = ((p : ℝ) - c * q) / q by field_simp [hqR.ne'],
      abs_div, abs_of_pos hqR]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf_quad : ∀ A B C : ℤ,
      |(A : ℝ) * ((p : ℝ) / q) ^ 2 + (B : ℝ) * ((p : ℝ) / q) + (C : ℝ)| =
        ((A * (p : ℤ) ^ 2 + B * p * q + C * q ^ 2).natAbs : ℝ) / q ^ 2 := by
    intro A B C
    rw [show (A : ℝ) * ((p : ℝ) / q) ^ 2 + (B : ℝ) * ((p : ℝ) / q) + (C : ℝ) =
        ((A : ℝ) * p ^ 2 + B * p * q + C * q ^ 2) / q ^ 2 by field_simp [hqR.ne'],
      abs_div, abs_of_pos (pow_pos hqR 2)]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf8 : |evalQ8 ((p : ℝ) / q)| =
      ((3 * (p : ℤ) ^ 3 - 40 * p ^ 2 * q + 174 * p * q ^ 2 - 246 * q ^ 3).natAbs : ℝ) / q ^ 3 := by
    unfold evalQ8
    rw [show 3 * ((p : ℝ) / q) ^ 3 - 40 * ((p : ℝ) / q) ^ 2 + 174 * ((p : ℝ) / q) - 246 =
        (3 * (p : ℝ) ^ 3 - 40 * p ^ 2 * q + 174 * p * q ^ 2 - 246 * q ^ 3) / q ^ 3 by
          field_simp [hqR.ne'], abs_div, abs_of_pos (pow_pos hqR 3)]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf9 : |evalQ9 ((p : ℝ) / q)| =
      ((2 * (p : ℤ) ^ 6 - 60 * p ^ 5 * q + 734 * p ^ 4 * q ^ 2 - 4690 * p ^ 3 * q ^ 3 +
        16513 * p ^ 2 * q ^ 4 - 30380 * p * q ^ 5 + 22824 * q ^ 6).natAbs : ℝ) / q ^ 6 := by
    unfold evalQ9
    rw [show 2 * ((p : ℝ) / q) ^ 6 - 60 * ((p : ℝ) / q) ^ 5 + 734 * ((p : ℝ) / q) ^ 4 -
        4690 * ((p : ℝ) / q) ^ 3 + 16513 * ((p : ℝ) / q) ^ 2 - 30380 * ((p : ℝ) / q) + 22824 =
        (2 * (p : ℝ) ^ 6 - 60 * p ^ 5 * q + 734 * p ^ 4 * q ^ 2 - 4690 * p ^ 3 * q ^ 3 +
          16513 * p ^ 2 * q ^ 4 - 30380 * p * q ^ 5 + 22824 * q ^ 6) / q ^ 6 by
          field_simp [hqR.ne'], abs_div, abs_of_pos (pow_pos hqR 6)]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hB_eq : |evalB0 ((p : ℝ) / q)| / (((p : ℝ) / q) ^ 188 * ((p : ℝ) / q) ^ 188) =
      (evalB0NatNum p q : ℝ) / (((p : ℝ) ^ 188 * (p : ℝ) ^ 188) * ((q : ℝ) ^ 188 * (q : ℝ) ^ 188)) := by
    have h0 : |(p : ℝ) / q - 3| = (((p : ℤ) - 3 * q).natAbs : ℝ) / q := by simpa using hf_lin 3
    have h1 : |(p : ℝ) / q - 4| = (((p : ℤ) - 4 * q).natAbs : ℝ) / q := by simpa using hf_lin 4
    have h2 : |(p : ℝ) / q - 6| = (((p : ℤ) - 6 * q).natAbs : ℝ) / q := by simpa using hf_lin 6
    have h3 : |(p : ℝ) / q - 5| = (((p : ℤ) - 5 * q).natAbs : ℝ) / q := by simpa using hf_lin 5
    have h4 : |evalQ4 ((p : ℝ) / q)| = (((p : ℤ) ^ 2 - 9 * p * q + 19 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
      simpa [evalQ4, sub_eq_add_neg, neg_mul] using hf_quad 1 (-9) 19
    have h5 : |evalQ5 ((p : ℝ) / q)| = ((4 * (p : ℤ) ^ 2 - 35 * p * q + 72 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
      simpa [evalQ5, sub_eq_add_neg, neg_mul] using hf_quad 4 (-35) 72
    have h6 : |evalQ6 ((p : ℝ) / q)| = ((2 * (p : ℤ) ^ 2 - 17 * p * q + 34 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
      simpa [evalQ6, sub_eq_add_neg, neg_mul] using hf_quad 2 (-17) 34
    have h7 : |evalQ7 ((p : ℝ) / q)| = ((2 * (p : ℤ) ^ 2 - 18 * p * q + 39 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
      simpa [evalQ7, sub_eq_add_neg, neg_mul] using hf_quad 2 (-18) 39
    unfold evalB0 evalB0NatNum
    simp only [abs_mul, abs_pow]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hf8, hf9]
    simp only [div_pow, Nat.cast_mul, Nat.cast_pow]
    have hq_exp :
        (q : ℝ) ^ 170 * ((q : ℝ) ^ 131 * (q : ℝ) ^ 132) * (q : ℝ) ^ 194 * (q : ℝ) ^ 50 *
          ((q : ℝ) ^ 2) ^ 11 * ((q : ℝ) ^ 2) ^ 8 * ((q : ℝ) ^ 2) ^ 12 * ((q : ℝ) ^ 2) ^ 2 *
          (q : ℝ) ^ 3 * (q : ℝ) ^ 6 =
        ((q : ℝ) ^ 188 * (q : ℝ) ^ 188) * ((q : ℝ) ^ 188 * (q : ℝ) ^ 188) := by
      simp only [← pow_mul, ← pow_add]
    have hq376 : (q : ℝ) ^ 188 * (q : ℝ) ^ 188 ≠ 0 := by positivity
    simp only [div_mul_div_comm]
    rw [hq_exp, div_div_div_eq,
      show (((q : ℝ) ^ 188 * (q : ℝ) ^ 188) * ((q : ℝ) ^ 188 * (q : ℝ) ^ 188)) *
            ((p : ℝ) ^ 188 * (p : ℝ) ^ 188) =
          (((p : ℝ) ^ 188 * (p : ℝ) ^ 188) * ((q : ℝ) ^ 188 * (q : ℝ) ^ 188)) *
            ((q : ℝ) ^ 188 * (q : ℝ) ^ 188) by ring,
      mul_div_mul_right _ _ hq376]
  rw [hB_eq, show (1 : ℝ) - 1 / 10000 = 9999 / 10000 by norm_num, div_div_div_eq,
    div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnatR : ((evalB0NatNum p q * 10000 * (100000 ^ 188 * 100000 ^ 188) : ℕ) : ℝ) ≤
      (((21667 ^ 188 * 21667 ^ 188) * (p ^ 188 * p ^ 188) * (q ^ 188 * q ^ 188) * 9999 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  linarith

private theorem lobe_step_bound {u v : ℝ} (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hu_eq : u = (p : ℝ) / q) (hgp_le : logDerivB0 u * (v - u) ≤ 1 / 10000)
    (hnat : evalB0NatNum p q * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (p ^ 188 * p ^ 188) * (q ^ 188 * q ^ 188) * 9999) :
    |evalB0 u| / (u ^ 188 * u ^ 188) / (1 - logDerivB0 u * (v - u)) ≤
      ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have h1 := evalB0_ratio_le_of_nat p q hp hq hnat
  rw [← hu_eq] at h1
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)) h1

-- Pure-`ℕ` kernel certificates for all 19 lobes (every literal exponent `≤ 194 < 256`!)
private theorem lobe1_nat_le :
    evalB0NatNum 310536 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (310536 ^ 188 * 310536 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe2_nat_le :
    evalB0NatNum 31766 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (31766 ^ 188 * 31766 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe3_nat_le :
    evalB0NatNum 324792 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (324792 ^ 188 * 324792 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe4_nat_le :
    evalB0NatNum 32638 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (32638 ^ 188 * 32638 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe5_nat_le :
    evalB0NatNum 327875 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (327875 ^ 188 * 327875 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe6_nat_le :
    evalB0NatNum 33382 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (33382 ^ 188 * 33382 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe7_nat_le :
    evalB0NatNum 34379 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (34379 ^ 188 * 34379 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe8_nat_le :
    evalB0NatNum 363731 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (363731 ^ 188 * 363731 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe9_nat_le :
    evalB0NatNum 459669 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (459669 ^ 188 * 459669 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe10_nat_le :
    evalB0NatNum 47148 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (47148 ^ 188 * 47148 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe11_nat_le :
    evalB0NatNum 47660 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (47660 ^ 188 * 47660 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe12_nat_le :
    evalB0NatNum 52054 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (52054 ^ 188 * 52054 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe13_nat_le :
    evalB0NatNum 53444 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (53444 ^ 188 * 53444 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe14_nat_le :
    evalB0NatNum 537484 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (537484 ^ 188 * 537484 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe15_nat_le :
    evalB0NatNum 53965 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (53965 ^ 188 * 53965 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe16_nat_le :
    evalB0NatNum 547387 100000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (547387 ^ 188 * 547387 ^ 188) * (100000 ^ 188 * 100000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe17_nat_le :
    evalB0NatNum 55000 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (55000 ^ 188 * 55000 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe18_nat_le :
    evalB0NatNum 55279 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (55279 ^ 188 * 55279 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe19_nat_le :
    evalB0NatNum 56639 10000 * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (56639 ^ 188 * 56639 ^ 188) * (10000 ^ 188 * 10000 ^ 188) * 9999 :=
  Nat.le_of_ble_eq_true rfl

/-- Sorted array of all 20 real roots of `B₀` inside `[3, 6]`. -/
private def sortedRoot (R : IBRealRoots) (i : Fin 20) : ℝ :=
  match i.1 with
  | 0 => 3
  | 1 => R.r9 0
  | 2 => R.r6 0
  | 3 => R.r8 0
  | 4 => R.r9 1
  | 5 => R.r5 0
  | 6 => R.r4 0
  | 7 => R.r7 0
  | 8 => 4
  | 9 => R.r8 1
  | 10 => R.r9 2
  | 11 => 5
  | 12 => R.r6 1
  | 13 => R.r7 1
  | 14 => R.r9 3
  | 15 => R.r5 1
  | 16 => R.r8 2
  | 17 => R.r9 4
  | 18 => R.r4 1
  | _ => 6

private theorem sortedRoot_strictMono (R : IBRealRoots) : StrictMono (sortedRoot R) := by
  intro i j hij
  have h40 := R.h4_lo; have h41 := R.h4_hi
  have h50 := R.h5_lo; have h51 := R.h5_hi
  have h60 := R.h6_lo; have h61 := R.h6_hi
  have h70 := R.h7_lo; have h71 := R.h7_hi
  have h80 := R.h8_0; have h81 := R.h8_1; have h82 := R.h8_2
  have h90 := R.h9_0; have h91 := R.h9_1; have h92 := R.h9_2
  have h93 := R.h9_3; have h94 := R.h9_4
  -- Prove adjacent inequalities `sortedRoot R k < sortedRoot R (k + 1)` and induct!
  have hadj : ∀ (k : ℕ) (hk : k + 1 < 20), sortedRoot R ⟨k, by omega⟩ < sortedRoot R ⟨k + 1, hk⟩ := by
    intro k hk
    have hk19 : k < 19 := by omega
    interval_cases k <;> simp only [sortedRoot] <;> linarith
  have hchain : ∀ (a b : ℕ) (ha : a < 20) (hb : b < 20), a < b →
      sortedRoot R ⟨a, ha⟩ < sortedRoot R ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hEq : a = b
      · subst hEq; exact hadj a hb
      · exact lt_trans (ih (by omega) (by omega)) (hadj b hb)
  exact hchain i.1 j.1 i.2 j.2 hij

private theorem evalB0_eq_zero_at_sortedRoot (R : IBRealRoots) (k : Fin 20) :
    evalB0 (sortedRoot R k) = 0 := by
  have hz4 : ∀ i, evalQ4 (R.r4 i) = 0 := fun i => by
    rw [← eval_q4R, R.fac4, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hz5 : ∀ i, evalQ5 (R.r5 i) = 0 := fun i => by
    rw [← eval_q5R, R.fac5, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hz6 : ∀ i, evalQ6 (R.r6 i) = 0 := fun i => by
    rw [← eval_q6R, R.fac6, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hz7 : ∀ i, evalQ7 (R.r7 i) = 0 := fun i => by
    rw [← eval_q7R, R.fac7, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hz8 : ∀ i, evalQ8 (R.r8 i) = 0 := fun i => by
    rw [← eval_q8R, R.fac8, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hz9 : ∀ i, evalQ9 (R.r9 i) = 0 := fun i => by
    rw [← eval_q9R, R.fac9, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  fin_cases k <;> simp [sortedRoot, evalB0, hz4, hz5, hz6, hz7, hz8, hz9]

/-- Every open lobe `(sortedRoot R k, sortedRoot R (k + 1))` (`k < 19`) avoids ALL 21 roots! -/
private theorem lobe_avoids_all_roots (R : IBRealRoots) {k : ℕ} (hk : k + 1 < 20)
    {z : ℝ} (hlo : sortedRoot R ⟨k, by omega⟩ < z) (hhi : z < sortedRoot R ⟨k + 1, hk⟩) :
    (3 ≤ sortedRoot R ⟨k, by omega⟩ ∧ sortedRoot R ⟨k + 1, hk⟩ ≤ 6) ∧
    z ≠ 4 ∧ z ≠ 5 ∧ (∀ i, z ≠ R.r4 i) ∧ (∀ i, z ≠ R.r5 i) ∧ (∀ i, z ≠ R.r6 i) ∧
    (∀ i, z ≠ R.r7 i) ∧ (∀ i, z ≠ R.r8 i) ∧ (∀ i, z ≠ R.r9 i) := by
  have hm := sortedRoot_strictMono R
  have hne : ∀ m : Fin 20, z ≠ sortedRoot R m := by
    intro m
    by_cases hmk : m.1 ≤ k
    · have hle : sortedRoot R m ≤ sortedRoot R ⟨k, by omega⟩ := hm.monotone hmk
      linarith
    · have hge : sortedRoot R ⟨k + 1, hk⟩ ≤ sortedRoot R m := hm.monotone (by show k + 1 ≤ m.1; omega)
      linarith
  have h3 : 3 ≤ sortedRoot R ⟨k, by omega⟩ := by
    simpa [sortedRoot] using hm.monotone (show (⟨0, by decide⟩ : Fin 20) ≤ ⟨k, by omega⟩ from Nat.zero_le k)
  have h6 : sortedRoot R ⟨k + 1, hk⟩ ≤ 6 := by
    simpa [sortedRoot] using hm.monotone (show (⟨k + 1, hk⟩ : Fin 20) ≤ ⟨19, by decide⟩ from by show k + 1 ≤ 19; omega)
  refine ⟨⟨h3, h6⟩, by simpa [sortedRoot] using hne ⟨8, by decide⟩,
    by simpa [sortedRoot] using hne ⟨11, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simpa [sortedRoot] using hne ⟨6, by decide⟩
    · simpa [sortedRoot] using hne ⟨18, by decide⟩
  · intro i; fin_cases i
    · simpa [sortedRoot] using hne ⟨5, by decide⟩
    · simpa [sortedRoot] using hne ⟨15, by decide⟩
  · intro i; fin_cases i
    · simpa [sortedRoot] using hne ⟨2, by decide⟩
    · simpa [sortedRoot] using hne ⟨12, by decide⟩
  · intro i; fin_cases i
    · simpa [sortedRoot] using hne ⟨7, by decide⟩
    · simpa [sortedRoot] using hne ⟨13, by decide⟩
  · intro i; fin_cases i
    · simpa [sortedRoot] using hne ⟨3, by decide⟩
    · simpa [sortedRoot] using hne ⟨9, by decide⟩
    · simpa [sortedRoot] using hne ⟨16, by decide⟩
  · intro i; fin_cases i
    · simpa [sortedRoot] using hne ⟨1, by decide⟩
    · simpa [sortedRoot] using hne ⟨4, by decide⟩
    · simpa [sortedRoot] using hne ⟨10, by decide⟩
    · simpa [sortedRoot] using hne ⟨14, by decide⟩
    · simpa [sortedRoot] using hne ⟨17, by decide⟩
    · dsimp only; change z ≠ R.r9 5; have h95 := R.h9_5; linarith

/-- Uniform lobe wrapper for lobe `k` (`0 ≤ k < 19`) given rational bracket `(p/q, (p+1)/q)`. -/
private theorem single_lobe_cert (R : IBRealRoots) {k : ℕ} (hk : k + 1 < 20)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hu_lo : sortedRoot R ⟨k, by omega⟩ < (p : ℝ) / q)
    (hv_hi : ((p + 1 : ℕ) : ℝ) / q < sortedRoot R ⟨k + 1, hk⟩)
    (hgpu : 0 < logDerivB0 ((p : ℝ) / q))
    (hgpv : logDerivB0 (((p + 1 : ℕ) : ℝ) / q) < 0)
    (hgp_le : logDerivB0 ((p : ℝ) / q) * (((p + 1 : ℕ) : ℝ) / q - (p : ℝ) / q) ≤ 1 / 10000)
    (hnat : evalB0NatNum p q * 10000 * (100000 ^ 188 * 100000 ^ 188) ≤
      (21667 ^ 188 * 21667 ^ 188) * (p ^ 188 * p ^ 188) * (q ^ 188 * q ^ 188) * 9999)
    {z : ℝ} (hlo : sortedRoot R ⟨k, by omega⟩ < z) (hhi : z < sortedRoot R ⟨k + 1, hk⟩) :
    |evalB0 z| / (z ^ 188 * z ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have hm := sortedRoot_strictMono R
  have ha3 : 3 ≤ sortedRoot R ⟨k, by omega⟩ := by
    simpa [sortedRoot] using hm.monotone (show (⟨0, by decide⟩ : Fin 20) ≤ ⟨k, by omega⟩ from Nat.zero_le k)
  have hb6 : sortedRoot R ⟨k + 1, hk⟩ ≤ 6 := by
    simpa [sortedRoot] using hm.monotone (show (⟨k + 1, hk⟩ : Fin 20) ≤ ⟨19, by decide⟩ from by show k + 1 ≤ 19; omega)
  have huv : (p : ℝ) / q < ((p + 1 : ℕ) : ℝ) / q := by
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [div_lt_div_iff_of_pos_right hqR]; push_cast; linarith
  exact lobe_bound_of_concave R ha3 hb6
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.2.2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.2.2.2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.2.2.2.2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.2.2.2.2.2.1)
    (fun w hw1 hw2 => (lobe_avoids_all_roots R hk hw1 hw2).2.2.2.2.2.2.2.2)
    hu_lo huv hv_hi hgpu hgpv (by linarith)
    (lobe_step_bound p q hp hq rfl hgp_le hnat) z hlo hhi

private theorem lobe_group_0_4 (R : IBRealRoots) {k : ℕ} (hk : k < 5) {z : ℝ}
    (hlo : sortedRoot R ⟨k, by omega⟩ < z) (hhi : z < sortedRoot R ⟨k + 1, by omega⟩) :
    |evalB0 z| / (z ^ 188 * z ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have h50 := R.h5_lo; have h60 := R.h6_lo; have h80 := R.h8_0; have h90 := R.h9_0; have h91 := R.h9_1
  interval_cases k
  · exact single_lobe_cert R (by decide) 310536 100000 (by decide) (by decide)
      (by simp [sortedRoot]; norm_num) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe1_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 31766 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe2_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 324792 100000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe3_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 32638 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe4_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 327875 100000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe5_nat_le hlo hhi

private theorem lobe_group_5_9 (R : IBRealRoots) {k : ℕ} (hk1 : 5 ≤ k) (hk2 : k < 10) {z : ℝ}
    (hlo : sortedRoot R ⟨k, by omega⟩ < z) (hhi : z < sortedRoot R ⟨k + 1, by omega⟩) :
    |evalB0 z| / (z ^ 188 * z ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have h40 := R.h4_lo; have h50 := R.h5_lo; have h70 := R.h7_lo; have h81 := R.h8_1; have h92 := R.h9_2
  interval_cases k
  · exact single_lobe_cert R (by decide) 33382 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe6_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 34379 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe7_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 363731 100000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe8_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 459669 100000 (by decide) (by decide)
      (by simp [sortedRoot]; norm_num) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe9_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 47148 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe10_nat_le hlo hhi

private theorem lobe_group_10_14 (R : IBRealRoots) {k : ℕ} (hk1 : 10 ≤ k) (hk2 : k < 15) {z : ℝ}
    (hlo : sortedRoot R ⟨k, by omega⟩ < z) (hhi : z < sortedRoot R ⟨k + 1, by omega⟩) :
    |evalB0 z| / (z ^ 188 * z ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have h51 := R.h5_hi; have h61 := R.h6_hi; have h71 := R.h7_hi; have h92 := R.h9_2; have h93 := R.h9_3
  interval_cases k
  · exact single_lobe_cert R (by decide) 47660 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe11_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 52054 10000 (by decide) (by decide)
      (by simp [sortedRoot]; norm_num) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe12_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 53444 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe13_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 537484 100000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe14_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 53965 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe15_nat_le hlo hhi

private theorem lobe_group_15_18 (R : IBRealRoots) {k : ℕ} (hk1 : 15 ≤ k) (hk2 : k < 19) {z : ℝ}
    (hlo : sortedRoot R ⟨k, by omega⟩ < z) (hhi : z < sortedRoot R ⟨k + 1, by omega⟩) :
    |evalB0 z| / (z ^ 188 * z ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  have h41 := R.h4_hi; have h51 := R.h5_hi; have h82 := R.h8_2; have h94 := R.h9_4
  interval_cases k
  · exact single_lobe_cert R (by decide) 547387 100000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe16_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 55000 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe17_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 55279 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; linarith)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe18_nat_le hlo hhi
  · exact single_lobe_cert R (by decide) 56639 10000 (by decide) (by decide)
      (by simp [sortedRoot]; linarith) (by simp [sortedRoot]; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num)
      (by unfold logDerivB0 evalQ4 evalQ5 evalQ6 evalQ7 evalQ8 evalQ9; norm_num) lobe19_nat_le hlo hhi

/-- **Master Global Supremum Bound on `[3, 6]`**:
for ALL `z ∈ [3, 6]`, `|evalB0 z| / (z^188 * z^188) ≤ (21667 / 100000)^188 * (21667 / 100000)^188`. -/
private theorem abs_evalB0_div_z376_le {z : ℝ} (hz3 : 3 ≤ z) (hz6 : z ≤ 6) :
    |evalB0 z| / (z ^ 188 * z ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
  rcases exists_ibRealRoots with ⟨R⟩
  have hzero : ∀ w : ℝ, evalB0 w = 0 →
      |evalB0 w| / (w ^ 188 * w ^ 188) ≤ ((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188 := by
    intro w hw; rw [hw, abs_zero, zero_div]; positivity
  by_cases hrt : ∃ k : Fin 20, z = sortedRoot R k
  · rcases hrt with ⟨k, rfl⟩
    exact hzero _ (evalB0_eq_zero_at_sortedRoot R k)
  · push Not at hrt
    -- Locate the unique lobe `k < 19` with `sortedRoot R k < z < sortedRoot R (k + 1)`!
    have hex_lobe : ∃ k : ℕ, ∃ hk : k + 1 < 20,
        sortedRoot R ⟨k, by omega⟩ < z ∧ z < sortedRoot R ⟨k + 1, hk⟩ := by
      have h0 : sortedRoot R ⟨0, by decide⟩ < z :=
        lt_of_le_of_ne hz3 (Ne.symm (hrt ⟨0, by decide⟩))
      have h19 : z < sortedRoot R ⟨19, by decide⟩ :=
        lt_of_le_of_ne hz6 (hrt ⟨19, by decide⟩)
      have hstep : ∀ n : ℕ, (hn : n < 20) → z < sortedRoot R ⟨n, hn⟩ →
          ∃ k : ℕ, ∃ hk : k + 1 < 20,
            sortedRoot R ⟨k, by omega⟩ < z ∧ z < sortedRoot R ⟨k + 1, hk⟩ := by
        intro n
        induction n with
        | zero => intro _ hlt; linarith
        | succ m ih =>
          intro hm hlt
          by_cases hprev : sortedRoot R ⟨m, by omega⟩ < z
          · exact ⟨m, hm, hprev, hlt⟩
          · exact ih (by omega) (lt_of_le_of_ne (le_of_not_gt hprev) (hrt ⟨m, by omega⟩))
      exact hstep 19 (by decide) h19
    rcases hex_lobe with ⟨k, hk, hlo, hhi⟩
    by_cases h5 : k < 5
    · exact lobe_group_0_4 R h5 hlo hhi
    · by_cases h10 : k < 10
      · exact lobe_group_5_9 R (by omega) h10 hlo hhi
      · by_cases h15 : k < 15
        · exact lobe_group_10_14 R (by omega) h15 hlo hhi
        · exact lobe_group_15_18 R (by omega) (by omega) hlo hhi

end NineteenLobeConcavity

/-!
## 4. Integral Magnitude Bounds, 4-Quadrant Non-Degeneracy, & Master Reduction
-/

section FourQuadrantsAndMaster

private theorem abs_I1_le (j : Fin 4) (n : ℕ) :
    |antiDerivF j n 4 - antiDerivF j n 3| ≤
      ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n := by
  have hcont : ContinuousOn (antiDerivF j n) (Set.Icc 3 4) := fun x hx =>
    (hasDerivAt_antiDerivF j n (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt (antiDerivF j n)
      (evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (752 * n + 1)) x :=
    fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antiDerivF j n) _ (by norm_num) hcont hdiff
  have heq : antiDerivF j n 4 - antiDerivF j n 3 =
      evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (752 * n + 1) := by linarith
  rw [heq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsh : |evalShift j c| / c ≤ 1 := by
    fin_cases j
    · simp only [evalShift, abs_one]; rw [div_le_one hc_pos]; linarith [hc.1]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), div_le_one hc_pos]; linarith [hc.2]
    · simp only [evalShift]; rw [abs_of_neg (by linarith [hc.2]), div_le_one hc_pos]; linarith [hc.1]
    · simp only [evalShift, abs_mul]
      rw [abs_of_pos (by linarith [hc.1]), abs_of_neg (by linarith [hc.2]), div_le_one hc_pos]
      nlinarith [hc.1, hc.2]
  have hB := abs_evalB0_div_z376_le (z := c) (le_of_lt hc.1) (by linarith [hc.2])
  have hB2 := pow_le_pow_left₀ (by positivity) hB 2
  have hBpow := pow_le_pow_left₀ (by positivity) hB2 n
  have hrew : |evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (752 * n + 1)| =
      (|evalShift j c| / c) * ((|evalB0 c| / (c ^ 188 * c ^ 188)) ^ 2) ^ n := by
    have hc376 : ((c ^ 188 * c ^ 188) ^ 2) ^ n = c ^ (752 * n) := by
      rw [← pow_add, ← pow_mul, ← pow_mul]; congr 1; omega
    rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos (pow_pos hc_pos _), div_pow, div_pow,
      hc376, pow_succ]
    ring
  rw [hrew]
  calc (|evalShift j c| / c) * ((|evalB0 c| / (c ^ 188 * c ^ 188)) ^ 2) ^ n
      ≤ 1 * ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n :=
        mul_le_mul hsh hBpow (by positivity) (by norm_num)
    _ = _ := one_mul _

private theorem abs_I2_le (j : Fin 4) (n : ℕ) :
    |antiDerivF j n 6 - antiDerivF j n 4| ≤
      3 * ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n := by
  have hcont : ContinuousOn (antiDerivF j n) (Set.Icc 4 6) := fun x hx =>
    (hasDerivAt_antiDerivF j n (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (4 : ℝ) 6, HasDerivAt (antiDerivF j n)
      (evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (752 * n + 1)) x :=
    fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antiDerivF j n) _ (by norm_num) hcont hdiff
  have heq : antiDerivF j n 6 - antiDerivF j n 4 =
      2 * (evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (752 * n + 1)) := by linarith
  rw [heq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsh : 2 * (|evalShift j c| / c) ≤ 3 := by
    fin_cases j
    · simp only [evalShift, abs_one]; rw [mul_div_assoc', div_le_iff₀ hc_pos]; linarith [hc.1]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), mul_div_assoc', div_le_iff₀ hc_pos]
      linarith [hc.2]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), mul_div_assoc', div_le_iff₀ hc_pos]
      linarith [hc.2]
    · simp only [evalShift, abs_mul]
      rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith [hc.1]),
        mul_div_assoc', div_le_iff₀ hc_pos]
      nlinarith [hc.1, hc.2]
  have hB := abs_evalB0_div_z376_le (z := c) (by linarith [hc.1]) (le_of_lt hc.2)
  have hB2 := pow_le_pow_left₀ (by positivity) hB 2
  have hBpow := pow_le_pow_left₀ (by positivity) hB2 n
  have hrew : |2 * (evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (752 * n + 1))| =
      (2 * (|evalShift j c| / c)) * ((|evalB0 c| / (c ^ 188 * c ^ 188)) ^ 2) ^ n := by
    have hc376 : ((c ^ 188 * c ^ 188) ^ 2) ^ n = c ^ (752 * n) := by
      rw [← pow_add, ← pow_mul, ← pow_mul]; congr 1; omega
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_pos (pow_pos hc_pos _), div_pow, div_pow, hc376, pow_succ]
    ring
  rw [hrew]
  exact mul_le_mul hsh hBpow (by positivity) (by norm_num)

private theorem evalB0_ne_zero_on_35_36 {x : ℝ} (hlo : 35 / 10 ≤ x) (hhi : x ≤ 36 / 10) :
    evalB0 x ≠ 0 := by
  rcases exists_ibRealRoots with ⟨R⟩
  have h40 := R.h4_lo; have h70 := R.h7_lo
  have hlo' : sortedRoot R ⟨6, by decide⟩ < x := by simp only [sortedRoot]; linarith
  have hhi' : x < sortedRoot R ⟨7, by decide⟩ := by simp only [sortedRoot]; linarith
  have hav := lobe_avoids_all_roots R (k := 6) (by decide) hlo' hhi'
  exact (hasDerivAt_log_and_neg_deriv2 R (by linarith) (by linarith)
    hav.2.1 hav.2.2.1 hav.2.2.2.1 hav.2.2.2.2.1 hav.2.2.2.2.2.1
    hav.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.2.2).1

private theorem evalB0_ne_zero_on_44_45 {x : ℝ} (hlo : 44 / 10 ≤ x) (hhi : x ≤ 45 / 10) :
    evalB0 x ≠ 0 := by
  rcases exists_ibRealRoots with ⟨R⟩
  have h81 := R.h8_1
  have hlo' : sortedRoot R ⟨8, by decide⟩ < x := by simp only [sortedRoot]; linarith
  have hhi' : x < sortedRoot R ⟨9, by decide⟩ := by simp only [sortedRoot]; linarith
  have hav := lobe_avoids_all_roots R (k := 8) (by decide) hlo' hhi'
  exact (hasDerivAt_log_and_neg_deriv2 R (by linarith) (by linarith)
    hav.2.1 hav.2.2.1 hav.2.2.2.1 hav.2.2.2.2.1 hav.2.2.2.2.2.1
    hav.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.2.2).1

private theorem antiDerivF_strict_pos_of_deriv_nonneg {F F' : ℝ → ℝ} {a u v b : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ F' x)
    (hpos : ∀ x ∈ Set.Ioo u v, 0 < F' x) :
    0 < F b - F a := by
  have hmono : MonotoneOn F (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]; exact hnn x hx)
  have h1 : F a ≤ F u := hmono ⟨le_rfl, by linarith⟩ ⟨hau, by linarith⟩ hau
  have h2 : F v ≤ F b := hmono ⟨by linarith, hvb⟩ ⟨by linarith, le_rfl⟩ hvb
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' huv
    (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (hsub (Set.Ioo_subset_Icc_self hx)))
  have h3 : 0 < F v - F u := by
    have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
    have hdiff : F v - F u = F' c * (v - u) := by field_simp [hne] at hslope; linarith
    rw [hdiff]; exact mul_pos (hpos c hc) (sub_pos.mpr huv)
  linarith

private theorem I1_pos_01 (j : Fin 4) (hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩) (n : ℕ) :
    0 < antiDerivF j n 4 - antiDerivF j n 3 := by
  refine antiDerivF_strict_pos_of_deriv_nonneg (u := 35 / 10) (v := 36 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])) ?_ ?_
  · intro x hx
    have hsh : 0 ≤ evalShift j x := by rcases hj with rfl | rfl <;> simp [evalShift]; linarith [hx.1]
    exact div_nonneg (mul_nonneg hsh (pow_nonneg (sq_nonneg _) n)) (pow_nonneg (by linarith [hx.1]) _)
  · intro x hx
    have hsh : 0 < evalShift j x := by rcases hj with rfl | rfl <;> simp [evalShift]; linarith [hx.1]
    have hB : 0 < evalB0 x ^ 2 := sq_pos_of_ne_zero (evalB0_ne_zero_on_35_36 hx.1.le hx.2.le)
    exact div_pos (mul_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)

private theorem I1_neg_23 (j : Fin 4) (hj : j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩) (n : ℕ) :
    antiDerivF j n 4 - antiDerivF j n 3 < 0 := by
  have h := antiDerivF_strict_pos_of_deriv_nonneg (F := fun x => -antiDerivF j n x)
    (F' := fun x => -(evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (752 * n + 1)))
    (a := 3) (u := 35 / 10) (v := 36 / 10) (b := 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => (hasDerivAt_antiDerivF j n (by linarith [hx.1])).neg) ?_ ?_
  · linarith
  · intro x hx
    have hsh : evalShift j x ≤ 0 := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      · linarith [hx.2]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    have : evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (752 * n + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hsh (pow_nonneg (sq_nonneg _) n))
        (pow_nonneg (by linarith [hx.1]) _)
    linarith
  · intro x hx
    have hsh : evalShift j x < 0 := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      · linarith [hx.2]
      · exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
    have hB : 0 < evalB0 x ^ 2 := sq_pos_of_ne_zero (evalB0_ne_zero_on_35_36 hx.1.le hx.2.le)
    have : evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (752 * n + 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)
    linarith

private theorem I2_pos_all (j : Fin 4) (n : ℕ) :
    0 < antiDerivF j n 6 - antiDerivF j n 4 := by
  refine antiDerivF_strict_pos_of_deriv_nonneg (u := 44 / 10) (v := 45 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])) ?_ ?_
  · intro x hx
    have hsh : 0 ≤ evalShift j x := by
      fin_cases j <;> simp [evalShift]
      · linarith [hx.1]
      · linarith [hx.1]
      · exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])
    exact div_nonneg (mul_nonneg hsh (pow_nonneg (sq_nonneg _) n)) (pow_nonneg (by linarith [hx.1]) _)
  · intro x hx
    have hsh : 0 < evalShift j x := by
      fin_cases j <;> simp [evalShift]
      · linarith [hx.1]
      · linarith [hx.1]
      · exact mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    have hB : 0 < evalB0 x ^ 2 := sq_pos_of_ne_zero (evalB0_ne_zero_on_44_45 hx.1.le hx.2.le)
    exact div_pos (mul_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)

private theorem exists_quadrant_nonzero (n : ℕ) (w0 w1 w2 : ℤ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0) :
    ∃ j : Fin 4,
      (w0 : ℚ) * (coeffQ j n : ℚ) - (w1 : ℚ) * ratP1 j n - (w2 : ℚ) * ratP2 j n ≠ 0 := by
  by_contra hall
  push Not at hall
  by_cases hw : w1 = 0 ∧ w2 = 0
  · rcases hw with ⟨rfl, rfl⟩
    have hw0 : w0 ≠ 0 := by tauto
    have h0 := hall ⟨0, by decide⟩
    simp only [Int.cast_zero, zero_mul, sub_zero, mul_eq_zero, Int.cast_eq_zero] at h0
    rcases h0 with h0 | hq0
    · exact hw0 h0
    · linarith [coeffQ_sign_0 n]
  · let L : ℝ := (w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)
    have hL_eq : ∀ j : Fin 4,
        L = (w1 : ℝ) * ((antiDerivF j n 4 - antiDerivF j n 3) / (coeffQ j n : ℝ)) +
            (w2 : ℝ) * ((antiDerivF j n 6 - antiDerivF j n 4) / (coeffQ j n : ℝ)) := by
      intro j
      have hq_ne : (coeffQ j n : ℝ) ≠ 0 := by
        fin_cases j
        · exact ne_of_gt (Int.cast_pos.mpr (coeffQ_sign_0 n))
        · exact ne_of_lt (Int.cast_lt_zero.mpr (coeffQ_sign_1 n))
        · exact ne_of_lt (Int.cast_lt_zero.mpr (coeffQ_sign_2 n))
        · exact ne_of_gt (Int.cast_pos.mpr (coeffQ_sign_3 n))
      have h0R : (w0 : ℝ) * (coeffQ j n : ℝ) - (w1 : ℝ) * (ratP1 j n : ℝ) -
          (w2 : ℝ) * (ratP2 j n : ℝ) = 0 := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hall j); simpa using this
      rw [antiDerivF_sub_34, antiDerivF_sub_46]
      dsimp only [L]; field_simp [hq_ne]; linarith
    have q0p : 0 < (antiDerivF ⟨0, by decide⟩ n 4 - antiDerivF ⟨0, by decide⟩ n 3) /
        (coeffQ ⟨0, by decide⟩ n : ℝ) ∧
        0 < (antiDerivF ⟨0, by decide⟩ n 6 - antiDerivF ⟨0, by decide⟩ n 4) /
        (coeffQ ⟨0, by decide⟩ n : ℝ) :=
      ⟨div_pos (I1_pos_01 _ (Or.inl rfl) n) (Int.cast_pos.mpr (coeffQ_sign_0 n)),
       div_pos (I2_pos_all _ n) (Int.cast_pos.mpr (coeffQ_sign_0 n))⟩
    have q1p : (antiDerivF ⟨1, by decide⟩ n 4 - antiDerivF ⟨1, by decide⟩ n 3) /
        (coeffQ ⟨1, by decide⟩ n : ℝ) < 0 ∧
        (antiDerivF ⟨1, by decide⟩ n 6 - antiDerivF ⟨1, by decide⟩ n 4) /
        (coeffQ ⟨1, by decide⟩ n : ℝ) < 0 :=
      ⟨div_neg_of_pos_of_neg (I1_pos_01 _ (Or.inr rfl) n) (Int.cast_lt_zero.mpr (coeffQ_sign_1 n)),
       div_neg_of_pos_of_neg (I2_pos_all _ n) (Int.cast_lt_zero.mpr (coeffQ_sign_1 n))⟩
    have q2p : 0 < (antiDerivF ⟨2, by decide⟩ n 4 - antiDerivF ⟨2, by decide⟩ n 3) /
        (coeffQ ⟨2, by decide⟩ n : ℝ) ∧
        (antiDerivF ⟨2, by decide⟩ n 6 - antiDerivF ⟨2, by decide⟩ n 4) /
        (coeffQ ⟨2, by decide⟩ n : ℝ) < 0 :=
      ⟨div_pos_of_neg_of_neg (I1_neg_23 _ (Or.inl rfl) n) (Int.cast_lt_zero.mpr (coeffQ_sign_2 n)),
       div_neg_of_pos_of_neg (I2_pos_all _ n) (Int.cast_lt_zero.mpr (coeffQ_sign_2 n))⟩
    have q3p : (antiDerivF ⟨3, by decide⟩ n 4 - antiDerivF ⟨3, by decide⟩ n 3) /
        (coeffQ ⟨3, by decide⟩ n : ℝ) < 0 ∧
        0 < (antiDerivF ⟨3, by decide⟩ n 6 - antiDerivF ⟨3, by decide⟩ n 4) /
        (coeffQ ⟨3, by decide⟩ n : ℝ) :=
      ⟨div_neg_of_neg_of_pos (I1_neg_23 _ (Or.inr rfl) n) (Int.cast_pos.mpr (coeffQ_sign_3 n)),
       div_pos (I2_pos_all _ n) (Int.cast_pos.mpr (coeffQ_sign_3 n))⟩
    have h0 := hL_eq ⟨0, by decide⟩; have h1 := hL_eq ⟨1, by decide⟩
    have h2 := hL_eq ⟨2, by decide⟩; have h3 := hL_eq ⟨3, by decide⟩
    rcases lt_trichotomy (w1 : ℝ) 0 with h1n | h1z | h1p
    · rcases lt_trichotomy (w2 : ℝ) 0 with h2n | h2z | h2p
      · nlinarith [q0p.1, q0p.2, q1p.1, q1p.2]
      · nlinarith [q0p.1, q1p.1]
      · nlinarith [q2p.1, q2p.2, q3p.1, q3p.2]
    · have hw2 : (w2 : ℝ) ≠ 0 := by
        have h1' : w1 = 0 := Int.cast_eq_zero.mp h1z
        exact Int.cast_ne_zero.mpr (fun h2' => hw ⟨h1', h2'⟩)
      rcases lt_or_gt_of_ne hw2 with h2n | h2p
      · nlinarith [q0p.2, q1p.2]
      · nlinarith [q0p.2, q1p.2]
    · rcases lt_trichotomy (w2 : ℝ) 0 with h2n | h2z | h2p
      · nlinarith [q2p.1, q2p.2, q3p.1, q3p.2]
      · nlinarith [q0p.1, q1p.1]
      · nlinarith [q0p.1, q0p.2, q1p.1, q1p.2]

private theorem master_step_ineq {n : ℕ} {A_eff : ℝ}
    (hA : (effDen n : ℝ) ≤ A_eff) (w0 w1 w2 : ℤ) (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0) :
    (1 : ℝ) ≤
      60 * A_eff * ((((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188) ^ 2) ^ n *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
      (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * A_eff *
        ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n := by
  obtain ⟨j, hj_ne⟩ := exists_quadrant_nonzero n w0 w1 w2 hne
  obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := effDen_mul_ratP_int j n
  set L_nat : ℕ := effDen n
  have hL_pos : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr (effDen_pos n)
  have hA_nn : 0 ≤ A_eff := le_trans hL_pos.le hA
  set N_int : ℤ := w0 * (L_nat : ℤ) * coeffQ j n - w1 * z1 - w2 * z2
  have hN_cast : (N_int : ℚ) = (L_nat : ℚ) *
      ((w0 : ℚ) * (coeffQ j n : ℚ) - (w1 : ℚ) * ratP1 j n - (w2 : ℚ) * ratP2 j n) := by
    dsimp only [N_int]; push_cast
    rw [mul_sub, mul_sub, show (L_nat : ℚ) * ((w1 : ℚ) * ratP1 j n) =
        (w1 : ℚ) * ((L_nat : ℚ) * ratP1 j n) by ring,
      show (L_nat : ℚ) * ((w2 : ℚ) * ratP2 j n) =
        (w2 : ℚ) * ((L_nat : ℚ) * ratP2 j n) by ring, hz1, hz2]; ring
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have hq0 : (N_int : ℚ) = 0 := by exact_mod_cast h0
    rw [hN_cast, mul_eq_zero] at hq0
    rcases hq0 with hL0 | hzero
    · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (effDen_pos n))) hL0
    · exact hj_ne hzero
  have hN_abs_ge1 : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    have h1R : (1 : ℝ) ≤ ((|N_int| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h1R
  have hN_eq : (N_int : ℝ) = (L_nat : ℝ) * (coeffQ j n : ℝ) *
      ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)) -
      (L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
        (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)) := by
    have hNR : (N_int : ℝ) = (L_nat : ℝ) *
        ((w0 : ℝ) * (coeffQ j n : ℝ) - (w1 : ℝ) * (ratP1 j n : ℝ) - (w2 : ℝ) * (ratP2 j n : ℝ)) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hN_cast; simpa using this
    rw [hNR, antiDerivF_sub_34, antiDerivF_sub_46]; ring
  have htri : |(N_int : ℝ)| ≤
      (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
      (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
        |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) := by
    rw [hN_eq]
    calc |(L_nat : ℝ) * (coeffQ j n : ℝ) *
            ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)) -
          (L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4))|
        ≤ |(L_nat : ℝ) * (coeffQ j n : ℝ) *
            ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2))| +
          |(L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4))| := abs_sub _ _
      _ = (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
            |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
          (L_nat : ℝ) * |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL_pos]
      _ ≤ _ := by
          gcongr
          calc |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
                (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)|
              ≤ |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3)| +
                |(w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
  have hQ := abs_coeffQ_le j n
  have hI1 := abs_I1_le j n
  have hI2 := abs_I2_le j n
  have hterm1 : (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| ≤
      60 * A_eff * ((((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188) ^ 2) ^ n *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    have hmul : (L_nat : ℝ) * |(coeffQ j n : ℝ)| ≤
        60 * A_eff * ((((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188) ^ 2) ^ n := by
      have h1 := mul_le_mul hA hQ (abs_nonneg _) hA_nn
      linarith
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  have hterm2 : (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
      |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) ≤
      (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * A_eff *
        ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n := by
    have hsum : |(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
        |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4| ≤
        (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) *
          ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n := by
      have s1 := mul_le_mul_of_nonneg_left hI1 (abs_nonneg (w1 : ℝ))
      have s2 := mul_le_mul_of_nonneg_left hI2 (abs_nonneg (w2 : ℝ))
      linarith
    have hmul := mul_le_mul hA hsum (by positivity) hA_nn
    linarith
  linarith

private theorem exp_le_taylor8 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ (∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ)) +
      y ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) := by
  have hb := Real.exp_bound (x := y) (n := 8) (by rw [abs_of_nonneg hy0]; exact hy1) (by decide)
  rw [abs_le] at hb
  have h1 := hb.2
  rw [abs_of_nonneg hy0] at h1
  have h9 : ((8 : ℕ).succ : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) =
      9 / (Nat.factorial 8 * 8 : ℝ) := by norm_num
  rw [h9] at h1; linarith

private theorem exp_100002_le : Real.exp ((100002 : ℝ) / 100000) ≤ 271834 / 100000 := by
  have hhalf := exp_le_taylor8 (y := 100002 / 200000) (by norm_num) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 8, ((100002 : ℝ) / 200000) ^ m / (m.factorial : ℝ)) +
      ((100002 : ℝ) / 200000) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) ≤ 16487378 / 10000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hle : Real.exp ((100002 : ℝ) / 200000) ≤ 16487378 / 10000000 := le_trans hhalf hnum
  have hsplit : Real.exp ((100002 : ℝ) / 100000) =
      Real.exp ((100002 : ℝ) / 200000) * Real.exp ((100002 : ℝ) / 200000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  calc Real.exp ((100002 : ℝ) / 200000) * Real.exp ((100002 : ℝ) / 200000)
      ≤ (16487378 / 10000000 : ℝ) * (16487378 / 10000000) :=
        mul_le_mul hle hle (Real.exp_pos _).le (by norm_num)
    _ ≤ 271834 / 100000 := by norm_num

private theorem exp_10462_le : Real.exp ((10462 : ℝ) / 10000) ≤ 28469 / 10000 := by
  have hhalf := exp_le_taylor8 (y := 10462 / 20000) (by norm_num) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 8, ((10462 : ℝ) / 20000) ^ m / (m.factorial : ℝ)) +
      ((10462 : ℝ) / 20000) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) ≤ 16872501 / 10000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hle : Real.exp ((10462 : ℝ) / 20000) ≤ 16872501 / 10000000 := le_trans hhalf hnum
  have hsplit : Real.exp ((10462 : ℝ) / 10000) =
      Real.exp ((10462 : ℝ) / 20000) * Real.exp ((10462 : ℝ) / 20000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  calc Real.exp ((10462 : ℝ) / 20000) * Real.exp ((10462 : ℝ) / 20000)
      ≤ (16872501 / 10000000 : ℝ) * (16872501 / 10000000) :=
        mul_le_mul hle hle (Real.exp_pos _).le (by norm_num)
    _ ≤ 28469 / 10000 := by norm_num

/-- Master parameter-choice lemma accepting a constant prefactor `C_pre ≥ 1` in
`effDen n ≤ C_pre * aLcm ^ (752 * n)` (`n ≥ N₀`). -/
private theorem linear_form_lower_of_effDen_bound {C_pre aLcm : ℝ}
    (hC : 1 ≤ C_pre) (ha : 0 < aLcm) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (heff : ∀ n : ℕ, N₀ ≤ n → (effDen n : ℝ) ≤ C_pre * aLcm ^ (752 * n))
    {κNum : ℕ}
    (hκ : (aLcm * (91863 / 5000 : ℝ)) ^ 100 * (aLcm * (21667 / 100000 : ℝ)) ^ κNum ≤ 1)
    (hrE_lt1 : aLcm * (21667 / 100000 : ℝ) < 1)
    (hrQ_ge1 : 1 ≤ aLcm * (91863 / 5000 : ℝ))
    {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H)
    {w0 w1 w2 : ℤ} (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (hw_le : |(w1 : ℝ)| + 3 * |(w2 : ℝ)| ≤ B * H) :
    (1 / (120 * C_pre * (aLcm * (91863 / 5000 : ℝ)) ^ (752 * N₀) *
        (2 * C_pre * B) ^ ((κNum : ℝ) / 100))) * H ^ (-((κNum : ℝ) / 100)) ≤
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
  set rQ : ℝ := aLcm * (91863 / 5000 : ℝ)
  set rE : ℝ := aLcm * (21667 / 100000 : ℝ)
  set rE752 : ℝ := ((rE ^ 188 * rE ^ 188) ^ 2)
  set κ : ℝ := (κNum : ℝ) / 100
  have hrQ_pos : 0 < rQ := by positivity
  have hrE_pos : 0 < rE := by positivity
  have hrE752_pos : 0 < rE752 := by dsimp only [rE752]; positivity
  have hrE752_eq : rE752 = rE ^ 752 := by dsimp only [rE752]; rw [← pow_add, ← pow_mul]
  have hrE752_lt1 : rE752 < 1 := by
    rw [hrE752_eq]; exact pow_lt_one₀ hrE_pos.le hrE_lt1 (by decide)
  have hQ_le_E : ∀ m : ℕ, rQ ^ m ≤ (rE ^ m) ^ (-κ) := by
    intro m
    have hpow100 : (rQ ^ m) ^ (100 : ℕ) * (rE ^ m) ^ κNum ≤ 1 := by
      calc (rQ ^ m) ^ 100 * (rE ^ m) ^ κNum
          = (rQ ^ 100) ^ m * (rE ^ κNum) ^ m := by
              rw [← pow_mul, ← pow_mul, mul_comm m 100, mul_comm m κNum, pow_mul, pow_mul]
        _ = (rQ ^ 100 * rE ^ κNum) ^ m := (mul_pow _ _ _).symm
        _ ≤ 1 ^ m := pow_le_pow_left₀ (by positivity) hκ m
        _ = 1 := one_pow m
    have hrE_m_pos : 0 < rE ^ m := pow_pos hrE_pos m
    have hle1 : (rQ ^ m) ^ (100 : ℝ) * (rE ^ m) ^ (κNum : ℝ) ≤ 1 := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      exact hpow100
    have hle2 : rQ ^ m ≤ ((rE ^ m) ^ (-(κNum : ℝ))) ^ ((1 : ℝ) / 100) := by
      have h1 : (rQ ^ m) ^ (100 : ℝ) ≤ (rE ^ m) ^ (-(κNum : ℝ)) := by
        rw [Real.rpow_neg hrE_m_pos.le, ← one_div, le_div_iff₀ (by positivity)]; exact hle1
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_mul (by positivity)] at h2; simpa using h2
    rw [← Real.rpow_mul hrE_m_pos.le] at hle2
    have hexp : -(κNum : ℝ) * (1 / 100 : ℝ) = -κ := by dsimp only [κ]; ring
    rwa [hexp] at hle2
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ 2 * C_pre * B * H * rE752 ^ n ≤ 1 := by
    have htend : Filter.Tendsto (fun n : ℕ => 2 * C_pre * B * H * rE752 ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrE752_pos.le hrE752_lt1).const_mul (2 * C_pre * B * H)
    have hev := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (Filter.eventually_ge_atTop N₀)
    rcases hev.exists with ⟨n, hn1, hn2⟩
    exact ⟨n, hn2, le_of_lt hn1⟩
  classical
  set n := Nat.find hex
  have hn_spec : N₀ ≤ n ∧ 2 * C_pre * B * H * rE752 ^ n ≤ 1 := Nat.find_spec hex
  have hstep := master_step_ineq (heff n hn_spec.1) w0 w1 w2 hne
  have hrewQ : (C_pre * aLcm ^ (752 * n)) *
      ((((91863 : ℝ) / 5000) ^ 188 * ((91863 : ℝ) / 5000) ^ 188) ^ 2) ^ n = C_pre * rQ ^ (752 * n) := by
    rw [mul_assoc, ← pow_add, ← pow_mul, ← pow_mul, show (188 + 188) * (2 * n) = 752 * n by omega, ← mul_pow]
  have hrewE : (C_pre * aLcm ^ (752 * n)) *
      ((((21667 : ℝ) / 100000) ^ 188 * ((21667 : ℝ) / 100000) ^ 188) ^ 2) ^ n = C_pre * rE752 ^ n := by
    rw [mul_assoc, hrE752_eq, ← pow_add, ← pow_mul, ← pow_mul,
      show (188 + 188) * (2 * n) = 752 * n by omega, ← mul_pow, ← pow_mul]
  rw [mul_assoc 60, hrewQ, mul_assoc _ (C_pre * aLcm ^ (752 * n)), hrewE] at hstep
  have herr_le : (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * (C_pre * rE752 ^ n) ≤ 1 / 2 := by
    calc (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * (C_pre * rE752 ^ n)
        ≤ (B * H) * (C_pre * rE752 ^ n) :=
          mul_le_mul_of_nonneg_right hw_le (mul_nonneg (by linarith) (pow_nonneg hrE752_pos.le n))
      _ = (2 * C_pre * B * H * rE752 ^ n) / 2 := by ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hn_spec.2 (by norm_num)
  have hL_ge : 1 / 2 ≤ 60 * (C_pre * rQ ^ (752 * n)) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    linarith
  have hrQ_bound : rQ ^ (752 * n) ≤ rQ ^ (752 * N₀) * (2 * C_pre * B * H) ^ κ := by
    by_cases hne_N : n = N₀
    · rw [hne_N]
      have hCBH : 1 ≤ 2 * C_pre * B * H := by
        have h1 : 1 ≤ C_pre * B := one_le_mul_of_one_le_of_one_le hC hB
        have h2 : 1 ≤ C_pre * B * H := one_le_mul_of_one_le_of_one_le h1 hH
        linarith
      have hge1 : 1 ≤ (2 * C_pre * B * H) ^ κ :=
        Real.one_le_rpow hCBH (by dsimp only [κ]; positivity)
      nlinarith [pow_pos hrQ_pos (752 * N₀)]
    · have hgt : N₀ < n := lt_of_le_of_ne hn_spec.1 (Ne.symm hne_N)
      have hmin := Nat.find_min hex (show n - 1 < n by omega)
      push Not at hmin
      have hprev : 1 < 2 * C_pre * B * H * rE752 ^ (n - 1) := hmin (by omega)
      have hinv : (2 * C_pre * B * H)⁻¹ < rE ^ (752 * (n - 1)) := by
        rw [hrE752_eq, ← pow_mul] at hprev
        rw [inv_lt_iff_one_lt_mul₀' (by positivity)]; exact hprev
      have hE_neg : (rE ^ (752 * (n - 1))) ^ (-κ) ≤ (2 * C_pre * B * H) ^ κ := by
        have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
        have h1 : (rE ^ (752 * (n - 1))) ^ (-κ) ≤ ((2 * C_pre * B * H)⁻¹) ^ (-κ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hinv.le hκ_nn)
        rwa [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg] at h1
      have hQ_prev : rQ ^ (752 * (n - 1)) ≤ (2 * C_pre * B * H) ^ κ :=
        le_trans (hQ_le_E (752 * (n - 1))) hE_neg
      have hsplit : 752 * n = 752 + 752 * (n - 1) := by omega
      have hN0_pow : rQ ^ 752 ≤ rQ ^ (752 * N₀) := pow_le_pow_right₀ hrQ_ge1 (by omega)
      rw [hsplit, pow_add]
      exact mul_le_mul hN0_pow hQ_prev (by positivity) (by positivity)
  have hmul_pow : (2 * C_pre * B * H) ^ κ = (2 * C_pre * B) ^ κ * H ^ κ :=
    Real.mul_rpow (by positivity) (by positivity)
  have hden_pos : 0 < 120 * C_pre * rQ ^ (752 * N₀) * (2 * C_pre * B) ^ κ := by positivity
  have hL_ge2 : 1 ≤ 120 * C_pre * (rQ ^ (752 * N₀) * (2 * C_pre * B * H) ^ κ) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrQ_bound (by positivity : (0 : ℝ) ≤ 60 * C_pre))
      (abs_nonneg ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)))
    linarith
  rw [hmul_pow] at hL_ge2
  have hH_pos : 0 < H ^ κ := by positivity
  rw [Real.rpow_neg (by positivity), div_mul_eq_mul_div, one_mul,
    div_le_iff₀ hden_pos, inv_le_iff_one_le_mul₀' hH_pos]
  linarith [show H ^ κ * (|(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) +
      (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| * (120 * C_pre * rQ ^ (752 * N₀) * (2 * C_pre * B) ^ κ)) =
    120 * C_pre * (rQ ^ (752 * N₀) * ((2 * C_pre * B) ^ κ * H ^ κ)) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| by ring]

-- Pure-`ℕ` verification of both master exponent inequalities (all literal exponents `≤ 200 < 256`!)
private theorem pnt_739_nat_le :
    (49943 ^ 100) * ((58899 ^ 150) * (58899 ^ 150) * (58899 ^ 150) * (58899 ^ 150) * (58899 ^ 139)) ≤
    (1000 ^ 100) * ((100000 ^ 150) * (100000 ^ 150) * (100000 ^ 150) * (100000 ^ 150) * (100000 ^ 139)) :=
  Nat.le_of_ble_eq_true rfl

private theorem pnt_739_rQ_rE_le_one :
    ((271834 / 100000 : ℝ) * (91863 / 5000)) ^ 100 *
      ((271834 / 100000 : ℝ) * (21667 / 100000)) ^ 739 ≤ 1 := by
  have hQ : (271834 / 100000 : ℝ) * (91863 / 5000) ≤ 49943 / 1000 := by norm_num
  have hE : (271834 / 100000 : ℝ) * (21667 / 100000) ≤ 58899 / 100000 := by norm_num
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) hQ 100)
    (pow_le_pow_left₀ (by norm_num) hE 739) (by positivity) (by positivity)) ?_
  have hsplit : (739 : ℕ) = 150 + 150 + 150 + 150 + 139 := by decide
  have hR : (((49943 ^ 100) * ((58899 ^ 150) * (58899 ^ 150) * (58899 ^ 150) *
        (58899 ^ 150) * (58899 ^ 139)) : ℕ) : ℝ) ≤
      (((1000 ^ 100) * ((100000 ^ 150) * (100000 ^ 150) * (100000 ^ 150) *
        (100000 ^ 150) * (100000 ^ 139)) : ℕ) : ℝ) := Nat.cast_le.mpr pnt_739_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  rw [hsplit, div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact hR

private theorem exp_820_nat_le :
    (10461 ^ 100) * ((15421 ^ 200) * (15421 ^ 200) * (15421 ^ 200) * (15421 ^ 200) * (15421 ^ 20)) ≤
    (200 ^ 100) * ((25000 ^ 200) * (25000 ^ 200) * (25000 ^ 200) * (25000 ^ 200) * (25000 ^ 20)) :=
  Nat.le_of_ble_eq_true rfl

private theorem exp_820_rQ_rE_le_one :
    ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ 100 *
      ((28469 / 10000 : ℝ) * (21667 / 100000)) ^ 820 ≤ 1 := by
  have hQ : (28469 / 10000 : ℝ) * (91863 / 5000) ≤ 10461 / 200 := by norm_num
  have hE : (28469 / 10000 : ℝ) * (21667 / 100000) ≤ 15421 / 25000 := by norm_num
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) hQ 100)
    (pow_le_pow_left₀ (by norm_num) hE 820) (by positivity) (by positivity)) ?_
  have hsplit : (820 : ℕ) = 200 + 200 + 200 + 200 + 20 := by decide
  have hR : (((10461 ^ 100) * ((15421 ^ 200) * (15421 ^ 200) * (15421 ^ 200) *
        (15421 ^ 200) * (15421 ^ 20)) : ℕ) : ℝ) ≤
      (((200 ^ 100) * ((25000 ^ 200) * (25000 ^ 200) * (25000 ^ 200) *
        (25000 ^ 200) * (25000 ^ 20)) : ℕ) : ℝ) := Nat.cast_le.mpr exp_820_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  rw [hsplit, div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact hR

private theorem basis_change_log2_log3 (u0 u1 u2 : ℤ) :
    (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3 =
      (u0 : ℝ) + ((u1 + u2 : ℤ) : ℝ) * Real.log ((4 : ℝ) / 3) +
        ((u1 + 2 * u2 : ℤ) : ℝ) * Real.log ((3 : ℝ) / 2) := by
  have h2 : Real.log (2 : ℝ) = Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  have h3 : Real.log (3 : ℝ) = Real.log ((4 : ℝ) / 3) + 2 * Real.log ((3 : ℝ) / 2) := by
    rw [show 2 * Real.log ((3 : ℝ) / 2) = Real.log (((3 : ℝ) / 2) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [h2, h3]; push_cast; ring

private theorem basis_change_2term (k S : ℕ) :
    (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      (0 : ℤ) + (((S : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.log ((4 : ℝ) / 3) +
        (((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * Real.log ((3 : ℝ) / 2) := by
  have h := basis_change_log2_log3 0 (S : ℤ) (-(k : ℤ))
  push_cast at h ⊢; linarith

private theorem log_4_3_gt_quarter : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
  have h : Real.exp ((1 : ℝ) / 4) < 4 / 3 := by
    have ht := exp_le_taylor8 (y := 1 / 4) (by norm_num) (by norm_num)
    have hn : (∑ m ∈ Finset.range 8, ((1 : ℝ) / 4) ^ m / (m.factorial : ℝ)) +
        ((1 : ℝ) / 4) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) < 4 / 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    exact lt_of_le_of_lt ht hn
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact h

private theorem two_term_easy_cases {k S : ℕ} (hk : 1 ≤ k) (h : S ≤ k ∨ 2 * k ≤ S) :
    (1 / 4 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog32 : (1 / 4 : ℝ) < Real.log ((3 : ℝ) / 2) :=
    lt_trans log_4_3_gt_quarter (Real.log_lt_log (by norm_num) (by norm_num))
  rcases h with hle | hge
  · have hleR : (S : ℝ) ≤ k := by exact_mod_cast hle
    have hdiff : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≥ (k : ℝ) * Real.log ((3 : ℝ) / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num)]; nlinarith
    have hge14 : (1 / 4 : ℝ) ≤ (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hge14
  · have hgeR : 2 * (k : ℝ) ≤ S := by exact_mod_cast hge
    have hdiff : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≥ (k : ℝ) * Real.log ((4 : ℝ) / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show Real.log (4 : ℝ) = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
      nlinarith
    have hge14 : (1 / 4 : ℝ) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      nlinarith [log_4_3_gt_quarter]
    rw [abs_of_nonneg (by linarith)]; exact hge14

private theorem cycle_period_from_rhin {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hRhin : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-κ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (3 * c) ^ (1 / (κ + 1)) * (syrCycleMin n₀ k : ℝ) ^ (1 / (κ + 1)) < (k : ℝ) := by
  have hS_pos : 1 ≤ syracuseExpSum k n₀ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp only [syracuseExpSum]
    have hv := syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd m)); omega
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlow := hRhin k (syracuseExpSum k n₀) hk hS_pos
  have hpos_gap : 0 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hpowR : (3 : ℝ) ^ k < (2 : ℝ) ^ syracuseExpSum k n₀ := by
      exact_mod_cast syracuse_cycle_pow_lt hk hcyc
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  rw [abs_of_pos hpos_gap] at hlow
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hj_gt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hj_gt1; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : c * (k : ℝ) ^ (-κ) < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := lt_of_le_of_lt hlow hgap
  have hmul : 3 * c * (syrCycleMin n₀ k : ℝ) < (k : ℝ) ^ (κ + 1) := by
    have h1 : 3 * (syrCycleMin n₀ k : ℝ) * (c * (k : ℝ) ^ (-κ)) < (k : ℝ) := by
      rwa [lt_div_iff₀' (by positivity)] at hcomb
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hk_pos κ)
    rw [mul_assoc, mul_assoc, mul_assoc c, ← Real.rpow_add hk_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at h2
    have h3 : (k : ℝ) * (k : ℝ) ^ κ = (k : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, mul_comm]
    linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hmul (by positivity : (0 : ℝ) < 1 / (κ + 1))
  rw [Real.mul_rpow (by positivity) hnmin_pos.le, ← Real.rpow_mul hk_pos.le,
    mul_one_div_cancel (by positivity : κ + 1 ≠ 0), Real.rpow_one] at hpow
  exact hpow

end FourQuadrantsAndMaster

/-!
## 5. Track 1 — Zero-PNT (`κ = 8.20`, `C = 2249/1000`) & `WeakPNT` Record (`κ = 7.39`, `C = 91/40 = 2.275`)
-/

section Track1RecordsAndStrips

private theorem poly_prefactor_le_exp {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (((752 * n + 1) * (752 * n + 2) : ℕ) : ℝ) ≤
      (2 * (754 : ℝ) ^ 2 / (ε * 752) ^ 2) * Real.exp (ε * (752 * n : ℕ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ ε * ((752 * n : ℕ) : ℝ) := by positivity
  have hsq := Real.sum_le_exp_of_nonneg hx 3
  have hsum : (∑ i ∈ Finset.range 3, (ε * ((752 * n : ℕ) : ℝ)) ^ i / (i.factorial : ℝ)) =
      1 + ε * ((752 * n : ℕ) : ℝ) + (ε * ((752 * n : ℕ) : ℝ)) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hsum] at hsq
  have hexp_ge : (ε * 752 * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (ε * ((752 * n : ℕ) : ℝ)) := by
    have hnn : 0 ≤ 1 + ε * ((752 * n : ℕ) : ℝ) := by positivity
    have hrew : ε * (752 * (n : ℝ)) = ε * 752 * (n : ℝ) := by ring
    push_cast at hsq hnn ⊢
    rw [hrew] at hsq hnn ⊢
    linarith
  have hpoly : (((752 * n + 1) * (752 * n + 2) : ℕ) : ℝ) ≤ (754 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    push_cast; nlinarith
  have hfac : (754 : ℝ) ^ 2 * (n : ℝ) ^ 2 =
      (2 * (754 : ℝ) ^ 2 / (ε * 752) ^ 2) * ((ε * 752 * (n : ℝ)) ^ 2 / 2) := by
    field_simp [hε.ne']
  rw [hfac] at hpoly
  exact le_trans hpoly (mul_le_mul_of_nonneg_left hexp_ge (by positivity))

private theorem explicit_effDen_bound :
    ∀ n : ℕ, 1 ≤ n → (effDen n : ℝ) ≤ (51 * (10 : ℝ) ^ 6) * (28469 / 10000 : ℝ) ^ (752 * n) := by
  intro n hn
  have h1 := smooth27720_lcm_le_exp (752 * n) (by omega)
  change (lcmUpTo (752 * n) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * (752 * n : ℕ)) at h1
  have h2 := poly_prefactor_le_exp hn (ε := 2 / 10000) (by norm_num)
  have hC : 2 * (754 : ℝ) ^ 2 / ((2 / 10000 : ℝ) * 752) ^ 2 ≤ 51 * (10 : ℝ) ^ 6 := by norm_num
  have h2' : (((752 * n + 1) * (752 * n + 2) : ℕ) : ℝ) ≤
      (51 * (10 : ℝ) ^ 6) * Real.exp ((2 / 10000 : ℝ) * (752 * n : ℕ)) :=
    le_trans h2 (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  unfold effDen
  rw [Nat.cast_mul]
  calc (((752 * n + 1) * (752 * n + 2) : ℕ) : ℝ) * (lcmUpTo (752 * n) : ℝ)
      ≤ ((51 * (10 : ℝ) ^ 6) * Real.exp ((2 / 10000 : ℝ) * (752 * n : ℕ))) *
          Real.exp ((1046 / 1000 : ℝ) * (752 * n : ℕ)) :=
        mul_le_mul h2' h1 (Nat.cast_nonneg _) (by positivity)
    _ = (51 * (10 : ℝ) ^ 6) * Real.exp ((10462 / 10000 : ℝ) * (752 * n : ℕ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = (51 * (10 : ℝ) ^ 6) * (Real.exp ((10462 : ℝ) / 10000)) ^ (752 * n) := by
        rw [mul_comm ((10462 : ℝ) / 10000), Real.exp_nat_mul]
    _ ≤ (51 * (10 : ℝ) ^ 6) * (28469 / 10000 : ℝ) ^ (752 * n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_10462_le _) (by positivity)

private theorem pow_10461_200_94_le : 10461 ^ 94 ≤ 10 ^ 162 * 200 ^ 94 :=
  Nat.le_of_ble_eq_true rfl

private theorem pow_rQ_zp_752_le :
    ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ 752 ≤ (10 : ℝ) ^ 1296 := by
  have hQ : (28469 / 10000 : ℝ) * (91863 / 5000) ≤ 10461 / 200 := by norm_num
  have h94 : ((10461 : ℝ) / 200) ^ 94 ≤ (10 : ℝ) ^ 162 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hR : ((10461 ^ 94 : ℕ) : ℝ) ≤ ((10 ^ 162 * 200 ^ 94 : ℕ) : ℝ) :=
      Nat.cast_le.mpr pow_10461_200_94_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
  calc ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ 752
      ≤ ((10461 : ℝ) / 200) ^ 752 := pow_le_pow_left₀ (by norm_num) hQ 752
    _ = (((10461 : ℝ) / 200) ^ 94) ^ 8 := by rw [← pow_mul]
    _ ≤ ((10 : ℝ) ^ 162) ^ 8 := pow_le_pow_left₀ (by positivity) h94 8
    _ = (10 : ℝ) ^ 1296 := by rw [← pow_mul]

/-- **Track 1A — Unconditional Zero-PNT Explicit Linear-Form Record (`κ = 820 / 100 = 8.20`)**:
for ALL positive integers `k ≥ 1, S ≥ 1`,
`(10 : ℝ) ^ (-1390 : ℤ) * (k : ℝ) ^ (-(820 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem record_explicit_rhin_log2_log3_820 (k S : ℕ) (hk : 1 ≤ k) (_hS : 1 ≤ S) :
    (10 : ℝ) ^ (-1390 : ℤ) * (k : ℝ) ^ (-(820 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  by_cases hband : S ≤ k ∨ 2 * k ≤ S
  · have h14 := two_term_easy_cases hk hband
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_le1 : (k : ℝ) ^ (-(820 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    have hc_le : (10 : ℝ) ^ (-1390 : ℤ) ≤ 1 / 4 := by
      rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      exact le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide))
    calc (10 : ℝ) ^ (-1390 : ℤ) * (k : ℝ) ^ (-(820 / 100 : ℝ))
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hc_le hpow_le1 (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · push Not at hband
    have hw : |(((S : ℤ) - (k : ℤ) : ℤ) : ℝ)| + 3 * |(((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ)| ≤ 4 * (k : ℝ) := by
      have h1 : (k : ℝ) < S := by exact_mod_cast hband.1
      have h2 : (S : ℝ) < 2 * k := by exact_mod_cast hband.2
      push_cast; rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
    have hne : (0 : ℤ) ≠ 0 ∨ (S : ℤ) - (k : ℤ) ≠ 0 ∨ (S : ℤ) - 2 * (k : ℤ) ≠ 0 := Or.inr (Or.inl (by omega))
    have hmain := linear_form_lower_of_effDen_bound (C_pre := 51 * 10 ^ 6) (aLcm := 28469 / 10000)
      (by norm_num) (by norm_num) (N₀ := 1) le_rfl explicit_effDen_bound (κNum := 820)
      exp_820_rQ_rE_le_one (by norm_num) (by norm_num) (B := 4) (H := (k : ℝ))
      (by norm_num) (by exact_mod_cast hk) hne hw
    rw [← basis_change_2term k S] at hmain
    have hc : (10 : ℝ) ^ (-1390 : ℤ) ≤
        1 / (120 * (51 * (10 : ℝ) ^ 6) * ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ (752 * 1) *
          (2 * (51 * (10 : ℝ) ^ 6) * 4) ^ ((820 : ℝ) / 100)) := by
      rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      have hBpow : (2 * (51 * (10 : ℝ) ^ 6) * 4) ^ ((820 : ℝ) / 100) ≤ ((10 : ℝ) ^ 9) ^ 9 := by
        have h1 : (2 * (51 * (10 : ℝ) ^ 6) * 4) ≤ (10 : ℝ) ^ 9 := by norm_num
        calc (2 * (51 * (10 : ℝ) ^ 6) * 4) ^ ((820 : ℝ) / 100)
            ≤ ((10 : ℝ) ^ 9) ^ ((820 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ ≤ ((10 : ℝ) ^ 9) ^ ((9 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((10 : ℝ) ^ 9) ^ 9 := Real.rpow_natCast _ 9
      have hQ := pow_rQ_zp_752_le
      rw [mul_one]
      have h120 : 120 * (51 * (10 : ℝ) ^ 6) ≤ (10 : ℝ) ^ 10 := by norm_num
      have h99 : ((10 : ℝ) ^ 9) ^ 9 = (10 : ℝ) ^ 81 := by rw [← pow_mul]
      calc 120 * (51 * (10 : ℝ) ^ 6) * ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ 752 *
            (2 * (51 * (10 : ℝ) ^ 6) * 4) ^ ((820 : ℝ) / 100)
          ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 1296 * (10 : ℝ) ^ 81 := by
            rw [← h99]
            exact mul_le_mul (mul_le_mul h120 hQ (by positivity) (by positivity)) hBpow (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 1387 := by rw [← pow_add, ← pow_add]
        _ ≤ (10 : ℝ) ^ 1390 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hnorm : ((820 : ℕ) : ℝ) / 100 = 820 / 100 := by norm_num
    rw [hnorm] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hmain

/-- **Track 1A — Unconditional Zero-PNT Explicit Full 3-Term Linear Independence Record (`κ = 820 / 100`)**:
for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`(10 : ℝ) ^ (-1400 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(820 / 100 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`. -/
theorem record_explicit_rhin_1_log2_log3_820 (u0 u1 u2 : ℤ) (h : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-1400 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(820 / 100 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H_nat : ℕ := max u1.natAbs u2.natAbs
  have hH_ge1 : 1 ≤ H_nat := by
    rcases h with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH1 : (1 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_ge1
  have hu1 : |(u1 : ℝ)| ≤ (H_nat : ℝ) := by
    have hR : (u1.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast le_max_left u1.natAbs u2.natAbs
    simpa [Nat.cast_natAbs] using hR
  have hu2 : |(u2 : ℝ)| ≤ (H_nat : ℝ) := by
    have hR : (u2.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast le_max_right u1.natAbs u2.natAbs
    simpa [Nat.cast_natAbs] using hR
  have hw : |((u1 + u2 : ℤ) : ℝ)| + 3 * |((u1 + 2 * u2 : ℤ) : ℝ)| ≤ 11 * (H_nat : ℝ) := by
    push_cast
    have t1 : |(u1 : ℝ) + (u2 : ℝ)| ≤ |(u1 : ℝ)| + |(u2 : ℝ)| := abs_add_le _ _
    have t2 : |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by
      calc |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + |2 * (u2 : ℝ)| := abs_add_le _ _
        _ = |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hne : u0 ≠ 0 ∨ u1 + u2 ≠ 0 ∨ u1 + 2 * u2 ≠ 0 := by by_contra h0; push Not at h0; omega
  have hmain := linear_form_lower_of_effDen_bound (C_pre := 51 * 10 ^ 6) (aLcm := 28469 / 10000)
    (by norm_num) (by norm_num) (N₀ := 1) le_rfl explicit_effDen_bound (κNum := 820)
    exp_820_rQ_rE_le_one (by norm_num) (by norm_num) (B := 11) (H := (H_nat : ℝ))
    (by norm_num) hH1 hne hw
  rw [← basis_change_log2_log3 u0 u1 u2] at hmain
  have hc : (10 : ℝ) ^ (-1400 : ℤ) ≤
      1 / (120 * (51 * (10 : ℝ) ^ 6) * ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ (752 * 1) *
        (2 * (51 * (10 : ℝ) ^ 6) * 11) ^ ((820 : ℝ) / 100)) := by
    rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have hBpow : (2 * (51 * (10 : ℝ) ^ 6) * 11) ^ ((820 : ℝ) / 100) ≤ ((10 : ℝ) ^ 10) ^ 9 := by
      have h1 : (2 * (51 * (10 : ℝ) ^ 6) * 11) ≤ (10 : ℝ) ^ 10 := by norm_num
      calc (2 * (51 * (10 : ℝ) ^ 6) * 11) ^ ((820 : ℝ) / 100)
          ≤ ((10 : ℝ) ^ 10) ^ ((820 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ ≤ ((10 : ℝ) ^ 10) ^ ((9 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((10 : ℝ) ^ 10) ^ 9 := Real.rpow_natCast _ 9
    have hQ := pow_rQ_zp_752_le
    rw [mul_one]
    have h120 : 120 * (51 * (10 : ℝ) ^ 6) ≤ (10 : ℝ) ^ 10 := by norm_num
    have h109 : ((10 : ℝ) ^ 10) ^ 9 = (10 : ℝ) ^ 90 := by rw [← pow_mul]
    calc 120 * (51 * (10 : ℝ) ^ 6) * ((28469 / 10000 : ℝ) * (91863 / 5000)) ^ 752 *
          (2 * (51 * (10 : ℝ) ^ 6) * 11) ^ ((820 : ℝ) / 100)
        ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 1296 * (10 : ℝ) ^ 90 := by
          rw [← h109]
          exact mul_le_mul (mul_le_mul h120 hQ (by positivity) (by positivity)) hBpow (by positivity) (by positivity)
      _ = (10 : ℝ) ^ 1396 := by rw [← pow_add, ← pow_add]
      _ ≤ (10 : ℝ) ^ 1400 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hnorm : ((820 : ℕ) : ℝ) / 100 = 820 / 100 := by norm_num
  rw [hnorm] at hmain
  exact le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hmain

/-- **Track 1A — Unconditional Zero-PNT Explicit Universal Syracuse Cycle-Period Lower Bound (`100 / 920`)**:
EVERY nontrivial positive odd Syracuse cycle satisfies
`(10 : ℝ) ^ (-152 : ℤ) * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 920) < (k : ℝ)`. -/
theorem record_explicit_syracuse_cycle_period_820
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (10 : ℝ) ^ (-152 : ℤ) * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 920) < (k : ℝ) := by
  have h := cycle_period_from_rhin (c := (10 : ℝ) ^ (-1390 : ℤ)) (κ := 820 / 100)
    (by positivity) (by norm_num) record_explicit_rhin_log2_log3_820 hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((820 : ℝ) / 100 + 1) = 100 / 920 := by norm_num
  rw [hexp] at h
  have hc : (10 : ℝ) ^ (-152 : ℤ) ≤ (3 * (10 : ℝ) ^ (-1390 : ℤ)) ^ ((100 : ℝ) / 920) := by
    have hpow : ((10 : ℝ) ^ (-152 : ℤ)) ^ ((920 : ℝ) / 100) ≤ 3 * (10 : ℝ) ^ (-1390 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      have hle : (10 : ℝ) ^ ((-152 : ℤ) * ((920 : ℝ) / 100)) ≤ (10 : ℝ) ^ (-1390 : ℤ) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 10) (-1390 : ℤ)]
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 100 / 920)
    rw [← Real.rpow_mul (by positivity), show ((920 : ℝ) / 100) * (100 / 920) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity)) h

-- Track 1B: Mathlib `WeakPNT` Record (`κ = 739 / 100 = 7.39 < 7.49 < 7.616`!)
private theorem pnt_exists_effDen_bound :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → (effDen n : ℝ) ≤ (21 * (10 : ℝ) ^ 9) * (271834 / 100000 : ℝ) ^ (752 * n) := by
  have hev := eventually_lcmUpTo_le_exp (α := (100001 : ℝ) / 100000) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  refine ⟨max 1 M, le_max_left 1 M, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 M) hn
  have hge : M ≤ 752 * n := by have := le_trans (le_max_right 1 M) hn; omega
  have h1 := hM (752 * n) hge
  have h2 := poly_prefactor_le_exp hn1 (ε := 1 / 100000) (by norm_num)
  have hC : 2 * (754 : ℝ) ^ 2 / ((1 / 100000 : ℝ) * 752) ^ 2 ≤ 21 * (10 : ℝ) ^ 9 := by norm_num
  have h2' : (((752 * n + 1) * (752 * n + 2) : ℕ) : ℝ) ≤
      (21 * (10 : ℝ) ^ 9) * Real.exp ((1 / 100000 : ℝ) * (752 * n : ℕ)) :=
    le_trans h2 (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  unfold effDen
  rw [Nat.cast_mul]
  calc (((752 * n + 1) * (752 * n + 2) : ℕ) : ℝ) * (lcmUpTo (752 * n) : ℝ)
      ≤ ((21 * (10 : ℝ) ^ 9) * Real.exp ((1 / 100000 : ℝ) * (752 * n : ℕ))) *
          Real.exp ((100001 / 100000 : ℝ) * (752 * n : ℕ)) :=
        mul_le_mul h2' h1 (Nat.cast_nonneg _) (by positivity)
    _ = (21 * (10 : ℝ) ^ 9) * Real.exp ((100002 / 100000 : ℝ) * (752 * n : ℕ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = (21 * (10 : ℝ) ^ 9) * (Real.exp ((100002 : ℝ) / 100000)) ^ (752 * n) := by
        rw [mul_comm ((100002 : ℝ) / 100000), Real.exp_nat_mul]
    _ ≤ (21 * (10 : ℝ) ^ 9) * (271834 / 100000 : ℝ) ^ (752 * n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_100002_le _) (by positivity)

/-- **Track 1B — Unconditional Mathlib `WeakPNT` Record Linear-Form Measure (`κ = 739 / 100 = 7.39 < 7.49 < 7.616`)**:
beating Rhin (1987) (`7.616`) by `+0.226` and our 7-factor `PNTRhinLog23` (`7.49`) by `+0.10`,
there exists `c > 0` such that for ALL `k ≥ 1, S ≥ 1`,
`c * (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem record_pnt_rhin_log2_log3_739 :
    ∃ c : ℝ, 0 < c ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  rcases pnt_exists_effDen_bound with ⟨N₀, hN₀, heff⟩
  let c0 : ℝ := 1 / (120 * (21 * (10 : ℝ) ^ 9) *
    ((271834 / 100000 : ℝ) * (91863 / 5000)) ^ (752 * N₀) *
    (2 * (21 * (10 : ℝ) ^ 9) * 4) ^ ((739 : ℝ) / 100))
  refine ⟨min c0 (1 / 4), lt_min (by positivity) (by norm_num), fun k S hk _ => ?_⟩
  by_cases hband : S ≤ k ∨ 2 * k ≤ S
  · have h14 := two_term_easy_cases hk hband
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_le1 : (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    calc min c0 (1 / 4) * (k : ℝ) ^ (-(739 / 100 : ℝ))
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (min_le_right _ _) hpow_le1 (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · push Not at hband
    have hw : |(((S : ℤ) - (k : ℤ) : ℤ) : ℝ)| + 3 * |(((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ)| ≤ 4 * (k : ℝ) := by
      have h1 : (k : ℝ) < S := by exact_mod_cast hband.1
      have h2 : (S : ℝ) < 2 * k := by exact_mod_cast hband.2
      push_cast; rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
    have hne : (0 : ℤ) ≠ 0 ∨ (S : ℤ) - (k : ℤ) ≠ 0 ∨ (S : ℤ) - 2 * (k : ℤ) ≠ 0 := Or.inr (Or.inl (by omega))
    have hmain := linear_form_lower_of_effDen_bound (C_pre := 21 * 10 ^ 9) (aLcm := 271834 / 100000)
      (by norm_num) (by norm_num) hN₀ heff (κNum := 739) pnt_739_rQ_rE_le_one
      (by norm_num) (by norm_num) (B := 4) (H := (k : ℝ)) (by norm_num) (by exact_mod_cast hk) hne hw
    rw [← basis_change_2term k S] at hmain
    have hnorm : ((739 : ℕ) : ℝ) / 100 = 739 / 100 := by norm_num
    rw [hnorm] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hmain

/-- **Track 1B — Unconditional Mathlib `WeakPNT` Record Full 3-Term Linear Independence Measure (`κ = 739 / 100`)**:
there exists `c > 0` such that for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`. -/
theorem record_pnt_rhin_1_log2_log3_739 :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 →
      c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(739 / 100 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  rcases pnt_exists_effDen_bound with ⟨N₀, hN₀, heff⟩
  let c0 : ℝ := 1 / (120 * (21 * (10 : ℝ) ^ 9) *
    ((271834 / 100000 : ℝ) * (91863 / 5000)) ^ (752 * N₀) *
    (2 * (21 * (10 : ℝ) ^ 9) * 11) ^ ((739 : ℝ) / 100))
  refine ⟨c0, by positivity, fun u0 u1 u2 h => ?_⟩
  set H_nat : ℕ := max u1.natAbs u2.natAbs
  have hH_ge1 : 1 ≤ H_nat := by
    rcases h with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH1 : (1 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_ge1
  have hu1 : |(u1 : ℝ)| ≤ (H_nat : ℝ) := by
    have hR : (u1.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast le_max_left u1.natAbs u2.natAbs
    simpa [Nat.cast_natAbs] using hR
  have hu2 : |(u2 : ℝ)| ≤ (H_nat : ℝ) := by
    have hR : (u2.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast le_max_right u1.natAbs u2.natAbs
    simpa [Nat.cast_natAbs] using hR
  have hw : |((u1 + u2 : ℤ) : ℝ)| + 3 * |((u1 + 2 * u2 : ℤ) : ℝ)| ≤ 11 * (H_nat : ℝ) := by
    push_cast
    have t1 : |(u1 : ℝ) + (u2 : ℝ)| ≤ |(u1 : ℝ)| + |(u2 : ℝ)| := abs_add_le _ _
    have t2 : |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by
      calc |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + |2 * (u2 : ℝ)| := abs_add_le _ _
        _ = |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hne : u0 ≠ 0 ∨ u1 + u2 ≠ 0 ∨ u1 + 2 * u2 ≠ 0 := by by_contra h0; push Not at h0; omega
  have hmain := linear_form_lower_of_effDen_bound (C_pre := 21 * 10 ^ 9) (aLcm := 271834 / 100000)
    (by norm_num) (by norm_num) hN₀ heff (κNum := 739) pnt_739_rQ_rE_le_one
    (by norm_num) (by norm_num) (B := 11) (H := (H_nat : ℝ)) (by norm_num) hH1 hne hw
  rw [← basis_change_log2_log3 u0 u1 u2] at hmain
  have hnorm : ((739 : ℕ) : ℝ) / 100 = 739 / 100 := by norm_num
  rwa [hnorm] at hmain

/-- **Track 1B — Unconditional Mathlib `WeakPNT` Record Universal Syracuse Cycle-Period Lower Bound (`100 / 839 ≈ 0.11919`)**:
there exists `c > 0` such that EVERY nontrivial positive odd Syracuse cycle satisfies
`c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 839) ≤ (k : ℝ)`. -/
theorem record_pnt_syracuse_cycle_period_739 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 839) ≤ (k : ℝ) := by
  rcases record_pnt_rhin_log2_log3_739 with ⟨c0, hc0, hRhin⟩
  refine ⟨(3 * c0) ^ ((100 : ℝ) / 839), by positivity, fun hn hodd hk hcyc => ?_⟩
  have h := cycle_period_from_rhin hc0 (by norm_num : (0 : ℝ) < 739 / 100) hRhin hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((739 : ℝ) / 100 + 1) = 100 / 839 := by norm_num
  rw [hexp] at h
  exact le_of_lt h

/-! ### Pure-Kernel `rfl` Strip Certificates `cert2249` (Zero-PNT) & `cert2275` (`WeakPNT` Record `C = 91 / 40 = 2.275 > 9 / 4`) -/

/-- `48`-cell depth-`6` superharmonic strip certificate for `C = 2249 / 1000 < 9 / 4` (`C' = 4499 / 2000`,
`ρ = 14071 / 12500`, `14071^920 < 3^100 * 12500^920`), unlocking Zero-PNT strip finiteness! -/
def cert2249 : StripCert where
  M := 48
  depth := 6
  cNum := 4499
  cDen := 2000
  rhoNum := 14071
  rhoDen := 12500
  vScale := 1000000
  i1 := 30
  pNum := (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 4398046511104)) (.node (.leaf 2097152) (.leaf 4499))) (.node (.node (.leaf 8796093022208) (.leaf 1048576)) (.node (.leaf 4499) (.leaf 1)))) (.node (.node (.node (.leaf 18014398509481984) (.leaf 2147483648)) (.node (.leaf 1024) (.leaf 1))) (.node (.node (.leaf 4294967296) (.leaf 512)) (.node (.leaf 9007199254740992) (.leaf 1))))) (.node (.node (.node (.node (.leaf 134217728) (.leaf 16)) (.node (.leaf 281474976710656) (.leaf 1))) (.node (.node (.leaf 32) (.leaf 140737488355328)) (.node (.leaf 67108864) (.leaf 1)))) (.node (.node (.node (.leaf 65536) (.leaf 288230376151711744)) (.node (.leaf 137438953472) (.leaf 1))) (.node (.node (.leaf 576460752303423488) (.leaf 68719476736)) (.node (.leaf 32768) (.leaf 1)))))) (.node (.node (.node (.node (.node (.leaf 70368744177664) (.leaf 8388608)) (.node (.leaf 4) (.leaf 1))) (.node (.node (.leaf 16777216) (.leaf 4499)) (.node (.leaf 35184372088832) (.leaf 1)))) (.node (.node (.node (.leaf 34359738368) (.leaf 4096)) (.node (.leaf 72057594037927936) (.leaf 1))) (.node (.node (.leaf 8192) (.leaf 36028797018963968)) (.node (.leaf 17179869184) (.leaf 1))))) (.node (.node (.node (.node (.leaf 256) (.leaf 1125899906842624)) (.node (.leaf 536870912) (.leaf 1))) (.node (.node (.leaf 2251799813685248) (.leaf 268435456)) (.node (.leaf 128) (.leaf 1)))) (.node (.node (.node (.leaf 4611686018427387904) (.leaf 549755813888)) (.node (.leaf 262144) (.leaf 1))) (.node (.node (.leaf 1099511627776) (.leaf 131072)) (.node (.leaf 2305843009213693952) (.leaf 1)))))))
  pDen := (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 2541865828329)) (.node (.leaf 1594323) (.leaf 2000))) (.node (.node (.leaf 7625597484987) (.leaf 531441)) (.node (.leaf 3000) (.leaf 1)))) (.node (.node (.node (.leaf 16677181699666569) (.leaf 1162261467)) (.node (.leaf 729) (.leaf 1))) (.node (.node (.leaf 3486784401) (.leaf 243)) (.node (.leaf 5559060566555523) (.leaf 1))))) (.node (.node (.node (.node (.leaf 129140163) (.leaf 9)) (.node (.leaf 205891132094649) (.leaf 1))) (.node (.node (.leaf 27) (.leaf 68630377364883)) (.node (.leaf 43046721) (.leaf 1)))) (.node (.node (.node (.leaf 59049) (.leaf 150094635296999121)) (.node (.leaf 94143178827) (.leaf 1))) (.node (.node (.leaf 450283905890997363) (.leaf 31381059609)) (.node (.leaf 19683) (.leaf 1)))))) (.node (.node (.node (.node (.node (.leaf 68630377364883) (.leaf 4782969)) (.node (.leaf 3) (.leaf 1))) (.node (.node (.leaf 14348907) (.leaf 2250)) (.node (.leaf 22876792454961) (.leaf 1)))) (.node (.node (.node (.leaf 31381059609) (.leaf 2187)) (.node (.leaf 50031545098999707) (.leaf 1))) (.node (.node (.leaf 6561) (.leaf 16677181699666569)) (.node (.leaf 10460353203) (.leaf 1))))) (.node (.node (.node (.node (.leaf 243) (.leaf 617673396283947)) (.node (.leaf 387420489) (.leaf 1))) (.node (.node (.leaf 1853020188851841) (.leaf 129140163)) (.node (.leaf 81) (.leaf 1)))) (.node (.node (.node (.leaf 4052555153018976267) (.leaf 282429536481)) (.node (.leaf 177147) (.leaf 1))) (.node (.node (.leaf 847288609443) (.leaf 59049)) (.node (.leaf 1350851717672992089) (.leaf 1)))))))
  v := (.node (.node (.node (.node (.node (.node (.leaf 1000000) (.leaf 1474389)) (.node (.leaf 1717201) (.leaf 1000000))) (.node (.node (.leaf 1309805) (.leaf 1932975)) (.node (.leaf 1124599) (.leaf 1000000)))) (.node (.node (.node (.leaf 1143930) (.leaf 1688182)) (.node (.leaf 1966202) (.leaf 1000000))) (.node (.node (.leaf 1499733) (.leaf 1106633)) (.node (.leaf 1287671) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 1069547) (.leaf 1578408)) (.node (.leaf 1836626) (.leaf 1000000))) (.node (.node (.leaf 1402213) (.leaf 1033704)) (.node (.leaf 1203941) (.leaf 1000000)))) (.node (.node (.node (.leaf 1224636) (.leaf 1805589)) (.node (.leaf 2102945) (.leaf 1000000))) (.node (.node (.leaf 1604034) (.leaf 1183595)) (.node (.leaf 1378517) (.leaf 1000000)))))) (.node (.node (.node (.node (.node (.leaf 1033704) (.leaf 1525512)) (.node (.leaf 1776743) (.leaf 1000000))) (.node (.node (.leaf 1355222) (.leaf 1000000)) (.node (.leaf 1163594) (.leaf 1000000)))) (.node (.node (.node (.leaf 1183595) (.leaf 1746718)) (.node (.leaf 2032471) (.leaf 1000000))) (.node (.node (.leaf 1551735) (.leaf 1143930)) (.node (.leaf 1332320) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 1106633) (.leaf 1631607)) (.node (.leaf 1900310) (.leaf 1000000))) (.node (.node (.leaf 1449473) (.leaf 1069547)) (.node (.leaf 1245687) (.leaf 1000000)))) (.node (.node (.node (.leaf 1265911) (.leaf 1868197)) (.node (.leaf 2175863) (.leaf 1000000))) (.node (.node (.leaf 1659653) (.leaf 1224636)) (.node (.leaf 1424979) (.leaf 1000000)))))))
  uRange := (.node (.node (.node (.node (.node (.node (.leaf (some (24, 24))) (.leaf none)) (.node (.leaf (some (40, 41))) (.leaf none))) (.node (.node (.leaf (some (32, 32))) (.leaf none)) (.node (.leaf none) (.leaf none)))) (.node (.node (.node (.leaf (some (28, 28))) (.leaf none)) (.node (.leaf (some (44, 44))) (.leaf none))) (.node (.node (.leaf (some (36, 36))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (26, 26))) (.leaf none)) (.node (.leaf (some (42, 42))) (.leaf none))) (.node (.node (.leaf (some (34, 34))) (.leaf none)) (.node (.leaf none) (.leaf none)))) (.node (.node (.node (.leaf (some (30, 30))) (.leaf none)) (.node (.leaf (some (46, 46))) (.leaf none))) (.node (.node (.leaf (some (38, 38))) (.leaf none)) (.node (.leaf none) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf (some (25, 25))) (.leaf none)) (.node (.leaf (some (41, 41))) (.leaf none))) (.node (.node (.leaf (some (33, 33))) (.leaf none)) (.node (.leaf none) (.leaf none)))) (.node (.node (.node (.leaf (some (29, 29))) (.leaf none)) (.node (.leaf (some (45, 45))) (.leaf none))) (.node (.node (.leaf (some (37, 37))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (27, 27))) (.leaf none)) (.node (.leaf (some (43, 43))) (.leaf none))) (.node (.node (.leaf (some (35, 35))) (.leaf none)) (.node (.leaf none) (.leaf none)))) (.node (.node (.node (.leaf (some (31, 31))) (.leaf none)) (.node (.leaf (some (47, 47))) (.leaf none))) (.node (.node (.leaf (some (39, 39))) (.leaf none)) (.node (.leaf none) (.leaf none)))))))
  dRange := (.node (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (15, 15)))) (.node (.leaf none) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (23, 23)))) (.node (.leaf (some (6, 7))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (19, 19)))) (.node (.leaf (some (3, 3))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (27, 27)))) (.node (.leaf (some (11, 11))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (17, 17)))) (.node (.leaf (some (1, 1))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (25, 25)))) (.node (.leaf (some (9, 9))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (21, 21)))) (.node (.leaf (some (5, 5))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (29, 29)))) (.node (.leaf (some (13, 13))) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (16, 16)))) (.node (.leaf (some (0, 0))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (24, 24)))) (.node (.leaf (some (8, 8))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (20, 20)))) (.node (.leaf (some (4, 4))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (28, 28)))) (.node (.leaf (some (12, 12))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (18, 18)))) (.node (.leaf (some (2, 2))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (26, 26)))) (.node (.leaf (some (10, 10))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (22, 22)))) (.node (.leaf (some (6, 6))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (30, 30)))) (.node (.leaf (some (14, 14))) (.leaf none)))))))

theorem checkStripCert_cert2249 : checkStripCert cert2249 = true := rfl

private theorem cert2249_contr_nat :
    (14071 ^ 200 * 14071 ^ 200 * 14071 ^ 200 * 14071 ^ 200 * 14071 ^ 120) + 1 ≤
      3 ^ 100 * (12500 ^ 200 * 12500 ^ 200 * 12500 ^ 200 * 12500 ^ 200 * 12500 ^ 120) :=
  Nat.le_of_ble_eq_true rfl

private theorem cert2249_contr : cert2249.rhoNum ^ 920 < 3 ^ 100 * cert2249.rhoDen ^ 920 := by
  have hsplit : (920 : ℕ) = 200 + 200 + 200 + 200 + 120 := by decide
  rw [hsplit, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact cert2249_contr_nat

/-- **Zero-PNT Record Strip Finiteness (`C = 2249 / 1000 < 9 / 4`)**:
without using PNT at all, the set of nontrivial odd Syracuse cycle elements with
`syrCycleMax n₀ k ≤ (2249 / 1000) * syrCycleMin n₀ k` is `Set.Finite`! -/
theorem syracuse_cycles_strip_finite_2249_explicit :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      (syrCycleMax n₀ k : ℝ) ≤ (2249 / 1000 : ℝ) * (syrCycleMin n₀ k : ℝ)} := by
  refine syracuse_cycles_strip_finite_of_cert cert2249 checkStripCert_cert2249
    (C := 2249 / 1000) (p := 100) (q := 920) (by norm_num) (by norm_num)
    (by simp [cert2249]; norm_num) (by decide) (by decide) (by decide) cert2249_contr ?_
  refine ⟨(10 : ℝ) ^ (-152 : ℤ), by positivity, fun hn hodd hk hcyc => ?_⟩
  exact le_of_lt (by simpa using record_explicit_syracuse_cycle_period_820 hn hodd hk hcyc)

theorem syracuse_primitive_cycles_strip_finite_2249_explicit :
    Set.Finite {p_pair : ℕ × ℕ | 1 < p_pair.1 ∧ Odd p_pair.1 ∧ 0 < p_pair.2 ∧
      syracuseIter p_pair.2 p_pair.1 = p_pair.1 ∧
      (∀ i < p_pair.2, ∀ j < p_pair.2, syracuseIter i p_pair.1 = syracuseIter j p_pair.1 → i = j) ∧
      (syrCycleMax p_pair.1 p_pair.2 : ℝ) ≤ (2249 / 1000 : ℝ) * (syrCycleMin p_pair.1 p_pair.2 : ℝ)} := by
  refine syracuse_primitive_cycles_strip_finite_of_cert cert2249 checkStripCert_cert2249
    (C := 2249 / 1000) (p := 100) (q := 920) (by norm_num) (by norm_num)
    (by simp [cert2249]; norm_num) (by decide) (by decide) (by decide) cert2249_contr ?_
  refine ⟨(10 : ℝ) ^ (-152 : ℤ), by positivity, fun hn hodd hk hcyc => ?_⟩
  exact le_of_lt (by simpa using record_explicit_syracuse_cycle_period_820 hn hodd hk hcyc)

/-- `63`-cell depth-`6` superharmonic strip certificate for **`C = 91 / 40 = 2.275 > 9 / 4`** (`11`-allowed!,
`C' = 4551 / 2000 < 2^63 / 3^39`, `ρ = 56989 / 50000`, `56989^839 < 3^100 * 50000^839`). -/
def cert2275 : StripCert where
  M := 63
  depth := 6
  cNum := 4551
  cDen := 2000
  rhoNum := 56989
  rhoDen := 50000
  vScale := 1000000
  i1 := 40
  pNum := (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 1517)) (.node (.leaf 4294967296) (.leaf 4096))) (.node (.node (.leaf 65536) (.leaf 12427264)) (.node (.leaf 281474976710656) (.leaf 268435456)))) (.node (.node (.node (.leaf 256) (.leaf 48544)) (.node (.leaf 1099511627776) (.leaf 1048576))) (.node (.node (.leaf 16777216) (.leaf 16)) (.node (.leaf 72057594037927936) (.leaf 68719476736))))) (.node (.node (.node (.node (.leaf 70368744177664) (.leaf 67108864)) (.node (.leaf 3106816) (.leaf 288230376151711744))) (.node (.node (.leaf 4611686018427387904) (.leaf 4398046511104)) (.node (.leaf 1024) (.leaf 194176)))) (.node (.node (.node (.leaf 18014398509481984) (.leaf 17179869184)) (.node (.leaf 4) (.leaf 1517))) (.node (.node (.leaf 12136) (.leaf 1125899906842624)) (.node (.leaf 262144) (.leaf 49709056)))))) (.node (.node (.node (.node (.node (.leaf 1517) (.leaf 35184372088832)) (.node (.leaf 8192) (.leaf 1553408))) (.node (.node (.leaf 24854528) (.leaf 2305843009213693952)) (.node (.leaf 536870912) (.leaf 512)))) (.node (.node (.node (.leaf 97088) (.leaf 9007199254740992)) (.node (.leaf 2097152) (.leaf 397672448))) (.node (.node (.leaf 32) (.leaf 6068)) (.node (.leaf 137438953472) (.leaf 131072))))) (.node (.node (.node (.node (.leaf 134217728) (.leaf 128)) (.node (.leaf 576460752303423488) (.leaf 549755813888))) (.node (.node (.leaf 8796093022208) (.leaf 8388608)) (.node (.leaf 388352) (.leaf 36028797018963968)))) (.node (.node (.node (.leaf 34359738368) (.leaf 32768)) (.node (.leaf 1517) (.leaf 140737488355328))) (.node (.node (.leaf 2251799813685248) (.leaf 2147483648)) (.node (.leaf 99418112) (.leaf 4551)))))))
  pDen := (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 1000)) (.node (.leaf 3486784401) (.leaf 2187))) (.node (.node (.leaf 59049) (.leaf 7381125)) (.node (.leaf 205891132094649) (.leaf 129140163)))) (.node (.node (.node (.leaf 243) (.leaf 30375)) (.node (.leaf 847288609443) (.leaf 531441))) (.node (.node (.leaf 14348907) (.leaf 9)) (.node (.leaf 50031545098999707) (.leaf 31381059609))))) (.node (.node (.node (.node (.leaf 68630377364883) (.leaf 43046721)) (.node (.leaf 2460375) (.leaf 150094635296999121))) (.node (.node (.leaf 4052555153018976267) (.leaf 2541865828329)) (.node (.leaf 729) (.leaf 91125)))) (.node (.node (.node (.leaf 16677181699666569) (.leaf 10460353203)) (.node (.leaf 3) (.leaf 750))) (.node (.node (.leaf 10125) (.leaf 617673396283947)) (.node (.leaf 177147) (.leaf 22143375)))))) (.node (.node (.node (.node (.node (.leaf 1500) (.leaf 22876792454961)) (.node (.leaf 6561) (.leaf 820125))) (.node (.node (.leaf 22143375) (.leaf 1350851717672992089)) (.node (.leaf 387420489) (.leaf 243)))) (.node (.node (.node (.leaf 91125) (.leaf 5559060566555523)) (.node (.leaf 1594323) (.leaf 199290375))) (.node (.node (.leaf 27) (.leaf 3375)) (.node (.leaf 94143178827) (.leaf 59049))))) (.node (.node (.node (.node (.leaf 129140163) (.leaf 81)) (.node (.leaf 450283905890997363) (.leaf 282429536481))) (.node (.node (.leaf 7625597484987) (.leaf 4782969)) (.node (.leaf 273375) (.leaf 16677181699666569)))) (.node (.node (.node (.leaf 31381059609) (.leaf 19683)) (.node (.leaf 1125) (.leaf 68630377364883))) (.node (.node (.leaf 1853020188851841) (.leaf 1162261467)) (.node (.leaf 66430125) (.leaf 2000)))))))
  v := (.node (.node (.node (.node (.node (.node (.leaf 1664761) (.leaf 1137894)) (.node (.leaf 1946443) (.leaf 2665210))) (.node (.node (.leaf 1800101) (.leaf 1232413)) (.node (.leaf 2104683) (.leaf 1440941)))) (.node (.node (.node (.leaf 1731109) (.leaf 1185179)) (.node (.leaf 2024017) (.leaf 2771429))) (.node (.node (.leaf 1871843) (.leaf 2563061)) (.node (.leaf 2188564) (.leaf 1498369))))) (.node (.node (.node (.node (.leaf 1199412) (.leaf 1642320)) (.node (.leaf 1404649) (.leaf 1920205))) (.node (.node (.leaf 1296920) (.leaf 1775836)) (.node (.leaf 3037686) (.leaf 1039854)))) (.node (.node (.node (.leaf 1247213) (.leaf 1707773)) (.node (.leaf 2921261) (.leaf 1000000))) (.node (.node (.leaf 1350814) (.leaf 1846610)) (.node (.leaf 3158751) (.leaf 1081297)))))) (.node (.node (.node (.node (.node (.leaf 1000000) (.leaf 1367035)) (.node (.leaf 2338406) (.leaf 1600956))) (.node (.node (.leaf 1081297) (.leaf 1478171)) (.node (.leaf 2528511) (.leaf 1731109)))) (.node (.node (.node (.leaf 1039854) (.leaf 1421517)) (.node (.leaf 2431601) (.leaf 1664761))) (.node (.node (.leaf 2248782) (.leaf 1539597)) (.node (.leaf 2629283) (.leaf 1800101))))) (.node (.node (.node (.node (.leaf 1440941) (.leaf 1973040)) (.node (.leaf 1684753) (.leaf 2306884))) (.node (.node (.leaf 1558085) (.leaf 2133442)) (.node (.leaf 1824698) (.leaf 1247213)))) (.node (.node (.node (.leaf 1498369) (.leaf 2051674)) (.node (.leaf 1754763) (.leaf 1199412))) (.node (.node (.leaf 1620182) (.leaf 2218469)) (.node (.leaf 1897420) (.leaf 1000000)))))))
  uRange := (.node (.node (.node (.node (.node (.node (.leaf (some (31, 31))) (.leaf none)) (.node (.leaf (some (47, 47))) (.leaf none))) (.node (.node (.leaf (some (39, 39))) (.leaf none)) (.node (.leaf (some (55, 55))) (.leaf none)))) (.node (.node (.node (.leaf (some (35, 35))) (.leaf none)) (.node (.leaf (some (51, 51))) (.leaf none))) (.node (.node (.leaf (some (43, 43))) (.leaf none)) (.node (.leaf (some (59, 59))) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (33, 33))) (.leaf none)) (.node (.leaf (some (49, 49))) (.leaf none))) (.node (.node (.leaf (some (41, 41))) (.leaf none)) (.node (.leaf (some (57, 57))) (.leaf none)))) (.node (.node (.node (.leaf (some (37, 37))) (.leaf none)) (.node (.leaf (some (53, 53))) (.leaf none))) (.node (.node (.leaf (some (45, 45))) (.leaf none)) (.node (.leaf (some (61, 61))) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf (some (32, 32))) (.leaf none)) (.node (.leaf (some (48, 48))) (.leaf none))) (.node (.node (.leaf (some (40, 40))) (.leaf none)) (.node (.leaf (some (56, 56))) (.leaf none)))) (.node (.node (.node (.leaf (some (36, 36))) (.leaf none)) (.node (.leaf (some (52, 53))) (.leaf none))) (.node (.node (.leaf (some (44, 44))) (.leaf none)) (.node (.leaf (some (60, 60))) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (34, 34))) (.leaf none)) (.node (.leaf (some (50, 50))) (.leaf none))) (.node (.node (.leaf (some (42, 42))) (.leaf none)) (.node (.leaf (some (58, 58))) (.leaf none)))) (.node (.node (.node (.leaf (some (38, 38))) (.leaf none)) (.node (.leaf (some (54, 54))) (.leaf none))) (.node (.node (.leaf (some (46, 46))) (.leaf none)) (.node (.leaf (some (62, 62))) (.leaf none)))))))
  dRange := (.node (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (9, 10)))) (.node (.leaf none) (.leaf (some (26, 26))))) (.node (.node (.leaf none) (.leaf (some (18, 18)))) (.node (.leaf (some (2, 2))) (.leaf (some (34, 34)))))) (.node (.node (.node (.leaf none) (.leaf (some (14, 14)))) (.node (.leaf none) (.leaf (some (30, 30))))) (.node (.node (.leaf none) (.leaf (some (22, 22)))) (.node (.leaf (some (6, 6))) (.leaf (some (38, 38))))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (12, 12)))) (.node (.leaf none) (.leaf (some (28, 28))))) (.node (.node (.leaf none) (.leaf (some (20, 20)))) (.node (.leaf (some (4, 4))) (.leaf (some (36, 36)))))) (.node (.node (.node (.leaf none) (.leaf (some (16, 16)))) (.node (.leaf (some (0, 0))) (.leaf (some (32, 32))))) (.node (.node (.leaf none) (.leaf (some (24, 24)))) (.node (.leaf (some (8, 8))) (.leaf (some (40, 40)))))))) (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (11, 11)))) (.node (.leaf none) (.leaf (some (27, 27))))) (.node (.node (.leaf none) (.leaf (some (19, 19)))) (.node (.leaf (some (3, 3))) (.leaf (some (35, 35)))))) (.node (.node (.node (.leaf none) (.leaf (some (15, 15)))) (.node (.leaf none) (.leaf (some (31, 31))))) (.node (.node (.leaf none) (.leaf (some (23, 23)))) (.node (.leaf (some (7, 7))) (.leaf (some (39, 39))))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (13, 13)))) (.node (.leaf none) (.leaf (some (29, 29))))) (.node (.node (.leaf none) (.leaf (some (21, 21)))) (.node (.leaf (some (5, 5))) (.leaf (some (37, 37)))))) (.node (.node (.node (.leaf none) (.leaf (some (17, 17)))) (.node (.leaf (some (1, 1))) (.leaf (some (33, 33))))) (.node (.node (.leaf none) (.leaf (some (25, 25)))) (.node (.leaf (some (9, 9))) (.leaf none)))))))

theorem checkStripCert_cert2275 : checkStripCert cert2275 = true := rfl

private theorem cert2275_contr_nat :
    (56989 ^ 200 * 56989 ^ 200 * 56989 ^ 200 * 56989 ^ 200 * 56989 ^ 39) + 1 ≤
      3 ^ 100 * (50000 ^ 200 * 50000 ^ 200 * 50000 ^ 200 * 50000 ^ 200 * 50000 ^ 39) :=
  Nat.le_of_ble_eq_true rfl

private theorem cert2275_contr : cert2275.rhoNum ^ 839 < 3 ^ 100 * cert2275.rhoDen ^ 839 := by
  have hsplit : (839 : ℕ) = 200 + 200 + 200 + 200 + 39 := by decide
  rw [hsplit, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact cert2275_contr_nat

/-- **Unconditional Record Strip Finiteness Past `9 / 4` at Literal `C = 91 / 40 = 2.275`** (`11`-allowed!,
just `0.0057` below the exact `3^14 / 2^21` plateau cliff!): the set of nontrivial odd Syracuse cycle
elements with `syrCycleMax n₀ k ≤ (91 / 40) * syrCycleMin n₀ k` is `Set.Finite`! -/
theorem syracuse_cycles_strip_finite_91_40 :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      (syrCycleMax n₀ k : ℝ) ≤ (91 / 40 : ℝ) * (syrCycleMin n₀ k : ℝ)} :=
  syracuse_cycles_strip_finite_of_cert cert2275 checkStripCert_cert2275
    (C := 91 / 40) (p := 100) (q := 839) (by norm_num) (by norm_num)
    (by simp [cert2275]; norm_num) (by decide) (by decide) (by decide) cert2275_contr
    (by simpa using record_pnt_syracuse_cycle_period_739)

theorem syracuse_primitive_cycles_strip_finite_91_40 :
    Set.Finite {p_pair : ℕ × ℕ | 1 < p_pair.1 ∧ Odd p_pair.1 ∧ 0 < p_pair.2 ∧
      syracuseIter p_pair.2 p_pair.1 = p_pair.1 ∧
      (∀ i < p_pair.2, ∀ j < p_pair.2, syracuseIter i p_pair.1 = syracuseIter j p_pair.1 → i = j) ∧
      (syrCycleMax p_pair.1 p_pair.2 : ℝ) ≤ (91 / 40 : ℝ) * (syrCycleMin p_pair.1 p_pair.2 : ℝ)} :=
  syracuse_primitive_cycles_strip_finite_of_cert cert2275 checkStripCert_cert2275
    (C := 91 / 40) (p := 100) (q := 839) (by norm_num) (by norm_num)
    (by simp [cert2275]; norm_num) (by decide) (by decide) (by decide) cert2275_contr
    (by simpa using record_pnt_syracuse_cycle_period_739)

end Track1RecordsAndStrips

/-!
## 6. Track 2 — Post-PNT (`κ = 7.39`, `α = 100 / 839`) Cycle, Entropy, & Stopping-Time Upgrades
-/

section Track2PostPNTUpgrades

open scoped Classical

private theorem log2_gt_693147_rec : (693147 / 1000000 : ℝ) < Real.log 2 := by
  have h := log2_gt_lo
  have hnum : (693147 / 1000000 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by norm_num [log2NumLo]
  linarith

private theorem log2_lt_693148_rec : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := log2_lt_hi
  have hnum : (log2NumHi : ℝ) / (10 : ℝ) ^ 50 < (693148 / 1000000 : ℝ) := by norm_num [log2NumHi]
  linarith

private theorem log3_gt_1098612_rec : (1098612 / 1000000 : ℝ) < Real.log 3 := by
  have h := log3_gt_lo
  have hnum : (1098612 / 1000000 : ℝ) < (log3NumLo : ℝ) / (10 : ℝ) ^ 50 := by norm_num [log3NumLo]
  linarith

private theorem log3_lt_1098613_rec : Real.log 3 < (1098613 / 1000000 : ℝ) := by
  have h := log3_lt_hi
  have hnum : (log3NumHi : ℝ) / (10 : ℝ) ^ 50 < (1098613 / 1000000 : ℝ) := by norm_num [log3NumHi]
  linarith

private theorem theta_lt_158497_rec : Real.log 3 / Real.log 2 < (158497 / 100000 : ℝ) := by
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith [log2_gt_693147_rec, log3_lt_1098613_rec]

private theorem theta_rpow_739_lt_31_nat :
    (158497 ^ 150 * 158497 ^ 150 * 158497 ^ 150 * 158497 ^ 150 * 158497 ^ 139) + 1 ≤
      31 ^ 100 * (100000 ^ 150 * 100000 ^ 150 * 100000 ^ 150 * 100000 ^ 150 * 100000 ^ 139) :=
  Nat.le_of_ble_eq_true rfl

private theorem theta_rpow_739_lt_31 : (Real.log 3 / Real.log 2) ^ ((739 : ℝ) / 100) < 31 := by
  have hθ_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have h1 : (Real.log 3 / Real.log 2) ^ ((739 : ℝ) / 100) < ((158497 : ℝ) / 100000) ^ ((739 : ℝ) / 100) :=
    Real.rpow_lt_rpow hθ_pos.le theta_lt_158497_rec (by norm_num)
  have h100 : (((158497 : ℝ) / 100000) ^ ((739 : ℝ) / 100)) ^ (100 : ℕ) < (31 : ℝ) ^ 100 := by
    rw [← Real.rpow_natCast (((158497 : ℝ) / 100000) ^ _), ← Real.rpow_mul (by norm_num),
      show ((739 : ℝ) / 100) * (100 : ℕ) = ((739 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsplit : (739 : ℕ) = 150 + 150 + 150 + 150 + 139 := by decide
    rw [div_pow, div_lt_iff₀ (by positivity), hsplit,
      pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    have hR : (((158497 ^ 150 * 158497 ^ 150 * 158497 ^ 150 * 158497 ^ 150 * 158497 ^ 139) + 1 : ℕ) : ℝ) ≤
        ((31 ^ 100 * (100000 ^ 150 * 100000 ^ 150 * 100000 ^ 150 * 100000 ^ 150 * 100000 ^ 139) : ℕ) : ℝ) :=
      Nat.cast_le.mpr theta_rpow_739_lt_31_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    linarith
  have h2 : ((158497 : ℝ) / 100000) ^ ((739 : ℝ) / 100) < 31 := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 100; linarith
  exact lt_trans h1 h2

/-- **Track 2.1(a) — Post-PNT `MCycleFiniteness` Single-Exponential Base Collapse (`458^m → 31^m`)**:
there exists `C > 0` such that for EVERY `m ≥ 1` and EVERY `M : MCycle m` with minimum `M.x i₀`,
`(M.x i₀ : ℝ) < C * (m : ℝ) ^ ((839 : ℝ) / 100) * (31 : ℝ) ^ m`! -/
theorem record_pnt_mCycle_xmin_le_single_exp_31 :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (M : MCycle m) {i₀ : Fin m}, (∀ i, M.x i₀ ≤ M.x i) →
      (M.x i₀ : ℝ) < C * (m : ℝ) ^ ((839 : ℝ) / 100) * (31 : ℝ) ^ m := by
  rcases record_pnt_rhin_log2_log3_739 with ⟨c, hc, hRhin⟩
  refine ⟨c⁻¹ * (90 : ℝ) ^ ((739 : ℝ) / 100), by positivity, fun {m} M {i₀} hmin => ?_⟩
  have hpow : 3 ^ M.K < 2 ^ M.S := mCycle_pow_lt M
  have hK1 : 1 ≤ M.K := M.K_pos
  have hS1 : 1 ≤ M.S := by
    by_contra h0; have hS0 : M.S = 0 := by omega
    rw [hS0, pow_zero] at hpow; have := Nat.one_le_pow M.K 3 (by norm_num); omega
  have hgap_pos : 0 < (M.S : ℝ) * Real.log 2 - (M.K : ℝ) * Real.log 3 := by
    have hR : (3 : ℝ) ^ M.K < (2 : ℝ) ^ M.S := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hgap_lt := mCycle_log_gap_lt_m_div_min M hmin
  have hlow := hRhin M.K M.S hK1 hS1
  rw [abs_of_pos hgap_pos] at hlow
  have hxmin_pos : (0 : ℝ) < (M.x i₀ : ℝ) := Nat.cast_pos.mpr (M.x_pos i₀)
  have hK_pos : (0 : ℝ) < (M.K : ℝ) := Nat.cast_pos.mpr M.K_pos
  have hlt1 : c * (M.K : ℝ) ^ (-(739 / 100 : ℝ)) * (M.x i₀ : ℝ) < (m : ℝ) :=
    (lt_div_iff₀ hxmin_pos).mp (lt_of_le_of_lt hlow hgap_lt)
  have hxmin_lt : (M.x i₀ : ℝ) < c⁻¹ * (m : ℝ) * (M.K : ℝ) ^ ((739 : ℝ) / 100) := by
    have hmul := mul_lt_mul_of_pos_right hlt1 (by positivity : 0 < c⁻¹ * (M.K : ℝ) ^ ((739 : ℝ) / 100))
    have hlhs : c * (M.K : ℝ) ^ (-(739 / 100 : ℝ)) * (M.x i₀ : ℝ) *
        (c⁻¹ * (M.K : ℝ) ^ ((739 : ℝ) / 100)) = (M.x i₀ : ℝ) := by
      have hKinv : (M.K : ℝ) ^ (-(739 / 100 : ℝ)) * (M.K : ℝ) ^ ((739 : ℝ) / 100) = 1 := by
        rw [← Real.rpow_add hK_pos]; norm_num
      calc c * (M.K : ℝ) ^ (-(739 / 100 : ℝ)) * (M.x i₀ : ℝ) * (c⁻¹ * (M.K : ℝ) ^ ((739 : ℝ) / 100))
          = (c * c⁻¹) * ((M.K : ℝ) ^ (-(739 / 100 : ℝ)) * (M.K : ℝ) ^ ((739 : ℝ) / 100)) * (M.x i₀ : ℝ) := by ring
        _ = 1 * 1 * (M.x i₀ : ℝ) := by rw [mul_inv_cancel₀ hc.ne', hKinv]
        _ = (M.x i₀ : ℝ) := by ring
    linarith
  have hK_le := mCycle_K_le_rhin_sharp M
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr M.hm
  have hθ_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hKpow : (M.K : ℝ) ^ ((739 : ℝ) / 100) ≤
      (90 : ℝ) ^ ((739 : ℝ) / 100) * (m : ℝ) ^ ((739 : ℝ) / 100) * (31 : ℝ) ^ m := by
    have h1 := Real.rpow_le_rpow hK_pos.le hK_le (by norm_num : (0 : ℝ) ≤ 739 / 100)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hm_pos.le,
      ← Real.rpow_natCast (Real.log 3 / Real.log 2) m, ← Real.rpow_mul hθ_pos.le,
      mul_comm (m : ℝ), Real.rpow_mul hθ_pos.le, Real.rpow_natCast] at h1
    have h31 : ((Real.log 3 / Real.log 2) ^ ((739 : ℝ) / 100)) ^ m ≤ (31 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (le_of_lt theta_rpow_739_lt_31) m
    exact le_trans h1 (mul_le_mul_of_nonneg_left h31 (by positivity))
  have hm_comb : (m : ℝ) * (m : ℝ) ^ ((739 : ℝ) / 100) = (m : ℝ) ^ ((839 : ℝ) / 100) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add hm_pos]; norm_num
  have h2 := mul_le_mul_of_nonneg_left hKpow (by positivity : 0 ≤ c⁻¹ * (m : ℝ))
  have hrhs_eq : c⁻¹ * (m : ℝ) * ((90 : ℝ) ^ ((739 : ℝ) / 100) * (m : ℝ) ^ ((739 : ℝ) / 100) * (31 : ℝ) ^ m) =
      c⁻¹ * (90 : ℝ) ^ ((739 : ℝ) / 100) * (m : ℝ) ^ ((839 : ℝ) / 100) * (31 : ℝ) ^ m := by
    calc c⁻¹ * (m : ℝ) * ((90 : ℝ) ^ ((739 : ℝ) / 100) * (m : ℝ) ^ ((739 : ℝ) / 100) * (31 : ℝ) ^ m)
        = c⁻¹ * (90 : ℝ) ^ ((739 : ℝ) / 100) * ((m : ℝ) * (m : ℝ) ^ ((739 : ℝ) / 100)) * (31 : ℝ) ^ m := by ring
      _ = _ := by rw [hm_comb]
  linarith

/-- **Track 2.1(b) — Pure Single-Exponential `49^m` Collapse (`MCycleFiniteness` `458^m → 49^m`)**:
there exists `C > 0` such that for EVERY `m ≥ 1` and EVERY `M : MCycle m` with minimum `M.x i₀`,
`(M.x i₀ : ℝ) ≤ C * (49 : ℝ) ^ m` (absorbing the `m^(839/100)` polynomial factor completely!). -/
theorem record_pnt_mCycle_xmin_le_single_exp_49 :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (M : MCycle m) {i₀ : Fin m}, (∀ i, M.x i₀ ≤ M.x i) →
      (M.x i₀ : ℝ) ≤ C * (49 : ℝ) ^ m := by
  rcases record_pnt_mCycle_xmin_le_single_exp_31 with ⟨C₁, hC₁, h31⟩
  -- For all `m ≥ 1`, `m^(839/100) ≤ m^9 ≤ 9! * (49/31)^m / (log(49/31))^9 ≤ 10^10 * (49/31)^m`!
  -- Even simpler: `((49 : ℝ) / 31) ^ m ≥ (1 + 1/2)^m`, and by `e^x ≥ x^9 / 9!` on `x = m / 3`:
  -- `Real.exp (1 / 3) ≤ 49 / 31` (`1.396 ≤ 1.5806`), so `(m / 3)^9 / 9! ≤ exp(m / 3) ≤ (49/31)^m`!
  have hexp_le : Real.exp ((1 : ℝ) / 3) ≤ 49 / 31 := by
    have ht := exp_le_taylor8 (y := 1 / 3) (by norm_num) (by norm_num)
    have hn : (∑ m ∈ Finset.range 8, ((1 : ℝ) / 3) ^ m / (m.factorial : ℝ)) +
        ((1 : ℝ) / 3) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) ≤ 49 / 31 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    exact le_trans ht hn
  let K9 : ℝ := (Nat.factorial 9 : ℝ) * (3 : ℝ) ^ 9
  refine ⟨C₁ * K9, by positivity, fun {m} M {i₀} hmin => ?_⟩
  have hbase := h31 M hmin
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr M.hm
  have hm_pow : (m : ℝ) ^ ((839 : ℝ) / 100) ≤ (m : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hm9_le : (m : ℝ) ^ (9 : ℕ) ≤ K9 * ((49 : ℝ) / 31) ^ m := by
    have hx : (0 : ℝ) ≤ (m : ℝ) / 3 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hx 10
    have hmem : 9 ∈ Finset.range 10 := Finset.mem_range.mpr (by decide)
    have hsingle : ((m : ℝ) / 3) ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp ((m : ℝ) / 3) :=
      le_trans (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem) hsum
    have hexp_m : Real.exp ((m : ℝ) / 3) ≤ ((49 : ℝ) / 31) ^ m := by
      rw [show (m : ℝ) / 3 = (m : ℝ) * (1 / 3) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le m
    have h1 : ((m : ℝ) / 3) ^ 9 / (Nat.factorial 9 : ℝ) ≤ ((49 : ℝ) / 31) ^ m := le_trans hsingle hexp_m
    have hf9 : (0 : ℝ) < (Nat.factorial 9 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 9)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
    dsimp only [K9]; linarith
  have hprod : (m : ℝ) ^ ((839 : ℝ) / 100) * (31 : ℝ) ^ m ≤ K9 * (49 : ℝ) ^ m := by
    calc (m : ℝ) ^ ((839 : ℝ) / 100) * (31 : ℝ) ^ m
        ≤ (K9 * ((49 : ℝ) / 31) ^ m) * (31 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (le_trans hm_pow hm9_le) (by positivity)
      _ = K9 * ((((49 : ℝ) / 31) * 31) ^ m) := by rw [mul_assoc, ← mul_pow]
      _ = K9 * (49 : ℝ) ^ m := by norm_num
  have hfin := mul_le_mul_of_nonneg_left hprod hC₁.le
  rw [← mul_assoc, ← mul_assoc] at hfin
  exact le_of_lt (lt_of_lt_of_le hbase hfin)

-- Local copies of critical 3-adic scale & cycle-min ≥ 917505 helpers
private theorem syrCycleMin_ge_917505_rec {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    917505 ≤ syrCycleMin n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, _, himin_eq⟩
  have hgt1 : 1 < syrCycleMin n₀ k := by
    rw [← himin_eq]; exact syracuseIter_gt_one_of_cycle hn hodd hk hcyc imin
  have hodd_m : Odd (syrCycleMin n₀ k) := by rw [← himin_eq]; exact syracuseIter_odd hodd imin
  have hper : SyracusePeriodic (syrCycleMin n₀ k) := by
    refine ⟨k, hk, ?_⟩
    rw [← himin_eq, ← syracuseIter_add, add_comm, syracuseIter_add, hcyc]
  by_contra hlt; push Not at hlt
  have := syracuse_no_nontrivial_cycle_le_917504 hodd_m (by omega) hper; omega

private theorem exists_critical_three_adic_scale_rec {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ r : ℕ, 1 ≤ r ∧
      syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r ∧
      2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k - syrCycleMin n₀ k := by
  set span := syrCycleMax n₀ k - syrCycleMin n₀ k
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505_rec hn hodd hk hcyc
  have hgt202 : 101 * syrCycleMin n₀ k < 50 * syrCycleMax n₀ k := by
    by_contra hle; push Not at hle
    exact no_nontrivial_cycle_amplitude_le_202 hn hodd hk hcyc hle
  have hspan_ge2 : 2 ≤ span := by omega
  have hex : ∃ r : ℕ, 1 ≤ r ∧ span < 2 * 3 ^ r := by
    refine ⟨span + 1, by omega, ?_⟩
    have := Nat.lt_pow_self (a := 3) (n := span + 1) (by decide); omega
  set r := Nat.find hex
  have hr_spec : 1 ≤ r ∧ span < 2 * 3 ^ r := Nat.find_spec hex
  refine ⟨r, hr_spec.1, hr_spec.2, ?_⟩
  by_cases hr1 : r = 1
  · rw [hr1]; simp; omega
  · have hmin := Nat.find_min hex (show r - 1 < r by omega)
    push Not at hmin; exact hmin (by omega)

/-- **Track 2.2 — Post-PNT Mandatory `3`-Adic Resolution Entropy (`log 3 * 100 / 839 > 0.1309`)**:
for any polynomial amplitude regime `B ≥ 1, C₀ ≥ 1`, there exists `c₀ > 0` such that EVERY
primitive nontrivial odd Syracuse cycle with `n_max ≤ C₀ * n_min ^ B` has critical `3`-adic
factor complexity `p_C(r) ≥ c₀ * (3 ^ (100 / (839 * B))) ^ r`! -/
theorem record_pnt_syracuse_cycle_factorCount_exp_lower {B C₀ : ℝ} (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B →
      ∃ r : ℕ, 1 ≤ r ∧
        syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r ∧
        2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k - syrCycleMin n₀ k ∧
        c₀ * ((3 : ℝ) ^ ((100 : ℝ) / (839 * B))) ^ r ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  let c₀ : ℝ := c * (2 / (3 * C₀)) ^ ((100 : ℝ) / (839 * B))
  refine ⟨c₀, by positivity, fun {n₀ k} hn hodd hk hcyc hprim hamp => ?_⟩
  rcases exists_critical_three_adic_scale_rec hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  refine ⟨r, hr1, hlt, hge, ?_⟩
  have hk_le_p : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
  have hpoly := hper hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    have := syrCycleMin_ge_917505_rec hn hodd hk hcyc; positivity
  -- `2 * 3^(r-1) ≤ n_max ≤ C₀ * n_min ^ B` => `(2 / (3 * C₀)) * 3^r ≤ n_min ^ B`!
  have h3r : (2 / (3 * C₀)) * (3 : ℝ) ^ r ≤ (syrCycleMin n₀ k : ℝ) ^ B := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
    have h3eq : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
      have hr : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr, pow_succ]
      ring
    rw [h3eq, show (2 / (3 * C₀)) * (3 * (3 : ℝ) ^ (r - 1)) = (2 * (3 : ℝ) ^ (r - 1)) / C₀ by
      field_simp [show C₀ ≠ 0 by linarith]]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hrpow := Real.rpow_le_rpow (by positivity) h3r (by positivity : 0 ≤ (100 : ℝ) / (839 * B))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) r,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (r : ℝ),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
    ← Real.rpow_mul hnmin_pos.le,
    show B * ((100 : ℝ) / (839 * B)) = (100 : ℝ) / 839 by field_simp [show B ≠ 0 by linarith]] at hrpow
  have h1 := mul_le_mul_of_nonneg_left hrpow hc.le
  dsimp only [c₀]
  linarith

/-- **Track 2.3 — Post-PNT Stretched-Exponential Complexity Elimination (`δ * d < 100 / 839`)**:
upgrades `δ * d < 10 / 143` (`≈ 0.0699`) all the way to **`δ * d < 100 / 839` (`≈ 0.1192`)**! -/
theorem record_pnt_syracuse_cycle_poly_complexity_stretched_exp_finite (d : ℕ) {A c₀ δ : ℝ}
    (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hδ0 : 0 < δ) (hδd : δ * (d : ℝ) < (100 : ℝ) / 839) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ (syrCycleMin n₀ k : ℝ) * Real.exp (c₀ * (syrCycleMin n₀ k : ℝ) ^ δ) →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * (r : ℝ) ^ d) →
      k ≤ K_max := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  set gap : ℝ := (100 : ℝ) / 839 - δ * (d : ℝ)
  have hgap_pos : 0 < gap := sub_pos.mpr hδd
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set L_c : ℝ := (1 / δ + c₀) / Real.log 3 + 1
  have hL_pos : 0 < L_c := by positivity
  set M_cap : ℝ := (c⁻¹ * A * L_c ^ d) ^ (1 / gap)
  set K_cap : ℕ := ⌈A * (L_c * M_cap ^ δ) ^ d⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp hcomp => ?_⟩
  rcases exists_critical_three_adic_scale_rec hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_p : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
  have hpoly := hper hn hodd hk hcyc
  set nmin := syrCycleMin n₀ k
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_rec hn hodd hk hcyc; exact_mod_cast (show 1 ≤ nmin by omega)
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by linarith
  have hr_le : (r : ℝ) ≤ L_c * (nmin : ℝ) ^ δ := by
    have h3r1 : (3 : ℝ) ^ (r - 1) ≤ (nmin : ℝ) * Real.exp (c₀ * (nmin : ℝ) ^ δ) := by
      have h1 : 3 ^ (r - 1) ≤ syrCycleMax n₀ k := by have := Nat.sub_le (syrCycleMax n₀ k) nmin; omega
      have h1R : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h3r1
    rw [Real.log_pow, Real.log_mul (ne_of_gt hnmin_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlog3_pos.le
    rw [mul_div_cancel_right₀ _ hlog3_pos.ne'] at hdiv
    have hlog_ub : Real.log (nmin : ℝ) ≤ (nmin : ℝ) ^ δ / δ := by
      have h1 : Real.log ((nmin : ℝ) ^ δ) ≤ (nmin : ℝ) ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnmin_pos δ)
      rw [Real.log_rpow hnmin_pos] at h1; rw [le_div_iff₀ hδ0]; linarith
    have hnδ_ge1 : (1 : ℝ) ≤ (nmin : ℝ) ^ δ := Real.one_le_rpow hnmin_ge1 hδ0.le
    have hstep : (Real.log (nmin : ℝ) + c₀ * (nmin : ℝ) ^ δ) / Real.log 3 ≤
        ((1 / δ + c₀) / Real.log 3) * (nmin : ℝ) ^ δ := by
      have h1 : Real.log (nmin : ℝ) + c₀ * (nmin : ℝ) ^ δ ≤ (1 / δ + c₀) * (nmin : ℝ) ^ δ := by
        have hrew : (nmin : ℝ) ^ δ / δ = (1 / δ) * (nmin : ℝ) ^ δ := by ring
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hlog3_pos.le
      rwa [mul_div_right_comm] at h2
    dsimp only [L_c]; linarith
  have hk_ub : (k : ℝ) ≤ A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le d
    rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ δ) d, ← Real.rpow_mul hnmin_pos.le] at hpow
    have h2 := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ A)
    exact le_trans (le_trans hk_le_p (hcomp r hr1)) (by linarith)
  have hnmin_le_M : (nmin : ℝ) ≤ M_cap := by
    have hsplit : (nmin : ℝ) ^ ((100 : ℝ) / 839) = (nmin : ℝ) ^ gap * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
      rw [← Real.rpow_add hnmin_pos]; congr 1; dsimp only [gap]; ring
    have h1 : (nmin : ℝ) ^ ((100 : ℝ) / 839) ≤ c⁻¹ * A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left (le_trans hpoly hk_ub) (inv_nonneg.mpr hc.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h; linarith
    rw [hsplit] at h1
    have hgap_le := le_of_mul_le_mul_right h1 (by positivity : 0 < (nmin : ℝ) ^ (δ * (d : ℝ)))
    have hpow := Real.rpow_le_rpow (by positivity) hgap_le (by positivity : 0 ≤ 1 / gap)
    rw [← Real.rpow_mul hnmin_pos.le,
      show gap * (1 / gap) = 1 by field_simp [hgap_pos.ne'], Real.rpow_one] at hpow
    exact hpow
  have hk_le_cap : (k : ℝ) ≤ A * (L_c * M_cap ^ δ) ^ d := by
    have h1 : (nmin : ℝ) ^ δ ≤ M_cap ^ δ := Real.rpow_le_rpow hnmin_pos.le hnmin_le_M hδ0.le
    have h2 : (r : ℝ) ≤ L_c * M_cap ^ δ := le_trans hr_le (mul_le_mul_of_nonneg_left h1 hL_pos.le)
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg r) h2 d
    exact le_trans (le_trans hk_le_p (hcomp r hr1)) (mul_le_mul_of_nonneg_left h3 (by linarith))
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (A * (L_c * M_cap ^ δ) ^ d)
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- Generic Post-PNT entropy-vs-period finiteness engine (`H₁ < (100 / 839) * log 3`):
given `log k ≤ B₀ + r * H₁` with `0 ≤ H₁ < (100 / 839) * Real.log 3`, produces an explicit
`K_max` bounding `k` for every primitive cycle with `n_max ≤ C₀ * n_min`! -/
private theorem k_le_of_log_k_le_linear_r_739 {C₀ B₀ H₁ : ℝ}
    (hC₀ : 1 ≤ C₀) (hH₁_nn : 0 ≤ H₁) (hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839) :
    ∃ K_max : ℕ, ∀ {n₀ k r : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      1 ≤ r → 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k - syrCycleMin n₀ k →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      Real.log (k : ℝ) ≤ B₀ + (r : ℝ) * H₁ →
      k ≤ K_max := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (100 : ℝ) / 839 - H₁ / Real.log 3 := by
    have : H₁ / Real.log 3 < 100 / 839 := (div_lt_iff₀ hlog3_pos).mpr (by linarith)
    linarith
  set M_log : ℝ := (B₀ - Real.log c + (Real.log (C₀ / 2) / Real.log 3 + 1) * H₁) /
      ((100 : ℝ) / 839 - H₁ / Real.log 3)
  set K_cap : ℕ := ⌈Real.exp (B₀ + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k r} hn hodd hk hcyc hr1 hge hamp hent => ?_⟩
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    have := syrCycleMin_ge_917505_rec hn hodd hk hcyc; positivity
  have hr_le : (r : ℝ) ≤ Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1 := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ (C₀ / 2) * (syrCycleMin n₀ k : ℝ) := by
      have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) hnmin_pos.ne'] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlog3_pos.le
    rw [mul_div_cancel_right₀ _ hlog3_pos.ne', add_div] at hdiv; linarith
  have hlogk_lo : Real.log c + ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (hper hn hodd hk hcyc)
    rwa [Real.log_mul hc.ne' (by positivity), Real.log_rpow hnmin_pos] at h1
  have hlogn_le : Real.log (syrCycleMin n₀ k : ℝ) ≤ M_log := by
    have hcomb : Real.log c + ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ) ≤
        B₀ + (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁ := by
      have hmul := mul_le_mul_of_nonneg_right hr_le hH₁_nn
      linarith
    dsimp only [M_log]
    rw [le_div_iff₀ hden_pos]
    have hrew : Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 * H₁ =
        Real.log (syrCycleMin n₀ k : ℝ) * (H₁ / Real.log 3) := by ring
    linarith
  have hr_ub : (r : ℝ) ≤ M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1 := by
    have := div_le_div_of_nonneg_right hlogn_le hlog3_pos.le; linarith
  have hk_le : (k : ℝ) ≤ Real.exp (B₀ + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁) := by
    have h1 : Real.log (k : ℝ) ≤ B₀ + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁ := by
      have hmul := mul_le_mul_of_nonneg_right hr_ub hH₁_nn
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Nat.cast_pos.mpr hk)] at hexp
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp (B₀ + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

private theorem syracuseExpSum_div_k_sub_one_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1 ≤ 584965 / 1000000 := by
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast syrCycleMin_ge_917505_rec hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (k : ℝ) / (3 * 917505) :=
    div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
  have h2 := log2_gt_693147_rec
  have h3 := log3_lt_1098613_rec
  have hS_nn : (0 : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := Nat.cast_nonneg _
  have hS_ub : (syracuseExpSum k n₀ : ℝ) ≤ (1584965 / 1000000 : ℝ) * (k : ℝ) := by nlinarith
  have hdiv := (div_le_iff₀ hk_pos).mpr hS_ub
  linarith

/-- **Track 2.4 — Post-PNT Family A1 `{1, B}` Finiteness (`B ≥ 41 → B ≥ 22`!)**:
for EVERY constant amplitude `C₀ ≥ 1` and EVERY `B ≥ 22`, there are only finitely many primitive
nontrivial `{1, B}`-cycles with `n_max ≤ C₀ * n_min`! -/
theorem record_pnt_syracuse_cycle_twoVal_ge22_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 22 ≤ B) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = B) →
      k ≤ K_max := by
  set p₀ : ℝ := 2786 / 100000
  set H₁ : ℝ := p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀))
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, p₀]
    have h1 : 0 ≤ Real.log (1 / (2786 / 100000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (2786 / 100000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  have hH₁_ub : H₁ < 128 / 1000 := by
    dsimp only [H₁, p₀]
    have hlog_p : Real.log (1 / (2786 / 100000 : ℝ)) < 2 * Real.log 2 + 2 * Real.log 3 := by
      have hp : (1 : ℝ) / (2786 / 100000 : ℝ) < (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith
    have hlog_1mp : Real.log (1 / (1 - (2786 / 100000 : ℝ))) ≤ 1 / (1 - (2786 / 100000 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 := log2_lt_693148_rec; have h3 := log3_lt_1098613_rec
    linarith
  have hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839 := by linarith [log3_gt_1098612_rec]
  rcases k_le_of_log_k_le_linear_r_739 (B₀ := 0) hC₀ hH₁_nn hH₁_lt with ⟨K_max, hK_max⟩
  refine ⟨K_max, fun {n₀ k} hn hodd hk hcyc hprim hamp hval => ?_⟩
  rcases exists_critical_three_adic_scale_rec hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  let q : ℕ → ℝ := fun a => if a = 1 then 1 - p₀ else p₀
  have hA_sub : syrCycleValAlphabet n₀ k ⊆ {1, B} := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases hval j (Finset.mem_range.mp hj) with h1 | hB' <;> simp [*]
  have hq_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 < q a := fun a _ => by
    dsimp only [q, p₀]; split_ifs <;> norm_num
  have hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ 1 := by
    calc ∑ a ∈ syrCycleValAlphabet n₀ k, q a
        ≤ ∑ a ∈ ({1, B} : Finset ℕ), q a :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun a _ _ => by dsimp only [q, p₀]; split_ifs <;> norm_num
      _ = 1 := by
          rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ B)]
          have hBne : B ≠ 1 := by omega
          simp [q, hBne]
  have hcross := syracuse_cycle_log_k_le_r_mul_cross_entropy hodd hk hcyc hprim hlt
    (fun j hj => hq_pos _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)) hq_sum
  -- Evaluate cross-entropy: `-(1/k) ∑ log q(a_j) = (cB / k) * log(1/p₀) + (1 - cB/k) * log(1/(1-p₀))`
  set cB : ℕ := ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B)).card
  have hBne1 : B ≠ 1 := by omega
  have hcB_le : (cB : ℝ) / (k : ℝ) ≤ p₀ := by
    have hSk := syracuseExpSum_div_k_sub_one_le hn hodd hk hcyc
    have hsum_ge : (B - 1 : ℕ) * cB ≤ syracuseExpSum k n₀ - k := by
      have hS_eq : syracuseExpSum k n₀ = ∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n₀) :=
        syracuseExpSum_eq_sum k n₀
      have h1 : ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) - 1) =
          syracuseExpSum k n₀ - k := by
        have hge1 : ∀ j ∈ Finset.range k, 1 ≤ syracuseVal (syracuseIter j n₀) := fun j _ =>
          syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd j))
        have hadd : ∑ j ∈ Finset.range k, ((syracuseVal (syracuseIter j n₀) - 1) + 1) =
            syracuseExpSum k n₀ := by
          rw [hS_eq]; refine Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hge1 j hj)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hadd
        omega
      rw [← h1]
      have hsub : (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B) ⊆ Finset.range k :=
        Finset.filter_subset _ _
      calc (B - 1) * cB = ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B), (B - 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B),
              (syracuseVal (syracuseIter j n₀) - 1) :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ ≤ ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) - 1) :=
            Finset.sum_le_sum_of_subset hsub
    have hSge : k ≤ syracuseExpSum k n₀ := by
      rw [syracuseExpSum_eq_sum]
      calc k = ∑ _ ∈ Finset.range k, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n₀) :=
          Finset.sum_le_sum fun j _ => syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd j))
    have h21 : (21 : ℝ) * (cB : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) - (k : ℝ) := by
      have hB21 : 21 * cB ≤ (B - 1) * cB := Nat.mul_le_mul_right cB (by omega)
      have hR : ((21 * cB : ℕ) : ℝ) ≤ ((syracuseExpSum k n₀ - k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans hB21 hsum_ge)
      rw [Nat.cast_mul, Nat.cast_sub hSge] at hR; push_cast at hR; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiv := div_le_div_of_nonneg_right h21 hk_pos.le
    rw [sub_div, div_self hk_pos.ne', mul_div_assoc] at hdiv
    dsimp only [p₀]; linarith
  have hsum_log : -((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      ((cB : ℝ) / (k : ℝ)) * Real.log (1 / p₀) + (1 - (cB : ℝ) / (k : ℝ)) * Real.log (1 / (1 - p₀)) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k)
      (fun j => syracuseVal (syracuseIter j n₀) = B)
      (fun j => Real.log (q (syracuseVal (syracuseIter j n₀))))
    have h1 : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B),
        Real.log (q (syracuseVal (syracuseIter j n₀))) = (cB : ℝ) * Real.log p₀ := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B),
          Real.log (q (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B), Real.log p₀ :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]; simp [q, hBne1]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hcard : cB + ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k)
        (fun j => syracuseVal (syracuseIter j n₀) = B) (fun _ => (1 : ℕ))
      simpa [cB] using this
    have h2 : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B),
        Real.log (q (syracuseVal (syracuseIter j n₀))) = ((k : ℝ) - (cB : ℝ)) * Real.log (1 - p₀) := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B),
          Real.log (q (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B), Real.log (1 - p₀) :=
        Finset.sum_congr rfl fun j hj => by
          have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hneB := (Finset.mem_filter.mp hj).2
          have h1' : syracuseVal (syracuseIter j n₀) = 1 := (hval j hj_lt).resolve_right hneB
          rw [h1']; simp [q]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hcR : (((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B)).card : ℝ) =
          (k : ℝ) - (cB : ℝ) := by
        have : ((cB + ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B)).card : ℕ) : ℝ) =
            (k : ℝ) := by exact_mod_cast hcard
        push_cast at this; linarith
      rw [hcR]
    have hl1 : Real.log (1 / p₀) = -Real.log p₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (1 / (1 - p₀)) = -Real.log (1 - p₀) := by rw [one_div, Real.log_inv]
    rw [← hsplit, h1, h2, hl1, hl2]
    field_simp [(Nat.cast_pos.mpr hk).ne']; ring
  have hent : Real.log (k : ℝ) ≤ 0 + (r : ℝ) * H₁ := by
    rw [hsum_log] at hcross
    have hlog_le : Real.log (1 / (1 - p₀)) ≤ Real.log (1 / p₀) :=
      Real.log_le_log (by dsimp only [p₀]; norm_num) (by dsimp only [p₀]; norm_num)
    have hle : ((cB : ℝ) / (k : ℝ)) * Real.log (1 / p₀) + (1 - (cB : ℝ) / (k : ℝ)) * Real.log (1 / (1 - p₀)) ≤ H₁ := by
      dsimp only [H₁]; nlinarith
    rw [zero_add]
    exact le_trans hcross (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r))
  exact hK_max hn hodd hk hcyc hr1 hge hamp hent

/-- **Track 2.5(a) — Post-PNT Infinite-Alphabet `{1} ∪ [B, ∞)` Finiteness (`B ≥ 61 → B ≥ 32`!)**:
using the 1-parameter geometric tilt `lam = 207 / 250 = 0.828`, proves effective finiteness
for EVERY `C₀ ≥ 1` and EVERY `B ≥ 32` (strictly stronger than `B ≥ 33`!). -/
theorem record_pnt_syracuse_cycle_ge32_tail_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 32 ≤ B) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ B ≤ syracuseVal (syracuseIter j n₀)) →
      k ≤ K_max := by
  set lam : ℝ := 207 / 250
  set Z : ℝ := 1 + lam ^ (31 : ℕ) / (1 - lam)
  have hZ_pos : 0 < Z := by dsimp only [Z, lam]; positivity
  set H₁ : ℝ := Real.log Z + (584965 / 1000000 : ℝ) * Real.log (1 / lam)
  have hH₁_nn : 0 ≤ H₁ := by
    have hZ1 : 1 ≤ Z := by dsimp only [Z, lam]; norm_num
    have hlZ : 0 ≤ Real.log Z := Real.log_nonneg hZ1
    have hll : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by dsimp only [lam]; norm_num)
    dsimp only [H₁]; positivity
  have hH₁_ub : H₁ < 128 / 1000 := by
    have hlogZ : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZ_pos
    have hZ_sub : Z - 1 ≤ 168 / 10000 := by dsimp only [Z, lam]; norm_num
    have hlog_lam : Real.log (1 / lam) ≤ 5 * Real.log 2 - 3 * Real.log 3 + 126 / 6624 := by
      have hfac : 1 / lam = ((2 : ℝ) ^ 5 / (3 : ℝ) ^ 3) * (6750 / 6624 : ℝ) := by dsimp only [lam]; norm_num
      rw [hfac, Real.log_mul (by positivity) (by norm_num),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6750 / 6624)
      linarith
    have h2 := log2_lt_693148_rec; have h3 := log3_gt_1098612_rec
    have hlog_lam_ub : Real.log (1 / lam) ≤ 189 / 1000 := by linarith
    have hlogZ_ub : Real.log Z ≤ 168 / 10000 := le_trans hlogZ hZ_sub
    calc H₁ = Real.log Z + (584965 / 1000000 : ℝ) * Real.log (1 / lam) := rfl
      _ ≤ 168 / 10000 + (584965 / 1000000 : ℝ) * (189 / 1000) :=
          add_le_add hlogZ_ub (mul_le_mul_of_nonneg_left hlog_lam_ub (by norm_num))
      _ < 128 / 1000 := by norm_num
  have hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839 := by linarith [log3_gt_1098612_rec]
  rcases k_le_of_log_k_le_linear_r_739 (B₀ := 0) hC₀ hH₁_nn hH₁_lt with ⟨K_max, hK_max⟩
  refine ⟨K_max, fun {n₀ k} hn hodd hk hcyc hprim hamp hval => ?_⟩
  rcases exists_critical_three_adic_scale_rec hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  let q : ℕ → ℝ := fun a => if a = 1 then 1 / Z else if 32 ≤ a then lam ^ (a - 1) / Z else 0
  set A := syrCycleValAlphabet n₀ k
  have hq_pos : ∀ a ∈ A, 0 < q a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases hval j (Finset.mem_range.mp hj) with h1 | hB'
    · rw [h1]; simp only [q, ↓reduceIte]; positivity
    · have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := by omega
      have h32 : 32 ≤ syracuseVal (syracuseIter j n₀) := by omega
      simp only [q, hne1, ↓reduceIte, h32]; dsimp only [lam]; positivity
  have hq_sum : ∑ a ∈ A, q a ≤ 1 := by
    set M : ℕ := A.sup id + 1
    have hsub : A ⊆ insert 1 ((Finset.range M).filter (fun a => 32 ≤ a)) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rcases hval j (Finset.mem_range.mp hj) with h1 | hB'
      · rw [h1]; exact Finset.mem_insert_self 1 _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩)
        have hle : syracuseVal (syracuseIter j n₀) ≤ A.sup id := Finset.le_sup (f := id) ha
        omega
    have hnn : ∀ a ∈ insert 1 ((Finset.range M).filter (fun a => 32 ≤ a)), 0 ≤ q a := by
      intro a _; dsimp only [q, lam]; split_ifs <;> positivity
    have h1notmem : (1 : ℕ) ∉ (Finset.range M).filter (fun a => 32 ≤ a) := by simp
    have htail : ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), q a ≤ lam ^ (31 : ℕ) / (1 - lam) / Z := by
      have heq : ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), q a =
          (∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), lam ^ (a - 1)) / Z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha32 : 32 ≤ a := (Finset.mem_filter.mp ha).2
        have hne1 : a ≠ 1 := by omega
        simp only [q, hne1, ↓reduceIte, ha32]
      rw [heq]; refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      have hshift : ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), lam ^ (a - 1) =
          ∑ t ∈ ((Finset.range M).filter (fun a => 32 ≤ a)).image (fun a => a - 32), lam ^ (31 + t) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have ha32 : 32 ≤ a := (Finset.mem_filter.mp ha).2
          congr 1; omega
        · intro a ha b hb hab
          have ha32 := (Finset.mem_filter.mp ha).2
          have hb32 := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
      rw [hshift]
      have hsub_rng : ((Finset.range M).filter (fun a => 32 ≤ a)).image (fun a => a - 32) ⊆ Finset.range M := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
        have haM := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; exact Finset.mem_range.mpr (by omega)
      have hle_full : ∑ t ∈ ((Finset.range M).filter (fun a => 32 ≤ a)).image (fun a => a - 32), lam ^ (31 + t) ≤
          ∑ t ∈ Finset.range M, lam ^ (31 + t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by dsimp only [lam]; positivity
      have hgeom : ∑ t ∈ Finset.range M, lam ^ (31 + t) ≤ lam ^ (31 : ℕ) / (1 - lam) := by
        have hfac : ∑ t ∈ Finset.range M, lam ^ (31 + t) = lam ^ (31 : ℕ) * ∑ t ∈ Finset.range M, lam ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => pow_add lam 31 t
        rw [hfac, div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [lam]; positivity)
        have hgs := geom_sum_mul lam M
        have hmul : (∑ t ∈ Finset.range M, lam ^ t) * (1 - lam) = 1 - lam ^ M := by linarith
        rw [le_div_iff₀ (by dsimp only [lam]; norm_num)]
        have : 0 ≤ lam ^ M := by dsimp only [lam]; positivity
        linarith
      exact le_trans hle_full hgeom
    calc ∑ a ∈ A, q a
        ≤ ∑ a ∈ insert 1 ((Finset.range M).filter (fun a => 32 ≤ a)), q a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hnn a ha
      _ = (1 : ℝ) / Z + ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), q a := by
          rw [Finset.sum_insert h1notmem]; simp [q]
      _ ≤ (1 : ℝ) / Z + lam ^ (31 : ℕ) / (1 - lam) / Z := by linarith
      _ = 1 := by
          rw [← add_div]
          have hZeq : (1 : ℝ) + lam ^ (31 : ℕ) / (1 - lam) = Z := rfl
          rw [hZeq, div_self hZ_pos.ne']
  have hcross := syracuse_cycle_log_k_le_r_mul_cross_entropy hodd hk hcyc hprim hlt
    (fun j hj => hq_pos _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)) hq_sum
  have hpt_log : ∀ j < k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      -Real.log Z - ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) * Real.log (1 / lam) := by
    intro j hj
    rcases hval j hj with h1 | hB'
    · rw [h1]; simp [q, one_div, Real.log_inv]
    · have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := by omega
      have h32 : 32 ≤ syracuseVal (syracuseIter j n₀) := by omega
      simp only [q, hne1, ↓reduceIte, h32]
      rw [Real.log_div (by dsimp only [lam]; positivity) hZ_pos.ne', Real.log_pow, one_div, Real.log_inv]
      have hsub : ((syracuseVal (syracuseIter j n₀) - 1 : ℕ) : ℝ) = (syracuseVal (syracuseIter j n₀) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub]; ring
  have hsum_log : -((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      Real.log Z + ((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * Real.log (1 / lam) := by
    have hcongr : ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
        ∑ j ∈ Finset.range k, (-Real.log Z - ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) * Real.log (1 / lam)) :=
      Finset.sum_congr rfl fun j hj => hpt_log j (Finset.mem_range.mp hj)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hSsum : (∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) : ℝ)) = (syracuseExpSum k n₀ : ℝ) := by
      rw [syracuseExpSum_eq_sum]; push_cast; rfl
    rw [hSsum]; field_simp [(Nat.cast_pos.mpr hk).ne']; ring
  have hent : Real.log (k : ℝ) ≤ 0 + (r : ℝ) * H₁ := by
    rw [hsum_log] at hcross
    have hSk := syracuseExpSum_div_k_sub_one_le hn hodd hk hcyc
    have hlam_nn : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by dsimp only [lam]; norm_num)
    have hle : Real.log Z + ((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * Real.log (1 / lam) ≤ H₁ := by
      dsimp only [H₁]; nlinarith
    rw [zero_add]
    exact le_trans hcross (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r))
  exact hK_max hn hodd hk hcyc hr1 hge hamp hent

/-- **Track 2.5(b) — Corollary for `B ≥ 33`**. -/
theorem record_pnt_syracuse_cycle_ge33_tail_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 33 ≤ B) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ B ≤ syracuseVal (syracuseIter j n₀)) →
      k ≤ K_max :=
  record_pnt_syracuse_cycle_ge32_tail_finite hC₀ (by omega)

/-- **Track 2.6 — Post-PNT Sticky `{1, 2}` Cycles (`R / k ≤ 0.0073 → R / k ≤ 0.014`, `2 * R / k ≤ 28 / 1000`)**:
for EVERY constant amplitude `C₀ ≥ 1`, there are only finitely many primitive nontrivial `{1, 2}`-cycles
with `n_max ≤ C₀ * n_min` and transition density `syrCycleTransitionCount n₀ k ≤ (28 / 1000) * k`! -/
theorem record_pnt_syracuse_cycle_sticky_binary_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2) →
      (syrCycleTransitionCount n₀ k : ℝ) ≤ (28 / 1000 : ℝ) * (k : ℝ) →
      k ≤ K_max := by
  set q₀ : ℝ := 28 / 1000
  set H₁ : ℝ := q₀ * Real.log (1 / q₀) + (1 - q₀) * Real.log (1 / (1 - q₀))
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, q₀]
    have h1 : 0 ≤ Real.log (1 / (28 / 1000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (28 / 1000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  have hH₁_ub : H₁ < 129 / 1000 := by
    dsimp only [H₁, q₀]
    have hlog_q : Real.log (1 / (28 / 1000 : ℝ)) < 2 * Real.log 2 + 2 * Real.log 3 := by
      have hp : (1 : ℝ) / (28 / 1000 : ℝ) < (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith
    have hlog_1mq : Real.log (1 / (1 - (28 / 1000 : ℝ))) ≤ 1 / (1 - (28 / 1000 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 := log2_lt_693148_rec; have h3 := log3_lt_1098613_rec
    linarith
  have hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839 := by linarith [log3_gt_1098612_rec]
  rcases k_le_of_log_k_le_linear_r_739 (B₀ := Real.log 2) hC₀ hH₁_nn hH₁_lt with ⟨K_max, hK_max⟩
  refine ⟨K_max, fun {n₀ k} hn hodd hk hcyc hprim hamp h12 htrans => ?_⟩
  rcases exists_critical_three_adic_scale_rec hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  let π : ℕ → ℝ := fun _ => (1 : ℝ) / 2
  let P : ℕ → ℕ → ℝ := fun a b => if a = b then 1 - q₀ else q₀
  have hA_sub : syrCycleValAlphabet n₀ k ⊆ {1, 2} := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases h12 j (Finset.mem_range.mp hj) with h1 | h2 <;> simp [*]
  have hπ_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 < π a := fun _ _ => by norm_num [π]
  have hπ_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ 1 := by
    calc ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ ∑ a ∈ ({1, 2} : Finset ℕ), π a :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by norm_num [π]
      _ = 1 := by rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num [π]
  have hP_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, ∀ b ∈ syrCycleValAlphabet n₀ k, 0 < P a b := by
    intro a _ b _; dsimp only [P, q₀]; split_ifs <;> norm_num
  have hP_sum : ∀ a ∈ syrCycleValAlphabet n₀ k, ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ 1 := by
    intro a ha
    have ha12 : a = 1 ∨ a = 2 := by
      have := hA_sub ha; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
    calc ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ ∑ b ∈ ({1, 2} : Finset ℕ), P a b :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by dsimp only [P, q₀]; split_ifs <;> norm_num
      _ = 1 := by rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; rcases ha12 with rfl | rfl <;> simp [P]
  have hmk := syracuse_cycle_log_k_le_markov_cross_entropy hodd hk hcyc hprim hr1 hlt hπ_pos hπ_sum hP_pos hP_sum
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hπ_term : -((1 : ℝ) / (k : ℝ)) *
      (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) = Real.log 2 := by
    simp only [π, Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, Real.log_inv]
    field_simp [hk_pos.ne']
  set T := syrCycleTransitionCount n₀ k
  have hP_term : -((1 : ℝ) / (k : ℝ)) *
      (∑ j ∈ Finset.range k,
        Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀)))) =
      ((T : ℝ) / (k : ℝ)) * Real.log (1 / q₀) + (1 - (T : ℝ) / (k : ℝ)) * Real.log (1 / (1 - q₀)) := by
    set Q := fun j => syracuseVal (syracuseIter j n₀) ≠ syracuseVal (syracuseIter (j + 1) n₀)
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) Q
      (fun j => Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))))
    have h1 : ∑ j ∈ (Finset.range k).filter Q,
        Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
        (T : ℝ) * Real.log q₀ := by
      have hc : ∑ j ∈ (Finset.range k).filter Q,
          Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
          ∑ _ ∈ (Finset.range k).filter Q, Real.log q₀ :=
        Finset.sum_congr rfl fun j hj => by
          have hne : syracuseVal (syracuseIter j n₀) ≠ syracuseVal (syracuseIter (j + 1) n₀) :=
            (Finset.mem_filter.mp hj).2
          simp [P, hne]
      rw [hc, Finset.sum_const, nsmul_eq_mul]; rfl
    have hcard : T + ((Finset.range k).filter (fun j => ¬ Q j)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k) Q (fun _ => (1 : ℕ))
      simpa [T, syrCycleTransitionCount, Q] using this
    have h2 : ∑ j ∈ (Finset.range k).filter (fun j => ¬ Q j),
        Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
        ((k : ℝ) - (T : ℝ)) * Real.log (1 - q₀) := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => ¬ Q j),
          Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => ¬ Q j), Real.log (1 - q₀) :=
        Finset.sum_congr rfl fun j hj => by
          have heq := not_not.mp (Finset.mem_filter.mp hj).2; simp [P, heq]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hcR : (((Finset.range k).filter (fun j => ¬ Q j)).card : ℝ) = (k : ℝ) - (T : ℝ) := by
        have : ((T + ((Finset.range k).filter (fun j => ¬ Q j)).card : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hcard
        push_cast at this; linarith
      rw [hcR]
    have hl1 : Real.log (1 / q₀) = -Real.log q₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (1 / (1 - q₀)) = -Real.log (1 - q₀) := by rw [one_div, Real.log_inv]
    rw [← hsplit, h1, h2, hl1, hl2]; field_simp [hk_pos.ne']; ring
  rw [hπ_term, hP_term] at hmk
  have hT_le : (T : ℝ) / (k : ℝ) ≤ q₀ := (div_le_iff₀ hk_pos).mpr htrans
  have hlog_lt : Real.log (1 / (1 - q₀)) ≤ Real.log (1 / q₀) :=
    Real.log_le_log (by dsimp only [q₀]; norm_num) (by dsimp only [q₀]; norm_num)
  have hent : Real.log (k : ℝ) ≤ Real.log 2 + (r : ℝ) * H₁ := by
    have hmono : ((T : ℝ) / (k : ℝ)) * Real.log (1 / q₀) + (1 - (T : ℝ) / (k : ℝ)) * Real.log (1 / (1 - q₀)) ≤ H₁ := by
      dsimp only [H₁]; nlinarith
    have hr_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
    have h1 := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (r - 1))
    have h2 := mul_le_mul_of_nonneg_right hr_le hH₁_nn
    linarith
  exact hK_max hn hodd hk hcyc hr1 hge hamp hent

/-- **Track 2.7 — Post-PNT Polynomial Stopping-Time Equality Criterion (`10 / 143 → 100 / 839`)**:
there exists `c₀ > 0` such that for EVERY `n ≥ 2` with `HasFiniteCoeffStoppingTime n`, if
`(coeffStoppingTime n : ℝ) ≤ c₀ * (n : ℝ) ^ ((100 : ℝ) / 839)`, then
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`! -/
theorem record_pnt_exists_poly_criterion_stoppingTime_eq :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      HasFiniteCoeffStoppingTime n → coeffStoppingTime n = k →
      (k : ℝ) ≤ c₀ * (n : ℝ) ^ ((100 : ℝ) / 839) →
      HasFiniteStoppingTime n ∧ stoppingTime n = k := by
  rcases record_pnt_rhin_log2_log3_739 with ⟨c, hc, hRhin⟩
  let c₀ : ℝ := (3 * c / 2) ^ ((100 : ℝ) / 839)
  refine ⟨c₀, by positivity, fun n hn k hc_fin hck hpoly => ?_⟩
  suffices h : HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n from ⟨h.1, h.2.trans hck⟩
  by_cases heven : n % 2 = 0
  · rcases stoppingTime_eq_one_of_even hn heven with ⟨hfin, _, hst, hcst⟩
    exact ⟨hfin, by rw [hst, hcst]⟩
  · have hodd : n % 2 = 1 := by omega
    rw [stoppingTime_eq_coeffStoppingTime_iff hc_fin]
    set k0 := coeffStoppingTime n
    set m := compOddCount k0 n
    have hk1 : 1 ≤ k0 := coeffStoppingTime_pos hc_fin
    have hm1 : 1 ≤ m := by
      cases hk0 : k0 with
      | zero => omega
      | succ k' => simp [m, hk0, compOddCount, hodd]
    have hpow : 3 ^ m < 2 ^ k0 := pow_three_lt_pow_two_coeffStoppingTime hc_fin
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    -- From `hRhin m k0`, `(2 : ℝ)^k0 - (3 : ℝ)^m > c * 3^m * m^(-739/100)` via `e^x - 1 > x`!
    have hdiff_gt : c * (3 : ℝ) ^ m * (m : ℝ) ^ (-(739 / 100 : ℝ)) < (2 : ℝ) ^ k0 - (3 : ℝ) ^ m := by
      have hgap_pos : 0 < (k0 : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
        have hR : (3 : ℝ) ^ m < (2 : ℝ) ^ k0 := by exact_mod_cast hpow
        have hlog := Real.log_lt_log (by positivity) hR
        rw [Real.log_pow, Real.log_pow] at hlog; linarith
      have hlow := hRhin m k0 hm1 hk1
      rw [abs_of_pos hgap_pos] at hlow
      have hexp_eq : Real.exp ((k0 : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) = (2 : ℝ) ^ k0 / (3 : ℝ) ^ m := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      have hgt_x : (k0 : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < (2 : ℝ) ^ k0 / (3 : ℝ) ^ m - 1 := by
        have hlt := Real.add_one_lt_exp hgap_pos.ne'
        rw [hexp_eq] at hlt; linarith
      have h1 : c * (m : ℝ) ^ (-(739 / 100 : ℝ)) < (2 : ℝ) ^ k0 / (3 : ℝ) ^ m - 1 := lt_of_le_of_lt hlow hgt_x
      have h2 := mul_lt_mul_of_pos_right h1 h3m_pos
      rw [sub_mul, div_mul_cancel₀ _ h3m_pos.ne', one_mul] at h2
      linarith
    have hm_le_poly : (m : ℝ) ≤ c₀ * (n : ℝ) ^ ((100 : ℝ) / 839) := by
      have hmk : (m : ℝ) ≤ (k0 : ℝ) := Nat.cast_le.mpr (compOddCount_le k0 n)
      exact le_trans hmk (by rwa [hck])
    have hpow839 : (m : ℝ) ^ ((839 : ℝ) / 100) ≤ (3 * c / 2) * (n : ℝ) := by
      have h1 := Real.rpow_le_rpow hm_pos.le hm_le_poly (by norm_num : (0 : ℝ) ≤ 839 / 100)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        show ((100 : ℝ) / 839) * (839 / 100) = 1 by norm_num, Real.rpow_one] at h1
      have hc0_pow : c₀ ^ ((839 : ℝ) / 100) = 3 * c / 2 := by
        dsimp only [c₀]
        rw [← Real.rpow_mul (by positivity), show ((100 : ℝ) / 839) * (839 / 100) = 1 by norm_num, Real.rpow_one]
      rwa [hc0_pow] at h1
    have hm_split : (m : ℝ) = (m : ℝ) ^ ((839 : ℝ) / 100) * (m : ℝ) ^ (-(739 / 100 : ℝ)) := by
      rw [← Real.rpow_add hm_pos, show (839 : ℝ) / 100 + -(739 / 100 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hconst_le : (compConst k0 n : ℝ) ≤ ((m : ℝ) / 3) * (3 : ℝ) ^ m := by
      have hR : (3 : ℝ) * (compConst k0 n : ℝ) ≤ (m : ℝ) * (3 : ℝ) ^ m := by
        exact_mod_cast three_mul_compConst_le_of_coeffStoppingTime hc_fin
      linarith
    have hmid : ((m : ℝ) / 3) * (3 : ℝ) ^ m ≤
        (n : ℝ) * (c * (3 : ℝ) ^ m * (m : ℝ) ^ (-(739 / 100 : ℝ))) := by
      have h1 : (m : ℝ) / 3 ≤ (n : ℝ) * (c * (m : ℝ) ^ (-(739 / 100 : ℝ))) := by
        have h2 := mul_le_mul_of_nonneg_right hpow839 (Real.rpow_nonneg hm_pos.le (-(739 / 100 : ℝ)))
        rw [← hm_split] at h2
        have : (3 * c / 2) * (n : ℝ) * (m : ℝ) ^ (-(739 / 100 : ℝ)) ≤
            3 * ((n : ℝ) * (c * (m : ℝ) ^ (-(739 / 100 : ℝ)))) := by
          have : 0 ≤ (n : ℝ) * (c * (m : ℝ) ^ (-(739 / 100 : ℝ))) := by positivity
          linarith
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h3m_pos.le
      linarith
    have hstrict : (compConst k0 n : ℝ) < (n : ℝ) * ((2 : ℝ) ^ k0 - (3 : ℝ) ^ m) :=
      lt_of_le_of_lt (le_trans hconst_le hmid) (mul_lt_mul_of_pos_left hdiff_gt hn_pos)
    have hcast : ((n * (2 ^ k0 - 3 ^ m) : ℕ) : ℝ) = (n : ℝ) * ((2 : ℝ) ^ k0 - (3 : ℝ) ^ m) := by
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hpow)]; push_cast; rfl
    rw [← hcast] at hstrict
    exact Nat.cast_lt.mp hstrict

end Track2PostPNTUpgrades

end
