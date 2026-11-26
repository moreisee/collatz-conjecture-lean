module

public import Collatz.ChebyshevLcm
public import Collatz.NearSturmianCycles
public import Collatz.RhinIntegral

/-!
# Unconditional Effective Rhin-Type Measure for `{1, log 2, log 3}` and Collatz Cycle Theorems

This module combines the unconditional elementary Chebyshev-30 LCM bound
`chebyshev30_lcm_le_exp` (`Collatz/ChebyshevLcm.lean`) with the elementary real-variable
asymmetric `(6, 7, 4; 7)` simultaneous integral engine (`Collatz/RhinIntegral.lean`) to export
**100% unconditional** effective Diophantine measures and Collatz cycle non-existence theorems
(zero Prime Number Theorem, zero complex contour integrals, zero measure theory, zero extra
hypotheses):

1. **`rhin_linear_form_log2_log3`**:
   For all `k ≥ 1, S ≥ 1`,
   `(10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`.
2. **`rhin_linear_independence_1_log2_log3`**:
   For all integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
   `(10 : ℝ) ^ (-37 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`.
3. **`rhinLogBoundNat_unconditional : RhinLogBoundNat`** and **`two_pow_sub_three_pow_poly_lower`**:
   Unconditional discharge of `RhinLogBoundNat` and effective polynomial lower bound
   `(10 : ℝ) ^ (-13 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(133 / 10 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k`.
4. **`no_nontrivial_cycle_amplitude_le_202`**:
   **100% unconditional complete non-existence (`False`) strictly above amplitude 2** —
   no nontrivial positive odd Syracuse cycle of any period `k` or wave count `m` satisfies
   `50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k` (`n_max ≤ 2.02 * n_min`).
5. **`syracuse_cycle_period_poly_lower`**:
   **100% unconditional universal polynomial cycle-period lower bound** —
   every nontrivial positive odd Syracuse cycle satisfies
   `(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (k : ℝ)`.
6. **Additional 100% Unconditional Discharges**:
   - `no_mSpaced_cycle_unconditional` (all `m`-spaced Sturmian cycles for every `m ≥ 1`)
   - `syracuse_cycle_level3_finite_unconditional`
-/

@[expose] public section

section UnconditionalRhinLog23

private theorem hLcm_chebyshev30 :
    ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N) :=
  chebyshev30_lcm_le_exp

/-- **Theorem 1 (100% Unconditional Effective Rhin Measure for `|S log 2 - k log 3|`)**:
for ALL `k ≥ 1, S ≥ 1`,
`(10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem rhin_linear_form_log2_log3 (k S : ℕ) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  rhin_linear_form_log2_log3_of_lcm hLcm_chebyshev30 k S hk hS

/-- **Theorem 2 (100% Unconditional Linear Independence Measure for `{1, log 2, log 3}`)**:
for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`(10 : ℝ) ^ (-37 : ℤ) * H ^ (-(133 / 10 : ℝ)) ≤ |u0 + u1 * Real.log 2 + u2 * Real.log 3|`
where `H = max |u1| |u2|`. -/
theorem rhin_linear_independence_1_log2_log3 (u0 u1 u2 : ℤ) (h12 : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-37 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  rhin_linear_independence_1_log2_log3_of_lcm hLcm_chebyshev30 u0 u1 u2 h12

/-- **Theorem 3a (100% Unconditional Discharge of `RhinLogBoundNat`)**. -/
theorem rhinLogBoundNat_unconditional : RhinLogBoundNat :=
  rhinLogBoundNat_of_lcm hLcm_chebyshev30

/-- **Theorem 3b (100% Unconditional Polynomial Lower Bound on `2^S - 3^k`)**:
for ALL `k ≥ 1` and `3^k < 2^S`,
`(10 : ℝ) ^ (-13 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(133 / 10 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k`. -/
theorem two_pow_sub_three_pow_poly_lower (k S : ℕ) (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    (10 : ℝ) ^ (-13 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(133 / 10 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k :=
  two_pow_sub_three_pow_poly_lower_of_lcm hLcm_chebyshev30 k S hk hpow

/-- **Theorem 4 (100% Unconditional Complete Non-Existence Strictly Above Amplitude 2 — Level-3 `n_max ≤ 2.02 * n_min`)**:
NO nontrivial positive odd Syracuse cycle (of any period `k` and any wave count `m`) satisfies
`50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k`! -/
theorem no_nontrivial_cycle_amplitude_le_202 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_202_of_lcm hLcm_chebyshev30 hn hodd hk hcyc hamp

/-- **Theorem 5 (100% Unconditional Universal Polynomial Cycle-Period Lower Bound)**:
EVERY nontrivial positive odd Syracuse cycle satisfies
`(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (k : ℝ)`. -/
theorem syracuse_cycle_period_poly_lower {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (k : ℝ) :=
  syracuse_cycle_period_poly_lower_of_lcm hLcm_chebyshev30 hn hodd hk hcyc

/-- **Unconditional Elimination of All `m`-Spaced Sturmian Syracuse Cycles (`m ≥ 1`)**. -/
theorem no_mSpaced_cycle_unconditional {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) : False :=
  no_mSpaced_cycle_of_rhin rhinLogBoundNat_unconditional hcyc

/-- **Unconditional Effective Finiteness Corollary (`CycleAmplitudeComplexity`)**. -/
theorem syracuse_cycle_level3_finite_unconditional :
    ∃ K : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k → k ≤ K :=
  syracuse_cycle_level3_finite_of_rhin rhinLogBoundNat_unconditional

end UnconditionalRhinLog23

end
