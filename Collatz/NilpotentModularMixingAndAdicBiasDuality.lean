module

public import Collatz.Core
public import Collatz.LogDensity
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nilpotent Modular Mixing and `a`-Adic vs. Prime Bias Duality

This standalone module formalizes the `[EJ1]` and `[EK1]` finite-time rank-1 nilpotent mixing
phenomena for Syracuse Markov kernels on `(ℤ / 2^K ℤ)^× × (ℤ / a^M ℤ)^×`, exact rational
stationary bias laws on `3^M` and `5^M`, and the sharp dichotomy with prime-to-`6` `ℤ / p ℤ`
doubly-stochastic non-nilpotent Syracuse dynamics:

1. **Part 1 — General `M`-Step `a^M`-Memory Annihilation & `(ℤ / 2^K ℤ)^×` Collapse**:
   - `syrStepMod` and `syrWordMod` model Syracuse transitions on `ZMod (a ^ M)` for any odd `a`,
     modulus power `M`, and affine shift `s : ℤ`.
   - `syrWordMod_indep_of_le_length`: every valuation word `vs` of length `M ≤ vs.length` annihilates
     all dependence on the initial residue in `ZMod (a ^ M)` (`(a : ZMod (a ^ M)) ^ vs.length = 0`).
   - Explicit rational bit-memory kernels `dyadicBitKer` collapse identically to the uniform
     `1 / 2 ^ (K - 1)` rank-1 matrix in `K - 1` steps for `K = 2, 3, 4, 5`, making every
     non-principal eigenvalue `0`.
   - Coupled joint chains `jointBitModKer K M` on `(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^×` collapse to
     exact rank-1 product stationary distributions `unif_{2^K} ⊗ π_{3^M}` in `t_mix = K + M - 1`
     steps, verified for `(K, M) ∈ {(2, 1), (3, 1), (4, 1), (2, 2)}` (`16 × 16` at `(4, 1)` and
     `12 × 12` at `(2, 2)`).

2. **Part 2 — Exact `3^M` and `5^M` Stationary Measure Formulas**:
   - Finite prefix sums `∑_{k < N} 2^{-(d*k + j)}` equal `(2^{d-j}/(2^d - 1)) * (1 - 2^{-d*N})`
     and converge to `geomCosetWeight d j = 2^{d-j} / (2^d - 1)` as `N → ∞`.
   - Exact rational stationary vectors and kernel-invariance (`π P = π`) for:
     * `3x + 1 mod 3` (`denom = 3`, `{1: 1/3, 2: 2/3}`, `2×` bias),
     * `3x + 1 mod 9` (`denom = 63`, `{1: 8, 2: 16, 4: 11, 5: 4, 7: 2, 8: 22} / 63`, `11×` bias),
     * `3x + 1 mod 27` (`denom = 262143`, min `25 ↦ 1598`, max `26 ↦ 46570`, `> 29×` bias),
     * `5x + 1 mod 5` (`denom = 15`, `{1: 1, 2: 2, 3: 8, 4: 4} / 15`, `8×` bias),
     * `5x + 1 mod 25` (`denom = 1048575`, min `11 ↦ 2206`, max `8 ↦ 282368`, exact `128×` bias).

3. **Part 3 — Prime-to-`6` `ℤ / p ℤ` Doubly-Stochastic & Non-Nilpotent Spectrum**:
   - `syrModPrimeP` defines exact rational `3x + 1` geometric kernels on `ℤ / 5ℤ` (`denom = 15`)
     and `ℤ / 7ℤ` (`denom = 7`).
   - Both `p = 5` and `p = 7` are proved both row-stochastic and column-stochastic (doubly
     stochastic), preserving the zero-bias uniform measure `1 / p` (`1×`).
   - Exact centered traces `Tr((P_5 - J_5 / 5)^2) = 244 / 225 > 0` and
     `Tr((P_7 - J_7 / 7)^2) = 16 / 49 > 0`, together with explicit IVT polynomial eigenvectors in
     `1^⊥`, establish `(P_p - J_p / p)^k ≠ 0` for all `k : ℕ` (strict non-nilpotency) and genuine
     non-principal real eigenvalues `|λ₂(5)| > 7 / 10` (`-1 ≤ λ₂ < -0.70`) and
     `|λ₂(7)| > 52 / 100` (`0.52 < λ₂ ≤ 1`).

4. **Part 4 — Master Capstone**: `nilpotent_modular_mixing_and_adic_bias_duality_master`.
-/

@[expose] public section

namespace Collatz

namespace NilpotentModularMixingAndAdicBiasDuality

/-! ## Shared Integer-Scaled Matrix Infrastructure -/

/-- Exact integer matrix multiplication on `Fin n → Fin n → ℤ`. -/
def intMatMul {n : ℕ} (A B : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Exact integer matrix power on `Fin n → Fin n → ℤ`. -/
def intMatPow {n : ℕ} (A : Fin n → Fin n → ℤ) : ℕ → Fin n → Fin n → ℤ
  | 0 => fun i j => if i = j then 1 else 0
  | t + 1 => intMatMul (intMatPow A t) A

/-- Rational matrix obtained by dividing every integer entry by `d`. -/
def scaledIntMat {n : ℕ} (d : ℤ) (A : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (A i j : ℚ) / (d : ℚ)

/-- Uniform constant `1 / n` rank-1 matrix on `Fin n`. -/
def unifRankOneMat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun _ _ => 1 / (n : ℚ)

/-- Lift a rational matrix entrywise to `ℝ`. -/
def matRatToReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (M i j : ℝ)

/-- Modular power `b ^ e % m` computed with bounded intermediate residues. -/
def powModNat (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 => (b * powModNat b e m) % m

theorem powModNat_eq (b e m : ℕ) : powModNat b e m = b ^ e % m := by
  induction e with
  | zero => simp [powModNat]
  | succ e ih =>
    simp [powModNat, pow_succ, mul_comm, ih, Nat.mul_mod]

theorem scaledIntMat_one {n : ℕ} {d : ℤ} (_hd : d ≠ 0) :
    scaledIntMat d (fun i j : Fin n => if i = j then (1 : ℤ) else 0) =
      Matrix.of (fun i j => if i = j then (1 : ℚ) / (d : ℚ) else 0) := by
  ext i j
  by_cases h : i = j <;> simp [scaledIntMat, h]

theorem scaledIntMat_mul {n : ℕ} {d₁ d₂ : ℤ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (A B : Fin n → Fin n → ℤ) :
    scaledIntMat d₁ A * scaledIntMat d₂ B = scaledIntMat (d₁ * d₂) (intMatMul A B) := by
  have hd₁q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁
  have hd₂q : (d₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₂
  ext i j
  simp only [Matrix.mul_apply, scaledIntMat, Matrix.of_apply, intMatMul]
  have hterm :
      (∑ k : Fin n, ((A i k : ℚ) / (d₁ : ℚ)) * ((B k j : ℚ) / (d₂ : ℚ))) =
        (∑ k : Fin n, ((A i k * B k j : ℤ) : ℚ)) / ((d₁ : ℚ) * (d₂ : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    field_simp
  rw [hterm]
  push_cast
  rfl

theorem scaledIntMat_pow {n : ℕ} {d : ℤ} (hd : d ≠ 0)
    (A : Fin n → Fin n → ℤ) (t : ℕ) :
    (scaledIntMat d A) ^ t = scaledIntMat (d ^ t) (intMatPow A t) := by
  induction t with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [scaledIntMat, intMatPow, h]
  | succ t ih =>
    rw [pow_succ, ih, scaledIntMat_mul (pow_ne_zero t hd) hd]
    simp [intMatPow, pow_succ]

theorem scaledIntMat_rowSum {n : ℕ} {d : ℤ} (hd : d ≠ 0)
    (A : Fin n → Fin n → ℤ) (hrow : ∀ i : Fin n, ∑ j : Fin n, A i j = d) :
    ∀ i : Fin n, ∑ j : Fin n, scaledIntMat d A i j = 1 := by
  intro i
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  simp only [scaledIntMat, Matrix.of_apply, ← Finset.sum_div]
  have hcast : (∑ j : Fin n, (A i j : ℚ)) = (d : ℚ) := by
    exact_mod_cast hrow i
  rw [hcast, div_self hdq]

theorem scaledIntMat_colSum {n : ℕ} {d : ℤ} (hd : d ≠ 0)
    (A : Fin n → Fin n → ℤ) (hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = d) :
    ∀ j : Fin n, ∑ i : Fin n, scaledIntMat d A i j = 1 := by
  intro j
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  simp only [scaledIntMat, Matrix.of_apply, ← Finset.sum_div]
  have hcast : (∑ i : Fin n, (A i j : ℚ)) = (d : ℚ) := by
    exact_mod_cast hcol j
  rw [hcast, div_self hdq]

theorem vecMul_scaledIntMat {n : ℕ} {dπ dA : ℤ} (hdπ : dπ ≠ 0) (hdA : dA ≠ 0)
    (w : Fin n → ℤ) (A : Fin n → Fin n → ℤ)
    (hinv : ∀ j : Fin n, ∑ i : Fin n, w i * A i j = dA * w j) :
    Matrix.vecMul (fun i => (w i : ℚ) / (dπ : ℚ)) (scaledIntMat dA A) =
      fun j => (w j : ℚ) / (dπ : ℚ) := by
  have hdπq : (dπ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdπ
  have hdAq : (dA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdA
  ext j
  simp only [Matrix.vecMul, dotProduct, scaledIntMat, Matrix.of_apply]
  have hterm :
      (∑ i : Fin n, ((w i : ℚ) / (dπ : ℚ)) * ((A i j : ℚ) / (dA : ℚ))) =
        (∑ i : Fin n, ((w i * A i j : ℤ) : ℚ)) / ((dπ : ℚ) * (dA : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  have hcast : (∑ i : Fin n, ((w i * A i j : ℤ) : ℚ)) = (dA : ℚ) * (w j : ℚ) := by
    exact_mod_cast hinv j
  rw [hterm, hcast]
  field_simp

theorem matRatToReal_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    matRatToReal (M ^ k) = (matRatToReal M) ^ k := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [matRatToReal, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [matRatToReal, Matrix.mul_apply]

theorem matRatToReal_mulVec_zero_of_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (k : ℕ) (hM : M ^ k = 0) (v : Fin n → ℝ) :
    Matrix.mulVec ((matRatToReal M) ^ k) v = 0 := by
  rw [← matRatToReal_pow, hM]
  ext i
  simp [matRatToReal, Matrix.mulVec, dotProduct]

private theorem mat_pow_mulVec_eig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (lam : ℝ) (hM : Matrix.mulVec M v = lam • v) (t : ℕ) :
    Matrix.mulVec (M ^ t) v = lam ^ t • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hM, smul_smul, ← pow_succ]

private theorem scaledVec_sum_eq_one {n : ℕ} {d : ℤ} (hd : d ≠ 0) (w : Fin n → ℤ)
    (hsum : ∑ i, w i = d) : ∑ i, (w i : ℚ) / (d : ℚ) = 1 := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [← Finset.sum_div]
  have hcast : (∑ i, (w i : ℚ)) = (d : ℚ) := by exact_mod_cast hsum
  rw [hcast, div_self hdq]

private theorem trace_scaledIntMat_eq {n : ℕ} {d p q : ℤ} (hd : d ≠ 0) (hq : q ≠ 0)
    (A : Fin n → Fin n → ℤ) (htr : q * ∑ i, A i i = p * d) :
    (∑ i, scaledIntMat d A i i) = (p : ℚ) / (q : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hqq : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  simp only [scaledIntMat, Matrix.of_apply, ← Finset.sum_div]
  have hcast : (q : ℚ) * ∑ i, (A i i : ℚ) = (p : ℚ) * (d : ℚ) := by exact_mod_cast htr
  rw [div_eq_div_iff hdq hqq]
  linarith

private theorem scaledVec_ratio_eq {n : ℕ} {d : ℤ} (w : Fin n → ℤ) (i j : Fin n) {r : ℚ}
    (hd : d ≠ 0) (hwi : w j ≠ 0) (hr : ((w i : ℚ) / (w j : ℚ)) = r) :
    ((w i : ℚ) / (d : ℚ)) / ((w j : ℚ) / (d : ℚ)) = r := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hq : (w j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hwi
  calc
    ((w i : ℚ) / (d : ℚ)) / ((w j : ℚ) / (d : ℚ)) = (w i : ℚ) / (w j : ℚ) := by
      field_simp
    _ = r := hr

/-! ## Part 1: General `M`-Step `a^M`-Memory Annihilation & `(ℤ / 2^K ℤ)^×` Collapse -/

/-- General Syracuse transition step on `ZMod (a ^ M)` for multiplier `a`, affine shift `s : ℤ`,
and `2`-adic valuation `v`. -/
def syrStepMod (a M : ℕ) (s : ℤ) (v : ℕ) (y : ZMod (a ^ M)) : ZMod (a ^ M) :=
  (2 : ZMod (a ^ M))⁻¹ ^ v * ((a : ZMod (a ^ M)) * y + (s : ZMod (a ^ M)))

/-- Multi-step Syracuse valuation-word evaluation on `ZMod (a ^ M)`. -/
def syrWordMod (a M : ℕ) (s : ℤ) : List ℕ → ZMod (a ^ M) → ZMod (a ^ M)
  | [], y => y
  | v :: vs, y => syrWordMod a M s vs (syrStepMod a M s v y)

/-- Single-step difference in `ZMod (a ^ M)` factors cleanly through multiplication by `a`. -/
theorem syrStepMod_sub (a M : ℕ) (s : ℤ) (v : ℕ) (y₁ y₂ : ZMod (a ^ M)) :
    syrStepMod a M s v y₁ - syrStepMod a M s v y₂ =
      (2 : ZMod (a ^ M))⁻¹ ^ v * (a : ZMod (a ^ M)) * (y₁ - y₂) := by
  unfold syrStepMod
  ring

/-- Multi-step valuation-word difference on `ZMod (a ^ M)` carries factor `(a : ZMod (a ^ M)) ^ vs.length`. -/
theorem syrWordMod_sub (a M : ℕ) (s : ℤ) (vs : List ℕ) (y₁ y₂ : ZMod (a ^ M)) :
    syrWordMod a M s vs y₁ - syrWordMod a M s vs y₂ =
      (2 : ZMod (a ^ M))⁻¹ ^ vs.sum * (a : ZMod (a ^ M)) ^ vs.length * (y₁ - y₂) := by
  induction vs generalizing y₁ y₂ with
  | nil => simp [syrWordMod]
  | cons v vs ih =>
    simp only [syrWordMod, List.sum_cons, List.length_cons]
    rw [ih (syrStepMod a M s v y₁) (syrStepMod a M s v y₂), syrStepMod_sub]
    rw [pow_add, pow_succ']
    ring

/-- **General `M`-step `a^M`-memory annihilation (`[EJ1] + [EK1]`)**:
every valuation word `vs` with `M ≤ vs.length` annihilates all initial state dependence in
`ZMod (a ^ M)`, making `syrWordMod a M s vs y₁ = syrWordMod a M s vs y₂` unconditionally. -/
theorem syrWordMod_indep_of_le_length (a M : ℕ) (s : ℤ) (vs : List ℕ)
    (hlen : M ≤ vs.length) (y₁ y₂ : ZMod (a ^ M)) :
    syrWordMod a M s vs y₁ = syrWordMod a M s vs y₂ := by
  have hsub := syrWordMod_sub a M s vs y₁ y₂
  have ha0 : (a : ZMod (a ^ M)) ^ vs.length = 0 := by
    have hp : vs.length = M + (vs.length - M) := by omega
    rw [hp, pow_add]
    have hpowM : (a : ZMod (a ^ M)) ^ M = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpowM, zero_mul]
  rw [ha0, mul_zero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- When `a` is odd, `2` is coprime to `a ^ M`, so `(2 : ZMod (a ^ M)) * (2 : ZMod (a ^ M))⁻¹ = 1`. -/
theorem two_mul_inv_zmod_pow {a M : ℕ} (ha : Odd a) :
    (2 : ZMod (a ^ M)) * (2 : ZMod (a ^ M))⁻¹ = 1 := by
  have hcop2a : Nat.Coprime 2 a := by
    rw [Nat.coprime_two_left]
    exact ha
  have hcop : Nat.Coprime 2 (a ^ M) := hcop2a.pow_right M
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 2 (a ^ M)).mpr hcop)

/-- **Integer-orbit compatibility**: whenever `a` is odd and `2 ^ v * q = a * n + s` over `ℤ`,
the `ZMod (a ^ M)` projection satisfies `(q : ZMod (a ^ M)) = syrStepMod a M s v (n : ZMod (a ^ M))`. -/
theorem syrStepMod_realizes {a M v : ℕ} {s n q : ℤ} (ha : Odd a)
    (hstep : (2 : ℤ) ^ v * q = (a : ℤ) * n + s) :
    (q : ZMod (a ^ M)) = syrStepMod a M s v (n : ZMod (a ^ M)) := by
  have hcast : (((2 : ℤ) ^ v * q : ℤ) : ZMod (a ^ M)) =
      (((a : ℤ) * n + s : ℤ) : ZMod (a ^ M)) := congrArg Int.cast hstep
  push_cast at hcast
  unfold syrStepMod
  calc
    (q : ZMod (a ^ M))
        = ((2 : ZMod (a ^ M))⁻¹ * (2 : ZMod (a ^ M))) ^ v * (q : ZMod (a ^ M)) := by
          rw [mul_comm (2 : ZMod (a ^ M))⁻¹, two_mul_inv_zmod_pow ha, one_pow, one_mul]
    _ = (2 : ZMod (a ^ M))⁻¹ ^ v * ((2 : ZMod (a ^ M)) ^ v * (q : ZMod (a ^ M))) := by
          rw [mul_pow]; ring
    _ = (2 : ZMod (a ^ M))⁻¹ ^ v * ((a : ZMod (a ^ M)) * (n : ZMod (a ^ M)) + (s : ZMod (a ^ M))) := by
          rw [hcast]

/-- Structurally recursive `2`-adic valuation bounded by `fuel` steps for kernel reduction. -/
def twoValBounded : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % 2 = 0 then 1 + twoValBounded f (n / 2) else 0

/-- Integer numerator table (with uniform denominator `2 ^ (K - 1)`) for the `(ℤ / 2^K ℤ)^×`
Syracuse bit-memory kernel `dyadicBitKer`. -/
def dyadicBitKerNum (a K : ℕ) : Fin (2 ^ (K - 1)) → Fin (2 ^ (K - 1)) → ℤ :=
  fun i j =>
    let y := a * (2 * i.val + 1) + 1
    let v := twoValBounded (K + 4) y
    if v < K then
      if (2 * j.val + 1) % 2 ^ (K - v) = (y / 2 ^ v) % 2 ^ (K - v) then
        (2 ^ (K - 1 - v) : ℤ)
      else 0
    else 1

/-- Exact rational transition matrix on `(ℤ / 2^K ℤ)^×` for odd multiplier `a`. -/
def dyadicBitKer (a K : ℕ) : Matrix (Fin (2 ^ (K - 1))) (Fin (2 ^ (K - 1))) ℚ :=
  scaledIntMat (2 ^ (K - 1) : ℤ) (dyadicBitKerNum a K)

/-- Centered `(dyadicBitKer a K) - unifRankOneMat (2 ^ (K - 1))` numerator table. -/
def dyadicBitCenteredNum (a K : ℕ) : Fin (2 ^ (K - 1)) → Fin (2 ^ (K - 1)) → ℤ :=
  fun i j => dyadicBitKerNum a K i j - 1

theorem dyadicBitKer_sub_unif (a K : ℕ) :
    dyadicBitKer a K - unifRankOneMat (2 ^ (K - 1)) =
      scaledIntMat (2 ^ (K - 1) : ℤ) (dyadicBitCenteredNum a K) := by
  ext i j
  simp [dyadicBitKer, unifRankOneMat, scaledIntMat, dyadicBitCenteredNum, sub_div]

private theorem dyadicBitKer_collapse_helper (K : ℕ) (hden : (2 ^ (K - 1) : ℤ) ≠ 0)
    (hrow : ∀ i : Fin (2 ^ (K - 1)), ∑ j : Fin (2 ^ (K - 1)), dyadicBitKerNum 3 K i j = 2 ^ (K - 1))
    (hpow : ∀ i j : Fin (2 ^ (K - 1)),
      intMatPow (dyadicBitKerNum 3 K) (K - 1) i j = (2 ^ (K - 1)) ^ (K - 2))
    (hnil : ∀ i j : Fin (2 ^ (K - 1)),
      intMatPow (dyadicBitCenteredNum 3 K) (K - 1) i j = 0)
    (hpow_eq : (2 ^ (K - 1) : ℚ) ^ (K - 1) =
      ((2 ^ (K - 1)) ^ (K - 2) : ℚ) * (2 ^ (K - 1) : ℚ)) :
    (∀ i, ∑ j, dyadicBitKer 3 K i j = 1) ∧
      (dyadicBitKer 3 K) ^ (K - 1) = unifRankOneMat (2 ^ (K - 1)) ∧
      (dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (K - 1) = 0 ∧
      (∀ (v : Fin (2 ^ (K - 1)) → ℝ) (lam : ℝ),
        v ≠ 0 → (∑ i, v i = 0) →
          Matrix.mulVec (matRatToReal (dyadicBitKer 3 K)) v = lam • v → lam = 0) := by
  have hr := scaledIntMat_rowSum hden (dyadicBitKerNum 3 K) hrow
  have hp : (dyadicBitKer 3 K) ^ (K - 1) = unifRankOneMat (2 ^ (K - 1)) := by
    unfold dyadicBitKer
    rw [scaledIntMat_pow hden]
    ext i j
    simp only [scaledIntMat, Matrix.of_apply, unifRankOneMat, hpow i j]
    push_cast
    rw [hpow_eq]
    have hq : ((2 ^ (K - 1) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
    field_simp
  have hn : (dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (K - 1) = 0 := by
    rw [dyadicBitKer_sub_unif, scaledIntMat_pow hden]
    ext i j
    simp [scaledIntMat, hnil i j]
  refine ⟨hr, hp, hn, ?_⟩
  intro v lam hv hsum heig
  have hmul_zero : Matrix.mulVec (matRatToReal (unifRankOneMat (2 ^ (K - 1)))) v = 0 := by
    ext i
    simp [matRatToReal, unifRankOneMat, Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum]
  have hcenter :
      Matrix.mulVec (matRatToReal (dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1)))) v =
        lam • v := by
    have hdiff :
        matRatToReal (dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) =
          matRatToReal (dyadicBitKer 3 K) - matRatToReal (unifRankOneMat (2 ^ (K - 1))) := by
      ext i j; simp [matRatToReal]
    rw [hdiff, Matrix.sub_mulVec, heig, hmul_zero, sub_zero]
  have hpow_eig :
      Matrix.mulVec ((matRatToReal (dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1)))) ^ (K - 1)) v =
        lam ^ (K - 1) • v :=
    mat_pow_mulVec_eig _ v lam hcenter (K - 1)
  rw [matRatToReal_mulVec_zero_of_eq _ (K - 1) hn v] at hpow_eig
  have hlampow : lam ^ (K - 1) = 0 := by
    by_contra hne
    have h0 : v = 0 := by
      ext i
      have hi := congrFun hpow_eig i
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hne
    exact hv h0
  exact eq_zero_of_pow_eq_zero hlampow

/-- Exact `K = 2` rank-1 collapse in `K - 1 = 1` step on `(ℤ / 4ℤ)^×` (every non-principal
eigenvalue is `0`). -/
theorem dyadicBitKer_collapse_K2 :
    (∀ i, ∑ j, dyadicBitKer 3 2 i j = 1) ∧
      (dyadicBitKer 3 2) ^ 1 = unifRankOneMat 2 ∧
      (dyadicBitKer 3 2 - unifRankOneMat 2) ^ 1 = 0 ∧
      (∀ (v : Fin 2 → ℝ) (lam : ℝ),
        v ≠ 0 → (∑ i, v i = 0) →
          Matrix.mulVec (matRatToReal (dyadicBitKer 3 2)) v = lam • v → lam = 0) :=
  dyadicBitKer_collapse_helper 2 (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num)

/-- Exact `K = 3` rank-1 collapse in `K - 1 = 2` steps on `(ℤ / 8ℤ)^×`. -/
theorem dyadicBitKer_collapse_K3 :
    (∀ i, ∑ j, dyadicBitKer 3 3 i j = 1) ∧
      (dyadicBitKer 3 3) ^ 2 = unifRankOneMat 4 ∧
      (dyadicBitKer 3 3 - unifRankOneMat 4) ^ 2 = 0 ∧
      (∀ (v : Fin 4 → ℝ) (lam : ℝ),
        v ≠ 0 → (∑ i, v i = 0) →
          Matrix.mulVec (matRatToReal (dyadicBitKer 3 3)) v = lam • v → lam = 0) :=
  dyadicBitKer_collapse_helper 3 (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num)

/-- Exact `K = 4` rank-1 collapse in `K - 1 = 3` steps on `(ℤ / 16ℤ)^×`. -/
theorem dyadicBitKer_collapse_K4 :
    (∀ i, ∑ j, dyadicBitKer 3 4 i j = 1) ∧
      (dyadicBitKer 3 4) ^ 3 = unifRankOneMat 8 ∧
      (dyadicBitKer 3 4 - unifRankOneMat 8) ^ 3 = 0 ∧
      (∀ (v : Fin 8 → ℝ) (lam : ℝ),
        v ≠ 0 → (∑ i, v i = 0) →
          Matrix.mulVec (matRatToReal (dyadicBitKer 3 4)) v = lam • v → lam = 0) :=
  dyadicBitKer_collapse_helper 4 (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num)

/-- Exact `K = 5` rank-1 collapse in `K - 1 = 4` steps on `(ℤ / 32ℤ)^×`. -/
theorem dyadicBitKer_collapse_K5 :
    (∀ i, ∑ j, dyadicBitKer 3 5 i j = 1) ∧
      (dyadicBitKer 3 5) ^ 4 = unifRankOneMat 16 ∧
      (dyadicBitKer 3 5 - unifRankOneMat 16) ^ 4 = 0 ∧
      (∀ (v : Fin 16 → ℝ) (lam : ℝ),
        v ≠ 0 → (∑ i, v i = 0) →
          Matrix.mulVec (matRatToReal (dyadicBitKer 3 5)) v = lam • v → lam = 0) :=
  dyadicBitKer_collapse_helper 5 (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num)

/-- Bijection index `Fin (2 * 3 ^ (M - 1)) → ℕ` enumerating units `(ℤ / 3^M ℤ)^×` in increasing
order: `k ↦ 3 * (k / 2) + k % 2 + 1`. -/
def unitThreePowOfFin (k : ℕ) : ℕ :=
  3 * (k / 2) + k % 2 + 1

/-- Common integer denominator `(2 ^ (2 * 3 ^ (M - 1)) - 1) * 2 ^ (K - 1)` for the coupled
Syracuse kernel on `(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^×`. -/
def jointDenom (K M : ℕ) : ℤ :=
  ((2 ^ (2 * 3 ^ (M - 1)) - 1) * 2 ^ (K - 1) : ℤ)

/-- Integer numerator table for the coupled Syracuse Markov chain on
`(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^×` (`(r₂, r₃)` packed in row-major index
`i₂ * (2 * 3 ^ (M - 1)) + i₃`). -/
def jointBitModKerNum (K M : ℕ) :
    Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) →
      Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → ℤ :=
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2 := (m₃ + 1) / 2
  fun i j =>
    let i₂ := i.val / n₃
    let i₃ := i.val % n₃
    let j₂ := j.val / n₃
    let j₃ := j.val % n₃
    let r₂ := 2 * i₂ + 1
    let r₃ := unitThreePowOfFin i₃
    let s₂ := 2 * j₂ + 1
    let s₃ := unitThreePowOfFin j₃
    let y₂ := 3 * r₂ + 1
    let y₃ := (3 * r₃ + 1) % m₃
    let v := twoValBounded (K + 4) y₂
    if v < K then
      let q₂ := (y₂ / 2 ^ v) % 2 ^ (K - v)
      let q₃ := (y₃ * powModNat inv2 v m₃) % m₃
      if s₂ % 2 ^ (K - v) = q₂ ∧ s₃ = q₃ then
        ((2 ^ n₃ - 1) * 2 ^ (K - 1 - v) : ℤ)
      else 0
    else
      (∑ t₀ ∈ Finset.range n₃,
        if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then
          (2 ^ (n₃ - 1 - t₀) : ℤ)
        else 0)

/-- Exact rational Markov transition matrix `P_{K, M}` on `(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^×`. -/
def jointBitModKer (K M : ℕ) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))))
      (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) ℚ :=
  scaledIntMat (jointDenom K M) (jointBitModKerNum K M)

/-- Helper proving row-stochasticity and exact rank-1 collapse `(P_{K,M})^(K+M-1) = rank1(π)`
from integer matrix arithmetic. -/
private theorem jointBitModKer_rank_one_helper (K M : ℕ)
    (hden : jointDenom K M ≠ 0)
    (hrow : ∀ i, ∑ j, jointBitModKerNum K M i j = jointDenom K M)
    (π_num : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → ℤ) (dπ : ℤ) (hdπ : dπ ≠ 0)
    (hpow : ∀ i j,
      dπ * intMatPow (jointBitModKerNum K M) (K + M - 1) i j =
        (jointDenom K M) ^ (K + M - 1) * π_num j) :
    (∀ i, ∑ j, jointBitModKer K M i j = 1) ∧
      (jointBitModKer K M) ^ (K + M - 1) =
        Matrix.of (fun _ j => (π_num j : ℚ) / (dπ : ℚ)) := by
  refine ⟨scaledIntMat_rowSum hden _ hrow, ?_⟩
  unfold jointBitModKer
  rw [scaledIntMat_pow hden]
  ext i j
  simp only [scaledIntMat, Matrix.of_apply]
  push_cast
  have hdπq : (dπ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdπ
  have hdPq : ((jointDenom K M : ℚ) ^ (K + M - 1)) ≠ 0 :=
    pow_ne_zero (K + M - 1) (Int.cast_ne_zero.mpr hden)
  have hcast :
      (dπ : ℚ) * (intMatPow (jointBitModKerNum K M) (K + M - 1) i j : ℚ) =
        ((jointDenom K M : ℚ) ^ (K + M - 1)) * (π_num j : ℚ) := by
    exact_mod_cast hpow i j
  rw [div_eq_div_iff hdPq hdπq]
  linarith

/-- Product stationary numerator vector on `(ℤ / 2^K ℤ)^× × (ℤ / 3ℤ)^×` (`unif_{2^K} ⊗ (1/3, 2/3)`). -/
def jointProdM1Num (K : ℕ) (j : Fin (2 ^ (K - 1) * (2 * 3 ^ 0))) : ℤ :=
  if j.val % 2 = 0 then 1 else 2

/-- Product stationary numerator vector on `(ℤ / 4ℤ)^× × (ℤ / 9ℤ)^×` (`unif_4 ⊗ π_9`, denom `126`). -/
def jointProd22Num (j : Fin (2 ^ 1 * (2 * 3 ^ 1))) : ℤ :=
  match j.val % 6 with
  | 0 => 8
  | 1 => 16
  | 2 => 11
  | 3 => 4
  | 4 => 2
  | _ => 22

/-- Exact `t_mix = K + M - 1 = 2` rank-1 collapse on `(ℤ / 4ℤ)^× × (ℤ / 3ℤ)^×` (`4 × 4`). -/
theorem jointBitModKer_collapse_2_1 :
    (∀ i, ∑ j, jointBitModKer 2 1 i j = 1) ∧
      (jointBitModKer 2 1) ^ 2 =
        Matrix.of (fun _ j => (jointProdM1Num 2 j : ℚ) / 6) :=
  jointBitModKer_rank_one_helper 2 1 (by decide) (by decide)
    (jointProdM1Num 2) 6 (by norm_num) (by decide)

/-- Exact `t_mix = K + M - 1 = 3` rank-1 collapse on `(ℤ / 8ℤ)^× × (ℤ / 3ℤ)^×` (`8 × 8`). -/
theorem jointBitModKer_collapse_3_1 :
    (∀ i, ∑ j, jointBitModKer 3 1 i j = 1) ∧
      (jointBitModKer 3 1) ^ 3 =
        Matrix.of (fun _ j => (jointProdM1Num 3 j : ℚ) / 12) :=
  jointBitModKer_rank_one_helper 3 1 (by decide) (by decide)
    (jointProdM1Num 3) 12 (by norm_num) (by decide)

/-- Exact `t_mix = K + M - 1 = 4` rank-1 collapse on `(ℤ / 16ℤ)^× × (ℤ / 3ℤ)^×` (`16 × 16`). -/
theorem jointBitModKer_collapse_4_1 :
    (∀ i, ∑ j, jointBitModKer 4 1 i j = 1) ∧
      (jointBitModKer 4 1) ^ 4 =
        Matrix.of (fun _ j => (jointProdM1Num 4 j : ℚ) / 24) :=
  jointBitModKer_rank_one_helper 4 1 (by decide) (by decide)
    (jointProdM1Num 4) 24 (by norm_num) (by decide)

/-- Exact `t_mix = K + M - 1 = 3` rank-1 collapse on `(ℤ / 4ℤ)^× × (ℤ / 9ℤ)^×` (`12 × 12`). -/
theorem jointBitModKer_collapse_2_2 :
    (∀ i, ∑ j, jointBitModKer 2 2 i j = 1) ∧
      (jointBitModKer 2 2) ^ 3 =
        Matrix.of (fun _ j => (jointProd22Num j : ℚ) / 126) :=
  jointBitModKer_rank_one_helper 2 2 (by decide) (by decide)
    jointProd22Num 126 (by norm_num) (by decide)

/-! ## Part 2: Exact Geometric Series & `3^M`, `5^M` Stationary Measure Formulas -/

/-- Exact rational geometric coset weight `2 ^ (d - j) / (2 ^ d - 1)` for `1 ≤ j ≤ d`. -/
def geomCosetWeight (d j : ℕ) : ℚ :=
  (2 ^ (d - j) : ℚ) / ((2 ^ d - 1 : ℕ) : ℚ)

/-- Exact finite geometric prefix-sum identity for residue-class weights `2 ^ (-(d * k + j))`. -/
theorem geomCosetPartialSum_eq {d j : ℕ} (hd : 0 < d) (_hj1 : 1 ≤ j) (hjd : j ≤ d) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (d * k + j)) =
      (geomCosetWeight d j : ℝ) * (1 - (1 / 2 : ℝ) ^ (d * N)) := by
  have hd_gt : (1 : ℝ) < (2 : ℝ) ^ d := by
    have h2 : (1 : ℕ) < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast h2
  have hden_ne : ((2 : ℝ) ^ d - 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hd_gt)
  have hcast_wt :
      (geomCosetWeight d j : ℝ) = (2 : ℝ) ^ (d - j) / ((2 : ℝ) ^ d - 1) := by
    unfold geomCosetWeight
    have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1pow]
    rfl
  rw [hcast_wt]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hj_sub : j + (d - j) = d := by omega
    have hpow_add : d * (N + 1) = (d * N + j) + (d - j) := by
      calc
        d * (N + 1) = d * N + d := by ring
        _ = d * N + (j + (d - j)) := by rw [hj_sub]
        _ = (d * N + j) + (d - j) := by ring
    have hj_split : (1 / 2 : ℝ) ^ (d * N + j) = (2 : ℝ) ^ (d - j) * (1 / 2 : ℝ) ^ (d * (N + 1)) := by
      have h2d : (1 / 2 : ℝ) ^ (d - j) * (2 : ℝ) ^ (d - j) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (1 / 2 : ℝ) ^ (d * N + j)
            = (1 / 2 : ℝ) ^ (d * N + j) * ((1 / 2 : ℝ) ^ (d - j) * (2 : ℝ) ^ (d - j)) := by
              rw [h2d, mul_one]
        _ = (2 : ℝ) ^ (d - j) * ((1 / 2 : ℝ) ^ (d * N + j) * (1 / 2 : ℝ) ^ (d - j)) := by ring
        _ = (2 : ℝ) ^ (d - j) * (1 / 2 : ℝ) ^ (d * (N + 1)) := by
          rw [← pow_add, ← hpow_add]
    have hpow_step : (1 / 2 : ℝ) ^ (d * (N + 1)) = (1 / 2 : ℝ) ^ (d * N) * (1 / 2 : ℝ) ^ d := by
      rw [← pow_add, show d * N + d = d * (N + 1) by ring]
    have h2pow_d : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    field_simp
    calc
      (2 : ℝ) ^ (d - j) * (1 - (1 / 2 : ℝ) ^ (d * N)) +
          ((2 : ℝ) ^ d - 1) * (1 / 2 : ℝ) ^ (d * N + j)
          = (2 : ℝ) ^ (d - j) * (1 - (1 / 2 : ℝ) ^ (d * N)) +
              (2 : ℝ) ^ (d - j) * (1 / 2 : ℝ) ^ (d * N) * ((1 / 2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1)) := by
            rw [hj_split, hpow_step]; ring
      _ = (2 : ℝ) ^ (d - j) * (1 - (1 / 2 : ℝ) ^ (d * N)) +
              (2 : ℝ) ^ (d - j) * (1 / 2 : ℝ) ^ (d * N) * (1 - (1 / 2 : ℝ) ^ d) := by
            have hd_eq : (1 / 2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1) = 1 - (1 / 2 : ℝ) ^ d := by
              nlinarith [h2pow_d]
            rw [hd_eq]
      _ = (2 : ℝ) ^ (d - j) * (1 - (1 / 2 : ℝ) ^ (d * (N + 1))) := by
            rw [hpow_step]; ring

/-- Convergence of the geometric prefix sums to `geomCosetWeight d j` as `N → ∞`. -/
theorem geomCosetPartialSum_tendsto {d j : ℕ} (hd : 0 < d) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (d * k + j))
      Filter.atTop (nhds (geomCosetWeight d j : ℝ)) := by
  have hfun : (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (d * k + j)) =
      fun N : ℕ => (geomCosetWeight d j : ℝ) * (1 - ((1 / 2 : ℝ) ^ d) ^ N) := by
    ext N
    rw [geomCosetPartialSum_eq hd hj1 hjd N, ← pow_mul]
  rw [hfun]
  have hbase_lt : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpow0 : Filter.Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ d) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt
  simpa [mul_one, sub_zero] using
    Filter.Tendsto.const_mul (geomCosetWeight d j : ℝ)
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0)

/-- The period-`d` geometric coset weights sum to `1`. -/
theorem sum_geomCosetWeight_eq_one {d : ℕ} (hd : 0 < d) :
    ∑ j ∈ Finset.Icc 1 d, geomCosetWeight d j = 1 := by
  unfold geomCosetWeight
  rw [← Finset.sum_div]
  have hnat : ∑ j ∈ Finset.Icc 1 d, 2 ^ (d - j) = 2 ^ d - 1 := by
    have hbij : ∑ j ∈ Finset.Icc 1 d, 2 ^ (d - j) = ∑ k ∈ Finset.range d, 2 ^ k := by
      refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
      · intro j hj
        have h := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨d - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    clear hbij hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ]
      omega
  have hcast : ∑ j ∈ Finset.Icc 1 d, (2 ^ (d - j) : ℚ) = ((2 ^ d - 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hne : ((2 ^ d - 1 : ℕ) : ℚ) ≠ 0 := by
    have hlt : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast (by omega : 2 ^ d - 1 ≠ 0)
  rw [hcast, div_self hne]

/-- Integer numerator table for the Syracuse Markov chain on `ZMod m` (`m = a ^ M`, odd `a`)
over period `ord2 = ord_m(2)`. -/
def syrPowKerNum (a m ord2 : ℕ) : Fin m → Fin m → ℤ :=
  let inv2 := (m + 1) / 2
  fun i j =>
    ∑ v ∈ Finset.Icc 1 ord2,
      if ((a * i.val + 1) * powModNat inv2 v m) % m = j.val then
        (2 ^ (ord2 - v) : ℤ)
      else 0

/-- Exact rational transition matrix on `ZMod m` with denominator `2 ^ ord2 - 1`. -/
def syrPowKer (a m ord2 : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  scaledIntMat (2 ^ ord2 - 1 : ℤ) (syrPowKerNum a m ord2)

/-- Exact stationary numerator vectors for `3x+1 mod 3, 9, 27` and `5x+1 mod 5, 25`. -/
def syr3Mod3Num : Fin 3 → ℤ := ![0, 1, 2]

def syr3Mod9Num : Fin 9 → ℤ := ![0, 8, 16, 0, 11, 4, 0, 2, 22]

def syr3Mod27Num : Fin 27 → ℤ :=
  ![0, 9632, 19264, 0, 5240, 8632, 0, 2408, 10480, 0, 17264, 12784, 0, 23285,
    4816, 0, 4316, 34492, 0, 6392, 34528, 0, 17246, 3196, 0, 1598, 46570]

def syr5Mod5Num : Fin 5 → ℤ := ![0, 1, 2, 8, 4]

def syr5Mod25Num : Fin 25 → ℤ :=
  ![0, 35296, 70592, 43968, 141184, 0, 18031, 10992, 282368, 35504, 0, 2206, 36062,
    17648, 21984, 0, 5496, 17752, 71008, 8824, 0, 8876, 4412, 144248, 72124]

def syr3Mod3Pi : Fin 3 → ℚ := fun i => (syr3Mod3Num i : ℚ) / 3
def syr3Mod9Pi : Fin 9 → ℚ := fun i => (syr3Mod9Num i : ℚ) / 63
def syr3Mod27Pi : Fin 27 → ℚ := fun i => (syr3Mod27Num i : ℚ) / 262143
def syr5Mod5Pi : Fin 5 → ℚ := fun i => (syr5Mod5Num i : ℚ) / 15
def syr5Mod25Pi : Fin 25 → ℚ := fun i => (syr5Mod25Num i : ℚ) / 1048575

/-- Fast stationary check for `syrPowKer`: for every `j`, push `w i * 2^(ord2 - v)` directly. -/
theorem syrPowKer_vecMul_eq_of_push {a m ord2 : ℕ} {d : ℤ} (hd : d ≠ 0)
    (hden : (2 ^ ord2 - 1 : ℤ) = d) (w : Fin m → ℤ)
    (hpush : ∀ j : Fin m,
      (∑ i : Fin m, ∑ v ∈ Finset.Icc 1 ord2,
        if ((a * i.val + 1) * powModNat ((m + 1) / 2) v m) % m = j.val then
          w i * (2 ^ (ord2 - v) : ℤ)
        else 0) = d * w j) :
    Matrix.vecMul (fun i => (w i : ℚ) / (d : ℚ)) (syrPowKer a m ord2) =
      fun j => (w j : ℚ) / (d : ℚ) := by
  have hden_ne : (2 ^ ord2 - 1 : ℤ) ≠ 0 := by rw [hden]; exact hd
  refine vecMul_scaledIntMat hd hden_ne w (syrPowKerNum a m ord2) ?_
  intro j
  rw [hden, ← hpush j]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [syrPowKerNum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- **`3x + 1 mod 3` (`M = 1`) exact stationary measure `{1: 1/3, 2: 2/3}` (`2×` bias)**. -/
theorem syr3Mod3_stationary :
    (∀ i, ∑ j, syrPowKer 3 3 2 i j = 1) ∧
      ∑ i, syr3Mod3Pi i = 1 ∧
      Matrix.vecMul syr3Mod3Pi (syrPowKer 3 3 2) = syr3Mod3Pi ∧
      syr3Mod3Pi 2 / syr3Mod3Pi 1 = 2 := by
  refine ⟨scaledIntMat_rowSum (by norm_num : (2 ^ 2 - 1 : ℤ) ≠ 0) _ (by decide),
    scaledVec_sum_eq_one (by norm_num) syr3Mod3Num (by decide),
    syrPowKer_vecMul_eq_of_push (by norm_num) (by norm_num) syr3Mod3Num (by decide), ?_⟩
  exact scaledVec_ratio_eq syr3Mod3Num 2 1 (by norm_num)
    (by decide) (by norm_num [syr3Mod3Num])

/-- **`3x + 1 mod 9` (`M = 2`) exact stationary measure `{1: 8, 2: 16, 4: 11, 5: 4, 7: 2, 8: 22} / 63`
(`11×` bias)**. -/
theorem syr3Mod9_stationary :
    (∀ i, ∑ j, syrPowKer 3 9 6 i j = 1) ∧
      ∑ i, syr3Mod9Pi i = 1 ∧
      Matrix.vecMul syr3Mod9Pi (syrPowKer 3 9 6) = syr3Mod9Pi ∧
      syr3Mod9Pi 8 / syr3Mod9Pi 7 = 11 := by
  refine ⟨scaledIntMat_rowSum (by norm_num : (2 ^ 6 - 1 : ℤ) ≠ 0) _ (by decide),
    scaledVec_sum_eq_one (by norm_num) syr3Mod9Num (by decide),
    syrPowKer_vecMul_eq_of_push (by norm_num) (by norm_num) syr3Mod9Num (by decide), ?_⟩
  exact scaledVec_ratio_eq syr3Mod9Num 8 7 (by norm_num)
    (by decide) (by norm_num [syr3Mod9Num])

/-- **`3x + 1 mod 27` (`M = 3`, `denom = 2^18 - 1 = 262143`) exact stationary invariance**,
verifying extreme entries `25 ↦ 1598/262143` vs `26 ↦ 46570/262143` (`ratio > 29`, `[EK1]` `29.14×`). -/
theorem syr3Mod27_stationary :
    (∀ i, ∑ j, syrPowKer 3 27 18 i j = 1) ∧
      ∑ i, syr3Mod27Pi i = 1 ∧
      Matrix.vecMul syr3Mod27Pi (syrPowKer 3 27 18) = syr3Mod27Pi ∧
      syr3Mod27Pi 25 = 1598 / 262143 ∧
      syr3Mod27Pi 26 = 46570 / 262143 ∧
      (29 : ℚ) < syr3Mod27Pi 26 / syr3Mod27Pi 25 := by
  have h25 : syr3Mod27Num 25 = 1598 := by decide
  have h26 : syr3Mod27Num 26 = 46570 := by decide
  have hp25 : syr3Mod27Pi 25 = 1598 / 262143 := by unfold syr3Mod27Pi; rw [h25]; norm_num
  have hp26 : syr3Mod27Pi 26 = 46570 / 262143 := by unfold syr3Mod27Pi; rw [h26]; norm_num
  refine ⟨scaledIntMat_rowSum (by norm_num : (2 ^ 18 - 1 : ℤ) ≠ 0) _ (by decide),
    scaledVec_sum_eq_one (by norm_num) syr3Mod27Num (by decide),
    syrPowKer_vecMul_eq_of_push (by norm_num) (by norm_num) syr3Mod27Num (by decide),
    hp25, hp26, ?_⟩
  rw [hp25, hp26]
  norm_num

/-- **`5x + 1 mod 5` (`M = 1`, `denom = 15`) exact stationary measure `{1: 1, 2: 2, 3: 8, 4: 4} / 15`
(`8×` bias)**. -/
theorem syr5Mod5_stationary :
    (∀ i, ∑ j, syrPowKer 5 5 4 i j = 1) ∧
      ∑ i, syr5Mod5Pi i = 1 ∧
      Matrix.vecMul syr5Mod5Pi (syrPowKer 5 5 4) = syr5Mod5Pi ∧
      syr5Mod5Pi 3 / syr5Mod5Pi 1 = 8 := by
  refine ⟨scaledIntMat_rowSum (by norm_num : (2 ^ 4 - 1 : ℤ) ≠ 0) _ (by decide),
    scaledVec_sum_eq_one (by norm_num) syr5Mod5Num (by decide),
    syrPowKer_vecMul_eq_of_push (by norm_num) (by norm_num) syr5Mod5Num (by decide), ?_⟩
  exact scaledVec_ratio_eq syr5Mod5Num 3 1 (by norm_num)
    (by decide) (by norm_num [syr5Mod5Num])

/-- **`5x + 1 mod 25` (`M = 2`, `denom = 2^20 - 1 = 1048575`) exact stationary invariance**,
verifying extreme entries `11 ↦ 2206/1048575` vs `8 ↦ 282368/1048575` (exact `128×` bias). -/
theorem syr5Mod25_stationary :
    (∀ i, ∑ j, syrPowKer 5 25 20 i j = 1) ∧
      ∑ i, syr5Mod25Pi i = 1 ∧
      Matrix.vecMul syr5Mod25Pi (syrPowKer 5 25 20) = syr5Mod25Pi ∧
      syr5Mod25Pi 11 = 2206 / 1048575 ∧
      syr5Mod25Pi 8 = 282368 / 1048575 ∧
      syr5Mod25Pi 8 / syr5Mod25Pi 11 = 128 := by
  have h11 : syr5Mod25Num 11 = 2206 := by decide
  have h8 : syr5Mod25Num 8 = 282368 := by decide
  have hp11 : syr5Mod25Pi 11 = 2206 / 1048575 := by unfold syr5Mod25Pi; rw [h11]; norm_num
  have hp8 : syr5Mod25Pi 8 = 282368 / 1048575 := by unfold syr5Mod25Pi; rw [h8]; norm_num
  refine ⟨scaledIntMat_rowSum (by norm_num : (2 ^ 20 - 1 : ℤ) ≠ 0) _ (by decide),
    scaledVec_sum_eq_one (by norm_num) syr5Mod25Num (by decide),
    syrPowKer_vecMul_eq_of_push (by norm_num) (by norm_num) syr5Mod25Num (by decide),
    hp11, hp8, ?_⟩
  rw [hp11, hp8]
  norm_num

/-! ## Part 3: Prime-to-`6` `ℤ / p ℤ` Doubly-Stochastic & Non-Nilpotent Spectrum -/

/-- Integer numerator table (denominator `2 ^ ord2 - 1`) for the exact `3x + 1` geometric
Syracuse kernel on `ℤ / p ℤ` for odd `p` coprime to `6`. -/
def syrModPrimePNum (p ord2 : ℕ) : Fin p → Fin p → ℤ :=
  let inv2 := (p + 1) / 2
  fun i j =>
    let val := (3 * i.val + 1) % p
    if val = 0 then
      if j.val = 0 then (2 ^ ord2 - 1 : ℤ) else 0
    else
      ∑ v ∈ Finset.Icc 1 ord2,
        if (val * powModNat inv2 v p) % p = j.val then (2 ^ (ord2 - v) : ℤ) else 0

/-- Exact rational transition matrix `P_p` on `ℤ / p ℤ`. -/
def syrModPrimeP (p ord2 : ℕ) : Matrix (Fin p) (Fin p) ℚ :=
  scaledIntMat (2 ^ ord2 - 1 : ℤ) (syrModPrimePNum p ord2)

/-- Uniform probability distribution `1 / p` on `Fin p`. -/
def unifVec (p : ℕ) : Fin p → ℚ := fun _ => 1 / (p : ℚ)

/-- **`ℤ / 5 ℤ` doubly stochastic & zero-bias invariance**: both row sums and column sums equal `1`,
and the uniform measure `(1/5, …, 1/5)` is invariant (`1×` bias). -/
theorem syrModPrimeP_doublyStochastic_5 :
    (∀ i, ∑ j, syrModPrimeP 5 4 i j = 1) ∧
      (∀ j, ∑ i, syrModPrimeP 5 4 i j = 1) ∧
      Matrix.vecMul (unifVec 5) (syrModPrimeP 5 4) = unifVec 5 := by
  have hr : ∀ i, ∑ j, syrModPrimeP 5 4 i j = 1 :=
    scaledIntMat_rowSum (by norm_num : (2 ^ 4 - 1 : ℤ) ≠ 0) (syrModPrimePNum 5 4) (by decide)
  have hc : ∀ j, ∑ i, syrModPrimeP 5 4 i j = 1 :=
    scaledIntMat_colSum (by norm_num : (2 ^ 4 - 1 : ℤ) ≠ 0) (syrModPrimePNum 5 4) (by decide)
  refine ⟨hr, hc, ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, unifVec, ← Finset.mul_sum, hc j, mul_one]

/-- **`ℤ / 7 ℤ` doubly stochastic & zero-bias invariance**: both row sums and column sums equal `1`,
and the uniform measure `(1/7, …, 1/7)` is invariant (`1×` bias). -/
theorem syrModPrimeP_doublyStochastic_7 :
    (∀ i, ∑ j, syrModPrimeP 7 3 i j = 1) ∧
      (∀ j, ∑ i, syrModPrimeP 7 3 i j = 1) ∧
      Matrix.vecMul (unifVec 7) (syrModPrimeP 7 3) = unifVec 7 := by
  have hr : ∀ i, ∑ j, syrModPrimeP 7 3 i j = 1 :=
    scaledIntMat_rowSum (by norm_num : (2 ^ 3 - 1 : ℤ) ≠ 0) (syrModPrimePNum 7 3) (by decide)
  have hc : ∀ j, ∑ i, syrModPrimeP 7 3 i j = 1 :=
    scaledIntMat_colSum (by norm_num : (2 ^ 3 - 1 : ℤ) ≠ 0) (syrModPrimePNum 7 3) (by decide)
  refine ⟨hr, hc, ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, unifVec, ← Finset.mul_sum, hc j, mul_one]

/-- Centered operator traces on `ℤ / 5 ℤ`: `Tr(P_5) = 13/15`, `Tr(P_5^2) = 469/225`, and
`Tr((P_5 - J_5/5)^2) = 244/225 > 0`. -/
theorem syrModPrimeP_trace_center_sq_5 :
    (∑ i : Fin 5, syrModPrimeP 5 4 i i) = 13 / 15 ∧
      (∑ i : Fin 5, (syrModPrimeP 5 4 ^ 2) i i) = 469 / 225 ∧
      (∑ i : Fin 5, ((syrModPrimeP 5 4 - unifRankOneMat 5) ^ 2) i i) = 244 / 225 := by
  have hp2 : (syrModPrimeP 5 4) ^ 2 =
      scaledIntMat (15 ^ 2 : ℤ) (intMatPow (syrModPrimePNum 5 4) 2) := by
    have hp := scaledIntMat_pow (by norm_num : (2 ^ 4 - 1 : ℤ) ≠ 0) (syrModPrimePNum 5 4) 2
    simpa [syrModPrimeP, show (2 ^ 4 - 1 : ℤ) = 15 by norm_num] using hp
  have hc_sub : syrModPrimeP 5 4 - unifRankOneMat 5 =
      scaledIntMat 15 (fun i j => syrModPrimePNum 5 4 i j - 3) := by
    ext i j
    simp only [syrModPrimeP, unifRankOneMat, scaledIntMat, Matrix.sub_apply, Matrix.of_apply]
    have h15 : ((2 ^ 4 - 1 : ℤ) : ℚ) = 15 := by norm_num
    rw [h15]
    push_cast
    ring
  have hc2 : (syrModPrimeP 5 4 - unifRankOneMat 5) ^ 2 =
      scaledIntMat (15 ^ 2 : ℤ) (intMatPow (fun i j => syrModPrimePNum 5 4 i j - 3) 2) := by
    rw [hc_sub]
    exact scaledIntMat_pow (by norm_num) _ 2
  refine ⟨trace_scaledIntMat_eq (by norm_num : (2 ^ 4 - 1 : ℤ) ≠ 0) (by norm_num) _ (by decide),
    ?_, ?_⟩
  · rw [hp2]
    exact trace_scaledIntMat_eq (by norm_num) (by norm_num) _ (by decide)
  · rw [hc2]
    exact trace_scaledIntMat_eq (by norm_num) (by norm_num) _ (by decide)

/-- Centered operator traces on `ℤ / 7 ℤ`: `Tr(P_7) = 1`, `Tr(P_7^2) = 65/49`, and
`Tr((P_7 - J_7/7)^2) = 16/49 > 0`. -/
theorem syrModPrimeP_trace_center_sq_7 :
    (∑ i : Fin 7, syrModPrimeP 7 3 i i) = 1 ∧
      (∑ i : Fin 7, (syrModPrimeP 7 3 ^ 2) i i) = 65 / 49 ∧
      (∑ i : Fin 7, ((syrModPrimeP 7 3 - unifRankOneMat 7) ^ 2) i i) = 16 / 49 := by
  have hp2 : (syrModPrimeP 7 3) ^ 2 =
      scaledIntMat (7 ^ 2 : ℤ) (intMatPow (syrModPrimePNum 7 3) 2) := by
    have hp := scaledIntMat_pow (by norm_num : (2 ^ 3 - 1 : ℤ) ≠ 0) (syrModPrimePNum 7 3) 2
    simpa [syrModPrimeP, show (2 ^ 3 - 1 : ℤ) = 7 by norm_num] using hp
  have hc_sub : syrModPrimeP 7 3 - unifRankOneMat 7 =
      scaledIntMat 7 (fun i j => syrModPrimePNum 7 3 i j - 1) := by
    ext i j
    simp only [syrModPrimeP, unifRankOneMat, scaledIntMat, Matrix.sub_apply, Matrix.of_apply]
    have h7 : ((2 ^ 3 - 1 : ℤ) : ℚ) = 7 := by norm_num
    rw [h7]
    push_cast
    ring
  have hc2 : (syrModPrimeP 7 3 - unifRankOneMat 7) ^ 2 =
      scaledIntMat (7 ^ 2 : ℤ) (intMatPow (fun i j => syrModPrimePNum 7 3 i j - 1) 2) := by
    rw [hc_sub]
    exact scaledIntMat_pow (by norm_num) _ 2
  have htr1 : (∑ i : Fin 7, syrModPrimeP 7 3 i i) = (1 : ℚ) / (1 : ℤ) :=
    trace_scaledIntMat_eq (by norm_num : (2 ^ 3 - 1 : ℤ) ≠ 0) (by norm_num) _ (by decide)
  refine ⟨by simpa using htr1, ?_, ?_⟩
  · rw [hp2]
    exact trace_scaledIntMat_eq (by norm_num) (by norm_num) _ (by decide)
  · rw [hc2]
    exact trace_scaledIntMat_eq (by norm_num) (by norm_num) _ (by decide)

/-- Explicit integer numerator reference table for `P₅` (denominator `15`). -/
private def syrModPrimeP5Ref : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, 2, 8, 4],
    ![0, 4, 8, 2, 1],
    ![0, 8, 1, 4, 2],
    ![15, 0, 0, 0, 0],
    ![0, 2, 4, 1, 8]]

/-- Explicit integer numerator reference table for `P₇` (denominator `7`). -/
private def syrModPrimeP7Ref : Fin 7 → Fin 7 → ℤ :=
  ![![0, 1, 2, 0, 4, 0, 0],
    ![0, 2, 4, 0, 1, 0, 0],
    ![7, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 4, 2],
    ![0, 0, 0, 4, 0, 2, 1],
    ![0, 4, 1, 0, 2, 0, 0],
    ![0, 0, 0, 2, 0, 1, 4]]

/-- Exact reduced polynomial eigenvector `v₅(x) ∈ 1^⊥` for `P₅` modulo `15x^4 + 2x^3 - 8x^2 + 1`. -/
private def eigenPolyVec5 (x : ℝ) : Fin 5 → ℝ :=
  ![6 - 8 * x - 37 * x ^ 2 + 60 * x ^ 3,
    2 - 8 * x + 2 * x ^ 2 + 15 * x ^ 3,
    -1 + 5 * x - 13 * x ^ 2 + 15 * x ^ 3,
    -8 + 11 * x + 48 * x ^ 2 - 90 * x ^ 3,
    1]

/-- Exact reduced polynomial eigenvector `v₇(x) ∈ 1^⊥` for `P₇` modulo `49x^6 - 8x^4 + 2x^2 - 1`. -/
private def eigenPolyVec7 (x : ℝ) : Fin 7 → ℝ :=
  ![-76 + 118 * x - 22 * x ^ 2 + 141 * x ^ 3 - 1666 * x ^ 4 + 3038 * x ^ 5,
    -82 + 96 * x - 324 * x ^ 2 + 842 * x ^ 3 - 1617 * x ^ 4 + 2646 * x ^ 5,
    118 - 174 * x + 141 * x ^ 2 - 1058 * x ^ 3 + 3038 * x ^ 4 - 3724 * x ^ 5,
    -75 + 215 * x - 205 * x ^ 2 + 205 * x ^ 3 - 245 * x ^ 4 + 245 * x ^ 5,
    70 - 70 * x + 280 * x ^ 3 - 1715 * x ^ 5,
    10 - 185 * x + 410 * x ^ 2 - 410 * x ^ 3 + 490 * x ^ 4 - 490 * x ^ 5,
    35]

private theorem syrModPrimeP_centered_pow_nonzero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℚ)
    (lam : ℝ) (hlam : lam ≠ 0) (v : Fin n → ℝ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (heig : Matrix.mulVec (matRatToReal P) v = lam • v) :
    ∀ k : ℕ, (P - unifRankOneMat n) ^ k ≠ 0 := by
  have hmul_zero : Matrix.mulVec (matRatToReal (unifRankOneMat n)) v = 0 := by
    ext i
    simp [matRatToReal, unifRankOneMat, Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum]
  have hcenter : Matrix.mulVec (matRatToReal (P - unifRankOneMat n)) v = lam • v := by
    have hdiff : matRatToReal (P - unifRankOneMat n) =
        matRatToReal P - matRatToReal (unifRankOneMat n) := by
      ext i j; simp [matRatToReal]
    rw [hdiff, Matrix.sub_mulVec, heig, hmul_zero, sub_zero]
  intro k hk
  have hzero := matRatToReal_mulVec_zero_of_eq (P - unifRankOneMat n) k hk v
  have hpow : Matrix.mulVec ((matRatToReal (P - unifRankOneMat n)) ^ k) v = lam ^ k • v :=
    mat_pow_mulVec_eig _ v lam hcenter k
  rw [hzero] at hpow
  have hlampow : lam ^ k ≠ 0 := pow_ne_zero k hlam
  apply hv
  ext i
  have hi := congrFun hpow i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left hlampow

/-- **`ℤ / 5 ℤ` genuine real non-principal eigenvalue (`|λ₂(5)| > 0.70`) & strict non-nilpotency**:
unlike nilpotent `2^K · 3^M`, `(P_5 - J_5 / 5)^k ≠ 0` for every `k : ℕ`, witnessed by an exact
real eigenvector `v ∈ 1^⊥` with `-1 ≤ λ < -7 / 10`. -/
theorem syrModPrimeP_spectral_and_nonNilpotent_5 :
    (∃ lam : ℝ, ∃ v : Fin 5 → ℝ,
      v ≠ 0 ∧ (∑ i, v i = 0) ∧ Matrix.mulVec (matRatToReal (syrModPrimeP 5 4)) v = lam • v ∧
        (7 / 10 : ℝ) < |lam| ∧ |lam| ≤ 1) ∧
      (∀ k : ℕ, (syrModPrimeP 5 4 - unifRankOneMat 5) ^ k ≠ 0) := by
  let f : ℝ → ℝ := fun x => 15 * x ^ 4 + 2 * x ^ 3 - 8 * x ^ 2 + 1
  have hf_cont : Continuous f := by continuity
  have hf_neg1 : f (-1) = 6 := by norm_num [f]
  have hf_end : f (-7 / 10) = -9 / 2000 := by norm_num [f]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (-7 / 10)) (f (-1)) := by
    rw [hf_neg1, hf_end]
    exact ⟨by norm_num, by norm_num⟩
  rcases intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -7 / 10) hf_cont.continuousOn h0_mem with
    ⟨lam, hlam_Icc, hlam_root⟩
  have hlam_ne : lam ≠ -7 / 10 := by
    intro heq
    rw [heq, hf_end] at hlam_root
    norm_num at hlam_root
  have hlam_lt : lam < -7 / 10 := lt_of_le_of_ne hlam_Icc.2 hlam_ne
  have hlam_ge : -1 ≤ lam := hlam_Icc.1
  have hlam_abs_gt : (7 / 10 : ℝ) < |lam| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hlam_abs_le : |lam| ≤ 1 := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hv_ne : eigenPolyVec5 lam ≠ 0 := by
    intro hzero
    have h4 := congrFun hzero 4
    norm_num [eigenPolyVec5] at h4
  have hv_sum : ∑ i : Fin 5, eigenPolyVec5 lam i = 0 := by
    simp [Fin.sum_univ_five, eigenPolyVec5]
    ring
  have hnum_eq : ∀ i j : Fin 5, syrModPrimePNum 5 4 i j = syrModPrimeP5Ref i j := by decide
  have hmat_entry : ∀ i j : Fin 5,
      matRatToReal (syrModPrimeP 5 4) i j = ((syrModPrimeP5Ref i j : ℤ) : ℝ) / 15 := by
    intro i j
    simp only [matRatToReal, syrModPrimeP, scaledIntMat, Matrix.of_apply, hnum_eq i j]
    have h15 : (((2 ^ 4 - 1 : ℤ) : ℚ) : ℝ) = 15 := by norm_num
    rw [Rat.cast_div, h15]
    simp
  have hv_eig :
      Matrix.mulVec (matRatToReal (syrModPrimeP 5 4)) (eigenPolyVec5 lam) =
        lam • eigenPolyVec5 lam := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hmat_entry, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [syrModPrimeP5Ref, eigenPolyVec5] <;> norm_num
    · apply sub_eq_zero.mp
      calc
        _ = -4 * (15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1) := by ring
        _ = 0 := by rw [show 15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = -(15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1) := by ring
        _ = 0 := by rw [show 15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = -(15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1) := by ring
        _ = 0 := by rw [show 15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = 6 * (15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1) := by ring
        _ = 0 := by rw [show 15 * lam ^ 4 + 2 * lam ^ 3 - 8 * lam ^ 2 + 1 = f lam by rfl, hlam_root]; ring
    · ring
  have hlam_ne0 : lam ≠ 0 := by linarith
  refine ⟨⟨lam, eigenPolyVec5 lam, hv_ne, hv_sum, hv_eig, hlam_abs_gt, hlam_abs_le⟩,
    syrModPrimeP_centered_pow_nonzero (syrModPrimeP 5 4) lam hlam_ne0 (eigenPolyVec5 lam)
      hv_ne hv_sum hv_eig⟩

/-- **`ℤ / 7 ℤ` genuine real non-principal eigenvalue (`|λ₂(7)| > 0.52`) & strict non-nilpotency**:
`(P_7 - J_7 / 7)^k ≠ 0` for every `k : ℕ`, witnessed by an exact real eigenvector `v ∈ 1^⊥` with
`52 / 100 < λ ≤ 1`. -/
theorem syrModPrimeP_spectral_and_nonNilpotent_7 :
    (∃ lam : ℝ, ∃ v : Fin 7 → ℝ,
      v ≠ 0 ∧ (∑ i, v i = 0) ∧ Matrix.mulVec (matRatToReal (syrModPrimeP 7 3)) v = lam • v ∧
        (52 / 100 : ℝ) < |lam| ∧ |lam| ≤ 1) ∧
      (∀ k : ℕ, (syrModPrimeP 7 3 - unifRankOneMat 7) ^ k ≠ 0) := by
  let f : ℝ → ℝ := fun x => 49 * x ^ 6 - 8 * x ^ 4 + 2 * x ^ 2 - 1
  have hf_cont : Continuous f := by continuity
  have hf_end : f (52 / 100) = -18400734 / 244140625 := by norm_num [f]
  have hf_1 : f 1 = 42 := by norm_num [f]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (52 / 100)) (f 1) := by
    rw [hf_end, hf_1]
    exact ⟨by norm_num, by norm_num⟩
  rcases intermediate_value_Icc (by norm_num : (52 / 100 : ℝ) ≤ 1) hf_cont.continuousOn h0_mem with
    ⟨lam, hlam_Icc, hlam_root⟩
  have hlam_ne : lam ≠ 52 / 100 := by
    intro heq
    rw [heq, hf_end] at hlam_root
    norm_num at hlam_root
  have hlam_gt : (52 / 100 : ℝ) < lam := lt_of_le_of_ne hlam_Icc.1 (Ne.symm hlam_ne)
  have hlam_le : lam ≤ 1 := hlam_Icc.2
  have hlam_abs_gt : (52 / 100 : ℝ) < |lam| := by
    rw [abs_of_pos (by linarith)]
    exact hlam_gt
  have hlam_abs_le : |lam| ≤ 1 := by
    rw [abs_of_pos (by linarith)]
    exact hlam_le
  have hv_ne : eigenPolyVec7 lam ≠ 0 := by
    intro hzero
    have h6 := congrFun hzero 6
    norm_num [eigenPolyVec7] at h6
  have hv_sum : ∑ i : Fin 7, eigenPolyVec7 lam i = 0 := by
    simp [Fin.sum_univ_seven, eigenPolyVec7]
    ring
  have hnum_eq : ∀ i j : Fin 7, syrModPrimePNum 7 3 i j = syrModPrimeP7Ref i j := by decide
  have hmat_entry : ∀ i j : Fin 7,
      matRatToReal (syrModPrimeP 7 3) i j = ((syrModPrimeP7Ref i j : ℤ) : ℝ) / 7 := by
    intro i j
    simp only [matRatToReal, syrModPrimeP, scaledIntMat, Matrix.of_apply, hnum_eq i j]
    have h7 : (((2 ^ 3 - 1 : ℤ) : ℚ) : ℝ) = 7 := by norm_num
    rw [Rat.cast_div, h7]
    simp
  have hv_eig :
      Matrix.mulVec (matRatToReal (syrModPrimeP 7 3)) (eigenPolyVec7 lam) =
        lam • eigenPolyVec7 lam := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, hmat_entry, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [syrModPrimeP7Ref, eigenPolyVec7] <;> norm_num
    · apply sub_eq_zero.mp
      calc
        _ = -62 * (49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1) := by ring
        _ = 0 := by rw [show 49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = -54 * (49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1) := by ring
        _ = 0 := by rw [show 49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = 76 * (49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1) := by ring
        _ = 0 := by rw [show 49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = -5 * (49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1) := by ring
        _ = 0 := by rw [show 49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = 35 * (49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1) := by ring
        _ = 0 := by rw [show 49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1 = f lam by rfl, hlam_root]; ring
    · apply sub_eq_zero.mp
      calc
        _ = 10 * (49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1) := by ring
        _ = 0 := by rw [show 49 * lam ^ 6 - 8 * lam ^ 4 + 2 * lam ^ 2 - 1 = f lam by rfl, hlam_root]; ring
    · ring
  have hlam_ne0 : lam ≠ 0 := by linarith
  refine ⟨⟨lam, eigenPolyVec7 lam, hv_ne, hv_sum, hv_eig, hlam_abs_gt, hlam_abs_le⟩,
    syrModPrimeP_centered_pow_nonzero (syrModPrimeP 7 3) lam hlam_ne0 (eigenPolyVec7 lam)
      hv_ne hv_sum hv_eig⟩

/-! ## Part 4: Master Capstone -/

/-- **Master Capstone (`[EJ1] + [EK1]`)**:
unifies general `M`-step `a^M`-memory annihilation, exact `K - 1` uniform rank-1 collapse on
`(ℤ / 2^K ℤ)^×` (`K = 2, 3, 4, 5`), exact `t_mix = K + M - 1` coupled `(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^×`
collapse (`(2, 1), (3, 1), (4, 1), (2, 2)`), exact `3^M` (`2×, 11×, >29×`) and `5^M` (`8×, 128×`)
stationary bias measures, and the prime-to-`6` `ℤ / 5ℤ`, `ℤ / 7ℤ` doubly-stochastic non-nilpotent
contrast (`(P_p - J_p / p)^k ≠ 0`, `|λ₂(5)| > 0.70`, `|λ₂(7)| > 0.52`). -/
theorem nilpotent_modular_mixing_and_adic_bias_duality_master :
    (∀ (a M : ℕ) (s : ℤ) (vs : List ℕ) (_ : M ≤ vs.length) (y₁ y₂ : ZMod (a ^ M)),
        syrWordMod a M s vs y₁ = syrWordMod a M s vs y₂) ∧
      ((dyadicBitKer 3 2) ^ 1 = unifRankOneMat 2 ∧
       (dyadicBitKer 3 3) ^ 2 = unifRankOneMat 4 ∧
       (dyadicBitKer 3 4) ^ 3 = unifRankOneMat 8 ∧
       (dyadicBitKer 3 5) ^ 4 = unifRankOneMat 16) ∧
      ((jointBitModKer 4 1) ^ 4 = Matrix.of (fun _ j => (jointProdM1Num 4 j : ℚ) / 24) ∧
       (jointBitModKer 2 2) ^ 3 = Matrix.of (fun _ j => (jointProd22Num j : ℚ) / 126)) ∧
      (syr3Mod3Pi 2 / syr3Mod3Pi 1 = 2 ∧
       syr3Mod9Pi 8 / syr3Mod9Pi 7 = 11 ∧
       (29 : ℚ) < syr3Mod27Pi 26 / syr3Mod27Pi 25 ∧
       syr5Mod5Pi 3 / syr5Mod5Pi 1 = 8 ∧
       syr5Mod25Pi 8 / syr5Mod25Pi 11 = 128) ∧
      (Matrix.vecMul (unifVec 5) (syrModPrimeP 5 4) = unifVec 5 ∧
       Matrix.vecMul (unifVec 7) (syrModPrimeP 7 3) = unifVec 7 ∧
       (∑ i : Fin 5, ((syrModPrimeP 5 4 - unifRankOneMat 5) ^ 2) i i) = 244 / 225 ∧
       (∑ i : Fin 7, ((syrModPrimeP 7 3 - unifRankOneMat 7) ^ 2) i i) = 16 / 49 ∧
       (∀ k : ℕ, (syrModPrimeP 5 4 - unifRankOneMat 5) ^ k ≠ 0) ∧
       (∀ k : ℕ, (syrModPrimeP 7 3 - unifRankOneMat 7) ^ k ≠ 0) ∧
       (∃ lam : ℝ, ∃ v : Fin 5 → ℝ,
         v ≠ 0 ∧ (∑ i, v i = 0) ∧ Matrix.mulVec (matRatToReal (syrModPrimeP 5 4)) v = lam • v ∧
           (7 / 10 : ℝ) < |lam| ∧ |lam| ≤ 1) ∧
       (∃ lam : ℝ, ∃ v : Fin 7 → ℝ,
         v ≠ 0 ∧ (∑ i, v i = 0) ∧ Matrix.mulVec (matRatToReal (syrModPrimeP 7 3)) v = lam • v ∧
           (52 / 100 : ℝ) < |lam| ∧ |lam| ≤ 1)) := by
  refine ⟨fun a M s vs hlen y₁ y₂ => syrWordMod_indep_of_le_length a M s vs hlen y₁ y₂,
    ⟨dyadicBitKer_collapse_K2.2.1, dyadicBitKer_collapse_K3.2.1,
     dyadicBitKer_collapse_K4.2.1, dyadicBitKer_collapse_K5.2.1⟩,
    ⟨jointBitModKer_collapse_4_1.2, jointBitModKer_collapse_2_2.2⟩,
    ⟨syr3Mod3_stationary.2.2.2, syr3Mod9_stationary.2.2.2, syr3Mod27_stationary.2.2.2.2.2,
     syr5Mod5_stationary.2.2.2, syr5Mod25_stationary.2.2.2.2.2⟩,
    ⟨syrModPrimeP_doublyStochastic_5.2.2, syrModPrimeP_doublyStochastic_7.2.2,
     syrModPrimeP_trace_center_sq_5.2.2, syrModPrimeP_trace_center_sq_7.2.2,
     syrModPrimeP_spectral_and_nonNilpotent_5.2, syrModPrimeP_spectral_and_nonNilpotent_7.2,
     syrModPrimeP_spectral_and_nonNilpotent_5.1, syrModPrimeP_spectral_and_nonNilpotent_7.1⟩⟩

end NilpotentModularMixingAndAdicBiasDuality

end Collatz

end
