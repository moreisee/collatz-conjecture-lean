module

public import Collatz.Basic
public import Collatz.NilpotentModularMixingAndAdicBiasDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Krasikov–Lagarias Backward Perron Operator and Finite-Horizon Syracuse Entropy Law (`[FL1]`)

This module formalizes the backward Krasikov–Lagarias `3`-adic Perron–Frobenius duality and the
exact finite-horizon Syracuse `2`-adic valuation CLT constant (`2.409` / variance `2`):

1. **Part 1 — Exact Krasikov–Lagarias `s = 1` Backward Operator `B_M(1)` & Index-`M` Nilpotent Collapse**:
   - `unitRes` / `resIdx` bijectively index the `φ(3^M) = 2 · 3^(M - 1)` units `(ℤ/3^M ℤ)^×`.
   - `krasikovMatQ M` sums `(1 / 3) · (3 / 2^v) / (1 - 2^{-2·3^M})` across `c ∈ {0, 1, 2}` and
     `1 ≤ v ≤ 2 · 3^M` over backward preimages `(2^v (y + c · 3^M) - 1) / 3 ≡ x (mod 3^M)` with
     `2^v (y + c · 3^M) ≡ 1 (mod 3)` and `≢ 1 (mod 9)`.
   - `pow_sub_idemp_eq_pow_sub`: universal matrix identity `(B - E)^k = B^k - E` whenever
     `B * E = E`, `E * B = E`, `E^2 = E` (`(B - E)^M = 0` when `B^M = E`).
   - Exact certified closures for `M = 1` (`2 × 2`), `M = 2` (`6 × 6`), and `M = 3` (`18 × 18` via
     `B_3 = U_3 * V_3`, `V_3 * U_3 = B_2`): row sums `= 1`, **`B_M^M = 1 ⊗ π_{3^M}`**, exact
     Jordan nilpotency **`(B_M - 1 ⊗ π_{3^M})^M = 0`**, and exact identification with forward
     stationary distributions `syr3Mod3Pi`, `syr3Mod9Pi`, `syr3Mod27Pi` (`[8,16,11,4,2,22]/63` at `M = 2`).

2. **Part 2 — Symbolic Real-`s` Krasikov–Lagarias Perron Eigenvalue `λ_PF(s) = 3^{s-1} / (2^s - 1)`**:
   - Parameterized real matrices `krasikovMatR M s` for all real `s > 0` (`r := 2^{-s}`, `c_3 := 3^{s-1}`).
   - At `s = 1`, `krasikovMatR M 1` recovers `(krasikovMatQ M : ℝ)`.
   - Closed-form symbolic row formulas for `M = 1` and `M = 2` (`2`-row structure `[a,b,c,d,e,f]` and
     `[e,d,a,f,c,b]` with `denom = 1 - r^6`) yielding exact right Perron vector `1`, normalized left
     Perron vector `krasikovLeftVec2 s`, `Tr(B_2(s)) = λ_PF(s)`, **`B_2(s)^2 = λ_PF(s)^2 • (1 ⊗ v_L)`**,
     and symbolic Jordan nilpotency **`(B_2(s) - λ_PF(s) • (1 ⊗ v_L))^2 = 0`**.
   - Universal supercriticality `0 < s < 1 → 1 < λ_PF(s)` (via MVT on `2^x - 3^{x-1}`) plus certified
     rational specializations at `s = 1/2`, `s = 4/5`, and `s = 21/25` (`λ_PF(0.84) > 106/100`).

3. **Part 3 — Exact Finite-Horizon Syracuse `v_2`-Entropy & Variance-`2` CLT Constant (`2.409`)**:
   - Exact finite sums `∑_{k=1}^K 2^{-k} = 1 - 2^{-K}`, `∑_{k=1}^K k · 2^{-k} = 2 - (K + 2) / 2^K`,
     and **`∑_{k=1}^K (k - 2)^2 · 2^{-k} = 2 - (K^2 + 2) / 2^K`** (converging exponentially to `2`).
   - Exact deterministic valuation `syrStepValL L m = min (L + 1) (twoVal (3 * (2 * m + 1) + 1))`
     across all `2^L` odd residues: `E[v] = 2 - 2^{-L}`, `E[(v - 2)^2] = 2 - (2 L + 1) / 2^L`,
     and `O_t`-block variance scaling `O_t · σ_L^2 → 2 · O_t` (`Var[V_t - 2 O_t] → 2 O_t`).
   - Certified Syracuse stopping-drift enclosure **`2409 / 1000 < Real.log 2 / Real.log (4 / 3) < 2410 / 1000`**
     (`2^84 < 3^53` and `3^147 < 2^233`, matching `[FL1]`'s `2.409331`).

4. **Part 4 — Master Capstone**: `krasikov_lagarias_backward_perron_and_entropy_law_master`.
-/

@[expose] public section

namespace Collatz

namespace KrasikovLagariasBackwardPerronAndFiniteHorizonEntropyLaw

open scoped BigOperators
open NilpotentModularMixingAndAdicBiasDuality

/-! ## Part 1: Exact Krasikov–Lagarias `s = 1` Backward Operator & Index-`M` Nilpotent Collapse -/

/-- Canonical index-to-unit map `i ↦ 3 * (i / 2) + (i % 2 + 1)` enumerating `(ℤ/3^M ℤ)^×`. -/
def unitRes (i : ℕ) : ℕ :=
  3 * (i / 2) + (i % 2 + 1)

/-- Inverse unit-to-index map `r ↦ 2 * (r / 3) + (r % 3 - 1)` on `{r | r % 3 ≠ 0}`. -/
def resIdx (r : ℕ) : ℕ :=
  2 * (r / 3) + (r % 3 - 1)

theorem unitRes_lt {M i : ℕ} (hM : 1 ≤ M) (hi : i < 2 * 3 ^ (M - 1)) : unitRes i < 3 ^ M := by
  unfold unitRes
  have hM1 : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  omega

theorem unitRes_mod_three (i : ℕ) : unitRes i % 3 ≠ 0 := by
  unfold unitRes
  omega

theorem resIdx_unitRes (i : ℕ) : resIdx (unitRes i) = i := by
  unfold resIdx unitRes
  omega

theorem unitRes_resIdx {r : ℕ} (hr : r % 3 ≠ 0) : unitRes (resIdx r) = r := by
  unfold unitRes resIdx
  omega

theorem resIdx_lt {M r : ℕ} (hM : 1 ≤ M) (hr_lt : r < 3 ^ M) (_hr3 : r % 3 ≠ 0) :
    resIdx r < 2 * 3 ^ (M - 1) := by
  unfold resIdx
  have hM1 : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  omega

/-- Unit residue equivalence `Fin (2 * 3 ^ (M - 1)) ≃ {r : Fin (3 ^ M) // r.val % 3 ≠ 0}`. -/
def unitResEquiv (M : ℕ) (hM : 1 ≤ M) :
    Fin (2 * 3 ^ (M - 1)) ≃ { r : Fin (3 ^ M) // r.val % 3 ≠ 0 } where
  toFun i := ⟨⟨unitRes i.val, unitRes_lt hM i.isLt⟩, unitRes_mod_three i.val⟩
  invFun r := ⟨resIdx r.val.val, resIdx_lt hM r.val.isLt r.property⟩
  left_inv i := Fin.ext (resIdx_unitRes i.val)
  right_inv r := Subtype.ext (Fin.ext (unitRes_resIdx r.property))

/-- Exact rational Krasikov–Lagarias `s = 1` backward transfer matrix `B_M(1)` on `(ℤ/3^M ℤ)^×`. -/
def krasikovMatQ (M : ℕ) : Matrix (Fin (2 * 3 ^ (M - 1))) (Fin (2 * 3 ^ (M - 1))) ℚ :=
  let m := 3 ^ M
  let m1 := 3 ^ (M + 1)
  let per1 := 2 * 3 ^ M
  Matrix.of fun i j =>
    let x := unitRes i.val
    let y := unitRes j.val
    (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 per1,
      let val := (2 ^ v * (y + c * m)) % m1
      if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % m = x then
        ((2 ^ (per1 - v) : ℕ) : ℚ)
      else 0) / ((2 ^ per1 - 1 : ℕ) : ℚ)

/-- Rank-1 matrix `1 ⊗ v` with every row equal to `v`. -/
def outerOne {n : Type*} [Fintype n] (v : n → ℚ) : Matrix n n ℚ :=
  Matrix.of fun _ j => v j

/-- Universal rank-1 idempotent expansion theorem: if `B * E = E`, `E * B = E`, and `E * E = E`,
then `(B - E)^k = B^k - E` for all `k ≥ 1`; in particular, `B^M = E` implies `(B - E)^M = 0`. -/
theorem pow_sub_idemp_eq_pow_sub {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Ring R] {B E : Matrix n n R}
    (hBE : B * E = E) (hEB : E * B = E) (hEE : E * E = E) :
    (∀ k : ℕ, 1 ≤ k → (B - E) ^ k = B ^ k - E) ∧
    (∀ M : ℕ, 1 ≤ M → B ^ M = E → (B - E) ^ M = 0) := by
  have hpowBE : ∀ k : ℕ, B ^ k * E = E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hBE, ih]
  have hpow : ∀ k : ℕ, 1 ≤ k → (B - E) ^ k = B ^ k - E := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
            have hk' : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
            rw [pow_succ, ih hk', pow_succ]
            calc (B ^ (k' + 1) - E) * (B - E)
                = B ^ (k' + 1) * B - B ^ (k' + 1) * E - E * B + E * E := by noncomm_ring
              _ = B ^ (k' + 1) * B - E - E + E := by rw [hpowBE (k' + 1), hEB, hEE]
              _ = B ^ (k' + 1) * B - E := by noncomm_ring
  refine ⟨hpow, fun M hM hBM => ?_⟩
  rw [hpow M hM, hBM, sub_self]

/-- Any Markov matrix `B` (`B *ᵥ 1 = 1`) on a nonempty finite index set satisfying `B^M = 1 ⊗ π`
(`M ≥ 1`) automatically satisfies `∑ π = 1`, `π^T * B = π^T`, and index-`M` Jordan nilpotency
`(B - 1 ⊗ π)^M = 0`. -/
theorem pow_sub_outerOne_zero_of_pow_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℚ} {π : n → ℚ} {M : ℕ} (hM : 1 ≤ M)
    (hrow : ∀ i : n, ∑ j : n, B i j = 1)
    (hBM : B ^ M = outerOne π) :
    (∑ j : n, π j = 1) ∧
    (Matrix.vecMul π B = π) ∧
    ((B - outerOne π) ^ M = 0) := by
  have hpow_row : ∀ k : ℕ, ∀ i : n, ∑ j : n, (B ^ k) i j = 1 := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
        intro i
        simp_rw [pow_succ, Matrix.mul_apply]
        calc ∑ j : n, ∑ z : n, (B ^ k) i z * B z j
            = ∑ z : n, ∑ j : n, (B ^ k) i z * B z j := Finset.sum_comm
          _ = ∑ z : n, (B ^ k) i z * ∑ j : n, B z j := by
              refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ z : n, (B ^ k) i z := by
              refine Finset.sum_congr rfl fun z _ => by rw [hrow z, mul_one]
          _ = 1 := ih i
  let i0 : n := Classical.arbitrary n
  have hsum_pi : ∑ j : n, π j = 1 := by
    calc ∑ j : n, π j = ∑ j : n, outerOne π i0 j := rfl
      _ = ∑ j : n, (B ^ M) i0 j := by rw [hBM]
      _ = 1 := hpow_row M i0
  have hEE : outerOne π * outerOne π = outerOne π := by
    ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hsum_pi, one_mul]
  have hBE : B * outerOne π = outerOne π := by
    ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hrow i, one_mul]
  have hEB : outerOne π * B = outerOne π := by
    calc outerOne π * B = B ^ M * B := by rw [hBM]
      _ = B ^ (M + 1) := (pow_succ B M).symm
      _ = B * B ^ M := pow_succ' B M
      _ = B * outerOne π := by rw [hBM]
      _ = outerOne π := hBE
  have hvec : Matrix.vecMul π B = π := by
    ext j
    have hij := congrArg (fun X => X i0 j) hEB
    simpa only [Matrix.mul_apply, outerOne, Matrix.of_apply, Matrix.vecMul, dotProduct] using hij
  exact ⟨hsum_pi, hvec, (pow_sub_idemp_eq_pow_sub hBE hEB hEE).2 M hM hBM⟩

/-- Exact unit-residue stationary vectors `π_3`, `π_9`, `π_27` on `Fin (2 * 3 ^ (M - 1))`. -/
def pi3Q : Fin 2 → ℚ := ![1 / 3, 2 / 3]

def pi9Num : Fin 6 → ℕ := ![8, 16, 11, 4, 2, 22]

def pi9Q : Fin 6 → ℚ := fun j => (pi9Num j : ℚ) / 63

def pi27Num : Fin 18 → ℕ :=
  ![9632, 19264, 5240, 8632, 2408, 10480, 17264, 12784, 23285,
    4816, 4316, 34492, 6392, 34528, 17246, 3196, 1598, 46570]

def pi27Q : Fin 18 → ℚ := fun j => (pi27Num j : ℚ) / 262143

private def b1Num (_i j : Fin 2) : ℕ :=
  if j.val = 0 then 1 else 2

private theorem krasikovMatQ_m1_num :
    ∀ i j : Fin 2,
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 6,
        let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then
          2 ^ (6 - v)
        else 0) = 21 * b1Num i j := by
  decide

/-- **`M = 1` (`2 × 2`) Exact Krasikov–Lagarias Closure (`B_1(1)`)**:
`B_1(1)` equals `1 ⊗ π_3` (`π_3 = [1/3, 2/3]`, matching `syr3Mod3Pi` on `{1, 2}`), satisfies
`B_1 *ᵥ 1 = 1`, `π_3^T * B_1 = π_3^T`, and **`B_1 - 1 ⊗ π_3 = 0`** (rank `1` in `1` step!). -/
theorem krasikovMatQ_m1_exact :
    (krasikovMatQ 1 = outerOne pi3Q) ∧
    (Matrix.mulVec (krasikovMatQ 1) (fun _ => 1) = fun _ => 1) ∧
    (∑ j : Fin 2, pi3Q j = 1) ∧
    (Matrix.vecMul pi3Q (krasikovMatQ 1) = pi3Q) ∧
    (krasikovMatQ 1 - outerOne pi3Q = 0) ∧
    (∀ j : Fin 2, pi3Q j = syr3Mod3Pi ⟨unitRes j.val,
      by have h := unitRes_lt (M := 1) (by decide) j.isLt; norm_num at h; exact h⟩) := by
  have hB : krasikovMatQ 1 = outerOne pi3Q := by
    ext i j
    unfold krasikovMatQ outerOne
    have hn := krasikovMatQ_m1_num i j
    have hnQ :
        (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 6,
          let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then
            ((2 ^ (6 - v) : ℕ) : ℚ)
          else 0) = ((21 * b1Num i j : ℕ) : ℚ) := by
      have hcast := congrArg (Nat.cast (R := ℚ)) hn
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using hcast
    have hnorm :
        (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 (2 * 3 ^ 1),
          let val := (2 ^ v * (unitRes j.val + c * 3 ^ 1)) % 3 ^ (1 + 1)
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 ^ 1 = unitRes i.val then
            ((2 ^ (2 * 3 ^ 1 - v) : ℕ) : ℚ)
          else 0) =
        (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 6,
          let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then
            ((2 ^ (6 - v) : ℕ) : ℚ)
          else 0) := by
      norm_num
    simp only [Matrix.of_apply]
    rw [hnorm, hnQ]
    fin_cases i <;> fin_cases j <;> norm_num [pi3Q, b1Num]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, krasikovMatQ 1 i j = 1 := by
    intro i; rw [hB]; fin_cases i <;> norm_num [outerOne, pi3Q]
  have hmulv : Matrix.mulVec (krasikovMatQ 1) (fun _ => 1) = fun _ => 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, mul_one]; exact hrow i
  have hnilp := pow_sub_outerOne_zero_of_pow_eq (M := 1) (by decide) hrow (by rw [pow_one, hB])
  have hnilp1 : krasikovMatQ 1 - outerOne pi3Q = 0 := by simpa only [pow_one] using hnilp.2.2
  have hlink : ∀ j : Fin 2, pi3Q j = syr3Mod3Pi ⟨unitRes j.val,
      by have h := unitRes_lt (M := 1) (by decide) j.isLt; norm_num at h; exact h⟩ := by
    intro j; fin_cases j <;> norm_num [pi3Q, syr3Mod3Pi, syr3Mod3Num, unitRes]
  exact ⟨hB, hmulv, hnilp.1, hnilp.2.1, hnilp1, hlink⟩

/-- Integer numerator matrix of `B_2(1)` (`1/63` scaling). -/
def b2NumMat : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of
    ![![16, 32, 1, 8, 4, 2],
      ![4, 8, 16, 2, 1, 32],
      ![16, 32, 1, 8, 4, 2],
      ![4, 8, 16, 2, 1, 32],
      ![16, 32, 1, 8, 4, 2],
      ![4, 8, 16, 2, 1, 32]]

private theorem krasikovMatQ_m2_num :
    ∀ i j : Fin 6,
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 18,
        let val := (powModNat 2 v 27 * (unitRes j.val + c * 9)) % 27
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 9 = unitRes i.val then
          2 ^ (18 - v)
        else 0) = 4161 * b2NumMat i j := by
  decide

private theorem b2NumMat_row_sum :
    ∀ i : Fin 6, ∑ j : Fin 6, b2NumMat i j = 63 := by
  decide

private theorem b2NumMat_sq_eq_pi9 :
    ∀ i j : Fin 6, ∑ z : Fin 6, b2NumMat i z * b2NumMat z j = 63 * pi9Num j := by
  decide

/-- **`M = 2` (`6 × 6`) Exact Krasikov–Lagarias Closure (`B_2(1)`)**:
`B_2(1) = (1/63) • b2NumMat`, `B_2 *ᵥ 1 = 1`, `π_9 = [8, 16, 11, 4, 2, 22] / 63` (`syr3Mod9Pi`),
**`B_2^2 = 1 ⊗ π_9`**, and **exact Jordan nilpotency `(B_2 - 1 ⊗ π_9)^2 = 0`**, with marginal
projection `(8 + 11 + 2)/63 = 1/3` and `(16 + 4 + 22)/63 = 2/3`. -/
theorem krasikovMatQ_m2_exact :
    (krasikovMatQ 2 = Matrix.of (fun i j => (b2NumMat i j : ℚ) / 63)) ∧
    (Matrix.mulVec (krasikovMatQ 2) (fun _ => 1) = fun _ => 1) ∧
    (∑ j : Fin 6, pi9Q j = 1) ∧
    (Matrix.vecMul pi9Q (krasikovMatQ 2) = pi9Q) ∧
    ((krasikovMatQ 2) ^ 2 = outerOne pi9Q) ∧
    ((krasikovMatQ 2 - outerOne pi9Q) ^ 2 = 0) ∧
    (∀ j : Fin 6, pi9Q j = syr3Mod9Pi ⟨unitRes j.val,
      by have h := unitRes_lt (M := 2) (by decide) j.isLt; norm_num at h; exact h⟩) ∧
    (pi9Q 0 + pi9Q 2 + pi9Q 4 = 1 / 3 ∧ pi9Q 1 + pi9Q 3 + pi9Q 5 = 2 / 3) := by
  have hB : krasikovMatQ 2 = Matrix.of (fun i j => (b2NumMat i j : ℚ) / 63) := by
    ext i j
    unfold krasikovMatQ
    have hpow : ∀ v : ℕ, ∀ y c : ℕ,
        (2 ^ v * (y + c * 9)) % 27 = (powModNat 2 v 27 * (y + c * 9)) % 27 := by
      intro v y c
      have hpm : powModNat 2 v 27 % 27 = powModNat 2 v 27 := by
        rw [powModNat_eq, Nat.mod_mod]
      rw [Nat.mul_mod, ← powModNat_eq 2 v 27]
      conv_rhs => rw [Nat.mul_mod, hpm]
    have hn := krasikovMatQ_m2_num i j
    have hsum_eq :
        (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 (2 * 3 ^ 2),
          let val := (2 ^ v * (unitRes j.val + c * 3 ^ 2)) % 3 ^ (2 + 1)
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 ^ 2 = unitRes i.val then
            ((2 ^ (2 * 3 ^ 2 - v) : ℕ) : ℚ)
          else 0) = ((4161 * b2NumMat i j : ℕ) : ℚ) := by
      have hcast := congrArg (Nat.cast (R := ℚ)) hn
      rw [← hcast]
      have h32 : 3 ^ 2 = 9 := by norm_num
      have h33 : 3 ^ (2 + 1) = 27 := by norm_num
      rw [show (2 * 3 ^ 2 : ℕ) = 18 by norm_num]
      simp only [h32, h33, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hpow v (unitRes j.val) c]
    simp only [Matrix.of_apply]
    rw [hsum_eq]
    have hden : ((2 ^ (2 * 3 ^ 2) - 1 : ℕ) : ℚ) = (4161 * 63 : ℚ) := by norm_num
    rw [hden]
    push_cast
    ring
  have hrow : ∀ i : Fin 6, ∑ j : Fin 6, krasikovMatQ 2 i j = 1 := by
    intro i
    rw [hB]
    simp only [Matrix.of_apply, ← Finset.sum_div]
    have hrs : (∑ j : Fin 6, (b2NumMat i j : ℚ)) = 63 := by
      have h := congrArg (Nat.cast (R := ℚ)) (b2NumMat_row_sum i)
      simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
    rw [hrs]; norm_num
  have hmulv : Matrix.mulVec (krasikovMatQ 2) (fun _ => 1) = fun _ => 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, mul_one]; exact hrow i
  have hsq : (krasikovMatQ 2) ^ 2 = outerOne pi9Q := by
    ext i j
    rw [pow_two, Matrix.mul_apply, hB]
    simp only [Matrix.of_apply, outerOne, pi9Q]
    change (∑ z : Fin 6, ((b2NumMat i z : ℚ) / 63) * ((b2NumMat z j : ℚ) / 63)) =
      (pi9Num j : ℚ) / 63
    have hconv :
        (∑ z : Fin 6, ((b2NumMat i z : ℚ) / 63) * ((b2NumMat z j : ℚ) / 63)) =
          (∑ z : Fin 6, (b2NumMat i z * b2NumMat z j : ℕ) : ℚ) / (63 * 63) := by
      simp only [Nat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hconv]
    have hmat := congrArg (Nat.cast (R := ℚ)) (b2NumMat_sq_eq_pi9 i j)
    simp only [Nat.cast_sum] at hmat
    rw [hmat]
    push_cast
    ring
  have hnilp := pow_sub_outerOne_zero_of_pow_eq (M := 2) (by decide) hrow hsq
  have hlink : ∀ j : Fin 6, pi9Q j = syr3Mod9Pi ⟨unitRes j.val,
      by have h := unitRes_lt (M := 2) (by decide) j.isLt; norm_num at h; exact h⟩ := by
    intro j; fin_cases j <;> norm_num [pi9Q, pi9Num, syr3Mod9Pi, syr3Mod9Num, unitRes]
  have hmarg : pi9Q 0 + pi9Q 2 + pi9Q 4 = 1 / 3 ∧ pi9Q 1 + pi9Q 3 + pi9Q 5 = 2 / 3 := by
    norm_num [pi9Q, pi9Num]
  exact ⟨hB, hmulv, hnilp.1, hnilp.2.1, hsq, hnilp.2.2, hlink, hmarg⟩

/-! ### `M = 3` (`18 × 18`) Block Rank Factorization `B_3 = U_3 * V_3` (`V_3 * U_3 = B_2`) -/

def v3Row0 : Fin 18 → ℕ :=
  ![65536, 131072, 1, 8, 16384, 2, 16, 2048, 64, 32768, 4, 8192, 1024, 32, 4096, 512, 256, 128]
def v3Row1 : Fin 18 → ℕ :=
  ![4, 8, 16, 128, 1, 32, 256, 32768, 1024, 2, 64, 131072, 16384, 512, 65536, 8192, 4096, 2048]
def v3Row2 : Fin 18 → ℕ :=
  ![1024, 2048, 4096, 32768, 256, 8192, 65536, 32, 1, 512, 16384, 128, 16, 131072, 64, 8, 4, 2]
def v3Row3 : Fin 18 → ℕ :=
  ![16384, 32768, 65536, 2, 4096, 131072, 4, 512, 16, 8192, 1, 2048, 256, 8, 1024, 128, 64, 32]
def v3Row4 : Fin 18 → ℕ :=
  ![16, 32, 64, 512, 4, 128, 1024, 131072, 4096, 8, 256, 2, 65536, 2048, 1, 32768, 16384, 8192]
def v3Row5 : Fin 18 → ℕ :=
  ![256, 512, 1024, 8192, 64, 2048, 16384, 8, 65536, 128, 4096, 32, 4, 32768, 16, 2, 1, 131072]

/-- Integer numerator of the `6 × 18` transition block `V_3` (`1 / 262143` scaling). -/
def v3Num (k : Fin 6) (j : Fin 18) : ℕ :=
  match k.val with
  | 0 => v3Row0 j
  | 1 => v3Row1 j
  | 2 => v3Row2 j
  | 3 => v3Row3 j
  | 4 => v3Row4 j
  | _ => v3Row5 j

private theorem check_v3_match :
    ∀ k : Fin 6, ∀ j : Fin 18,
      (∑ v0 ∈ Finset.Icc 1 18,
        let r0 := (powModNat 2 v0 27 * unitRes j.val) % 27
        if r0 % 3 = 1 ∧ r0 % 9 ≠ 1 ∧ ((r0 - 1) / 3) % 9 = unitRes k.val then
          2 ^ (18 - v0)
        else 0) = v3Num k j := by
  decide

private theorem check_v3_row_sum :
    ∀ k : Fin 6, ∑ j : Fin 18, v3Num k j = 262143 := by
  decide

private theorem check_v3_vu_eq_b2 :
    ∀ k m : Fin 6,
      v3Num k ⟨m.val, by omega⟩ + v3Num k ⟨m.val + 6, by omega⟩ + v3Num k ⟨m.val + 12, by omega⟩ =
        4161 * b2NumMat k m := by
  decide

private theorem check_pi9_v3_eq_pi27 :
    ∀ j : Fin 18, ∑ m : Fin 6, pi9Num m * v3Num m j = 63 * pi27Num j := by
  decide

/-- Left `18 × 6` lift matrix `U_3(i, k) = δ_{i % 6, k}`. -/
def u3MatQ : Matrix (Fin 18) (Fin 6) ℚ :=
  Matrix.of fun i k => if i.val % 6 = k.val then 1 else 0

/-- Right `6 × 18` transition matrix `V_3(k, j) = v3Num(k, j) / 262143`. -/
def v3MatQ : Matrix (Fin 6) (Fin 18) ℚ :=
  Matrix.of fun k j => (v3Num k j : ℚ) / 262143

private theorem krasikovMatQ_m3_per_reduce (i j : Fin 18) :
    krasikovMatQ 3 i j = v3MatQ ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ j := by
  unfold krasikovMatQ v3MatQ
  simp only [Matrix.of_apply]
  have h2_54 : (2 * 3 ^ 3 : ℕ) = 54 := by norm_num
  have h3_3 : (3 ^ 3 : ℕ) = 27 := by norm_num
  have h3_4 : (3 ^ (3 + 1) : ℕ) = 81 := by norm_num
  rw [h2_54, h3_3, h3_4]
  set y : ℕ := unitRes j.val
  set x : ℕ := unitRes i.val
  have hy_lt : y < 27 := unitRes_lt (M := 3) (by decide) j.isLt
  have hx_lt : x < 27 := unitRes_lt (M := 3) (by decide) i.isLt
  -- Step 1: reduce `v ∈ Icc 1 54` to `(q, v0) ∈ range 3 ×ˢ Icc 1 18`
  have hsum_split :
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 54,
        let val := (2 ^ v * (y + c * 27)) % 81
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then
          ((2 ^ (54 - v) : ℕ) : ℚ)
        else 0) =
      (∑ q ∈ Finset.range 3, ∑ v0 ∈ Finset.Icc 1 18,
        ((2 ^ (54 - (v0 + 18 * q)) : ℕ) : ℚ) *
          (∑ c ∈ Finset.range 3,
            let val := (2 ^ (v0 + 18 * q) * (y + c * 27)) % 81
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0)) := by
    rw [Finset.sum_comm]
    have hswap :
        (∑ v ∈ Finset.Icc 1 54, ∑ c ∈ Finset.range 3,
          let val := (2 ^ v * (y + c * 27)) % 81
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then
            ((2 ^ (54 - v) : ℕ) : ℚ)
          else 0) =
        ∑ v ∈ Finset.Icc 1 54, ((2 ^ (54 - v) : ℕ) : ℚ) *
          (∑ c ∈ Finset.range 3,
            let val := (2 ^ v * (y + c * 27)) % 81
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only
      split_ifs <;> ring
    rw [hswap, ← Finset.sum_product']
    refine Finset.sum_bij' (fun v _ => ((v - 1) / 18, (v - 1) % 18 + 1))
      (fun p _ => p.2 + 18 * p.1) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      simp only [Finset.mem_Icc]
      omega
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      ext <;> simp only <;> omega
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      have hveq : (v - 1) % 18 + 1 + 18 * ((v - 1) / 18) = v := by omega
      simp only [hveq]
  -- Step 2: show `c`-sum is independent of `q ∈ {0, 1, 2}`
  have hc_indep : ∀ q ∈ Finset.range 3, ∀ v0 ∈ Finset.Icc 1 18,
      (∑ c ∈ Finset.range 3,
        let val := (2 ^ (v0 + 18 * q) * (y + c * 27)) % 81
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) =
      (∑ c ∈ Finset.range 3,
        let val := (2 ^ v0 * (y + c * 27)) % 81
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) := by
    intro q hq v0 _
    have hq3 : q < 3 := Finset.mem_range.mp hq
    have ha_mod : 2 ^ (18 * q) % 81 = 1 + 27 * q := by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> decide
    let shift : Fin 3 ≃ Fin 3 :=
      { toFun := fun c => ⟨(c.val + q * y) % 3, Nat.mod_lt _ (by decide)⟩
        invFun := fun c' => ⟨(c'.val + 3 - (q * y) % 3) % 3, Nat.mod_lt _ (by decide)⟩
        left_inv := fun c => Fin.ext (by dsimp only; fin_cases c <;> simp only <;> omega)
        right_inv := fun c' => Fin.ext (by dsimp only; fin_cases c' <;> simp only <;> omega) }
    have hfin3 : ∀ g : ℕ → ℚ, ∑ c ∈ Finset.range 3, g c = ∑ c : Fin 3, g c.val := fun g =>
      (Fin.sum_univ_eq_sum_range g 3).symm
    rw [hfin3, hfin3]
    refine Fintype.sum_equiv shift _ _ fun c => ?_
    have hval_eq :
        (2 ^ (v0 + 18 * q) * (y + c.val * 27)) % 81 =
          (2 ^ v0 * (y + (shift c).val * 27)) % 81 := by
      have hdm3 : c.val + q * y = 3 * ((c.val + q * y) / 3) + (c.val + q * y) % 3 :=
        (Nat.div_add_mod (c.val + q * y) 3).symm
      have h1 : (1 + 27 * q) * (y + c.val * 27) =
          y + ((c.val + q * y) % 3) * 27 +
            81 * (((c.val + q * y) / 3) + 9 * q * c.val) := by
        calc (1 + 27 * q) * (y + c.val * 27)
            = y + (c.val + q * y) * 27 + q * c.val * 729 := by ring
          _ = y + (3 * ((c.val + q * y) / 3) + (c.val + q * y) % 3) * 27 + q * c.val * 729 := by
              rw [← hdm3]
          _ = y + ((c.val + q * y) % 3) * 27 + 81 * (((c.val + q * y) / 3) + 9 * q * c.val) := by
              ring
      have hmod1 : ((1 + 27 * q) * (y + c.val * 27)) % 81 =
          (y + (shift c).val * 27) % 81 := by
        change ((1 + 27 * q) * (y + c.val * 27)) % 81 = (y + ((c.val + q * y) % 3) * 27) % 81
        rw [h1, Nat.add_mul_mod_self_left]
      have hm_lhs : (2 ^ (18 * q) * (y + c.val * 27)) % 81 = (y + (shift c).val * 27) % 81 := by
        have hlt81 : (1 + 27 * q) % 81 = 1 + 27 * q := Nat.mod_eq_of_lt (by omega)
        calc (2 ^ (18 * q) * (y + c.val * 27)) % 81
            = ((2 ^ (18 * q) % 81) * ((y + c.val * 27) % 81)) % 81 := Nat.mul_mod _ _ _
          _ = ((1 + 27 * q) * ((y + c.val * 27) % 81)) % 81 := by rw [ha_mod]
          _ = (((1 + 27 * q) % 81) * ((y + c.val * 27) % 81)) % 81 := by rw [hlt81]
          _ = ((1 + 27 * q) * (y + c.val * 27)) % 81 := (Nat.mul_mod _ _ _).symm
          _ = (y + (shift c).val * 27) % 81 := hmod1
      rw [pow_add, mul_assoc, Nat.mul_mod (2 ^ v0), hm_lhs, ← Nat.mul_mod (2 ^ v0)]
    simp only [hval_eq]
  rw [hsum_split]
  have hfact_sum :
      (∑ q ∈ Finset.range 3, ∑ v0 ∈ Finset.Icc 1 18,
        ((2 ^ (54 - (v0 + 18 * q)) : ℕ) : ℚ) *
          (∑ c ∈ Finset.range 3,
            let val := (2 ^ (v0 + 18 * q) * (y + c * 27)) % 81
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0)) =
      (1 + (2 : ℚ) ^ 18 + (2 : ℚ) ^ 36) *
        ∑ v0 ∈ Finset.Icc 1 18, ((2 ^ (18 - v0) : ℕ) : ℚ) *
          (∑ c ∈ Finset.range 3,
            let val := (2 ^ v0 * (y + c * 27)) % 81
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) := by
    have hsub1 :
        (∑ q ∈ Finset.range 3, ∑ v0 ∈ Finset.Icc 1 18,
          ((2 ^ (54 - (v0 + 18 * q)) : ℕ) : ℚ) *
            (∑ c ∈ Finset.range 3,
              let val := (2 ^ (v0 + 18 * q) * (y + c * 27)) % 81
              if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0)) =
        ∑ q ∈ Finset.range 3, ∑ v0 ∈ Finset.Icc 1 18,
          ((2 ^ (54 - (v0 + 18 * q)) : ℕ) : ℚ) *
            (∑ c ∈ Finset.range 3,
              let val := (2 ^ v0 * (y + c * 27)) % 81
              if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun v0 hv0 => ?_
      rw [hc_indep q hq v0 hv0]
    rw [hsub1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v0 hv0 => ?_
    simp only [Finset.mem_Icc] at hv0
    rw [← Finset.sum_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have e0 : 54 - (v0 + 18 * 0) = (18 - v0) + 36 := by omega
    have e1 : 54 - (v0 + 18 * 1) = (18 - v0) + 18 := by omega
    have e2 : 54 - (v0 + 18 * 2) = 18 - v0 := by omega
    rw [e0, e1, e2, pow_add, pow_add]
    push_cast
    ring
  rw [hfact_sum]
  -- Step 3: collapse `∑ c ∈ range 3` to indicator on `(powModNat 2 v0 27 * y) % 27`
  have hc_coll : ∀ v0 ∈ Finset.Icc 1 18,
      (∑ c ∈ Finset.range 3,
        let val := (2 ^ v0 * (y + c * 27)) % 81
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) =
      (let r0 := (powModNat 2 v0 27 * y) % 27
       if r0 % 3 = 1 ∧ r0 % 9 ≠ 1 ∧ ((r0 - 1) / 3) % 9 = unitRes (i.val % 6) then 1 else 0) := by
    intro v0 hv0
    set p0 := powModNat 2 v0 81
    have hp0_eq : p0 = 2 ^ v0 % 81 := powModNat_eq 2 v0 81
    have hp0_ne3 : p0 % 3 = 1 ∨ p0 % 3 = 2 := by
      have hnd : ¬ 3 ∣ 2 ^ v0 := fun hd => by
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hd
        omega
      have h81 : (2 ^ v0 % 81) % 3 = 2 ^ v0 % 3 := Nat.mod_mod_of_dvd _ (by decide)
      rw [hp0_eq]; omega
    have hr0_eq : (powModNat 2 v0 27 * y) % 27 = (p0 * y) % 27 := by
      rw [powModNat_eq, hp0_eq]
      rw [show 2 ^ v0 % 27 = (2 ^ v0 % 81) % 27 from
        (Nat.mod_mod_of_dvd (2 ^ v0) (by decide : 27 ∣ 81)).symm]
      have hL : (((2 ^ v0 % 81) % 27) * y) % 27 = ((2 ^ v0 % 81 % 27) * (y % 27)) % 27 := by
        calc (((2 ^ v0 % 81) % 27) * y) % 27
            = ((2 ^ v0 % 81 % 27 % 27) * (y % 27)) % 27 := Nat.mul_mod _ _ _
          _ = ((2 ^ v0 % 81 % 27) * (y % 27)) % 27 := by rw [Nat.mod_mod]
      rw [hL]
      exact (Nat.mul_mod (2 ^ v0 % 81) y 27).symm
    rw [hr0_eq]
    set s0 := (p0 * y) % 81
    set r0 := (p0 * y) % 27
    set d0 := s0 / 27
    have hr0_def : r0 = s0 % 27 := (Nat.mod_mod_of_dvd (p0 * y) (by decide : 27 ∣ 81)).symm
    have hs0_dec : s0 = r0 + 27 * d0 := by rw [hr0_def]; exact (Nat.mod_add_div s0 27).symm
    have hr0_lt : r0 < 27 := Nat.mod_lt _ (by decide)
    have hval_form : ∀ c : ℕ,
        (2 ^ v0 * (y + c * 27)) % 81 = r0 + 27 * ((d0 + p0 * c) % 3) := by
      intro c
      have h2m : (2 ^ v0 * (y + c * 27)) % 81 = (p0 * y + 27 * (p0 * c)) % 81 := by
        calc (2 ^ v0 * (y + c * 27)) % 81
            = ((2 ^ v0 % 81) * ((y + c * 27) % 81)) % 81 := Nat.mul_mod _ _ _
          _ = ((p0 % 81) * ((y + c * 27) % 81)) % 81 := by
                rw [hp0_eq, Nat.mod_mod_of_dvd _ (dvd_refl 81)]
          _ = (p0 * (y + c * 27)) % 81 := (Nat.mul_mod _ _ _).symm
          _ = (p0 * y + 27 * (p0 * c)) % 81 := by congr 1; ring
      rw [h2m, Nat.add_mod (p0 * y)]
      change (s0 + (27 * (p0 * c)) % 81) % 81 = _
      rw [hs0_dec]
      have h27m : (27 * (p0 * c)) % 81 = 27 * ((p0 * c) % 3) := by
        have hdm := Nat.div_add_mod (p0 * c) 3
        calc (27 * (p0 * c)) % 81
            = (27 * (3 * ((p0 * c) / 3) + (p0 * c) % 3)) % 81 := by rw [hdm]
          _ = (27 * ((p0 * c) % 3) + 81 * ((p0 * c) / 3)) % 81 := by congr 1; ring
          _ = (27 * ((p0 * c) % 3)) % 81 := Nat.add_mul_mod_self_left _ _ _
          _ = 27 * ((p0 * c) % 3) := Nat.mod_eq_of_lt (by omega)
      rw [h27m]
      have h3m : r0 + 27 * d0 + 27 * ((p0 * c) % 3) =
          r0 + 27 * ((d0 + p0 * c) % 3) + 81 * ((d0 + (p0 * c) % 3) / 3) := by
        have hm := Nat.div_add_mod (d0 + (p0 * c) % 3) 3
        have hmod : (d0 + (p0 * c) % 3) % 3 = (d0 + p0 * c) % 3 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod] at hm
        linarith
      rw [h3m, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hfin3 : ∀ g : ℕ → ℚ, ∑ c ∈ Finset.range 3, g c = ∑ c : Fin 3, g c.val := fun g =>
      (Fin.sum_univ_eq_sum_range g 3).symm
    rw [hfin3]
    have hshift_bij : ∃ e : Fin 3 ≃ Fin 3, ∀ c : Fin 3,
        ((d0 + p0 * c.val) % 3) = (e c).val := by
      rcases hp0_ne3 with hp1 | hp2
      · refine ⟨{ toFun := fun c => ⟨(d0 + c.val) % 3, Nat.mod_lt _ (by decide)⟩
                  invFun := fun c' => ⟨(c'.val + 3 - d0 % 3) % 3, Nat.mod_lt _ (by decide)⟩
                  left_inv := fun c => Fin.ext (by
                    rcases c with ⟨k, hk⟩; simp only
                    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega)
                  right_inv := fun c' => Fin.ext (by
                    rcases c' with ⟨k, hk⟩; simp only
                    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega) },
          fun c => ?_⟩
        rw [Nat.add_mod, Nat.mul_mod, hp1, one_mul, Nat.mod_mod, ← Nat.add_mod]
        rfl
      · refine ⟨{ toFun := fun c => ⟨(d0 + 2 * c.val) % 3, Nat.mod_lt _ (by decide)⟩
                  invFun := fun c' => ⟨(2 * (c'.val + 3 - d0 % 3)) % 3, Nat.mod_lt _ (by decide)⟩
                  left_inv := fun c => Fin.ext (by
                    rcases c with ⟨k, hk⟩; simp only
                    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega)
                  right_inv := fun c' => Fin.ext (by
                    rcases c' with ⟨k, hk⟩; simp only
                    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega) },
          fun c => ?_⟩
        have hm2 : (d0 + p0 * c.val) % 3 = (d0 + 2 * c.val) % 3 := by
          rw [Nat.add_mod, Nat.mul_mod p0, hp2]
          conv_rhs => rw [Nat.add_mod, Nat.mul_mod 2]
        exact hm2
    rcases hshift_bij with ⟨e, he⟩
    have he_eq :
        (∑ c : Fin 3,
          let val := (2 ^ v0 * (y + c.val * 27)) % 81
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) =
        ∑ d : Fin 3,
          let val := r0 + 27 * d.val
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0 := by
      refine Fintype.sum_equiv e _ _ fun c => ?_
      dsimp only
      rw [hval_form c.val, he c]
    rw [he_eq]
    have hx9 : x % 9 = unitRes (i.val % 6) := by
      dsimp only [x]; unfold unitRes; omega
    by_cases hr1 : r0 % 3 = 1
    · by_cases hr9 : r0 % 9 ≠ 1
      · have hcond_val : ∀ d : Fin 3,
            (r0 + 27 * d.val) % 3 = 1 ∧ (r0 + 27 * d.val) % 9 ≠ 1 := fun d => ⟨by omega, by omega⟩
        have hdiv_val : ∀ d : Fin 3,
            ((r0 + 27 * d.val - 1) / 3) % 27 = (r0 - 1) / 3 + 9 * d.val := fun d => by omega
        have hr0_div_lt : (r0 - 1) / 3 < 9 := by omega
        have hterm :
            (∑ d : Fin 3,
              let val := r0 + 27 * d.val
              if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) =
            ∑ d : Fin 3, if (r0 - 1) / 3 + 9 * d.val = x then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only
          simp only [(hcond_val d).1, eq_true (hcond_val d).2, hdiv_val d, true_and]
        rw [hterm]
        have hmod9 : ((r0 - 1) / 3) % 9 = (r0 - 1) / 3 := Nat.mod_eq_of_lt hr0_div_lt
        dsimp only
        rw [hmod9]
        simp only [hr1, hr9, ne_eq, not_false_eq_true, true_and]
        by_cases hxi : (r0 - 1) / 3 = unitRes (i.val % 6)
        · have hx_dec : x = (r0 - 1) / 3 + 9 * (x / 9) := by omega
          have hxd_lt : x / 9 < 3 := by omega
          have huniq :
              (∑ d : Fin 3, if (r0 - 1) / 3 + 9 * d.val = x then (1 : ℚ) else 0) = 1 := by
            have hd0 : ∀ d : Fin 3,
                ((r0 - 1) / 3 + 9 * d.val = x) ↔ d = ⟨x / 9, hxd_lt⟩ := fun d => by
              constructor
              · intro hd; ext; simp only; omega
              · intro hd; subst hd; simp only; omega
            rw [Finset.sum_congr rfl fun d _ => if_congr (hd0 d) rfl rfl]
            simp
          rw [huniq]
          simp only [hxi, ↓reduceIte]
        · have hzero :
              (∑ d : Fin 3, if (r0 - 1) / 3 + 9 * d.val = x then (1 : ℚ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun d _ => ?_
            split_ifs with heq
            · exfalso; apply hxi; rw [← hx9, ← heq]; omega
            · rfl
          rw [hzero]
          simp only [hxi, ↓reduceIte]
      · have hzero :
            (∑ d : Fin 3,
              let val := r0 + 27 * d.val
              if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun d _ => ?_
          dsimp only
          split_ifs with h
          · exfalso; apply hr9; omega
          · rfl
        rw [hzero]
        dsimp only
        simp only [hr1, hr9, true_and, false_and, ↓reduceIte]
    · have hzero :
          (∑ d : Fin 3,
            let val := r0 + 27 * d.val
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        dsimp only
        split_ifs with h
        · exfalso; apply hr1; omega
        · rfl
      rw [hzero]
      simp only [hr1, false_and, ↓reduceIte]
  have hsum_v0 :
      (∑ v0 ∈ Finset.Icc 1 18, ((2 ^ (18 - v0) : ℕ) : ℚ) *
        (∑ c ∈ Finset.range 3,
          let val := (2 ^ v0 * (y + c * 27)) % 81
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0)) =
      ((v3Num ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ j : ℕ) : ℚ) := by
    have h1 :
        (∑ v0 ∈ Finset.Icc 1 18, ((2 ^ (18 - v0) : ℕ) : ℚ) *
          (∑ c ∈ Finset.range 3,
            let val := (2 ^ v0 * (y + c * 27)) % 81
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 27 = x then (1 : ℚ) else 0)) =
        ((∑ v0 ∈ Finset.Icc 1 18,
          let r0 := (powModNat 2 v0 27 * y) % 27
          if r0 % 3 = 1 ∧ r0 % 9 ≠ 1 ∧ ((r0 - 1) / 3) % 9 = unitRes (i.val % 6) then
            2 ^ (18 - v0)
          else 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun v0 hv0 => ?_
      rw [hc_coll v0 hv0]
      dsimp only
      split_ifs <;> simp
    rw [h1, check_v3_match ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ j]
  rw [hsum_v0]
  have hden54 : ((2 ^ 54 - 1 : ℕ) : ℚ) = (1 + (2 : ℚ) ^ 18 + (2 : ℚ) ^ 36) * 262143 := by norm_num
  rw [hden54]
  have hne : (1 + (2 : ℚ) ^ 18 + (2 : ℚ) ^ 36) ≠ 0 := by norm_num
  field_simp [hne]

/-- **`M = 3` (`18 × 18`) Exact Krasikov–Lagarias Closure (`B_3(1)`)**:
`B_3(1) = U_3 * V_3` with `V_3 * U_3 = B_2(1)`, `B_3 *ᵥ 1 = 1`, `π_27` (`syr3Mod27Pi` on `(ℤ/27ℤ)^×`),
**`B_3^3 = 1 ⊗ π_{27}`**, and **exact index-`3` Jordan nilpotency `(B_3 - 1 ⊗ π_{27})^3 = 0`**. -/
theorem krasikovMatQ_m3_exact :
    (krasikovMatQ 3 = u3MatQ * v3MatQ) ∧
    (v3MatQ * u3MatQ = krasikovMatQ 2) ∧
    (Matrix.mulVec (krasikovMatQ 3) (fun _ => 1) = fun _ => 1) ∧
    (∑ j : Fin 18, pi27Q j = 1) ∧
    (Matrix.vecMul pi27Q (krasikovMatQ 3) = pi27Q) ∧
    ((krasikovMatQ 3) ^ 3 = outerOne pi27Q) ∧
    ((krasikovMatQ 3 - outerOne pi27Q) ^ 3 = 0) ∧
    (∀ j : Fin 18, pi27Q j = syr3Mod27Pi ⟨unitRes j.val,
      by have h := unitRes_lt (M := 3) (by decide) j.isLt; norm_num at h; exact h⟩) := by
  have hB3_fac : krasikovMatQ 3 = u3MatQ * v3MatQ := by
    ext i j
    rw [krasikovMatQ_m3_per_reduce i j, Matrix.mul_apply]
    unfold u3MatQ v3MatQ
    simp only [Matrix.of_apply]
    have huniq :
        (∑ k : Fin 6, (if i.val % 6 = k.val then (1 : ℚ) else 0) * ((v3Num k j : ℚ) / 262143)) =
          (v3Num ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ j : ℚ) / 262143 := by
      have hiff : ∀ k : Fin 6, (i.val % 6 = k.val) ↔ k = ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ :=
        fun k => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
      have hterm :
          (∑ k : Fin 6, (if i.val % 6 = k.val then (1 : ℚ) else 0) * ((v3Num k j : ℚ) / 262143)) =
            ∑ k : Fin 6, if k = ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ then
              (v3Num k j : ℚ) / 262143 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_congr (hiff k) rfl rfl]
        split_ifs <;> simp
      rw [hterm]
      simp
    exact huniq.symm
  have hVU : v3MatQ * u3MatQ = krasikovMatQ 2 := by
    ext k m
    rw [Matrix.mul_apply, krasikovMatQ_m2_exact.1]
    unfold u3MatQ v3MatQ
    simp only [Matrix.of_apply]
    have hvu_nat := congrArg (Nat.cast (R := ℚ)) (check_v3_vu_eq_b2 k m)
    have hrow_eq :
        (∑ i : Fin 18, ((v3Num k i : ℚ) / 262143) * (if i.val % 6 = m.val then (1 : ℚ) else 0)) =
          ((v3Num k ⟨m.val, by omega⟩ : ℚ) + (v3Num k ⟨m.val + 6, by omega⟩ : ℚ) +
            (v3Num k ⟨m.val + 12, by omega⟩ : ℚ)) / 262143 := by
      have hdec :
          (∑ i : Fin 18,
            ((v3Num k i : ℚ) / 262143) * (if i.val % 6 = m.val then (1 : ℚ) else 0)) =
          ∑ i : Fin 18,
            if i = ⟨m.val, by omega⟩ ∨ i = ⟨m.val + 6, by omega⟩ ∨ i = ⟨m.val + 12, by omega⟩ then
              (v3Num k i : ℚ) / 262143
            else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : (i.val % 6 = m.val) ↔
            (i = ⟨m.val, by omega⟩ ∨ i = ⟨m.val + 6, by omega⟩ ∨ i = ⟨m.val + 12, by omega⟩) := by
          constructor
          · intro hmod
            have hi := i.isLt
            rcases (by omega : i.val = m.val ∨ i.val = m.val + 6 ∨ i.val = m.val + 12) with
              h0 | h6 | h12
            · left; exact Fin.ext h0
            · right; left; exact Fin.ext h6
            · right; right; exact Fin.ext h12
          · rintro (rfl | rfl | rfl) <;> simp only <;> omega
        rw [if_congr hiff rfl rfl]
        split_ifs <;> ring
      rw [hdec]
      let s : Finset (Fin 18) :=
        {⟨m.val, by omega⟩, ⟨m.val + 6, by omega⟩, ⟨m.val + 12, by omega⟩}
      have heq_s :
          (∑ i : Fin 18,
            if i = ⟨m.val, by omega⟩ ∨ i = ⟨m.val + 6, by omega⟩ ∨ i = ⟨m.val + 12, by omega⟩ then
              (v3Num k i : ℚ) / 262143
            else 0) = ∑ i ∈ s, ((v3Num k i : ℚ) / 262143) := by
        rw [← Finset.sum_filter]
        congr 1; ext i
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      rw [heq_s]
      have hne1 : (⟨m.val, by omega⟩ : Fin 18) ∉
          ({⟨m.val + 6, by omega⟩, ⟨m.val + 12, by omega⟩} : Finset (Fin 18)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have hne2 : (⟨m.val + 6, by omega⟩ : Fin 18) ∉
          ({⟨m.val + 12, by omega⟩} : Finset (Fin 18)) := by
        simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      simp only [s]
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      ring
    rw [hrow_eq]
    push_cast at hvu_nat
    rw [hvu_nat]
    have hden262 : (262143 : ℚ) = 4161 * 63 := by norm_num
    rw [hden262]
    ring
  have hrow : ∀ i : Fin 18, ∑ j : Fin 18, krasikovMatQ 3 i j = 1 := by
    intro i
    simp_rw [krasikovMatQ_m3_per_reduce i]
    unfold v3MatQ
    simp only [Matrix.of_apply, ← Finset.sum_div]
    have hrs := congrArg (Nat.cast (R := ℚ))
      (check_v3_row_sum ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩)
    simp only [Nat.cast_sum, Nat.cast_ofNat] at hrs
    rw [hrs]; norm_num
  have hmulv : Matrix.mulVec (krasikovMatQ 3) (fun _ => 1) = fun _ => 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, mul_one]; exact hrow i
  have hB3_cube : (krasikovMatQ 3) ^ 3 = outerOne pi27Q := by
    have hassoc : (u3MatQ * v3MatQ) ^ 3 = u3MatQ * ((v3MatQ * u3MatQ) ^ 2) * v3MatQ := by
      calc (u3MatQ * v3MatQ) ^ 3
          = (u3MatQ * v3MatQ) * (u3MatQ * v3MatQ) * (u3MatQ * v3MatQ) := by
              rw [pow_succ, pow_two]
        _ = u3MatQ * ((v3MatQ * u3MatQ) * (v3MatQ * u3MatQ)) * v3MatQ := by
              simp only [Matrix.mul_assoc]
        _ = u3MatQ * ((v3MatQ * u3MatQ) ^ 2) * v3MatQ := by rw [pow_two]
    rw [hB3_fac, hassoc, hVU, krasikovMatQ_m2_exact.2.2.2.2.1]
    ext i j
    simp_rw [Matrix.mul_apply]
    simp only [outerOne, u3MatQ, v3MatQ, Matrix.of_apply]
    have hinner : ∀ m : Fin 6,
        (∑ z : Fin 6, (if i.val % 6 = z.val then (1 : ℚ) else 0) * pi9Q m) = pi9Q m := by
      intro m
      rw [← Finset.sum_mul]
      have huniq :
          (∑ z : Fin 6, if i.val % 6 = z.val then (1 : ℚ) else 0) = 1 := by
        have hiff : ∀ z : Fin 6, (i.val % 6 = z.val) ↔ z = ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ :=
          fun z => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
        rw [Finset.sum_congr rfl fun z _ => if_congr (hiff z) rfl rfl]
        simp
      rw [huniq, one_mul]
    simp only [hinner]
    have hmul :
        (∑ m : Fin 6, pi9Q m * ((v3Num m j : ℚ) / 262143)) =
          (∑ m : Fin 6, (pi9Num m * v3Num m j : ℕ) : ℚ) / (63 * 262143) := by
      simp only [pi9Q, Nat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hmul]
    have hp := congrArg (Nat.cast (R := ℚ)) (check_pi9_v3_eq_pi27 j)
    simp only [Nat.cast_sum] at hp
    rw [hp]
    unfold pi27Q
    push_cast
    ring
  have hnilp := pow_sub_outerOne_zero_of_pow_eq (M := 3) (by decide) hrow hB3_cube
  have hlink : ∀ j : Fin 18, pi27Q j = syr3Mod27Pi ⟨unitRes j.val,
      by have h := unitRes_lt (M := 3) (by decide) j.isLt; norm_num at h; exact h⟩ := by
    intro j
    fin_cases j <;> norm_num [pi27Q, pi27Num, syr3Mod27Pi, syr3Mod27Num, unitRes]
  exact ⟨hB3_fac, hVU, hmulv, hnilp.1, hnilp.2.1, hB3_cube, hnilp.2.2, hlink⟩

/-! ## Part 2: Symbolic Real-`s` Krasikov–Lagarias Perron Eigenvalue `λ_PF(s) = 3^{s-1} / (2^s - 1)` -/

/-- Exact Perron eigenvalue `λ_PF(s) = 3^{s - 1} / (2^s - 1)` of `B_M(s)` for `s > 0`. -/
noncomputable def krasikovPerronEig (s : ℝ) : ℝ :=
  (3 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)

/-- Symbolic real-`s` Krasikov–Lagarias backward transfer matrix `B_M(s)` on `Fin (2 * 3^(M-1))`. -/
noncomputable def krasikovMatR (M : ℕ) (s : ℝ) :
    Matrix (Fin (2 * 3 ^ (M - 1))) (Fin (2 * 3 ^ (M - 1))) ℝ :=
  let m := 3 ^ M
  let m1 := 3 ^ (M + 1)
  let per1 := 2 * 3 ^ M
  let r : ℝ := (2 : ℝ) ^ (-s)
  let c3 : ℝ := (3 : ℝ) ^ (s - 1)
  Matrix.of fun i j =>
    let x := unitRes i.val
    let y := unitRes j.val
    c3 * (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 per1,
      let val := (2 ^ v * (y + c * m)) % m1
      if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % m = x then
        r ^ v
      else 0) / (1 - r ^ per1)

/-- At `s = 1`, `krasikovMatR M 1` recovers `(krasikovMatQ M : ℝ)` identically for every `M`. -/
theorem krasikovMatR_one_eq_krasikovMatQ (M : ℕ) (i j : Fin (2 * 3 ^ (M - 1))) :
    krasikovMatR M 1 i j = (krasikovMatQ M i j : ℝ) := by
  unfold krasikovMatR krasikovMatQ
  simp only [Matrix.of_apply, sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one]
  set per1 := 2 * 3 ^ M
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ per1 := by positivity
  have hpow : (2 : ℝ) ^ per1 ≠ 0 := hden_pos.ne'
  have hden1 : (2 : ℝ) ^ per1 - 1 ≠ 0 := by
    have hgt : 1 < 2 ^ per1 := Nat.one_lt_pow (by positivity) (by decide)
    have hgtR : (1 : ℝ) < (2 : ℝ) ^ per1 := by exact_mod_cast hgt
    linarith
  have h1m : (1 : ℝ) - ((2 : ℝ)⁻¹) ^ per1 = ((2 ^ per1 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ per1 := by
    have hle : 1 ≤ 2 ^ per1 := Nat.succ_le_of_lt (Nat.two_pow_pos per1)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, inv_pow]
    field_simp [hpow]
  have hnum :
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 per1,
        let val := (2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1)
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 ^ M = unitRes i.val then
          ((2 : ℝ)⁻¹) ^ v
        else 0) =
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 per1,
        let val := (2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1)
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 ^ M = unitRes i.val then
          (((2 ^ (per1 - v) : ℕ) : ℚ) : ℝ)
        else 0) / (2 : ℝ) ^ per1 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_le : v ≤ per1 := (Finset.mem_Icc.mp hv).2
    dsimp only
    split_ifs
    · have h2p : ((2 ^ (per1 - v) : ℕ) : ℝ) / (2 : ℝ) ^ per1 = ((2 : ℝ)⁻¹) ^ v := by
        have hsp : 2 ^ per1 = 2 ^ v * 2 ^ (per1 - v) := by
          rw [← pow_add, Nat.add_sub_cancel' hv_le]
        have hspR : (2 : ℝ) ^ per1 = (2 : ℝ) ^ v * (2 : ℝ) ^ (per1 - v) := by
          exact_mod_cast hsp
        rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, hspR]
        field_simp
      rw [← h2p]
      simp only [Rat.cast_natCast]
    · rw [zero_div]
  have hrhs_cast :
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 per1,
        if (2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1) % 3 = 1 ∧
            (2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1) % 9 ≠ 1 ∧
            ((2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1) - 1) / 3 % 3 ^ M =
              unitRes i.val then
          ((2 ^ (per1 - v) : ℕ) : ℝ)
        else 0) =
      ∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 per1,
        (Rat.cast (if (2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1) % 3 = 1 ∧
            (2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1) % 9 ≠ 1 ∧
            ((2 ^ v * (unitRes j.val + c * 3 ^ M)) % 3 ^ (M + 1) - 1) / 3 % 3 ^ M =
              unitRes i.val then
          ((2 ^ (per1 - v) : ℕ) : ℚ)
        else (0 : ℚ)) : ℝ) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp only [Rat.cast_natCast, Rat.cast_zero]
  rw [hnum, h1m]
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  rw [← hrhs_cast, Nat.cast_sub (Nat.succ_le_of_lt (Nat.two_pow_pos per1))]
  push_cast
  field_simp [hpow, hden1]

private theorem r_pos_lt_one {s : ℝ} (hs : 0 < s) :
    0 < (2 : ℝ) ^ (-s) ∧ (2 : ℝ) ^ (-s) < 1 := by
  have h1lt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  have hr : (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ := Real.rpow_neg (by norm_num) s
  rw [hr]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h1lt⟩

def mask2V0 (i j : Fin 6) : ℕ :=
  match i.val % 2 with
  | 0 => ![2, 1, 6, 3, 4, 5] j
  | _ => ![4, 3, 2, 5, 6, 1] j

private theorem check_mask2_eq :
    ∀ i j : Fin 6, ∀ v ∈ Finset.Icc 1 18,
      (∑ c ∈ Finset.range 3,
        let val := (powModNat 2 v 27 * (unitRes j.val + c * 9)) % 27
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 9 = unitRes i.val then 1 else 0) =
      if v = mask2V0 i j ∨ v = mask2V0 i j + 6 ∨ v = mask2V0 i j + 12 then 1 else 0 := by
  decide

private theorem check_mask1_eq :
    ∀ i j : Fin 2, ∀ v ∈ Finset.Icc 1 6,
      (∑ c ∈ Finset.range 3,
        let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then 1 else 0) =
      if v = (if j.val = 0 then 2 else 1) ∨ v = (if j.val = 0 then 2 else 1) + 2 ∨
          v = (if j.val = 0 then 2 else 1) + 4 then 1 else 0 := by
  decide

/-- Symbolic closed-form formula for `krasikovMatR 1 s` (`2 × 2`) for any real `s > 0`. -/
theorem krasikovMatR_m1_formula {s : ℝ} (hs : 0 < s) :
    let r : ℝ := (2 : ℝ) ^ (-s)
    let c3 : ℝ := (3 : ℝ) ^ (s - 1)
    krasikovMatR 1 s =
      Matrix.of (fun _ j => c3 * r ^ (if j.val = 0 then 2 else 1) / (1 - r ^ 2)) := by
  intro r c3
  rcases r_pos_lt_one hs with ⟨hr_pos, hr_lt⟩
  have hr2_ne : 1 - r ^ 2 ≠ 0 := by
    have : r ^ 2 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by decide)
    linarith
  have hr6_ne : 1 - r ^ 6 ≠ 0 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by decide)
    linarith
  have hcyc : 1 + r ^ 2 + r ^ 4 ≠ 0 := by positivity
  ext i j
  unfold krasikovMatR
  simp only [Matrix.of_apply, show (3 ^ 1 : ℕ) = 3 by norm_num, show (3 ^ (1 + 1) : ℕ) = 9 by norm_num,
    show (2 * 3 : ℕ) = 6 by norm_num]
  have hswap :
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 6,
        let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then r ^ v else 0) =
      ∑ v ∈ Finset.Icc 1 6,
        ((∑ c ∈ Finset.range 3,
          let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then
            (1 : ℕ)
          else 0 : ℕ) : ℝ) * r ^ v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    split_ifs <;> simp
  rw [hswap]
  have hmask :
      (∑ v ∈ Finset.Icc 1 6,
        ((∑ c ∈ Finset.range 3,
          let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then
            (1 : ℕ)
          else 0 : ℕ) : ℝ) * r ^ v) =
      r ^ (if j.val = 0 then 2 else 1) * (1 + r ^ 2 + r ^ 4) := by
    have hcong :
        (∑ v ∈ Finset.Icc 1 6,
          ((∑ c ∈ Finset.range 3,
            let val := (2 ^ v * (unitRes j.val + c * 3)) % 9
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 3 = unitRes i.val then
              (1 : ℕ)
            else 0 : ℕ) : ℝ) * r ^ v) =
        ∑ v ∈ Finset.Icc 1 6,
          ((if v = (if j.val = 0 then 2 else 1) ∨ v = (if j.val = 0 then 2 else 1) + 2 ∨
              v = (if j.val = 0 then 2 else 1) + 4 then (1 : ℕ) else 0 : ℕ) : ℝ) * r ^ v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [check_mask1_eq i j v hv]
    rw [hcong]
    have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc6]
    fin_cases j <;>
    · norm_num
      ring
  rw [hmask]
  change c3 * (r ^ (if j.val = 0 then 2 else 1) * (1 + r ^ 2 + r ^ 4)) / (1 - r ^ 6) =
    c3 * r ^ (if j.val = 0 then 2 else 1) / (1 - r ^ 2)
  have hfac : 1 - r ^ 6 = (1 - r ^ 2) * (1 + r ^ 2 + r ^ 4) := by ring
  rw [hfac]
  field_simp [hr2_ne, hcyc]

/-- Symbolic closed-form formula for `krasikovMatR 2 s` (`6 × 6`) for any real `s > 0`:
rows `0, 2, 4` share `[r^2, r, r^6, r^3, r^4, r^5]`, rows `1, 3, 5` share `[r^4, r^3, r^2, r^5, r^6, r]`,
all scaled by `3^{s-1} / (1 - r^6)`. -/
theorem krasikovMatR_m2_formula {s : ℝ} (hs : 0 < s) :
    let r : ℝ := (2 : ℝ) ^ (-s)
    let c3 : ℝ := (3 : ℝ) ^ (s - 1)
    krasikovMatR 2 s = Matrix.of (fun i j => c3 * r ^ (mask2V0 i j) / (1 - r ^ 6)) := by
  intro r c3
  rcases r_pos_lt_one hs with ⟨hr_pos, hr_lt⟩
  have hr6_ne : 1 - r ^ 6 ≠ 0 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by decide)
    linarith
  have hcyc : 1 + r ^ 6 + r ^ 12 ≠ 0 := by positivity
  ext i j
  unfold krasikovMatR
  simp only [Matrix.of_apply, show (3 ^ 2 : ℕ) = 9 by norm_num, show (3 ^ (2 + 1) : ℕ) = 27 by norm_num,
    show (2 * 9 : ℕ) = 18 by norm_num]
  have hpow : ∀ v c : ℕ,
      (2 ^ v * (unitRes j.val + c * 9)) % 27 = (powModNat 2 v 27 * (unitRes j.val + c * 9)) % 27 := by
    intro v c
    have hpm : powModNat 2 v 27 % 27 = powModNat 2 v 27 := by
      rw [powModNat_eq, Nat.mod_mod]
    rw [Nat.mul_mod, ← powModNat_eq 2 v 27]
    conv_rhs => rw [Nat.mul_mod, hpm]
  have hswap :
      (∑ c ∈ Finset.range 3, ∑ v ∈ Finset.Icc 1 18,
        let val := (2 ^ v * (unitRes j.val + c * 9)) % 27
        if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 9 = unitRes i.val then r ^ v else 0) =
      ∑ v ∈ Finset.Icc 1 18,
        ((∑ c ∈ Finset.range 3,
          let val := (powModNat 2 v 27 * (unitRes j.val + c * 9)) % 27
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 9 = unitRes i.val then
            (1 : ℕ)
          else 0 : ℕ) : ℝ) * r ^ v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpow v c]
    dsimp only
    split_ifs <;> simp
  rw [hswap]
  have hmask :
      (∑ v ∈ Finset.Icc 1 18,
        ((∑ c ∈ Finset.range 3,
          let val := (powModNat 2 v 27 * (unitRes j.val + c * 9)) % 27
          if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 9 = unitRes i.val then
            (1 : ℕ)
          else 0 : ℕ) : ℝ) * r ^ v) =
      r ^ (mask2V0 i j) * (1 + r ^ 6 + r ^ 12) := by
    have hcong :
        (∑ v ∈ Finset.Icc 1 18,
          ((∑ c ∈ Finset.range 3,
            let val := (powModNat 2 v 27 * (unitRes j.val + c * 9)) % 27
            if val % 3 = 1 ∧ val % 9 ≠ 1 ∧ ((val - 1) / 3) % 9 = unitRes i.val then
              (1 : ℕ)
            else 0 : ℕ) : ℝ) * r ^ v) =
        ∑ v ∈ Finset.Icc 1 18,
          ((if v = mask2V0 i j ∨ v = mask2V0 i j + 6 ∨ v = mask2V0 i j + 12 then
            (1 : ℕ) else 0 : ℕ) : ℝ) * r ^ v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [check_mask2_eq i j v hv]
    rw [hcong]
    set k0 := mask2V0 i j
    have hk0_mem : k0 ∈ Finset.Icc 1 6 := by
      fin_cases i <;> fin_cases j <;> simp [k0, mask2V0]
    have hsplit : Finset.Icc 1 18 =
        (Finset.Icc 1 6 ∪ Finset.Icc 7 12) ∪ Finset.Icc 13 18 := by
      decide
    have hsum3 :
        (∑ v ∈ Finset.Icc 1 18,
          ((if v = k0 ∨ v = k0 + 6 ∨ v = k0 + 12 then (1 : ℕ) else 0 : ℕ) : ℝ) * r ^ v) =
        r ^ k0 + r ^ (k0 + 6) + r ^ (k0 + 12) := by
      have hk_1 : k0 ≤ 6 := (Finset.mem_Icc.mp hk0_mem).2
      have hk_lo : 1 ≤ k0 := (Finset.mem_Icc.mp hk0_mem).1
      have hiff_set : ∀ v ∈ Finset.Icc 1 18,
          ((if v = k0 ∨ v = k0 + 6 ∨ v = k0 + 12 then (1 : ℕ) else 0 : ℕ) : ℝ) * r ^ v =
            (if v = k0 then r ^ v else 0) + (if v = k0 + 6 then r ^ v else 0) +
              (if v = k0 + 12 then r ^ v else 0) := by
        intro v _
        by_cases h1 : v = k0 <;> by_cases h2 : v = k0 + 6 <;> by_cases h3 : v = k0 + 12 <;>
          first | omega | (simp [h1, h2, h3])
      rw [Finset.sum_congr rfl hiff_set, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have ha : k0 ∈ Finset.Icc 1 18 := Finset.mem_Icc.mpr ⟨hk_lo, by omega⟩
      have hb : k0 + 6 ∈ Finset.Icc 1 18 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc : k0 + 12 ∈ Finset.Icc 1 18 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [ha, hb, hc]
    rw [hsum3]
    rw [pow_add, pow_add]
    ring
  rw [hmask]
  change c3 * (r ^ (mask2V0 i j) * (1 + r ^ 6 + r ^ 12)) / (1 - r ^ 18) =
    c3 * r ^ (mask2V0 i j) / (1 - r ^ 6)
  have hfac : 1 - r ^ 18 = (1 - r ^ 6) * (1 + r ^ 6 + r ^ 12) := by ring
  rw [hfac]
  field_simp [hr6_ne, hcyc]

/-- Symbolic normalized left Perron eigenvector `v_L(2, s)` for `B_2(s)` at any real `s > 0`,
reducing at `s = 1` to `pi9Q = [8, 16, 11, 4, 2, 22] / 63`. -/
noncomputable def krasikovLeftVec2 (s : ℝ) : Fin 6 → ℝ :=
  let r : ℝ := (2 : ℝ) ^ (-s)
  let coeff : ℝ := (1 - r) / ((1 + r) * (1 - r ^ 6))
  fun j => coeff * ![r ^ 2 + r ^ 3, r + r ^ 2, r ^ 6 + r, r ^ 3 + r ^ 4, r ^ 4 + r ^ 5, r ^ 5 + 1] j

/-- Symbolic Perron–Frobenius and rank-`1` nilpotency theorem for `krasikovMatR 2 s` (`∀ s > 0`):
- `B_2(s) *ᵥ 1 = λ_PF(s) • 1`
- `v_L(2, s) ᵥ* B_2(s) = λ_PF(s) • v_L(2, s)` (`0 ≤ v_L(2, s)`, `∑ v_L(2, s) = 1`)
- `Tr(B_2(s)) = λ_PF(s)`
- **`B_2(s)^2 = λ_PF(s)^2 • (1 ⊗ v_L(2, s))`**
- **`(B_2(s) - λ_PF(s) • (1 ⊗ v_L(2, s)))^2 = 0`**
- At `s = 1`, `krasikovLeftVec2 1 j = (pi9Q j : ℝ)`. -/
theorem krasikovMatR_m2_perron_and_nilpotent {s : ℝ} (hs : 0 < s) :
    let B := krasikovMatR 2 s
    let vL := krasikovLeftVec2 s
    let lam := krasikovPerronEig s
    let E : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun _ j => vL j
    (∀ j : Fin 6, 0 ≤ vL j) ∧
    (∑ j : Fin 6, vL j = 1) ∧
    (Matrix.mulVec B (fun _ => 1) = fun _ => lam) ∧
    (Matrix.vecMul vL B = lam • vL) ∧
    (Matrix.trace B = lam) ∧
    (B ^ 2 = (lam ^ 2) • E) ∧
    ((B - lam • E) ^ 2 = 0) ∧
    (∀ j : Fin 6, krasikovLeftVec2 1 j = (pi9Q j : ℝ)) := by
  intro B vL lam E
  set r : ℝ := (2 : ℝ) ^ (-s)
  set c3 : ℝ := (3 : ℝ) ^ (s - 1)
  rcases r_pos_lt_one hs with ⟨hr_pos, hr_lt⟩
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1mr6_pos : 0 < 1 - r ^ 6 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by decide)
    linarith
  have h2s_sub : (2 : ℝ) ^ s - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
    linarith
  have hr2s : (2 : ℝ) ^ s * r = 1 := by
    change (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hlam_eq : lam = c3 * r / (1 - r) := by
    unfold lam krasikovPerronEig
    field_simp [h1mr_pos.ne', h2s_sub]
    dsimp only [c3]
    calc (3 : ℝ) ^ (s - 1) * (1 - r) = (3 : ℝ) ^ (s - 1) * ((2 : ℝ) ^ s * r - r) := by rw [hr2s]
      _ = ((2 : ℝ) ^ s - 1) * ((3 : ℝ) ^ (s - 1) * r) := by ring
      _ = ((2 : ℝ) ^ s - 1) * (3 : ℝ) ^ (s - 1) * r := by ring
  have hr_nn : 0 ≤ r := hr_pos.le
  have hvL_nn : ∀ j : Fin 6, 0 ≤ vL j := by
    intro j
    have hcoeff_nn : 0 ≤ (1 - r) / ((1 + r) * (1 - r ^ 6)) :=
      div_nonneg h1mr_pos.le (mul_pos h1pr_pos h1mr6_pos).le
    fin_cases j <;> dsimp only [vL, krasikovLeftVec2] <;> norm_num <;>
      exact mul_nonneg hcoeff_nn (by positivity)
  have hvL_sum : ∑ j : Fin 6, vL j = 1 := by
    dsimp only [vL, krasikovLeftVec2]
    rw [← Finset.mul_sum]
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum :
        (r ^ 2 + r ^ 3) + (r + r ^ 2) + (r ^ 6 + r) +
          (r ^ 3 + r ^ 4) + (r ^ 4 + r ^ 5) + (r ^ 5 + 1) =
          (1 + r) * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) := by ring
    change ((1 - r) / ((1 + r) * (1 - r ^ 6))) *
      ((r ^ 2 + r ^ 3) + (r + r ^ 2) + (r ^ 6 + r) +
        (r ^ 3 + r ^ 4) + (r ^ 4 + r ^ 5) + (r ^ 5 + 1)) = 1
    rw [hsum]
    have hgeom : (1 - r) * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) = 1 - r ^ 6 := by ring
    field_simp [h1pr_pos.ne', h1mr6_pos.ne']
    nlinarith [hgeom]
  have hB_eq : B = Matrix.of (fun i j => c3 * r ^ (mask2V0 i j) / (1 - r ^ 6)) :=
    krasikovMatR_m2_formula hs
  have hmulv : Matrix.mulVec B (fun _ => 1) = fun _ => lam := by
    ext i
    rw [hB_eq]
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.of_apply]
    change (∑ z : Fin 6, c3 * r ^ mask2V0 i z / (1 - r ^ 6)) = lam
    rw [Fin.sum_univ_six]
    fin_cases i <;>
    · norm_num [mask2V0]
      rw [hlam_eq]
      have hfac : 1 - r ^ 6 = (1 - r) * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) := by ring
      rw [hfac]
      field_simp [h1mr_pos.ne', h1mr6_pos.ne']
      ring
  have htrace : Matrix.trace B = lam := by
    rw [hB_eq]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.of_apply]
    change (∑ z : Fin 6, c3 * r ^ mask2V0 z z / (1 - r ^ 6)) = lam
    rw [Fin.sum_univ_six]
    norm_num [mask2V0]
    rw [hlam_eq]
    have hfac : 1 - r ^ 6 = (1 - r) * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) := by ring
    rw [hfac]
    field_simp [h1mr_pos.ne', h1mr6_pos.ne']
    ring
  have hsq : B ^ 2 = (lam ^ 2) • E := by
    ext i j
    rw [pow_two, Matrix.mul_apply, hB_eq]
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, E, vL, krasikovLeftVec2]
    change (∑ z : Fin 6, (c3 * r ^ mask2V0 i z / (1 - r ^ 6)) *
        (c3 * r ^ mask2V0 z j / (1 - r ^ 6))) = _
    rw [hlam_eq]
    have hstep1 :
        (∑ z : Fin 6, (c3 * r ^ mask2V0 i z / (1 - r ^ 6)) * (c3 * r ^ mask2V0 z j / (1 - r ^ 6))) =
          c3 ^ 2 / (1 - r ^ 6) ^ 2 *
            (r ^ mask2V0 (0 : Fin 6) j * (r ^ mask2V0 i (0 : Fin 6) +
              r ^ mask2V0 i (2 : Fin 6) + r ^ mask2V0 i (4 : Fin 6)) +
            r ^ mask2V0 (1 : Fin 6) j * (r ^ mask2V0 i (1 : Fin 6) +
              r ^ mask2V0 i (3 : Fin 6) + r ^ mask2V0 i (5 : Fin 6))) := by
      rw [Fin.sum_univ_six]
      have hm024 : mask2V0 (2 : Fin 6) j = mask2V0 (0 : Fin 6) j ∧
          mask2V0 (4 : Fin 6) j = mask2V0 (0 : Fin 6) j := by
        fin_cases j <;> simp [mask2V0]
      have hm135 : mask2V0 (3 : Fin 6) j = mask2V0 (1 : Fin 6) j ∧
          mask2V0 (5 : Fin 6) j = mask2V0 (1 : Fin 6) j := by
        fin_cases j <;> simp [mask2V0]
      rw [hm024.1, hm024.2, hm135.1, hm135.2]
      field_simp [h1mr6_pos.ne']
      ring
    rw [hstep1]
    have hrow_par :
        (r ^ mask2V0 i (0 : Fin 6) + r ^ mask2V0 i (2 : Fin 6) + r ^ mask2V0 i (4 : Fin 6) =
          r ^ 2 * (1 + r ^ 2 + r ^ 4)) ∧
        (r ^ mask2V0 i (1 : Fin 6) + r ^ mask2V0 i (3 : Fin 6) + r ^ mask2V0 i (5 : Fin 6) =
          r * (1 + r ^ 2 + r ^ 4)) := by
      fin_cases i <;> constructor <;> norm_num [mask2V0] <;> ring
    rw [hrow_par.1, hrow_par.2]
    have hfac6 : 1 - r ^ 6 = (1 - r ^ 2) * (1 + r ^ 2 + r ^ 4) := by ring
    have hfac2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have hr_def : (2 : ℝ) ^ (-s) = r := rfl
    fin_cases j <;>
    · norm_num [mask2V0, hr_def]
      rw [hfac6, hfac2]
      field_simp [h1mr_pos.ne', h1pr_pos.ne', h1mr6_pos.ne']
  have hEE : E * E = E := by
    ext i j
    simp only [Matrix.mul_apply, E, Matrix.of_apply, ← Finset.sum_mul, hvL_sum, one_mul]
  have hBE : B * E = lam • E := by
    ext i j
    simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_mul]
    have hri : ∑ z : Fin (2 * 3 ^ (2 - 1)), B i z = lam := by
      have hi := congrFun hmulv i
      simpa only [Matrix.mulVec, dotProduct, mul_one] using hi
    rw [hri]
  have hB_cube : B * B ^ 2 = B ^ 2 * B := by rw [← pow_succ', ← pow_succ]
  have hEB : E * B = lam • E := by
    have hlam2_ne : lam ^ 2 ≠ 0 := by
      rw [hlam_eq]
      have hc3_pos : 0 < c3 := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have h1 : lam ^ 2 • (E * B) = lam ^ 2 • (lam • E) := by
      calc lam ^ 2 • (E * B) = (lam ^ 2 • E) * B := (Matrix.smul_mul _ _ _).symm
        _ = B ^ 2 * B := by rw [hsq]
        _ = B * B ^ 2 := hB_cube.symm
        _ = B * (lam ^ 2 • E) := by rw [hsq]
        _ = lam ^ 2 • (B * E) := Matrix.mul_smul _ _ _
        _ = lam ^ 2 • (lam • E) := by rw [hBE]
    ext i j
    have hij := congrArg (fun X => X i j) h1
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hlam2_ne hij
  have hvec : Matrix.vecMul vL B = lam • vL := by
    ext j
    have hij := congrArg (fun X => X ⟨0, by decide⟩ j) hEB
    simpa only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Pi.smul_apply] using hij
  have hnilp : (B - lam • E) ^ 2 = 0 := by
    rw [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← pow_two B, hsq, Matrix.mul_smul, Matrix.smul_mul, hBE, hEB,
      Matrix.smul_mul, Matrix.mul_smul, hEE, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hone : ∀ j : Fin 6, krasikovLeftVec2 1 j = (pi9Q j : ℝ) := by
    intro j
    unfold krasikovLeftVec2 pi9Q
    norm_num [Real.rpow_neg_one]
    fin_cases j <;> norm_num [pi9Num]
  exact ⟨hvL_nn, hvL_sum, hmulv, hvec, htrace, hsq, hnilp, hone⟩

/-- **Universal Supercriticality & Certified `s = 1/2, 4/5, 0.84` Perron Lower Bounds**:
For EVERY real `s ∈ (0, 1)`, `1 < λ_PF(s) = 3^{s-1} / (2^s - 1)` (with `λ_PF(1) = 1`),
and specifically `1 < λ_PF(1/2)`, `1 < λ_PF(4/5)`, and `106 / 100 < λ_PF(21 / 25)` (`s = 0.84`). -/
theorem krasikovPerronEig_supercritical :
    (krasikovPerronEig 1 = 1) ∧
    (∀ s : ℝ, 0 < s → s < 1 → 1 < krasikovPerronEig s) ∧
    (1 < krasikovPerronEig (1 / 2)) ∧
    (1 < krasikovPerronEig (4 / 5)) ∧
    ((106 / 100 : ℝ) < krasikovPerronEig (21 / 25)) := by
  have h1 : krasikovPerronEig 1 = 1 := by
    unfold krasikovPerronEig
    norm_num
  have hgen : ∀ s : ℝ, 0 < s → s < 1 → 1 < krasikovPerronEig s := by
    intro s hs0 hs1
    unfold krasikovPerronEig
    have hden_pos : 0 < (2 : ℝ) ^ s - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs0
      linarith
    rw [one_lt_div hden_pos]
    let g : ℝ → ℝ := fun x => (2 : ℝ) ^ x - (3 : ℝ) ^ (x - 1)
    let g' : ℝ → ℝ := fun x =>
      Real.log 2 * 1 * (2 : ℝ) ^ x - Real.log 3 * 1 * (3 : ℝ) ^ (x - 1)
    have hcont : ContinuousOn g (Set.Icc s 1) := by
      intro x _
      have h1d : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) (Real.log 2 * 1 * (2 : ℝ) ^ x) x :=
        (hasDerivAt_id x).const_rpow (by norm_num)
      have h2d : HasDerivAt (fun t : ℝ => (3 : ℝ) ^ (t - 1))
          (Real.log 3 * 1 * (3 : ℝ) ^ (x - 1)) x :=
        ((hasDerivAt_id x).sub_const 1).const_rpow (by norm_num)
      exact (h1d.sub h2d).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo s 1, HasDerivAt g (g' x) x := fun x _ =>
      ((hasDerivAt_id x).const_rpow (by norm_num)).sub
        (((hasDerivAt_id x).sub_const 1).const_rpow (by norm_num))
    rcases exists_hasDerivAt_eq_slope g g' hs1 hcont hderiv with ⟨c, hc, hslope⟩
    have hc_le : c ≤ 1 := (Set.mem_Ioo.mp hc).2.le
    have h23 : (2 / 3 : ℝ) ^ (1 : ℝ) ≤ (2 / 3 : ℝ) ^ c :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc_le
    have h23_split : (2 : ℝ) ^ c / (3 : ℝ) ^ c = (2 / 3 : ℝ) ^ c :=
      (Real.div_rpow (by norm_num) (by norm_num) c).symm
    have h3c_pos : 0 < (3 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
    have h3sub : (3 : ℝ) ^ (c - 1) = (3 : ℝ) ^ c / 3 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    have hcmp23 : 2 * (3 : ℝ) ^ (c - 1) ≤ (2 : ℝ) ^ c := by
      have hmul : (2 / 3 : ℝ) * (3 : ℝ) ^ c ≤ (2 : ℝ) ^ c := by
        have := mul_le_mul_of_nonneg_right h23 h3c_pos.le
        rw [Real.rpow_one, ← h23_split, div_mul_cancel₀ _ h3c_pos.ne'] at this
        exact this
      rw [h3sub]
      linarith
    have hlog43 : Real.log 3 < 2 * Real.log 2 := by
      have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith
    have h3cm1_pos : 0 < (3 : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hg'_pos : 0 < g' c := by
      dsimp only [g']
      have hstep : Real.log 3 * (3 : ℝ) ^ (c - 1) < (2 * Real.log 2) * (3 : ℝ) ^ (c - 1) :=
        mul_lt_mul_of_pos_right hlog43 h3cm1_pos
      have hstep2 : (2 * Real.log 2) * (3 : ℝ) ^ (c - 1) ≤ Real.log 2 * (2 : ℝ) ^ c := by
        calc (2 * Real.log 2) * (3 : ℝ) ^ (c - 1)
            = Real.log 2 * (2 * (3 : ℝ) ^ (c - 1)) := by ring
          _ ≤ Real.log 2 * (2 : ℝ) ^ c := mul_le_mul_of_nonneg_left hcmp23 hlog2_pos.le
      linarith
    have hg1 : g 1 = 1 := by dsimp only [g]; norm_num
    have hnum_pos : 0 < g 1 - g s := by
      have hdiv_pos : 0 < (g 1 - g s) / (1 - s) := hslope ▸ hg'_pos
      have hs_pos : 0 < 1 - s := by linarith
      exact (div_pos_iff_of_pos_right hs_pos).mp hdiv_pos
    dsimp only [g] at hg1 hnum_pos
    linarith
  have h12 : 1 < krasikovPerronEig (1 / 2) := hgen (1 / 2) (by norm_num) (by norm_num)
  have h45 : 1 < krasikovPerronEig (4 / 5) := hgen (4 / 5) (by norm_num) (by norm_num)
  have h084 : (106 / 100 : ℝ) < krasikovPerronEig (21 / 25) := by
    unfold krasikovPerronEig
    have hden_pos : 0 < (2 : ℝ) ^ (21 / 25 : ℝ) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (21 / 25 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      linarith
    rw [lt_div_iff₀ hden_pos]
    have h2_hi : (2 : ℝ) ^ (21 / 25 : ℝ) < (17905 / 10000 : ℝ) := by
      have hpow : ((2 : ℝ) ^ (21 / 25 : ℝ)) ^ (25 : ℕ) < (17905 / 10000 : ℝ) ^ (25 : ℕ) := by
        have h21 : ((2 : ℝ) ^ (21 / 25 : ℝ)) ^ (25 : ℕ) = (2 : ℝ) ^ (21 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h21]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 25 (by norm_num) hpow
    have h3_lo : (838 / 1000 : ℝ) < (3 : ℝ) ^ ((21 / 25 : ℝ) - 1) := by
      have heq : (21 / 25 : ℝ) - 1 = -(4 / 25 : ℝ) := by ring
      rw [heq, Real.rpow_neg (by norm_num)]
      have hinv : ((3 : ℝ) ^ (4 / 25 : ℝ))⁻¹ = 1 / (3 : ℝ) ^ (4 / 25 : ℝ) := one_div _ |>.symm
      have h3pos : 0 < (3 : ℝ) ^ (4 / 25 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      rw [hinv, lt_div_iff₀ h3pos]
      have hpow : ((838 / 1000 : ℝ) * (3 : ℝ) ^ (4 / 25 : ℝ)) ^ (25 : ℕ) < (1 : ℝ) ^ (25 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (4 / 25 : ℝ)) 25,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 25 (by norm_num) hpow
    nlinarith
  exact ⟨h1, hgen, h12, h45, h084⟩

/-! ## Part 3: Exact Finite-Horizon Syracuse `v_2`-Entropy & Variance-`2` CLT Constant (`2.409`) -/

/-- Exact finite-horizon geometric zeroth, first, centered-second (`K^2 + 2`), and second moments
over `Finset.Icc 1 K` (`K : ℕ`). -/
theorem geomVal_finite_moments (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k)) = 1 - (1 / 2 : ℝ) ^ K ∧
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k) = 2 - ((K : ℝ) + 2) / (2 : ℝ) ^ K ∧
    (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) - 2) ^ 2 * (1 / 2 : ℝ) ^ k) =
      2 - ((K : ℝ) ^ 2 + 2) / (2 : ℝ) ^ K ∧
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) =
      6 - ((K : ℝ) ^ 2 + 4 * (K : ℝ) + 6) / (2 : ℝ) ^ K := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hIcc, Finset.sum_insert hnot, ih.1, pow_succ]
        ring
      · rw [hIcc, Finset.sum_insert hnot, ih.2.1]
        push_cast
        rw [one_div, inv_pow, pow_succ (2 : ℝ) K]
        field_simp [h2K]
        ring
      · rw [hIcc, Finset.sum_insert hnot, ih.2.2.1]
        push_cast
        rw [one_div, inv_pow, pow_succ (2 : ℝ) K]
        field_simp [h2K]
        ring
      · rw [hIcc, Finset.sum_insert hnot, ih.2.2.2]
        push_cast
        rw [one_div, inv_pow, pow_succ (2 : ℝ) K]
        field_simp [h2K]
        ring

private theorem nat_sq_le_sixteen_mul_three_halves (K : ℕ) :
    (K : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rcases le_or_gt K 4 with hle | hgt
      · rcases (by omega : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4) with rfl | rfl | rfl | rfl | rfl <;>
          norm_num
      · have hK5 : (5 : ℝ) ≤ K := by exact_mod_cast hgt
        have hstep : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (K : ℝ) ^ 2 := by
          push_cast
          nlinarith
        calc ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (K : ℝ) ^ 2 := hstep
          _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ K) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 16 * (3 / 2 : ℝ) ^ (K + 1) := by rw [pow_succ]; ring

/-- Exponential convergence of finite-horizon geometric variance `2 - (K^2 + 2)/2^K → 2`. -/
theorem geomValVariance_tendsto_two :
    Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) - 2) ^ 2 * (1 / 2 : ℝ) ^ k)
      Filter.atTop (nhds 2) := by
  have h34 : Filter.Tendsto (fun K : ℕ => 18 * (3 / 4 : ℝ) ^ K) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Filter.Tendsto (fun K : ℕ => (3 / 4 : ℝ) ^ K) Filter.atTop (nhds 0)).const_mul 18
    simpa using this
  have hpoly : Filter.Tendsto (fun K : ℕ => ((K : ℝ) ^ 2 + 2) / (2 : ℝ) ^ K) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h34 (fun K => by positivity)
      fun K => ?_
    have hK2 := nat_sq_le_sixteen_mul_three_halves K
    have h1pow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hnum : (K : ℝ) ^ 2 + 2 ≤ 18 * (3 / 2 : ℝ) ^ K := by linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    calc ((K : ℝ) ^ 2 + 2) / (2 : ℝ) ^ K
        ≤ (18 * (3 / 2 : ℝ) ^ K) / (2 : ℝ) ^ K := div_le_div_of_nonneg_right hnum h2pos.le
      _ = 18 * (3 / 4 : ℝ) ^ K := by
          have h34eq : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
          rw [mul_div_assoc, ← div_pow, h34eq]
  have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub hpoly
  simp only [sub_zero] at hsub
  exact Filter.Tendsto.congr (fun K => (geomVal_finite_moments K).2.2.1.symm) hsub

/-- Deterministic `2`-adic valuation `v_2(3(2m + 1) + 1)` capped at `L + 1` on `Fin (2^L)` odd residues. -/
def syrStepValL (L : ℕ) (m : Fin (2 ^ L)) : ℕ :=
  let rem := (3 * m.val + 2) % 2 ^ L
  if rem = 0 then L + 1 else 1 + twoVal rem

private theorem twoVal_add_pow_two_mul_lt {a L q : ℕ} (ha0 : a ≠ 0) (haL : a < 2 ^ L) :
    twoVal (a + 2 ^ L * q) = twoVal a ∧ 1 + twoVal a ≤ L := by
  induction a using Nat.strongRecOn generalizing L with
  | ind a ih =>
      cases L with
      | zero => simp at haL; omega
      | succ L' =>
          have h2x : a + 2 ^ (L' + 1) * q = a + 2 * (2 ^ L' * q) := by rw [pow_succ']; ring
          by_cases heven : a % 2 = 0
          · have ha'_lt : a / 2 < 2 ^ L' := by
              rw [pow_succ'] at haL; omega
            have ha'_ne : a / 2 ≠ 0 := by omega
            have hrec := ih (a / 2) (by omega) ha'_ne ha'_lt
            have hmul : (a + 2 ^ (L' + 1) * q) % 2 = 0 := by
              rw [h2x]; omega
            have hdiv : (a + 2 ^ (L' + 1) * q) / 2 = a / 2 + 2 ^ L' * q := by
              rw [h2x]; omega
            rw [twoVal_even (by omega) heven, twoVal_even (by omega) hmul, hdiv, hrec.1]
            exact ⟨rfl, by omega⟩
          · have hodd : a % 2 = 1 := by omega
            have hmul_odd : (a + 2 ^ (L' + 1) * q) % 2 = 1 := by
              rw [h2x]; omega
            rw [twoVal_odd hodd, twoVal_odd hmul_odd]
            exact ⟨rfl, by omega⟩

/-- Exact identity between `syrStepValL L m` and `min (L + 1) (twoVal (3 * (2 * m + 1) + 1))`. -/
theorem syrStepValL_eq_min_twoVal (L : ℕ) (m : Fin (2 ^ L)) :
    syrStepValL L m = min (L + 1) (twoVal (3 * (2 * m.val + 1) + 1)) := by
  have hmul : 3 * (2 * m.val + 1) + 1 = 2 * (3 * m.val + 2) := by ring
  have heven : (3 * (2 * m.val + 1) + 1) % 2 = 0 := by rw [hmul]; omega
  have hdiv : (3 * (2 * m.val + 1) + 1) / 2 = 3 * m.val + 2 := by rw [hmul]; omega
  rw [twoVal_even (by omega) heven, hdiv]
  unfold syrStepValL
  set rem := (3 * m.val + 2) % 2 ^ L
  have hdec : 3 * m.val + 2 = rem + 2 ^ L * ((3 * m.val + 2) / 2 ^ L) :=
    (Nat.mod_add_div (3 * m.val + 2) (2 ^ L)).symm
  by_cases hrem : rem = 0
  · simp only [hrem, ↓reduceIte]
    have hdvd : 2 ^ L ∣ 3 * m.val + 2 := Nat.dvd_of_mod_eq_zero hrem
    have hle : L ≤ twoVal (3 * m.val + 2) := by
      rw [twoVal_eq_factorization]
      have h2L : (2 ^ L).factorization 2 = L := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
        simp
      have hfac := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr hdvd 2
      linarith [h2L, hfac]
    omega
  · simp only [hrem, ↓reduceIte]
    have hrem_lt : rem < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
    have htv := twoVal_add_pow_two_mul_lt hrem hrem_lt (q := (3 * m.val + 2) / 2 ^ L)
    rw [← hdec] at htv
    rw [htv.1]
    omega

private theorem sum_fin_two_pow_twoVal_law (L : ℕ) :
    ∀ g : ℕ → ℝ,
      (∑ z : Fin (2 ^ L), g (if z.val = 0 then L + 1 else 1 + twoVal z.val)) =
        g (L + 1) + ∑ k ∈ Finset.Icc 1 L, ((2 ^ (L - k) : ℕ) : ℝ) * g k := by
  induction L with
  | zero =>
      intro g
      simp
  | succ L ih =>
      intro g
      have h2eq : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
      have hz_lt : ∀ z : Fin (2 ^ (L + 1)), z.val / 2 < 2 ^ L := fun z =>
        Nat.div_lt_of_lt_mul (h2eq ▸ z.isLt)
      let e : Fin (2 ^ (L + 1)) ≃ Fin (2 ^ L) × Fin 2 :=
        { toFun := fun z => ⟨⟨z.val / 2, hz_lt z⟩, ⟨z.val % 2, Nat.mod_lt _ (by decide)⟩⟩
          invFun := fun p => ⟨2 * p.1.val + p.2.val, by rw [h2eq]; omega⟩
          left_inv := fun z => Fin.ext (by dsimp only; omega)
          right_inv := fun p => Prod.ext
            (Fin.ext (by have hp2 := p.2.isLt; dsimp only; omega))
            (Fin.ext (by have hp2 := p.2.isLt; dsimp only; omega)) }
      have he_eq :
          (∑ z : Fin (2 ^ (L + 1)), g (if z.val = 0 then L + 1 + 1 else 1 + twoVal z.val)) =
          ∑ p : Fin (2 ^ L) × Fin 2,
            g (if 2 * p.1.val + p.2.val = 0 then L + 1 + 1 else 1 + twoVal (2 * p.1.val + p.2.val)) := by
        refine Fintype.sum_equiv e _ _ fun z => ?_
        have hz : 2 * (z.val / 2) + z.val % 2 = z.val := by omega
        simp only [e, Equiv.coe_fn_mk, hz]
      rw [he_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
      have hcomm :
          (∑ x : Fin (2 ^ L),
            (g (if 2 * x.val = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val)) +
              g (if 2 * x.val + 1 = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val + 1)))) =
          (∑ x : Fin (2 ^ L),
            g (if 2 * x.val = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val))) +
          ∑ x : Fin (2 ^ L),
            g (if 2 * x.val + 1 = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val + 1)) :=
        Finset.sum_add_distrib
      rw [hcomm]
      have hodd_sum :
          (∑ x : Fin (2 ^ L),
            g (if 2 * x.val + 1 = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val + 1))) =
          ((2 ^ L : ℕ) : ℝ) * g 1 := by
        have hterm : ∀ x : Fin (2 ^ L),
            g (if 2 * x.val + 1 = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val + 1)) = g 1 := by
          intro x
          have htv : twoVal (2 * x.val + 1) = 0 := twoVal_odd (by omega)
          simp [htv]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have heven_sum :
          (∑ x : Fin (2 ^ L),
            g (if 2 * x.val = 0 then L + 1 + 1 else 1 + twoVal (2 * x.val))) =
          ∑ x : Fin (2 ^ L),
            (fun t => g (t + 1)) (if x.val = 0 then L + 1 else 1 + twoVal x.val) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.val = 0
        · simp [hx]
        · have hx2 : 2 * x.val ≠ 0 := by omega
          have he : (2 * x.val) % 2 = 0 := by omega
          simp only [hx2, hx, ↓reduceIte, twoVal_even hx2 he]
          have hdiv2 : (2 * x.val) / 2 = x.val := by omega
          rw [hdiv2, add_assoc]
      rw [hodd_sum, heven_sum, ih (fun t => g (t + 1))]
      have hshift :
          (∑ k ∈ Finset.Icc 1 L, ((2 ^ (L - k) : ℕ) : ℝ) * g (k + 1)) =
          ∑ m ∈ Finset.Icc 2 (L + 1), ((2 ^ ((L + 1) - m) : ℕ) : ℝ) * g m := by
        refine Finset.sum_bij' (fun k _ => k + 1) (fun m _ => m - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro k _; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk; congr 3; omega
      rw [hshift]
      have hIcc1 : Finset.Icc 1 (L + 1) = insert 1 (Finset.Icc 2 (L + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (L + 1) := by simp
      rw [hIcc1, Finset.sum_insert hnot1]
      simp only [Nat.add_sub_cancel]
      ring

private theorem sum_syrStepValL_eq (L : ℕ) (g : ℕ → ℝ) :
    (∑ m : Fin (2 ^ L), g (syrStepValL L m)) =
      g (L + 1) + ∑ k ∈ Finset.Icc 1 L, ((2 ^ (L - k) : ℕ) : ℝ) * g k := by
  let shift : Fin (2 ^ L) ≃ Fin (2 ^ L) :=
    Equiv.ofBijective (fun m : Fin (2 ^ L) => ⟨(3 * m.val + 2) % 2 ^ L, Nat.mod_lt _ (Nat.two_pow_pos L)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun m₁ m₂ heq => by
        have hmod : (3 * m₁.val + 2) % 2 ^ L = (3 * m₂.val + 2) % 2 ^ L := congrArg Fin.val heq
        rcases le_total m₁.val m₂.val with hle | hle
        · have hdvd : 2 ^ L ∣ 3 * (m₂.val - m₁.val) := by
            have hdm1 := Nat.div_add_mod (3 * m₁.val + 2) (2 ^ L)
            have hdm2 := Nat.div_add_mod (3 * m₂.val + 2) (2 ^ L)
            have hqle : (3 * m₁.val + 2) / 2 ^ L ≤ (3 * m₂.val + 2) / 2 ^ L :=
              Nat.div_le_div_right (by omega)
            refine ⟨(3 * m₂.val + 2) / 2 ^ L - (3 * m₁.val + 2) / 2 ^ L, ?_⟩
            zify [hle, hqle]
            linarith [hdm1, hdm2, hmod]
          have hcop : Nat.Coprime (2 ^ L) 3 := Nat.Coprime.pow_left L (by decide)
          have hdvd2 : 2 ^ L ∣ m₂.val - m₁.val := hcop.dvd_of_dvd_mul_left hdvd
          have hm1 : m₁.val < 2 ^ L := m₁.isLt
          have hm2 : m₂.val < 2 ^ L := m₂.isLt
          have heq0 : m₂.val - m₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          exact Fin.ext (by omega)
        · have hdvd : 2 ^ L ∣ 3 * (m₁.val - m₂.val) := by
            have hdm1 := Nat.div_add_mod (3 * m₁.val + 2) (2 ^ L)
            have hdm2 := Nat.div_add_mod (3 * m₂.val + 2) (2 ^ L)
            have hqle : (3 * m₂.val + 2) / 2 ^ L ≤ (3 * m₁.val + 2) / 2 ^ L :=
              Nat.div_le_div_right (by omega)
            refine ⟨(3 * m₁.val + 2) / 2 ^ L - (3 * m₂.val + 2) / 2 ^ L, ?_⟩
            zify [hle, hqle]
            linarith [hdm1, hdm2, hmod]
          have hcop : Nat.Coprime (2 ^ L) 3 := Nat.Coprime.pow_left L (by decide)
          have hdvd2 : 2 ^ L ∣ m₁.val - m₂.val := hcop.dvd_of_dvd_mul_left hdvd
          have hm1 : m₁.val < 2 ^ L := m₁.isLt
          have hm2 : m₂.val < 2 ^ L := m₂.isLt
          have heq0 : m₁.val - m₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          exact Fin.ext (by omega), rfl⟩)
  have hsum : (∑ m : Fin (2 ^ L), g (syrStepValL L m)) =
      ∑ z : Fin (2 ^ L), g (if z.val = 0 then L + 1 else 1 + twoVal z.val) := by
    refine Fintype.sum_equiv shift _ _ fun m => ?_
    rfl
  rw [hsum, sum_fin_two_pow_twoVal_law L g]

/-- **Exact `2^L`-Residue `v_2(3x+1)` Counts & Moments**:
For EVERY `L : ℕ`, over the `2^L` uniform odd residues `2m + 1 mod 2^{L+1}`:
- `E[v] = 2 - 2^{-L}`, and
- `E[(v - 2)^2] = 2 - (2 L + 1) / 2^L` (converging exponentially to `2`). -/
theorem syrStepValL_moments (L : ℕ) :
    ((∑ m : Fin (2 ^ L), (syrStepValL L m : ℝ)) / (2 : ℝ) ^ L = 2 - 1 / (2 : ℝ) ^ L) ∧
    ((∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - 2) ^ 2) / (2 : ℝ) ^ L =
      2 - (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L) := by
  have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hm1 := sum_syrStepValL_eq L (fun k => (k : ℝ))
  have hm2 := sum_syrStepValL_eq L (fun k => ((k : ℝ) - 2) ^ 2)
  have hpull1 :
      (∑ k ∈ Finset.Icc 1 L, ((2 ^ (L - k) : ℕ) : ℝ) * (k : ℝ)) / (2 : ℝ) ^ L =
        ∑ k ∈ Finset.Icc 1 L, (k : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
    have hsp : (2 : ℝ) ^ L = (2 : ℝ) ^ k * (2 : ℝ) ^ (L - k) := by
      have : 2 ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← pow_add, Nat.add_sub_cancel' hkL]
      exact_mod_cast this
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, hsp]
    field_simp
  have hpull2 :
      (∑ k ∈ Finset.Icc 1 L, ((2 ^ (L - k) : ℕ) : ℝ) * ((k : ℝ) - 2) ^ 2) / (2 : ℝ) ^ L =
        ∑ k ∈ Finset.Icc 1 L, ((k : ℝ) - 2) ^ 2 * (1 / 2 : ℝ) ^ k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
    have hsp : (2 : ℝ) ^ L = (2 : ℝ) ^ k * (2 : ℝ) ^ (L - k) := by
      have : 2 ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← pow_add, Nat.add_sub_cancel' hkL]
      exact_mod_cast this
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, hsp]
    field_simp
  constructor
  · rw [hm1, add_div, hpull1, (geomVal_finite_moments L).2.1]
    push_cast
    field_simp [h2L]
    ring
  · rw [hm2, add_div, hpull2, (geomVal_finite_moments L).2.2.1]
    push_cast
    field_simp [h2L]
    ring

/-- **Exact `O_t`-Block `2`-Adic Syracuse Step-Variance Law (`Var[V_t - 2 O_t] = 2 O_t`)**:
For any `O_t` independent `L`-bit Syracuse odd steps `x : Fin O_t → Fin (2 ^ L)` (`(2^L)^{O_t} = 2^{L · O_t}`
uniform `2`-adic residues):
- Exact finite-`L` second moment `𝔼[(V_t - 2 O_t)^2] = O_t · (2 - (2L+1)/2^L) + O_t(O_t - 1) · 2^{-2L}`,
- Exact finite-`L` variance `Var[V_t - 2 O_t] = O_t · (2 - (2L+1)/2^L - 2^{-2L})`,
- Exact exponential limit `Filter.Tendsto ... Filter.atTop (nhds (2 * (O_t : ℝ)))`. -/
theorem syr_multiStep_variance_law (O_t : ℕ) :
    (∀ L : ℕ,
      let M : ℕ := (2 ^ L) ^ O_t
      let V : (Fin O_t → Fin (2 ^ L)) → ℝ := fun x => ∑ i : Fin O_t, (syrStepValL L (x i) : ℝ)
      let μ1 : ℝ := 2 - 1 / (2 : ℝ) ^ L
      let μ2 : ℝ := 2 - (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L
      (M = 2 ^ (L * O_t)) ∧
      ((∑ x : Fin O_t → Fin (2 ^ L), (V x - 2 * (O_t : ℝ)) ^ 2) / (M : ℝ) =
        (O_t : ℝ) * μ2 + (O_t : ℝ) * ((O_t : ℝ) - 1) * (1 / (2 : ℝ) ^ L) ^ 2) ∧
      ((∑ x : Fin O_t → Fin (2 ^ L), (V x - (O_t : ℝ) * μ1) ^ 2) / (M : ℝ) =
        (O_t : ℝ) * (μ2 - (1 / (2 : ℝ) ^ L) ^ 2))) ∧
    Filter.Tendsto
      (fun L : ℕ =>
        (∑ x : Fin O_t → Fin (2 ^ L),
          ((∑ i : Fin O_t, (syrStepValL L (x i) : ℝ)) - 2 * (O_t : ℝ)) ^ 2) /
            ((2 ^ (L * O_t) : ℕ) : ℝ))
      Filter.atTop (nhds (2 * (O_t : ℝ))) := by
  have hprod_moment :
      ∀ (L : ℕ) (c : ℝ),
        let V : (Fin O_t → Fin (2 ^ L)) → ℝ := fun x => ∑ i : Fin O_t, (syrStepValL L (x i) : ℝ)
        let e1 : ℝ := (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c)) / (2 : ℝ) ^ L
        let e2 : ℝ := (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c) ^ 2) / (2 : ℝ) ^ L
        (∑ x : Fin O_t → Fin (2 ^ L), (V x - (O_t : ℝ) * c) ^ 2) / (((2 ^ L) ^ O_t : ℕ) : ℝ) =
          (O_t : ℝ) * e2 + (O_t : ℝ) * ((O_t : ℝ) - 1) * e1 ^ 2 := by
    intro L c V e1 e2
    have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hpow_ne : (((2 ^ L) ^ O_t : ℕ) : ℝ) ≠ 0 := by positivity
    have hrewrite : ∀ x : Fin O_t → Fin (2 ^ L),
        V x - (O_t : ℝ) * c = ∑ i : Fin O_t, ((syrStepValL L (x i) : ℝ) - c) := by
      intro x
      dsimp only [V]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hrewrite, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    have hswap_in : ∀ i : Fin O_t,
        (∑ x : Fin O_t → Fin (2 ^ L), ∑ j : Fin O_t,
          ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c)) =
        ∑ j : Fin O_t, ∑ x : Fin O_t → Fin (2 ^ L),
          ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap_in]
    have hpair : ∀ i j : Fin O_t,
        (∑ x : Fin O_t → Fin (2 ^ L),
          ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c)) /
            (((2 ^ L) ^ O_t : ℕ) : ℝ) =
          if i = j then e2 else e1 ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        let f : Fin O_t → Fin (2 ^ L) → ℝ := fun k m =>
          if k = i then ((syrStepValL L m : ℝ) - c) ^ 2 else 1
        have hsum_eq :
            (∑ x : Fin O_t → Fin (2 ^ L),
              ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x i) : ℝ) - c)) =
              ∑ x : Fin O_t → Fin (2 ^ L), ∏ k : Fin O_t, f k (x k) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hprod_i : (∏ k : Fin O_t, f k (x k)) = ((syrStepValL L (x i) : ℝ) - c) ^ 2 := by
            rw [Finset.prod_ite_eq']
            simp
          rw [hprod_i, sq]
        rw [hsum_eq, ← Fintype.prod_sum]
        have hprod_val :
            (∏ k : Fin O_t, ∑ m : Fin (2 ^ L), f k m) =
              ((2 : ℝ) ^ L) ^ (O_t - 1) * ∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c) ^ 2 := by
          have hfi : ∀ k : Fin O_t, (∑ m : Fin (2 ^ L), f k m) =
              if k = i then (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c) ^ 2) else (2 : ℝ) ^ L := by
            intro k
            by_cases hk : k = i
            · subst hk; simp [f]
            · simp [f, hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_congr rfl fun k _ => hfi k]
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have hc1 : (Finset.univ.filter (fun k : Fin O_t => k = i)).card = 1 := by
            have heq : Finset.univ.filter (fun k : Fin O_t => k = i) = {i} := by
              ext k
              exact ⟨fun h => Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2,
                fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ k, Finset.mem_singleton.mp h⟩⟩
            rw [heq, Finset.card_singleton]
          have hc2 : (Finset.univ.filter (fun k : Fin O_t => k ≠ i)).card = O_t - 1 := by
            have heq : Finset.univ.filter (fun k : Fin O_t => k ≠ i) = Finset.univ.erase i := by
              ext k
              exact ⟨fun h => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2, Finset.mem_univ k⟩,
                fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_erase.mp h).1⟩⟩
            rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [hc1, hc2, pow_one]
          ring
        rw [hprod_val]
        have hOpos : 1 ≤ O_t := Nat.succ_le_of_lt (Fin.pos i)
        have hpow_sp : (((2 ^ L) ^ O_t : ℕ) : ℝ) = ((2 : ℝ) ^ L) ^ (O_t - 1) * (2 : ℝ) ^ L := by
          push_cast
          rw [← pow_succ, Nat.sub_add_cancel hOpos]
        rw [hpow_sp]
        have hne : ((2 : ℝ) ^ L) ^ (O_t - 1) ≠ 0 := by positivity
        dsimp only [e2]
        field_simp [hne, h2L]
      · simp only [hij, ↓reduceIte]
        let f : Fin O_t → Fin (2 ^ L) → ℝ := fun k m =>
          if k = i ∨ k = j then ((syrStepValL L m : ℝ) - c) else 1
        have hsum_eq :
            (∑ x : Fin O_t → Fin (2 ^ L),
              ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c)) =
              ∑ x : Fin O_t → Fin (2 ^ L), ∏ k : Fin O_t, f k (x k) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsub : ({i, j} : Finset (Fin O_t)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_mul_prod_compl ({i, j} : Finset (Fin O_t))]
          have hp1 : (∏ k ∈ ({i, j} : Finset (Fin O_t)), f k (x k)) =
              ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c) := by
            rw [Finset.prod_pair hij]
            simp [f]
          have hp2 : (∏ k ∈ ({i, j} : Finset (Fin O_t))ᶜ, f k (x k)) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [f, hk.1, hk.2]
          rw [hp1, hp2, mul_one]
        rw [hsum_eq, ← Fintype.prod_sum]
        have hfi : ∀ k : Fin O_t, (∑ m : Fin (2 ^ L), f k m) =
            if k ∈ ({i, j} : Finset (Fin O_t)) then
              (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c))
            else (2 : ℝ) ^ L := by
          intro k
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hk : k = i ∨ k = j
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_congr rfl fun m _ => by simp [f, hk]
          · simp only [hk, ↓reduceIte]
            have hconst : (∑ m : Fin (2 ^ L), f k m) = ∑ _m : Fin (2 ^ L), (1 : ℝ) :=
              Finset.sum_congr rfl fun m _ => by simp [f, hk]
            rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp
        rw [Finset.prod_congr rfl fun k _ => hfi k]
        rw [← Finset.prod_mul_prod_compl ({i, j} : Finset (Fin O_t))]
        have hp1 :
            (∏ k ∈ ({i, j} : Finset (Fin O_t)),
              if k ∈ ({i, j} : Finset (Fin O_t)) then
                ∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c)
              else (2 : ℝ) ^ L) =
            (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c)) ^ 2 := by
          rw [Finset.prod_pair hij]
          simp [sq]
        have hO2 : 2 ≤ O_t := by
          have h2le : ({i, j} : Finset (Fin O_t)).card ≤ Fintype.card (Fin O_t) :=
            Finset.card_le_univ _
          rw [Finset.card_pair hij, Fintype.card_fin] at h2le
          exact h2le
        have hp2 :
            (∏ k ∈ ({i, j} : Finset (Fin O_t))ᶜ,
              if k ∈ ({i, j} : Finset (Fin O_t)) then
                ∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c)
              else (2 : ℝ) ^ L) =
            ((2 : ℝ) ^ L) ^ (O_t - 2) := by
          have hconst :
              (∏ k ∈ ({i, j} : Finset (Fin O_t))ᶜ,
                if k ∈ ({i, j} : Finset (Fin O_t)) then
                  ∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - c)
                else (2 : ℝ) ^ L) =
              ∏ _k ∈ ({i, j} : Finset (Fin O_t))ᶜ, (2 : ℝ) ^ L :=
            Finset.prod_congr rfl fun k hk => by simp only [Finset.mem_compl.mp hk, ↓reduceIte]
          rw [hconst, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
            Finset.card_pair hij]
        rw [hp1, hp2]
        have hpow_sp : (((2 ^ L) ^ O_t : ℕ) : ℝ) = ((2 : ℝ) ^ L) ^ (O_t - 2) * (2 : ℝ) ^ L * (2 : ℝ) ^ L := by
          push_cast
          calc ((2 : ℝ) ^ L) ^ O_t = ((2 : ℝ) ^ L) ^ (O_t - 2 + 2) := by rw [Nat.sub_add_cancel hO2]
            _ = ((2 : ℝ) ^ L) ^ (O_t - 2) * ((2 : ℝ) ^ L) ^ 2 := pow_add _ _ _
            _ = ((2 : ℝ) ^ L) ^ (O_t - 2) * (2 : ℝ) ^ L * (2 : ℝ) ^ L := by ring
        rw [hpow_sp]
        have hne : ((2 : ℝ) ^ L) ^ (O_t - 2) ≠ 0 := by positivity
        dsimp only [e1]
        field_simp [hne, h2L]
    have hsplit_pair :
        (∑ i : Fin O_t, (∑ j : Fin O_t,
          (∑ x : Fin O_t → Fin (2 ^ L),
            ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c))) /
              (((2 ^ L) ^ O_t : ℕ) : ℝ)) =
        ∑ i : Fin O_t, ∑ j : Fin O_t,
          (∑ x : Fin O_t → Fin (2 ^ L),
            ((syrStepValL L (x i) : ℝ) - c) * ((syrStepValL L (x j) : ℝ) - c)) /
              (((2 ^ L) ^ O_t : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
    rw [hsplit_pair]
    simp_rw [hpair]
    have hrow_i : ∀ i : Fin O_t,
        (∑ j : Fin O_t, if i = j then e2 else e1 ^ 2) =
          e2 + ((O_t : ℝ) - 1) * e1 ^ 2 := by
      intro i
      have heq : (∑ j : Fin O_t, if i = j then e2 else e1 ^ 2) =
          e2 + ∑ j ∈ Finset.univ.erase i, e1 ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => if i = j then e2 else e1 ^ 2)
          (Finset.mem_univ i)]
        simp only [↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [hne, ↓reduceIte]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      cases O_t with
      | zero => exact Fin.elim0 i
      | succ k => push_cast; ring
    simp_rw [hrow_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpart1 :
      ∀ L : ℕ,
        let M : ℕ := (2 ^ L) ^ O_t
        let V : (Fin O_t → Fin (2 ^ L)) → ℝ := fun x => ∑ i : Fin O_t, (syrStepValL L (x i) : ℝ)
        let μ1 : ℝ := 2 - 1 / (2 : ℝ) ^ L
        let μ2 : ℝ := 2 - (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L
        (M = 2 ^ (L * O_t)) ∧
        ((∑ x : Fin O_t → Fin (2 ^ L), (V x - 2 * (O_t : ℝ)) ^ 2) / (M : ℝ) =
          (O_t : ℝ) * μ2 + (O_t : ℝ) * ((O_t : ℝ) - 1) * (1 / (2 : ℝ) ^ L) ^ 2) ∧
        ((∑ x : Fin O_t → Fin (2 ^ L), (V x - (O_t : ℝ) * μ1) ^ 2) / (M : ℝ) =
          (O_t : ℝ) * (μ2 - (1 / (2 : ℝ) ^ L) ^ 2)) := by
    intro L M V μ1 μ2
    have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hM_eq : M = 2 ^ (L * O_t) := by dsimp only [M]; rw [← pow_mul]
    rcases syrStepValL_moments L with ⟨hm1, hm2⟩
    have he1_2 : (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - 2)) / (2 : ℝ) ^ L =
        -(1 / (2 : ℝ) ^ L) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div]
      push_cast
      rw [mul_div_cancel_left₀ _ h2L, hm1]
      ring
    have hgoal1 := hprod_moment L 2
    dsimp only at hgoal1
    rw [hm2, he1_2] at hgoal1
    have hsq1 : (-(1 / (2 : ℝ) ^ L)) ^ 2 = (1 / (2 : ℝ) ^ L) ^ 2 := by ring
    rw [hsq1] at hgoal1
    have hgoal1' :
        (∑ x : Fin O_t → Fin (2 ^ L), (V x - 2 * (O_t : ℝ)) ^ 2) / (M : ℝ) =
          (O_t : ℝ) * μ2 + (O_t : ℝ) * ((O_t : ℝ) - 1) * (1 / (2 : ℝ) ^ L) ^ 2 := by
      simpa only [mul_comm (O_t : ℝ) 2] using hgoal1
    have he1_mu1 : (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - μ1)) / (2 : ℝ) ^ L = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div]
      push_cast
      rw [mul_div_cancel_left₀ _ h2L, hm1]
      dsimp only [μ1]; ring
    have he2_mu1 :
        (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - μ1) ^ 2) / (2 : ℝ) ^ L =
          μ2 - (1 / (2 : ℝ) ^ L) ^ 2 := by
      have hsq_exp : ∀ m : Fin (2 ^ L),
          ((syrStepValL L m : ℝ) - μ1) ^ 2 =
            ((syrStepValL L m : ℝ) - 2) ^ 2 +
              2 * (2 - μ1) * ((syrStepValL L m : ℝ) - 2) + (2 - μ1) ^ 2 := fun m => by ring
      simp_rw [hsq_exp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hmid :
          2 * (2 - μ1) * (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - 2)) / (2 : ℝ) ^ L =
            2 * (2 - μ1) * ((∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - 2)) / (2 : ℝ) ^ L) := by
        ring
      rw [add_div, add_div, hmid, he1_2, hm2, mul_div_cancel_left₀ _ h2L]
      dsimp only [μ1, μ2]
      ring
    have hgoal2 := hprod_moment L μ1
    dsimp only at hgoal2
    rw [he1_mu1, he2_mu1] at hgoal2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hgoal2
    exact ⟨hM_eq, hgoal1', hgoal2⟩
  refine ⟨hpart1, ?_⟩
  have ht_L2 : Filter.Tendsto (fun L : ℕ => (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L) Filter.atTop (nhds 0) := by
    have h16 : Filter.Tendsto (fun L : ℕ => 18 * (3 / 4 : ℝ) ^ L) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Filter.Tendsto (fun L : ℕ => (3 / 4 : ℝ) ^ L) Filter.atTop (nhds 0)).const_mul 18
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h16 (fun L => by positivity)
      fun L => ?_
    have hlin_le : 2 * (L : ℝ) + 1 ≤ (L : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((L : ℝ) - 1)]
    have hL2 := nat_sq_le_sixteen_mul_three_halves L
    have h1pow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have hnum : 2 * (L : ℝ) + 1 ≤ 18 * (3 / 2 : ℝ) ^ L := by linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    calc (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L
        ≤ (18 * (3 / 2 : ℝ) ^ L) / (2 : ℝ) ^ L := div_le_div_of_nonneg_right hnum h2pos.le
      _ = 18 * (3 / 4 : ℝ) ^ L := by
          have h34eq : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
          rw [mul_div_assoc, ← div_pow, h34eq]
  have ht_inv : Filter.Tendsto (fun L : ℕ => (1 / (2 : ℝ) ^ L) ^ 2) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Filter.Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) Filter.atTop (nhds 0)).pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    refine Filter.Tendsto.congr (fun L => ?_) h2
    simp only [one_div, inv_pow]
  have ht_rhs :
      Filter.Tendsto
        (fun L : ℕ =>
          (O_t : ℝ) * (2 - (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L) +
            (O_t : ℝ) * ((O_t : ℝ) - 1) * (1 / (2 : ℝ) ^ L) ^ 2)
        Filter.atTop (nhds (2 * (O_t : ℝ))) := by
    have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).sub ht_L2).const_mul (O_t : ℝ) |>.add
      (ht_inv.const_mul ((O_t : ℝ) * ((O_t : ℝ) - 1)))
    have heq : (O_t : ℝ) * (2 - 0) + (O_t : ℝ) * ((O_t : ℝ) - 1) * 0 = 2 * (O_t : ℝ) := by ring
    rwa [heq] at hlim
  refine Filter.Tendsto.congr (fun L => ?_) ht_rhs
  have hpL := hpart1 L
  have hcast : ((2 ^ (L * O_t) : ℕ) : ℝ) = (((2 ^ L) ^ O_t : ℕ) : ℝ) := by
    congr 1; exact (hpL.1).symm
  rw [hcast]
  exact hpL.2.1.symm

/-- **Exact Syracuse CLT Drift Slope & Certified `2.409` Enclosure (`[FL1]`)**:
- `Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 > 0`,
- **`2409 / 1000 < Real.log 2 / Real.log (4 / 3) < 2410 / 1000`** (`2^84 < 3^53` and `3^147 < 2^233`),
- **`1204 / 1000 < Real.log 2 / (2 * Real.log (4 / 3)) < 1205 / 1000`**, and
- Drift equation: `3^{O_t} / 2^{2 O_t} = 1 / n` implies `O_t = (Real.log n / Real.log 2) * (Real.log 2 / Real.log (4 / 3))`. -/
theorem syracuse_clt_slope_bounds :
    (Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3) ∧
    (0 < Real.log (4 / 3 : ℝ)) ∧
    ((2409 / 1000 : ℝ) < Real.log 2 / Real.log (4 / 3 : ℝ)) ∧
    (Real.log 2 / Real.log (4 / 3 : ℝ) < (2410 / 1000 : ℝ)) ∧
    ((1204 / 1000 : ℝ) < Real.log 2 / (2 * Real.log (4 / 3 : ℝ))) ∧
    (Real.log 2 / (2 * Real.log (4 / 3 : ℝ)) < (1205 / 1000 : ℝ)) ∧
    (∀ n O_t : ℝ, 0 < n → (3 : ℝ) ^ O_t / (2 : ℝ) ^ (2 * O_t) = 1 / n →
      O_t = (Real.log n / Real.log 2) * (Real.log 2 / Real.log (4 / 3 : ℝ))) := by
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (2409 / 1000 : ℝ) < Real.log 2 / Real.log (4 / 3 : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hlog43_pos, hlog43]
    have hpow : ((2 : ℝ) ^ (84 : ℕ)) < ((3 : ℝ) ^ (53 : ℕ)) := by norm_num
    have hlog : Real.log ((2 : ℝ) ^ (84 : ℕ)) < Real.log ((3 : ℝ) ^ (53 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hhi : Real.log 2 / Real.log (4 / 3 : ℝ) < (2410 / 1000 : ℝ) := by
    rw [div_lt_div_iff₀ hlog43_pos (by norm_num), hlog43]
    have hpow : ((3 : ℝ) ^ (147 : ℕ)) < ((2 : ℝ) ^ (233 : ℕ)) := by norm_num
    have hlog : Real.log ((3 : ℝ) ^ (147 : ℕ)) < Real.log ((2 : ℝ) ^ (233 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hhalf_lo : (1204 / 1000 : ℝ) < Real.log 2 / (2 * Real.log (4 / 3 : ℝ)) := by
    have h : Real.log 2 / (2 * Real.log (4 / 3 : ℝ)) = (Real.log 2 / Real.log (4 / 3 : ℝ)) / 2 := by ring
    rw [h]; linarith
  have hhalf_hi : Real.log 2 / (2 * Real.log (4 / 3 : ℝ)) < (1205 / 1000 : ℝ) := by
    have h : Real.log 2 / (2 * Real.log (4 / 3 : ℝ)) = (Real.log 2 / Real.log (4 / 3 : ℝ)) / 2 := by ring
    rw [h]; linarith
  have hdrift : ∀ n O_t : ℝ, 0 < n → (3 : ℝ) ^ O_t / (2 : ℝ) ^ (2 * O_t) = 1 / n →
      O_t = (Real.log n / Real.log 2) * (Real.log 2 / Real.log (4 / 3 : ℝ)) := by
    intro n O_t hn heq
    have h2 : (2 : ℝ) ^ (2 * O_t) = (4 : ℝ) ^ O_t := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), mul_comm]
    have h34 : (3 : ℝ) ^ O_t / (2 : ℝ) ^ (2 * O_t) = (3 / 4 : ℝ) ^ O_t := by
      rw [h2, Real.div_rpow (by norm_num) (by norm_num)]
    rw [h34] at heq
    have hlog_eq := congrArg Real.log heq
    rw [Real.log_rpow (by norm_num), Real.log_div (by norm_num) hn.ne', Real.log_one, zero_sub] at hlog_eq
    have h34_neg : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h34_neg] at hlog_eq
    have hO : O_t * Real.log (4 / 3 : ℝ) = Real.log n := by linarith
    field_simp [hlog2_pos.ne', hlog43_pos.ne']
    linarith
  exact ⟨hlog43, hlog43_pos, hlo, hhi, hhalf_lo, hhalf_hi, hdrift⟩

/-! ## Part 4: Master Capstone -/

/-- **Master Capstone (`krasikov_lagarias_backward_perron_and_entropy_law_master`)**:
Unifies all three pillars:
1. Exact Krasikov–Lagarias `M = 1, 2, 3` backward Markov operators (`B_M *ᵥ 1 = 1`), rank-`1` collapse
   `B_M^M = 1 ⊗ π_{3^M}`, index-`M` Jordan nilpotency `(B_M - 1 ⊗ π_{3^M})^M = 0`, and agreement
   with `syr3Mod3Pi`, `syr3Mod9Pi` (`[8,16,11,4,2,22]/63`), and `syr3Mod27Pi`.
2. Symbolic real-`s` Perron–Frobenius theory on `B_2(s)` (`∀ s > 0`): exact Perron eigenvalue
   `λ_PF(s) = 3^{s-1} / (2^s - 1)`, `Tr(B_2(s)) = λ_PF(s)`, `(B_2(s) - λ_PF(s)(1 ⊗ v_L))^2 = 0`,
   and universal supercriticality `0 < s < 1 → 1 < λ_PF(s)` (`106/100 < λ_PF(21/25)`).
3. Exact finite-horizon geometric CLT moments (`∑_{k=1}^K (k - 2)^2 · 2^{-k} = 2 - (K^2 + 2)/2^K`),
   deterministic `2^L`-residue `v_2`-variance `2 - (2 L + 1)/2^L` with `O_t`-block variance scaling
   `→ 2 · O_t`, and the certified Syracuse CLT slope `2409/1000 < ln 2 / ln(4/3) < 2410/1000`. -/
theorem krasikov_lagarias_backward_perron_and_entropy_law_master :
    ((krasikovMatQ 1 - outerOne pi3Q = 0) ∧
      ((krasikovMatQ 2) ^ 2 = outerOne pi9Q) ∧
      ((krasikovMatQ 2 - outerOne pi9Q) ^ 2 = 0) ∧
      ((krasikovMatQ 3) ^ 3 = outerOne pi27Q) ∧
      ((krasikovMatQ 3 - outerOne pi27Q) ^ 3 = 0)) ∧
    ((∀ s : ℝ, 0 < s →
        Matrix.mulVec (krasikovMatR 2 s) (fun _ => 1) = (fun _ => krasikovPerronEig s) ∧
        Matrix.trace (krasikovMatR 2 s) = krasikovPerronEig s ∧
        (krasikovMatR 2 s -
          krasikovPerronEig s • Matrix.of (fun _ j => krasikovLeftVec2 s j)) ^ 2 = 0) ∧
      (∀ s : ℝ, 0 < s → s < 1 → 1 < krasikovPerronEig s) ∧
      ((106 / 100 : ℝ) < krasikovPerronEig (21 / 25))) ∧
    ((∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) - 2) ^ 2 * (1 / 2 : ℝ) ^ k =
        2 - ((K : ℝ) ^ 2 + 2) / (2 : ℝ) ^ K) ∧
      (∀ L : ℕ,
        (∑ m : Fin (2 ^ L), ((syrStepValL L m : ℝ) - 2) ^ 2) / (2 : ℝ) ^ L =
          2 - (2 * (L : ℝ) + 1) / (2 : ℝ) ^ L) ∧
      ((2409 / 1000 : ℝ) < Real.log 2 / Real.log (4 / 3 : ℝ) ∧
        Real.log 2 / Real.log (4 / 3 : ℝ) < (2410 / 1000 : ℝ))) :=
  ⟨⟨krasikovMatQ_m1_exact.2.2.2.2.1,
      krasikovMatQ_m2_exact.2.2.2.2.1,
      krasikovMatQ_m2_exact.2.2.2.2.2.1,
      krasikovMatQ_m3_exact.2.2.2.2.2.1,
      krasikovMatQ_m3_exact.2.2.2.2.2.2.1⟩,
    ⟨fun _ hs =>
        ⟨(krasikovMatR_m2_perron_and_nilpotent hs).2.2.1,
          (krasikovMatR_m2_perron_and_nilpotent hs).2.2.2.2.1,
          (krasikovMatR_m2_perron_and_nilpotent hs).2.2.2.2.2.2.1⟩,
      krasikovPerronEig_supercritical.2.1,
      krasikovPerronEig_supercritical.2.2.2.2⟩,
    ⟨fun K => (geomVal_finite_moments K).2.2.1,
      fun L => (syrStepValL_moments L).2,
      ⟨syracuse_clt_slope_bounds.2.2.1, syracuse_clt_slope_bounds.2.2.2.1⟩⟩⟩

end KrasikovLagariasBackwardPerronAndFiniteHorizonEntropyLaw

end Collatz

end
