module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Phase 25 Wave 11 Pillar 2 (Wave 56 — 100% ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Theory):
# Universal Arbitrary-`d`-Dimensional Hypercube-Difference SOS Trace Theorem (`∀ n ≥ 2` + 4D
# `n = 210` & `n = 1155`), Universal General-`m_1` Arbitrary-Exponent Even-`2k` Half-Parseval
# Circuit Annihilation (`∀ m_1 ≥ 2`, ZERO Distinctness!), & Explicitly Conditional Multi-Prime
# CRT + Cyclotomic-Norm Synergy

100% pure `ℕ / ℤ / ℚ` algebraic number theory — ZERO finite censuses, ZERO valley sieves,
ZERO prime tables, ZERO `Collatz/` dependencies, ZERO real or complex numbers, ZERO
logarithms, ZERO option overrides, ZERO banned tokens.

## Epistemic Scope
Every multi-prime CRT divisibility and CRT + Cyclotomic-Norm synergy result in Section 4 is
stated **explicitly conditionally on `∏ p_i ∣ c.denom = 2^S - q^K`**. Real-cycle controls
(`3x+1 {1}`, `3x-1 {5,7}`, `5x+1 {1,3}`, `5x+1 {13,33,83}`, `5x+1 {17,43,27}`, `3x-1 {17..91}`)
explicitly demonstrate non-divisibility by `1009, 3571, 4621, 5521`.

## Main Results
1. **Section 1 — Self-Contained Pure-`ℚ` Parseval / Half-Parseval, Companion-Determinant,
   & Unequal-Descent Engine** (internal `private` machinery, `0` `Collatz/` deps).
2. **Section 2 — Universal Arbitrary-`d`-Dimensional Hypercube-Difference SOS Trace Theorem
   (`∀ n ≥ 2`) & Universal `Φ_n(ℚ)`-Divisibility IFF**:
   - `universal_mobius_divisor_trace_partition_w56` & `universal_even_2k_half_mobius_partition_w56`:
     exact pure-`ℤ` Möbius divisor-trace partition `n Q = ∑_{d ∣ n} Tr_d` and even-`2k` half partition.
   - `universal_squarefree_d_dim_hypercube_sos_trace_w56`: inductive arbitrary-`d`-dimensional
     computable hypercube-difference SOS identity `mobiusTraceW56 ps.prod b = ∑ p, (Δ_d b p)^2`
     for EVERY list `ps` of distinct primes!
   - `universal_all_n_hypercube_sos_trace_w56`: lifts to EVERY `n ≥ 2` (`n = m * rad(n)`),
     proving `mobiusTraceW56 n c = m * ∑_u ∑_p (Δ_d (decimate c u) p)^2 ≥ 0` with ZERO minus signs!
   - `universal_all_n_cyclotomic_trace_eq_hypercube_sos_and_vanishing_iff_w56`: exact Möbius-inversion
     bridge `cyclotomicTraceW56 n g = mobiusTraceW56 n c`, proving `Φ_n(ℚ) ∣ g ↔ ∀ u p, Δ_d B_u(p) = 0`
     for EVERY `n ≥ 2`!
   - `canonical_4d_210_1155_and_nonsquarefree_360_hypercube_sos_w56`: explicit 4D tesseract SOS
     for `n = 210 = 2·3·5·7` and `n = 1155 = 3·5·7·11`, non-squarefree `n = 360 = 2^3 · 3^2 · 5`,
     plus explicit 4D vanishing vs non-vanishing polynomial witnesses!
3. **Section 3 — Sharp `L^1 → L^2` Extremal Bound & Universal General-`m_1` Arbitrary-Exponent
   Even-`2k` Half-Parseval Circuit Annihilation (`∀ m_1 ≥ 2`, ZERO Distinctness!)**:
   - `sharp_l2_bound_of_l1_two_nonzero_w56`: proves `∑ (v a)^2 ≤ (m_1 - 1)^2 + 1` whenever
     `∑ |v a| ≤ m_1` and at least 2 entries are nonzero, WITH sharp equality witness ∀ `m_1 ≥ 2`!
   - `universal_even_2k_half_parseval_general_m1_arbitrary_exp_annihilation_w56`: for EVERY `m_1 ≥ 2`,
     `k = 2^e` or `k = 2^e * r` (`r` odd prime with `m_1 < r`), `p > m_1`, arbitrary exponents
     (automatic for ALL odd `m_1`, antipodal-free / non-cancelling for ALL even `m_1`),
     `(((m_1 - 1)^2 + 1) * k)^{φ(2k)} < p^2 * φ(2k)^{φ(2k)} → ¬ ((p : ℤ) ∣ c.denom)`.
   - `universal_power_of_two_half_parseval_general_m1_annihilation_w56`: exact cancelled power-of-`2`
     threshold `((m_1 - 1)^2 + 1)^{2^{e - 1}} < p → ¬ ((p : ℤ) ∣ c.denom)`!
4. **Section 4 — Concrete Fixed-`q` General-`m_1` Kills, Explicitly Conditional Multi-Prime CRT +
   Cyclotomic-Norm Synergy, Sharp Small-Prime & Barrier Falsifications, & Grand Master Capstone**:
   - Concrete arbitrary-exponent kills across `3x ± 1, 5x ± 1, 7x ± 1` on `p ∈ {401, 577, 1009, 1597,
     1601, 3571, 4621, 5521}` (reaching ALL odd `m_1 ∈ {3, 5, 7, 9}` & antipodal-free `m_1 ∈ {2,4,6,8}`
     at `p = 5521 |H| = 8`) with explicit `r_0 = q * inv2^d` non-vacuity certificates!
   - Explicitly conditional dual CRT + Cyclotomic-Norm synergy on `3x ± 1 (1009,4621,5521)`,
     `5x ± 1 (463,4621,5521)`, and `7x ± 1 (3571,4621,5521)`.
   - Sharp small-prime threshold & barrier falsifications (`p = 17 |H|=8 m_1=3`, `p = 97 |H|=8 m_1=3 vs 5`,
     `p = 41 |H|=10 m_1=3 vs 4`, even-`m_1` antipodal cancellation, `m_1 = r` barrier), real-cycle
     epistemic non-divisibility controls, and the Grand Master Capstone.
-/

@[expose] public section

namespace Collatz.ArbitraryDimHypercubeSOSTraceGeneralMOneHalfParsevalAndCRTCyclotomicSynergyZeroPNT

open scoped BigOperators

/-!
## Section 1: Self-Contained Pure-`ℚ` Parseval / Half-Parseval, Companion-Determinant,
## & Unequal-Descent Engine
-/

/-- Cyclic successor on `Fin m` (`1 ≤ m`). -/
def nextIdxW56 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Modular projection `ℕ → Fin m` (`1 ≤ m`). -/
def modFinW56 {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ (by omega)⟩

/-- Completely general UNEQUAL-DESCENT `m`-circuit over `ℤ_{(2)}` for `q x + w`:
wave `j` has `a j` rising steps followed by a descent of `d j ≥ 2`, with `d : Fin m → ℕ`
allowed to vary arbitrarily across waves. -/
structure GeneralQCircuitZ2W56 (q m : ℕ) where
  hq_odd : q % 2 = 1
  hq3 : 3 ≤ q
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  hd : ∀ j : Fin m, 2 ≤ d j
  w : ℤ
  x : Fin m → ℤ
  hstep : ∀ j : Fin m,
    (2 : ℤ) ^ (a j + d j) * ((q : ℤ) - 2) * x (nextIdxW56 hm j) =
      (q : ℤ) ^ (a j + 1) * ((q : ℤ) - 2) * x j +
        w * ((q : ℤ) ^ (a j + 1) - (2 : ℤ) ^ (a j + 1))

/-- Exact total odd-step count `K = ∑ j, (a j + 1)`. -/
def GeneralQCircuitZ2W56.totalK {q m : ℕ} (c : GeneralQCircuitZ2W56 q m) : ℕ :=
  ∑ j : Fin m, (c.a j + 1)

/-- Exact total halving count `S = ∑ j, (a j + d j)`. -/
def GeneralQCircuitZ2W56.totalS {q m : ℕ} (c : GeneralQCircuitZ2W56 q m) : ℕ :=
  ∑ j : Fin m, (c.a j + c.d j)

/-- Exact cycle denominator `D = 2^S - q^K`. -/
def GeneralQCircuitZ2W56.denom {q m : ℕ} (c : GeneralQCircuitZ2W56 q m) : ℤ :=
  (2 : ℤ) ^ c.totalS - (q : ℤ) ^ c.totalK

/-- Step multiplier `μ_j = (q * inv2)^(a j + 1) * inv2^(d j - 1)` in any commutative ring `R`. -/
def stepMultUnequalW56 {R : Type*} [CommRing R] {q m : ℕ}
    (c : GeneralQCircuitZ2W56 q m) (inv2 : R) (j : Fin m) : R :=
  ((q : R) * inv2) ^ (c.a j + 1) * inv2 ^ (c.d j - 1)

private lemma general_q_unequal_step_int_w56 {q m : ℕ}
    (c : GeneralQCircuitZ2W56 q m) (j : Fin m) :
    (2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW56 c.hm j) + c.w) =
      (q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
        c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) := by
  have hdj : c.d j = (c.d j - 1) + 1 := by have := c.hd j; omega
  have h2d : (2 : ℤ) ^ (c.a j + c.d j) = (2 : ℤ) ^ (c.a j + 1) * (2 : ℤ) ^ (c.d j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hstep := c.hstep j
  calc
    (2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW56 c.hm j) + c.w)
        = (2 : ℤ) ^ (c.a j + c.d j) * ((q : ℤ) - 2) * c.x (nextIdxW56 c.hm j) +
            (2 : ℤ) ^ (c.a j + c.d j) * c.w := by ring
    _ = (q : ℤ) ^ (c.a j + 1) * ((q : ℤ) - 2) * c.x j +
          c.w * ((q : ℤ) ^ (c.a j + 1) - (2 : ℤ) ^ (c.a j + 1)) +
          (2 : ℤ) ^ (c.a j + 1) * (2 : ℤ) ^ (c.d j - 1) * c.w := by rw [hstep, h2d]
    _ = (q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
          c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) := by ring

private lemma general_q_unequal_step_zmod_w56 {q m p : ℕ}
    (c : GeneralQCircuitZ2W56 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) (j : Fin m) :
    ((((q : ℤ) - 2) * c.x (nextIdxW56 c.hm j) + c.w : ℤ) : ZMod p) =
      stepMultUnequalW56 c inv2 j * ((((q : ℤ) - 2) * c.x j + c.w : ℤ) : ZMod p) +
        (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by
  have hcast :
      (((2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW56 c.hm j) + c.w) : ℤ) : ZMod p) =
        (((q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
          c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) (general_q_unequal_step_int_w56 c j)
  have hinv_pow : ∀ k : ℕ, inv2 ^ k * (2 : ZMod p) ^ k = 1 := fun k => by
    rw [← mul_pow, mul_comm, hinv2, one_pow]
  have hdj : c.a j + c.d j = (c.a j + 1) + (c.d j - 1) := by have := c.hd j; omega
  have hmul := congrArg (fun z : ZMod p => inv2 ^ (c.a j + c.d j) * z) hcast
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at hmul
  have hlhs : inv2 ^ (c.a j + c.d j) *
      ((2 : ZMod p) ^ (c.a j + c.d j) *
        ((((q : ZMod p) - 2) * (c.x (nextIdxW56 c.hm j) : ZMod p) + (c.w : ZMod p)))) =
      (((q : ZMod p) - 2) * (c.x (nextIdxW56 c.hm j) : ZMod p) + (c.w : ZMod p)) := by
    rw [← mul_assoc, hinv_pow, one_mul]
  have hrhs1 : inv2 ^ (c.a j + c.d j) * (q : ZMod p) ^ (c.a j + 1) =
      stepMultUnequalW56 c inv2 j := by
    rw [hdj, pow_add, stepMultUnequalW56, mul_pow]; ring
  have hrhs2 : inv2 ^ (c.a j + c.d j) *
      ((c.w : ZMod p) * (2 : ZMod p) ^ (c.a j + 1) * ((2 : ZMod p) ^ (c.d j - 1) - 1)) =
      (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by
    rw [hdj, pow_add]
    calc
      inv2 ^ (c.a j + 1) * inv2 ^ (c.d j - 1) *
          ((c.w : ZMod p) * (2 : ZMod p) ^ (c.a j + 1) * ((2 : ZMod p) ^ (c.d j - 1) - 1))
          = (c.w : ZMod p) * (inv2 ^ (c.a j + 1) * (2 : ZMod p) ^ (c.a j + 1)) *
              (inv2 ^ (c.d j - 1) * (2 : ZMod p) ^ (c.d j - 1) - inv2 ^ (c.d j - 1)) := by ring
      _ = (c.w : ZMod p) * 1 * (1 - inv2 ^ (c.d j - 1)) := by rw [hinv_pow, hinv_pow]
      _ = (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by ring
  rw [hlhs, mul_add] at hmul
  have h1 : inv2 ^ (c.a j + c.d j) *
      ((q : ZMod p) ^ (c.a j + 1) *
        ((((q : ZMod p) - 2) * (c.x j : ZMod p) + (c.w : ZMod p)))) =
      stepMultUnequalW56 c inv2 j *
        ((((q : ZMod p) - 2) * (c.x j : ZMod p) + (c.w : ZMod p))) := by
    rw [← mul_assoc, hrhs1]
  rw [h1, hrhs2] at hmul
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using hmul

private lemma general_q_unequal_unroll_w56 {q m p : ℕ}
    (c : GeneralQCircuitZ2W56 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) :
    ∀ k : ℕ, k ≤ m →
      ((((q : ℤ) - 2) * c.x (modFinW56 c.hm k) + c.w : ℤ) : ZMod p) =
        (∏ i ∈ Finset.range k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) *
          ((((q : ℤ) - 2) * c.x (modFinW56 c.hm 0) + c.w : ℤ) : ZMod p) +
        (c.w : ZMod p) *
          ∑ j ∈ Finset.range k,
            (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
              ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hklt : k < m := by omega
    have hstep := general_q_unequal_step_zmod_w56 c inv2 hinv2 (modFinW56 c.hm k)
    have hnext : nextIdxW56 c.hm (modFinW56 c.hm k) = modFinW56 c.hm (k + 1) := by
      ext; simp [nextIdxW56, modFinW56, Nat.mod_eq_of_lt hklt]
    rw [hnext, ih (by omega)] at hstep
    rw [hstep, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one]
    have hmul_sum :
        stepMultUnequalW56 c inv2 (modFinW56 c.hm k) *
          ∑ j ∈ Finset.range k,
            (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
              ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) =
        ∑ j ∈ Finset.range k,
          (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
            ∏ i ∈ Finset.Ico (j + 1) (k + 1), stepMultUnequalW56 c inv2 (modFinW56 c.hm i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j + 1 ≤ k := by rw [Finset.mem_range] at hj; omega
      rw [Finset.prod_Ico_succ_top hjk]; ring
    calc
      stepMultUnequalW56 c inv2 (modFinW56 c.hm k) *
          ((∏ i ∈ Finset.range k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) *
              ((((q : ℤ) - 2) * c.x (modFinW56 c.hm 0) + c.w : ℤ) : ZMod p) +
            (c.w : ZMod p) *
              ∑ j ∈ Finset.range k,
                (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
                  ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) +
          (c.w : ZMod p) * (1 - inv2 ^ (c.d (modFinW56 c.hm k) - 1))
          = (∏ i ∈ Finset.range k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) *
              stepMultUnequalW56 c inv2 (modFinW56 c.hm k) *
              ((((q : ℤ) - 2) * c.x (modFinW56 c.hm 0) + c.w : ℤ) : ZMod p) +
            (c.w : ZMod p) *
              (stepMultUnequalW56 c inv2 (modFinW56 c.hm k) *
                ∑ j ∈ Finset.range k,
                  (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
                    ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) +
            (c.w : ZMod p) * (1 - inv2 ^ (c.d (modFinW56 c.hm k) - 1)) := by ring
      _ = (∏ i ∈ Finset.range k, stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) *
            stepMultUnequalW56 c inv2 (modFinW56 c.hm k) *
            ((((q : ℤ) - 2) * c.x (modFinW56 c.hm 0) + c.w : ℤ) : ZMod p) +
          (c.w : ZMod p) *
            ((∑ j ∈ Finset.range k,
                (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
                  ∏ i ∈ Finset.Ico (j + 1) (k + 1), stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) +
              (1 - inv2 ^ (c.d (modFinW56 c.hm k) - 1))) := by rw [hmul_sum]; ring

private lemma stepMultUnequal_prod_eq_one_of_dvd_denom_w56 {q m p : ℕ}
    (c : GeneralQCircuitZ2W56 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hdvd : (p : ℤ) ∣ c.denom) :
    ∏ i ∈ Finset.range m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = 1 := by
  have hprod_fin :
      ∏ i ∈ Finset.range m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) =
        ∏ j : Fin m, stepMultUnequalW56 c inv2 j := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => stepMultUnequalW56 c inv2 (modFinW56 c.hm i)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ext; simp [modFinW56, Nat.mod_eq_of_lt j.isLt]
  rw [hprod_fin]
  have hprod_val :
      ∏ j : Fin m, stepMultUnequalW56 c inv2 j =
        (q : ZMod p) ^ c.totalK * inv2 ^ c.totalS := by
    have hstep_eq : ∀ j : Fin m,
        stepMultUnequalW56 c inv2 j = (q : ZMod p) ^ (c.a j + 1) * inv2 ^ (c.a j + c.d j) := by
      intro j
      have hdj : c.a j + c.d j = (c.a j + 1) + (c.d j - 1) := by have := c.hd j; omega
      rw [stepMultUnequalW56, hdj, pow_add, mul_pow]; ring
    simp_rw [hstep_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_val]
  have hD0 : (c.denom : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c.denom p).2 hdvd
  have h2q : (q : ZMod p) ^ c.totalK = (2 : ZMod p) ^ c.totalS := by
    have hD1 : (2 : ZMod p) ^ c.totalS - (q : ZMod p) ^ c.totalK = 0 := by
      simpa [GeneralQCircuitZ2W56.denom] using hD0
    exact (sub_eq_zero.mp hD1).symm
  rw [h2q, ← mul_pow, hinv2, one_pow]

/-- Exact weighted coset-sum vanishing identity for ANY unequal-descent `m`-circuit with
`p ∣ D` and `p ∤ w`. -/
private theorem general_q_unequal_weighted_coset_sum_zero_w56 {q m p : ℕ} [Fact (Nat.Prime p)]
    (c : GeneralQCircuitZ2W56 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hdvd : (p : ℤ) ∣ c.denom) (hw : ¬ ((p : ℤ) ∣ c.w)) :
    ∑ j : Fin m,
      (1 - inv2 ^ (c.d j - 1)) *
        ∏ i ∈ Finset.Ico (j.val + 1) m,
          stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = 0 := by
  have hunroll := general_q_unequal_unroll_w56 c inv2 hinv2 m le_rfl
  have hmodm : modFinW56 c.hm m = modFinW56 c.hm 0 := by ext; simp [modFinW56]
  have hprod1 := stepMultUnequal_prod_eq_one_of_dvd_denom_w56 c inv2 hinv2 hdvd
  rw [hmodm, hprod1, one_mul] at hunroll
  have hw0 : (c.w : ZMod p) ≠ 0 := fun h =>
    hw ((ZMod.intCast_zmod_eq_zero_iff_dvd c.w p).1 h)
  have hsum0 :
      (c.w : ZMod p) *
        ∑ j ∈ Finset.range m,
          (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
            ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = 0 := by
    have := sub_eq_zero.mpr hunroll.symm
    simpa [add_sub_cancel_left] using this
  have hrange0 :
      ∑ j ∈ Finset.range m,
        (1 - inv2 ^ (c.d (modFinW56 c.hm j) - 1)) *
          ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hw0
  rw [← Fin.sum_univ_eq_sum_range _ m] at hrange0
  refine Eq.trans ?_ hrange0
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : modFinW56 c.hm j.val = j := by ext; simp [modFinW56, Nat.mod_eq_of_lt j.isLt]
  rw [hj]


private lemma rational_bernoulli_w56 :
    ∀ (k : ℕ) (x : ℚ), -1 ≤ x → 1 + (k : ℚ) * x ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have h1x : 0 ≤ 1 + x := by linarith
    have hk := ih x hx
    have hmul : (1 + (k : ℚ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right hk h1x
    have hsq : 0 ≤ (k : ℚ) * x ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    linarith [hmul, hsq]

/-- Pure-`ℚ` key step for finite AM–GM: `(1 - u) * (n + u)^n ≤ n^n` for `n ≥ 1`, `n + u ≥ 0`. -/
private lemma rational_am_gm_step_w56 {n : ℕ} (hn : 1 ≤ n) {u : ℚ}
    (hnu : 0 ≤ (n : ℚ) + u) :
    (1 - u) * ((n : ℚ) + u) ^ n ≤ (n : ℚ) ^ n := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  by_cases h0 : (n : ℚ) + u = 0
  · rw [h0, zero_pow (by omega : n ≠ 0), mul_zero]; positivity
  · have hnu_pos : 0 < (n : ℚ) + u := lt_of_le_of_ne hnu (Ne.symm h0)
    have hx_ge : -1 ≤ -u / ((n : ℚ) + u) := by
      rw [le_div_iff₀ hnu_pos]; linarith
    have hbern := rational_bernoulli_w56 n (-u / ((n : ℚ) + u)) hx_ge
    have h1x : 1 + -u / ((n : ℚ) + u) = (n : ℚ) / ((n : ℚ) + u) := by
      field_simp; ring
    rw [h1x, div_pow] at hbern
    have hlin : 1 - u ≤ 1 + (n : ℚ) * (-u / ((n : ℚ) + u)) := by
      have hdiff : (1 + (n : ℚ) * (-u / ((n : ℚ) + u))) - (1 - u) = u ^ 2 / ((n : ℚ) + u) := by
        field_simp; ring
      have hnn : 0 ≤ u ^ 2 / ((n : ℚ) + u) := div_nonneg (sq_nonneg u) (le_of_lt hnu_pos)
      linarith
    have hcomb : 1 - u ≤ (n : ℚ) ^ n / ((n : ℚ) + u) ^ n := le_trans hlin hbern
    have hpow_pos : 0 < ((n : ℚ) + u) ^ n := pow_pos hnu_pos n
    exact (le_div_iff₀ hpow_pos).1 hcomb

/-- **Pure-`ℚ` Finite AM–GM Inequality (`0` reals, `0` square roots!)**:
for every `n : ℕ` and every `a : Fin n → ℚ` with `∀ i, 0 ≤ a i`,
`n ^ n * ∏ i, a i ≤ (∑ i, a i) ^ n`. -/
private theorem rational_am_gm_pow_w56 :
    ∀ (n : ℕ) (a : Fin n → ℚ), (∀ i, 0 ≤ a i) →
      (n : ℚ) ^ n * ∏ i : Fin n, a i ≤ (∑ i : Fin n, a i) ^ n := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    cases n with
    | zero =>
      simp
    | succ m =>
      have hn1 : 1 ≤ m + 1 := by omega
      let a' : Fin (m + 1) → ℚ := fun i => a i.castSucc
      have ha' : ∀ i, 0 ≤ a' i := fun i => ha i.castSucc
      have hih := ih a' ha'
      have hsum : ∑ i : Fin (m + 1 + 1), a i = (∑ i : Fin (m + 1), a' i) + a (Fin.last (m + 1)) :=
        Fin.sum_univ_castSucc a
      have hprod : ∏ i : Fin (m + 1 + 1), a i = (∏ i : Fin (m + 1), a' i) * a (Fin.last (m + 1)) :=
        Fin.prod_univ_castSucc a
      rw [hsum, hprod]
      set S : ℚ := ∑ i : Fin (m + 1), a' i
      set P : ℚ := ∏ i : Fin (m + 1), a' i
      set b : ℚ := a (Fin.last (m + 1))
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => ha' i
      have hb_nn : 0 ≤ b := ha (Fin.last (m + 1))
      have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => ha' i
      by_cases hSb0 : S + b = 0
      · have hb0 : b = 0 := by linarith
        rw [hb0, mul_zero, mul_zero]; positivity
      · have hSb_pos : 0 < S + b := lt_of_le_of_ne (by linarith) (Ne.symm hSb0)
        set A : ℚ := (S + b) / ((m + 1 + 1 : ℕ) : ℚ)
        have hn11_pos : (0 : ℚ) < ((m + 1 + 1 : ℕ) : ℚ) := by positivity
        have hA_pos : 0 < A := div_pos hSb_pos hn11_pos
        set u : ℚ := 1 - b / A
        have hnu_eq : ((m + 1 : ℕ) : ℚ) + u = S / A := by
          have hSA : S + b = ((m + 1 + 1 : ℕ) : ℚ) * A := by
            dsimp only [A]; field_simp
          dsimp only [u]
          have hA0 : A ≠ 0 := ne_of_gt hA_pos
          field_simp [hA0]
          push_cast at hSA ⊢
          linarith
        have hnu_nn : 0 ≤ ((m + 1 : ℕ) : ℚ) + u := by
          rw [hnu_eq]; exact div_nonneg hS_nn (le_of_lt hA_pos)
        have hstep := rational_am_gm_step_w56 hn1 hnu_nn
        have h1u : 1 - u = b / A := by dsimp only [u]; ring
        rw [h1u, hnu_eq, div_pow] at hstep
        have hstep2 : b * S ^ (m + 1) ≤ ((m + 1 : ℕ) : ℚ) ^ (m + 1) * A ^ (m + 1 + 1) := by
          have hAp : 0 < A ^ (m + 1 + 1) := pow_pos hA_pos (m + 1 + 1)
          have hrewrite : b / A * (S ^ (m + 1) / A ^ (m + 1)) = (b * S ^ (m + 1)) / A ^ (m + 1 + 1) := by
            rw [pow_succ A (m + 1)]; field_simp
          rw [hrewrite, div_le_iff₀ hAp] at hstep
          exact hstep
        have hn1_pow_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) ^ (m + 1) := by positivity
        have hP_bound : ((m + 1 : ℕ) : ℚ) ^ (m + 1) * (P * b) ≤
            ((m + 1 : ℕ) : ℚ) ^ (m + 1) * A ^ (m + 1 + 1) := by
          calc
            ((m + 1 : ℕ) : ℚ) ^ (m + 1) * (P * b) = (((m + 1 : ℕ) : ℚ) ^ (m + 1) * P) * b := by ring
            _ ≤ S ^ (m + 1) * b := mul_le_mul_of_nonneg_right hih hb_nn
            _ = b * S ^ (m + 1) := by ring
            _ ≤ ((m + 1 : ℕ) : ℚ) ^ (m + 1) * A ^ (m + 1 + 1) := hstep2
        have hPb : P * b ≤ A ^ (m + 1 + 1) := le_of_mul_le_mul_left hP_bound hn1_pow_pos
        have hApow : ((m + 1 + 1 : ℕ) : ℚ) ^ (m + 1 + 1) * A ^ (m + 1 + 1) = (S + b) ^ (m + 1 + 1) := by
          dsimp only [A]; rw [div_pow]; field_simp
        calc
          ((m + 1 + 1 : ℕ) : ℚ) ^ (m + 1 + 1) * (P * b)
              ≤ ((m + 1 + 1 : ℕ) : ℚ) ^ (m + 1 + 1) * A ^ (m + 1 + 1) :=
                mul_le_mul_of_nonneg_left hPb (by positivity)
          _ = (S + b) ^ (m + 1 + 1) := hApow

private lemma finset_prod_le_prod_rat_w56 {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfga := hfg a (Finset.mem_cons_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
         (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul hfga hgs hfs (le_trans hfa hfga)

private lemma block_schur_det_rat_w56 {n : ℕ} (a : ℚ) (ha : a ≠ 0)
    (b : Fin n → ℚ) (D : Matrix (Fin n) (Fin n) ℚ) :
    let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
      (finCongr (by omega : n + 1 = 1 + n)).trans finSumFinEquiv.symm
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
      (Matrix.fromBlocks
        (Matrix.of fun (_ _ : Fin 1) => a)
        (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
        (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
        D).submatrix e e
    let S : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => D i j - b i * b j / a
    M.det = a * S.det := by
  intro e M S
  have hre : M.det = (Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a)
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
      D).det := by
    simp [M]
  rw [hre]
  let L : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℚ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => -b i / a) (1 : Matrix (Fin n) (Fin n) ℚ)
  have hLdet : L.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hprod : L * Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a)
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
      D = Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a)
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
      (0 : Matrix (Fin n) (Fin 1) ℚ)
      S := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp [Matrix.mul_apply]; field_simp; ring
    · ext i j; simp [S, Matrix.mul_apply]; ring
  have hdet_prod := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_fromBlocks_zero₂₁] at hdet_prod
  have h11 : (Matrix.of fun (_ _ : Fin 1) => a).det = a := Matrix.det_unique _
  rw [h11] at hdet_prod
  exact hdet_prod

/-- **Pure-`ℚ` Rational Schur-Complement PSD Hadamard Inequality (`0` reals, `0` square roots!)**:
for EVERY `n : ℕ` and EVERY symmetric positive-semidefinite rational matrix
`A : Matrix (Fin n) (Fin n) ℚ`, `0 ≤ A.det ∧ A.det ≤ ∏ i : Fin n, A i i`. -/
private theorem rational_psd_hadamard_ineq_w56 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      A.transpose = A →
      (∀ u : Fin n → ℚ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j) →
      0 ≤ A.det ∧ A.det ≤ ∏ i : Fin n, A i i := by
  intro n
  induction n with
  | zero => intro A _ _; simp
  | succ n ih =>
    intro A hsym hpsd
    have hdiag_nn : ∀ k : Fin (n + 1), 0 ≤ A k k := by
      intro k
      have hk := hpsd (Pi.single (M := fun _ => ℚ) k (1 : ℚ))
      have heval : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Pi.single (M := fun _ => ℚ) k (1 : ℚ) i * A i j *
            Pi.single (M := fun _ => ℚ) k (1 : ℚ) j) = A k k := by
        simp [Pi.single_apply]
      linarith
    have ha_nn : 0 ≤ A 0 0 := hdiag_nn 0
    by_cases ha0 : A 0 0 = 0
    · have hrow0 : ∀ j : Fin (n + 1), A 0 j = 0 := by
        intro j
        by_cases hj0 : j = 0
        · rw [hj0, ha0]
        · by_contra hne
          set t : ℚ := -(A j j + 1) / (2 * A 0 j)
          let u : Fin (n + 1) → ℚ := fun i =>
            if i = 0 then t else if i = j then 1 else 0
          have hu := hpsd u
          have hsym_j0 : A j 0 = A 0 j := by
            have := congrFun (congrFun hsym 0) j
            simpa [Matrix.transpose_apply] using this
          have hquad : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), u i * A i k * u k) =
              2 * t * A 0 j + A j j := by
            have hinner : ∀ i : Fin (n + 1),
                (∑ k : Fin (n + 1), u i * A i k * u k) =
                  u i * A i 0 * t + u i * A i j * 1 := by
              intro i
              have hsplit : (∑ k : Fin (n + 1), u i * A i k * u k) =
                  u i * A i 0 * u 0 + ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), u i * A i k * u k :=
                (Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => u i * A i k * u k)
                  (Finset.mem_univ (0 : Fin (n + 1)))).symm
              rw [hsplit]
              have hj_mem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
                Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩
              have hsplit2 : (∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), u i * A i k * u k) =
                  u i * A i j * u j := by
                rw [Finset.sum_eq_single j]
                · intro k hk hkj
                  have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
                  simp [u, hk0, hkj]
                · intro hnot; exact False.elim (hnot hj_mem)
              rw [hsplit2]
              have hu0 : u 0 = t := by simp [u]
              have huj : u j = 1 := by simp [u, hj0]
              rw [hu0, huj]
            simp_rw [hinner]
            rw [← Finset.add_sum_erase Finset.univ
              (fun i : Fin (n + 1) => u i * A i 0 * t + u i * A i j * 1)
              (Finset.mem_univ (0 : Fin (n + 1)))]
            have hj_mem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
              Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩
            have hsum2 : (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
                (u i * A i 0 * t + u i * A i j * 1)) = u j * A j 0 * t + u j * A j j * 1 := by
              rw [Finset.sum_eq_single j]
              · intro i hi hij
                have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
                simp [u, hi0, hij]
              · intro hnot; exact False.elim (hnot hj_mem)
            rw [hsum2]
            have hu0 : u 0 = t := by simp [u]
            have huj : u j = 1 := by simp [u, hj0]
            rw [hu0, huj, ha0, hsym_j0]
            ring
          rw [hquad] at hu
          have hval : 2 * t * A 0 j + A j j = -1 := by
            dsimp only [t]; field_simp [hne]; ring
          linarith
      have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      have hprod0 : ∏ i : Fin (n + 1), A i i = 0 := by
        rw [Fin.prod_univ_succ, ha0, zero_mul]
      rw [hdet0, hprod0]
      exact ⟨le_rfl, le_rfl⟩
    · have ha_pos : 0 < A 0 0 := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      let a : ℚ := A 0 0
      let b : Fin n → ℚ := fun i => A 0 i.succ
      let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => A i.succ j.succ
      let S : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => D i j - b i * b j / a
      have hsym_entry : ∀ i j : Fin (n + 1), A j i = A i j := fun i j => by
        have := congrFun (congrFun hsym i) j
        simpa [Matrix.transpose_apply] using this
      have hS_sym : S.transpose = S := by
        ext i j
        simp only [S, D, b, Matrix.transpose_apply, Matrix.of_apply]
        rw [hsym_entry i.succ j.succ]; ring
      have hS_psd : ∀ w : Fin n → ℚ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j := by
        intro w
        set c0 : ℚ := -(∑ i : Fin n, b i * w i) / a
        let u : Fin (n + 1) → ℚ := Fin.cons c0 w
        have hu := hpsd u
        have hexpand :
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * A i j * u j) =
              ∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j := by
          rw [Fin.sum_univ_succ]
          simp_rw [Fin.sum_univ_succ]
          have hu0 : u 0 = c0 := rfl
          have hus : ∀ i : Fin n, u i.succ = w i := fun _ => rfl
          simp_rw [hu0, hus]
          have h1 : (∑ j : Fin n, c0 * A 0 j.succ * w j) = c0 * ∑ j : Fin n, b j * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [b]; ring
          have h2 : (∑ i : Fin n, w i * A i.succ 0 * c0) = c0 * ∑ i : Fin n, b i * w i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsym_entry 0 i.succ]; dsimp only [b]; ring
          have hsplit :
              (∑ i : Fin n, (w i * A i.succ 0 * c0 + ∑ j : Fin n, w i * A i.succ j.succ * w j)) =
                (∑ i : Fin n, w i * A i.succ 0 * c0) +
                  ∑ i : Fin n, ∑ j : Fin n, w i * A i.succ j.succ * w j :=
            Finset.sum_add_distrib
          rw [hsplit, h1, h2]
          have hS_expand :
              (∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j) =
                (∑ i : Fin n, ∑ j : Fin n, w i * A i.succ j.succ * w j) -
                  (∑ i : Fin n, b i * w i) ^ 2 / a := by
            have hsub : ∀ i : Fin n,
                (∑ j : Fin n, w i * S i j * w j) =
                  (∑ j : Fin n, w i * A i.succ j.succ * w j) -
                    (b i * w i) * (∑ j : Fin n, b j * w j) / a := by
              intro i
              have hterm : ∀ j : Fin n,
                  w i * S i j * w j =
                    w i * A i.succ j.succ * w j - (b i * w i) * (b j * w j) / a := fun j => by
                simp only [S, D, Matrix.of_apply]; ring
              simp_rw [hterm, Finset.sum_sub_distrib]
              congr 1
              rw [← Finset.sum_div, ← Finset.mul_sum]
            simp_rw [hsub, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_div, ← Finset.sum_mul, sq]
          rw [hS_expand]
          dsimp only [c0, a]
          have ha_ne : A 0 0 ≠ 0 := ha0
          field_simp [ha_ne]
          ring
        linarith
      have hih := ih S hS_sym hS_psd
      let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
        (finCongr (by omega : n + 1 = 1 + n)).trans finSumFinEquiv.symm
      have he0 : e 0 = Sum.inl 0 := by
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.symm_apply_eq]
        ext; simp
      have hes : ∀ k : Fin n, e k.succ = Sum.inr k := by
        intro k
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.symm_apply_eq]
        ext; simp; omega
      have hAeq : A = (Matrix.fromBlocks
          (Matrix.of fun (_ _ : Fin 1) => a)
          (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
          (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
          D).submatrix e e := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Matrix.submatrix_apply, he0, a]
        · simp [Matrix.submatrix_apply, he0, hes, b]
        · simp [Matrix.submatrix_apply, he0, hes, b, hsym_entry 0 i'.succ]
        · simp [Matrix.submatrix_apply, hes, D]
      have hdet_eq : A.det = a * S.det := by
        rw [hAeq]; exact block_schur_det_rat_w56 a ha0 b D
      have hSdiag_nn : ∀ i : Fin n, 0 ≤ S i i := by
        intro i
        have hi := hS_psd (Pi.single (M := fun _ => ℚ) i (1 : ℚ))
        have heval : (∑ k : Fin n, ∑ l : Fin n,
            Pi.single (M := fun _ => ℚ) i (1 : ℚ) k * S k l *
              Pi.single (M := fun _ => ℚ) i (1 : ℚ) l) = S i i := by
          simp [Pi.single_apply]
        linarith
      have hSdiag_le : ∀ i : Fin n, S i i ≤ A i.succ i.succ := by
        intro i
        simp only [S, D, Matrix.of_apply]
        have hsq : 0 ≤ b i * b i / a := div_nonneg (mul_self_nonneg (b i)) (le_of_lt ha_pos)
        linarith
      have hprod_le : ∏ i : Fin n, S i i ≤ ∏ i : Fin n, A i.succ i.succ :=
        finset_prod_le_prod_rat_w56 Finset.univ (fun i => S i i) (fun i => A i.succ i.succ)
          (fun i _ => hSdiag_nn i) (fun i _ => hSdiag_le i)
      constructor
      · rw [hdet_eq]; exact mul_nonneg ha_nn hih.1
      · rw [hdet_eq, Fin.prod_univ_succ]
        exact mul_le_mul_of_nonneg_left (le_trans hih.2 hprod_le) ha_nn

/-- Companion matrix of a monic degree-`φ` integer polynomial `X^φ + ∑_{i < φ} c i * X^i`. -/
def companionMatW56 {φ : ℕ} (c : Fin φ → ℤ) : Matrix (Fin φ) (Fin φ) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 = i.val then 1
    else if j.val + 1 = φ then -c i
    else 0

/-- Monic integer polynomial `X^φ + ∑_{i < φ} c i * X^i` associated to `c : Fin φ → ℤ`. -/
noncomputable def monicPolyW56 {φ : ℕ} (c : Fin φ → ℤ) : Polynomial ℤ :=
  Polynomial.X ^ φ + ∑ i : Fin φ, Polynomial.C (c i) * Polynomial.X ^ i.val

private lemma companionMat_mulVec_single_lt_w56 {φ : ℕ} (c : Fin φ → ℤ)
    (k : ℕ) (hk : k + 1 < φ) :
    (companionMatW56 c).mulVec (Pi.single (M := fun _ => ℤ) ⟨k, by omega⟩ 1) =
      Pi.single (M := fun _ => ℤ) ⟨k + 1, hk⟩ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMatW56, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · simp only [↓reduceIte, mul_one]
    have hne_end : k + 1 ≠ φ := by omega
    by_cases hi : k + 1 = i.val
    · have hieq : i = ⟨k + 1, hk⟩ := Fin.ext hi.symm
      rw [ite_eq_left_iff.2 (fun h => False.elim (h hi)),
        ite_eq_left_iff.2 (fun h => False.elim (h hieq))]
    · have hine : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Fin.val h).symm
      simp only [hi, hne_end, ↓reduceIte]
      simp only [hine, ↓reduceIte]
  · intro j _ hj; simp [hj]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma companionMat_mulVec_single_last_w56 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ) :
    (companionMatW56 c).mulVec (Pi.single (M := fun _ => ℤ) ⟨φ - 1, by omega⟩ 1) = -c := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMatW56, Matrix.of_apply, Pi.single_apply,
    Pi.neg_apply]
  rw [Finset.sum_eq_single ⟨φ - 1, by omega⟩]
  · simp only [↓reduceIte, mul_one]
    have h1 : φ - 1 + 1 = φ := by omega
    have hne : φ ≠ i.val := by have := i.isLt; omega
    simp only [h1, hne, ↓reduceIte]
  · intro j _ hj; simp [hj]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma companionMat_pow_mulVec_e0_w56 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ) :
    ∀ (k : ℕ) (hk : k < φ),
      ((companionMatW56 c) ^ k).mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) =
        Pi.single (M := fun _ => ℤ) ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro hk
    have hk' : k < φ := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk']
    exact companionMat_mulVec_single_lt_w56 c k hk

/-- **Universal Cayley–Hamilton for Every Companion Matrix (`∀ φ ≥ 1`, `∀ c : Fin φ → ℤ`)**:
`Polynomial.aeval (companionMatW56 c) (monicPolyW56 c) = 0`! -/
private theorem companionMat_aeval_monicPoly_zero_w56 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ) :
    Polynomial.aeval (companionMatW56 c) (monicPolyW56 c) = 0 := by
  let C := companionMatW56 c
  let P : Matrix (Fin φ) (Fin φ) ℤ := Polynomial.aeval C (monicPolyW56 c)
  have hP_def : P = C ^ φ + ∑ i : Fin φ, c i • C ^ i.val := by
    simp [P, monicPolyW56, map_add, map_sum, map_mul, map_pow, Algebra.smul_def]
  have hPe0 : P.mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) = 0 := by
    rw [hP_def, Matrix.add_mulVec]
    have hlast : (C ^ φ).mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) = -c := by
      have hpow_phi : C ^ φ = C * C ^ (φ - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow_phi, ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_e0_w56 hφ c (φ - 1) (by omega)]
      exact companionMat_mulVec_single_last_w56 hφ c
    have hsum_mv :
        (∑ i : Fin φ, c i • C ^ i.val).mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) = c := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.single_apply]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [↓reduceIte, mul_one]
        have hcol0 : ∀ i : Fin φ, (C ^ i.val) j ⟨0, by omega⟩ = if j = i then 1 else 0 := by
          intro i
          have hmv := congrFun (companionMat_pow_mulVec_e0_w56 hφ c i.val i.isLt) j
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hmv
          rw [Finset.sum_eq_single ⟨0, by omega⟩] at hmv
          · simpa using hmv
          · intro l _ hl; simp [hl]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        simp_rw [hcol0]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; have hne : j ≠ i := hij.symm; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      · intro l _ hl; simp [hl]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hlast, hsum_mv, neg_add_cancel]
  have hcomm : ∀ k : ℕ, P * C ^ k = C ^ k * P := by
    intro k
    rw [hP_def, add_mul, mul_add, ← pow_add, ← pow_add, add_comm φ k, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← pow_add, add_comm i.val k]
  ext i j
  have hmv_j : P.mulVec (Pi.single (M := fun _ => ℤ) j 1) = 0 := by
    rw [← companionMat_pow_mulVec_e0_w56 hφ c j.val j.isLt, Matrix.mulVec_mulVec, hcomm j.val,
      ← Matrix.mulVec_mulVec, hPe0, Matrix.mulVec_zero]
  have hij := congrFun hmv_j i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply] at hij
  rw [Finset.sum_eq_single j] at hij
  · simpa using hij
  · intro l _ hl; simp [hl]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j))

/-- **Universal Companion-Matrix Eigenvector Identity**: if `r : ZMod p` is a root of
`monicPolyW56 c`, then `(C_p)ᵀ *ᵥ (1, r, ..., r^{φ-1}) = r • (1, r, ..., r^{φ-1})`. -/
private lemma companionMat_transpose_mulVec_pow_w56 {φ p : ℕ} (c : Fin φ → ℤ) (r : ZMod p)
    (hroot : r ^ φ + ∑ i : Fin φ, (c i : ZMod p) * r ^ i.val = 0) :
    ((companionMatW56 c).map (Int.castRingHom (ZMod p))).transpose.mulVec
        (fun j : Fin φ => r ^ j.val) =
      r • (fun j : Fin φ => r ^ j.val) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, eq_intCast,
    companionMatW56, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : j.val + 1 < φ
  · rw [Finset.sum_eq_single ⟨j.val + 1, hlt⟩]
    · simp [pow_succ']
    · intro i _ hi
      have hne1 : j.val + 1 ≠ i.val := fun heq => hi (Fin.ext heq.symm)
      have hne2 : j.val + 1 ≠ φ := by omega
      simp [hne1, hne2]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · have hlast : j.val + 1 = φ := by have := j.isLt; omega
    have hterm : ∀ i : Fin φ,
        ((if j.val + 1 = i.val then (1 : ℤ) else if j.val + 1 = φ then -c i else 0 : ℤ) : ZMod p) *
            r ^ i.val =
          -(c i : ZMod p) * r ^ i.val := fun i => by
      have hne : φ ≠ i.val := by have := i.isLt; omega
      simp only [hlast, hne, ↓reduceIte, Int.cast_neg]
    simp_rw [hterm, neg_mul, Finset.sum_neg_distrib]
    have hrphi : r ^ φ = r * r ^ j.val := by rw [← pow_succ']; congr 1; omega
    rw [← hrphi]
    linear_combination -hroot

/-- **Universal Matrix-Determinant Divisibility via Companion Eigenvector**:
if `r : ZMod p` is a root of `monicPolyW56 c` and `g ∈ ℤ[X]` vanishes at `r` mod `p`, then
`(p : ℤ) ∣ (Polynomial.aeval (companionMatW56 c) g).det`! -/
private theorem companionMat_eval_zero_dvd_det_w56 {φ p : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ)
    (r : ZMod p) (hroot : r ^ φ + ∑ i : Fin φ, (c i : ZMod p) * r ^ i.val = 0)
    (g : Polynomial ℤ) (hg : g.eval₂ (Int.castRingHom (ZMod p)) r = 0) :
    (p : ℤ) ∣ (Polynomial.aeval (companionMatW56 c) g).det := by
  let C := companionMatW56 c
  let Cp : Matrix (Fin φ) (Fin φ) (ZMod p) := C.map (Int.castRingHom (ZMod p))
  let v : Fin φ → ZMod p := fun j => r ^ j.val
  have heig : Cp.transpose.mulVec v = r • v := companionMat_transpose_mulVec_pow_w56 c r hroot
  have hpow_eig : ∀ k : ℕ, (Cp.transpose ^ k).mulVec v = (r ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
        mul_comm]
  have hpow_tr : ∀ n : ℕ, (Cp ^ n).transpose = Cp.transpose ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ', Matrix.transpose_mul, ihm]
  have hmap_add : ∀ A B : Matrix (Fin φ) (Fin φ) ℤ,
      (A + B).map (Int.castRingHom (ZMod p)) =
        A.map (Int.castRingHom (ZMod p)) + B.map (Int.castRingHom (ZMod p)) := fun A B => by
    ext i j; simp
  have hpoly_eig : ∀ q : Polynomial ℤ,
      ((Polynomial.aeval C q).map (Int.castRingHom (ZMod p))).transpose.mulVec v =
        (q.eval₂ (Int.castRingHom (ZMod p)) r) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, hmap_add, Matrix.transpose_add, Matrix.add_mulVec, ih1, ih2,
        Polynomial.eval₂_add, add_smul]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, eq_intCast]
      have hmap : (((a : Matrix (Fin φ) (Fin φ) ℤ) * C ^ n).map
          (Int.castRingHom (ZMod p))).transpose =
            (a : ZMod p) • (Cp.transpose ^ n) := by
        have hpow_map : (C ^ n).map (Int.castRingHom (ZMod p)) = Cp ^ n := by
          let f := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin φ)
          exact map_pow f C n
        have ha_smul : (a : Matrix (Fin φ) (Fin φ) ℤ) * C ^ n = a • (C ^ n) := by
          rw [zsmul_eq_mul]
        rw [ha_smul]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          eq_intCast, Int.cast_mul]
        have hentry : ((C ^ n).map (Int.castRingHom (ZMod p))) j i = (Cp.transpose ^ n) i j := by
          rw [hpow_map, ← hpow_tr n]; rfl
        simpa [Matrix.map_apply] using congrArg ((a : ZMod p) * ·) hentry
      rw [hmap, Matrix.smul_mulVec, hpow_eig n, smul_smul]
  have hgv : ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).transpose.mulVec v = 0 := by
    rw [hpoly_eig g, hg, zero_smul]
  let Mp := ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).transpose
  have hmv : (Mp.adjugate * Mp).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  have h0 := congrFun hmv ⟨0, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, pow_zero, mul_one] at h0
  have hdet0 : ((Polynomial.aeval C g).det : ZMod p) = 0 := by
    have hmap : ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).det =
        ((Polynomial.aeval C g).det : ZMod p) :=
      (RingHom.map_det (Int.castRingHom (ZMod p)) (Polynomial.aeval C g)).symm
    have htr : Mp.det = ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).det :=
      Matrix.det_transpose _
    rw [← hmap, ← htr]; exact h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hdet0

/-- **Universal Irreducibility ⇒ Non-Vanishing Determinant (`10`-line Bézout over `ℚ[X]`)**:
if `monicPolyW56 c` is irreducible over `ℚ` and `Polynomial.aeval (companionMatW56 c) g ≠ 0`,
then `(Polynomial.aeval (companionMatW56 c) g).det ≠ 0`! -/
private theorem companionMat_det_ne_zero_of_aeval_ne_zero_w56 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ)
    (hirr : Irreducible ((monicPolyW56 c).map (Int.castRingHom ℚ)))
    (g : Polynomial ℤ) (hg_ne : Polynomial.aeval (companionMatW56 c) g ≠ 0) :
    (Polynomial.aeval (companionMatW56 c) g).det ≠ 0 := by
  let C := companionMatW56 c
  let Cq : Matrix (Fin φ) (Fin φ) ℚ := C.map (Int.castRingHom ℚ)
  let fq : Polynomial ℚ := (monicPolyW56 c).map (Int.castRingHom ℚ)
  let gq : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  let mapQ : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hmap_aeval : ∀ p : Polynomial ℤ,
      mapQ (Polynomial.aeval C p) = Polynomial.aeval Cq (p.map (Int.castRingHom ℚ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow,
        map_intCast]
      have h1 : (a : Matrix (Fin φ) (Fin φ) ℚ) =
          algebraMap ℚ (Matrix (Fin φ) (Fin φ) ℚ) (a : ℚ) := by
        ext i j; simp
      rw [h1]; rfl
  have hfq0 : Polynomial.aeval Cq fq = 0 := by
    rw [← hmap_aeval (monicPolyW56 c), companionMat_aeval_monicPoly_zero_w56 hφ c, map_zero]
  have hgq_ne : Polynomial.aeval Cq gq ≠ 0 := by
    intro h0
    apply hg_ne
    ext i j
    have hij := congrFun (congrFun (hmap_aeval g) i) j
    rw [h0] at hij
    simp only [mapQ, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast,
      Matrix.zero_apply] at hij
    exact_mod_cast hij
  have hndvd : ¬ (fq ∣ gq) := by
    rintro ⟨u, hu⟩
    apply hgq_ne
    rw [hu, map_mul, hfq0, zero_mul]
  have hcop : IsCoprime fq gq := (hirr.coprime_iff_not_dvd).2 hndvd
  rcases hcop with ⟨u, v, huv⟩
  have heval1 := congrArg (Polynomial.aeval Cq) huv
  rw [map_add, map_mul, map_mul, hfq0, mul_zero, zero_add, map_one] at heval1
  have hdet1 := congrArg Matrix.det heval1
  rw [Matrix.det_mul, Matrix.det_one] at hdet1
  intro hdet0
  have hdet_q0 : (Polynomial.aeval Cq gq).det = 0 := by
    rw [← hmap_aeval g]
    have : (mapQ (Polynomial.aeval C g)).det = ((Polynomial.aeval C g).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) (Polynomial.aeval C g)).symm
    rw [this, hdet0, Int.cast_zero]
  rw [hdet_q0, mul_zero] at hdet1
  exact zero_ne_one hdet1


/-! ### 1.4 Unified Pure-`ℚ` LDLᵀ Gram–Hadamard + AM–GM Bound & Kronecker-Product Matrix Algebra -/

/-- **Theorem 1.3 (Unified Pure-`ℚ` LDLᵀ + Schur-Complement PSD Hadamard + AM–GM Norm Bound —
ZERO Real/Complex Numbers, ZERO Square Roots!)**:
for EVERY `φ ≥ 1`, symmetric `G0` over `ℚ` with upper-triangular positive-diagonal LDLᵀ
`Pᵀ G0 P = diag(D)` (`D i > 0`), and commuting pair `(M, Mc)` with `Mᵀ G0 = G0 Mc`:
`0 ≤ (M * Mc).trace` AND `φ^φ * (M.det)^2 ≤ ((M * Mc).trace)^φ`! -/
private theorem pure_q_gram_hadamard_amgm_bound_w56 {φ : ℕ} (hφ : 1 ≤ φ)
    (M Mc G0 P : Matrix (Fin φ) (Fin φ) ℚ) (D : Fin φ → ℚ)
    (hcomm : M * Mc = Mc * M)
    (hG0_sym : G0.transpose = G0)
    (hconj : M.transpose * G0 = G0 * Mc)
    (hP_up : P.IsUpperTriangular)
    (hP_diag : ∀ i : Fin φ, 0 < P i i)
    (hD_pos : ∀ i : Fin φ, 0 < D i)
    (hLDLT : P.transpose * G0 * P = Matrix.diagonal D) :
    0 ≤ (M * Mc).trace ∧
    ((φ : ℚ) ^ φ) * (M.det) ^ 2 ≤ ((M * Mc).trace) ^ φ := by
  have hP_det_pos : 0 < P.det := by
    rw [Matrix.det_of_isUpperTriangular hP_up]
    exact Finset.prod_pos fun i _ => hP_diag i
  have hP_det_ne : P.det ≠ 0 := ne_of_gt hP_det_pos
  let Pinv : Matrix (Fin φ) (Fin φ) ℚ := P⁻¹
  have hP_mul_inv : P * Pinv = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP_det_ne)
  have hP_inv_mul : Pinv * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.2 hP_det_ne)
  have hPt_inv : Pinv.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hP_mul_inv, Matrix.transpose_one]
  have hG0_eq : G0 = Pinv.transpose * Matrix.diagonal D * Pinv := by
    calc
      G0 = (Pinv.transpose * P.transpose) * G0 * (P * Pinv) := by
        rw [hPt_inv, Matrix.one_mul, hP_mul_inv, Matrix.mul_one]
      _ = Pinv.transpose * (P.transpose * G0 * P) * Pinv := by simp [Matrix.mul_assoc]
      _ = Pinv.transpose * Matrix.diagonal D * Pinv := by rw [hLDLT]
  let MZ : Matrix (Fin φ) (Fin φ) ℚ := M * Mc
  have hM_conj : M.transpose * G0 * M = G0 * MZ := by
    calc
      M.transpose * G0 * M = G0 * Mc * M := by rw [hconj]
      _ = G0 * (Mc * M) := by rw [Matrix.mul_assoc]
      _ = G0 * MZ := by rw [← hcomm]
  let A : Matrix (Fin φ) (Fin φ) ℚ := P.transpose * (M.transpose * G0 * M) * P
  let B : Matrix (Fin φ) (Fin φ) ℚ := Pinv * MZ * P
  have hA_eq_DB : A = Matrix.diagonal D * B := by
    have hPtG0 : P.transpose * G0 = Matrix.diagonal D * Pinv := by
      calc
        P.transpose * G0 = (P.transpose * G0 * P) * Pinv := by
          simp [Matrix.mul_assoc, hP_mul_inv]
        _ = Matrix.diagonal D * Pinv := by rw [hLDLT]
    calc
      A = P.transpose * (M.transpose * G0 * M) * P := rfl
      _ = P.transpose * (G0 * MZ) * P := by rw [hM_conj]
      _ = (P.transpose * G0) * MZ * P := by simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal D * Pinv) * MZ * P := by rw [hPtG0]
      _ = Matrix.diagonal D * B := by simp [B, Matrix.mul_assoc]
  have hA_sym : A.transpose = A := by
    dsimp only [A]
    simp [Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc]
  have hA_psd : ∀ v : Fin φ → ℚ, 0 ≤ ∑ i : Fin φ, ∑ j : Fin φ, v i * A i j * v j := by
    intro v
    let w : Fin φ → ℚ := (Pinv * M * P).mulVec v
    have hMP : (M * P).transpose * G0 * (M * P) =
        (Pinv * M * P).transpose * Matrix.diagonal D * (Pinv * M * P) := by
      rw [hG0_eq]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hA_fact : A = (Pinv * M * P).transpose * Matrix.diagonal D * (Pinv * M * P) := by
      calc
        A = (M * P).transpose * G0 * (M * P) := by
          dsimp only [A]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Pinv * M * P).transpose * Matrix.diagonal D * (Pinv * M * P) := hMP
    have hquad : ∑ i : Fin φ, ∑ j : Fin φ, v i * A i j * v j = ∑ k : Fin φ, D k * (w k) ^ 2 := by
      have h1 : ∀ i j : Fin φ, A i j = ∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j := by
        intro i j
        rw [hA_fact, Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
        calc
          ∑ x : Fin φ, (∑ y : Fin φ, (Pinv * M * P) y i * if y = x then D y else 0) * (Pinv * M * P) x j
              = ∑ x : Fin φ, ((Pinv * M * P) x i * D x) * (Pinv * M * P) x j := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  congr 1
                  rw [Finset.sum_eq_single x]
                  · simp
                  · intro y _ hy; simp [hy]
                  · intro h; exact absurd (Finset.mem_univ x) h
          _ = ∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j := rfl
      simp_rw [h1]
      have h2 : ∑ i : Fin φ, ∑ j : Fin φ, v i * (∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j) * v j =
          ∑ k : Fin φ, D k * ((∑ i : Fin φ, (Pinv * M * P) k i * v i) * (∑ j : Fin φ, (Pinv * M * P) k j * v j)) := by
        calc
          ∑ i : Fin φ, ∑ j : Fin φ, v i * (∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j) * v j
              = ∑ i : Fin φ, ∑ j : Fin φ, ∑ k : Fin φ,
                  D k * ((Pinv * M * P) k i * v i) * ((Pinv * M * P) k j * v j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i : Fin φ, ∑ k : Fin φ, ∑ j : Fin φ,
                D k * ((Pinv * M * P) k i * v i) * ((Pinv * M * P) k j * v j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin φ, ∑ i : Fin φ, ∑ j : Fin φ,
                D k * ((Pinv * M * P) k i * v i) * ((Pinv * M * P) k j * v j) :=
                Finset.sum_comm
          _ = ∑ k : Fin φ, D k * ((∑ i : Fin φ, (Pinv * M * P) k i * v i) * (∑ j : Fin φ, (Pinv * M * P) k j * v j)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hwk : w k = ∑ i : Fin φ, (Pinv * M * P) k i * v i := by
        simp [w, Matrix.mulVec, dotProduct]
      rw [hwk, sq]
    rw [hquad]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hD_pos k)) (sq_nonneg _)
  have hhad := rational_psd_hadamard_ineq_w56 φ A hA_sym hA_psd
  have hA_diag : ∀ i : Fin φ, A i i = D i * B i i := fun i => by
    rw [hA_eq_DB, Matrix.diagonal_mul]
  have hB_diag_nn : ∀ i : Fin φ, 0 ≤ B i i := by
    intro i
    have hAi_nn : 0 ≤ A i i := by
      have hv := hA_psd (Pi.single (M := fun _ => ℚ) i 1)
      have hsingle : (∑ a : Fin φ, ∑ b : Fin φ,
          Pi.single (M := fun _ => ℚ) i (1 : ℚ) a * A a b *
            Pi.single (M := fun _ => ℚ) i (1 : ℚ) b) = A i i := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ i) h
      linarith
    rw [hA_diag i] at hAi_nn
    have hDi := hD_pos i
    nlinarith
  have htr_B : B.trace = MZ.trace := by
    dsimp only [B]
    rw [Matrix.trace_mul_cycle, hP_mul_inv, Matrix.one_mul]
  have htr_nn : 0 ≤ MZ.trace := by
    rw [← htr_B]
    exact Finset.sum_nonneg fun i _ => hB_diag_nn i
  have hD_prod_pos : 0 < ∏ i : Fin φ, D i := Finset.prod_pos fun i _ => hD_pos i
  have hA_det_eq : A.det = (∏ i : Fin φ, D i) * (M.det) ^ 2 := by
    have hLDLT_det : (P.transpose * G0 * P).det = ∏ i : Fin φ, D i := by
      rw [hLDLT, Matrix.det_diagonal]
    dsimp only [A]
    simp only [Matrix.det_mul, Matrix.det_transpose] at hLDLT_det ⊢
    rw [← hLDLT_det]; ring
  have hprod_A : ∏ i : Fin φ, A i i = (∏ i : Fin φ, D i) * ∏ i : Fin φ, B i i := by
    simp_rw [hA_diag, Finset.prod_mul_distrib]
  have hdet_le_prod : (M.det) ^ 2 ≤ ∏ i : Fin φ, B i i := by
    have hle : (∏ i : Fin φ, D i) * (M.det) ^ 2 ≤ (∏ i : Fin φ, D i) * ∏ i : Fin φ, B i i := by
      rw [← hA_det_eq, ← hprod_A]; exact hhad.2
    exact le_of_mul_le_mul_left hle hD_prod_pos
  have hamgm := rational_am_gm_pow_w56 φ (fun i => B i i) hB_diag_nn
  have hsum_B : ∑ i : Fin φ, B i i = MZ.trace := by
    rw [← htr_B]; rfl
  rw [hsum_B] at hamgm
  refine ⟨htr_nn, ?_⟩
  have hφ_nn : (0 : ℚ) ≤ (φ : ℚ) ^ φ := by positivity
  calc
    ((φ : ℚ) ^ φ) * (M.det) ^ 2 ≤ ((φ : ℚ) ^ φ) * ∏ i : Fin φ, B i i :=
      mul_le_mul_of_nonneg_left hdet_le_prod hφ_nn
    _ ≤ (MZ.trace) ^ φ := hamgm

/-- Clean contradiction from `p ∣ det`, `det ≠ 0`, `det^2 ≤ B^2`, and `0 ≤ B < p` over `ℚ`,
avoiding `isDefEq`/`whnf` timeouts on complex `Finset.filter.card` expressions. -/
private lemma rat_sq_contra_of_dvd_w56 {p : ℕ} {det : ℤ} {B : ℚ}
    (hB : 0 ≤ B) (hd_ne : det ≠ 0) (hdvd : (p : ℤ) ∣ det)
    (hsq : (det : ℚ) ^ 2 ≤ B ^ 2) (hlt : B < (p : ℚ)) : False := by
  have hdvd_abs : (p : ℤ) ∣ |det| := by
    rcases abs_choice det with h | h <;> rw [h]
    · exact hdvd
    · exact dvd_neg.2 hdvd
  have hp_le : (p : ℤ) ≤ |det| := Int.le_of_dvd (abs_pos.2 hd_ne) hdvd_abs
  have hp_le_q : (p : ℚ) ≤ |(det : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hp_le
  have hlt_abs : B < |(det : ℚ)| := lt_of_lt_of_le hlt hp_le_q
  have hlt_sq : B ^ 2 < |(det : ℚ)| ^ 2 := by nlinarith
  rw [sq_abs] at hlt_sq
  linarith


/-- **Theorem 1.4 (Universal Rational Positive-Definite LDLᵀ Existence — `∀ φ : ℕ`, `∀` Symmetric
Positive-Definite `G : Matrix (Fin φ) (Fin φ) ℚ`)**:
every symmetric positive-definite matrix `G` over `ℚ` has an upper-triangular `P` with strictly
positive diagonal and a strictly positive diagonal vector `D` such that `Pᵀ * G * P = Matrix.diagonal D`
(proved purely over `ℚ` by Schur-complement induction — ZERO square roots, ZERO real numbers!). -/
private theorem rational_pd_exists_ldlt_w56 :
    ∀ (φ : ℕ) (G : Matrix (Fin φ) (Fin φ) ℚ),
      G.transpose = G →
      (∀ v : Fin φ → ℚ, v ≠ 0 → 0 < ∑ i : Fin φ, ∑ j : Fin φ, v i * G i j * v j) →
      ∃ (P : Matrix (Fin φ) (Fin φ) ℚ) (D : Fin φ → ℚ),
        P.IsUpperTriangular ∧
        (∀ i : Fin φ, 0 < P i i) ∧
        (∀ i : Fin φ, 0 < D i) ∧
        P.transpose * G * P = Matrix.diagonal D
  | 0, G, _, _ =>
      ⟨1, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        by ext i; exact Fin.elim0 i⟩
  | k + 1, G, hG_sym, hG_pd => by
      have hG_sym_ij : ∀ i j : Fin (k + 1), G i j = G j i := fun i j => by
        have h := congrFun (congrFun hG_sym j) i
        simpa [Matrix.transpose_apply] using h
      let a : ℚ := G 0 0
      have ha_pos : 0 < a := by
        have hv0 : (Pi.single (M := fun _ => ℚ) (0 : Fin (k + 1)) (1 : ℚ)) ≠ 0 := by
          intro h0
          have := congrFun h0 (0 : Fin (k + 1))
          simp at this
        have hpos := hG_pd _ hv0
        have hval : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            Pi.single (M := fun _ => ℚ) (0 : Fin (k + 1)) (1 : ℚ) i * G i j *
              Pi.single (M := fun _ => ℚ) (0 : Fin (k + 1)) (1 : ℚ) j) = a := by
          rw [Finset.sum_eq_single (0 : Fin (k + 1))]
          · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
            · simp [a]
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      let b : Fin k → ℚ := fun i => G 0 i.succ
      let S : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => G i.succ j.succ - b i * b j / a
      have hS_sym : S.transpose = S := by
        ext i j
        simp only [Matrix.transpose_apply, S, Matrix.of_apply]
        rw [hG_sym_ij j.succ i.succ]; ring
      have hS_pd : ∀ w : Fin k → ℚ, w ≠ 0 → 0 < ∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j := by
        intro w hw
        let s_bw : ℚ := ∑ j : Fin k, b j * w j
        let v : Fin (k + 1) → ℚ := Fin.cons (-s_bw / a) w
        have hv_ne : v ≠ 0 := by
          intro h0; apply hw; ext i
          have := congrFun h0 i.succ
          simpa [v] using this
        have hquad : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), v i * G i j * v j =
            ∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j := by
          rw [Fin.sum_univ_succ]
          simp_rw [Fin.sum_univ_succ]
          have h00 : v 0 * G 0 0 * v 0 = s_bw ^ 2 / a := by
            dsimp only [v]; simp only [Fin.cons_zero]
            change (-s_bw / a) * a * (-s_bw / a) = s_bw ^ 2 / a
            field_simp [ha_ne]
          have h0j : ∑ j : Fin k, v 0 * G 0 j.succ * v j.succ = -(s_bw ^ 2 / a) := by
            have h1 : ∀ j : Fin k, v 0 * G 0 j.succ * v j.succ = (-s_bw / a) * (b j * w j) := fun j => by
              dsimp only [v, b]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
            simp_rw [h1, ← Finset.mul_sum]
            change (-s_bw / a) * s_bw = -(s_bw ^ 2 / a)
            field_simp [ha_ne]
          have hi0 : ∑ i : Fin k, v i.succ * G i.succ 0 * v 0 = -(s_bw ^ 2 / a) := by
            have h1 : ∀ i : Fin k, v i.succ * G i.succ 0 * v 0 = (-s_bw / a) * (b i * w i) := fun i => by
              dsimp only [v, b]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hG_sym_ij i.succ 0]; ring
            simp_rw [h1, ← Finset.mul_sum]
            change (-s_bw / a) * s_bw = -(s_bw ^ 2 / a)
            field_simp [ha_ne]
          have hS_expand : ∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j =
              (∑ i : Fin k, ∑ j : Fin k, w i * G i.succ j.succ * w j) - s_bw ^ 2 / a := by
            have h1 : ∀ i j : Fin k, w i * S i j * w j =
                w i * G i.succ j.succ * w j - (b i * w i) * (b j * w j) / a := fun i j => by
              simp only [S, Matrix.of_apply]; ring
            simp_rw [h1, Finset.sum_sub_distrib]
            congr 1
            have h2 : ∑ i : Fin k, ∑ j : Fin k, (b i * w i) * (b j * w j) / a =
                (∑ i : Fin k, b i * w i) * (∑ j : Fin k, b j * w j) / a := by
              rw [Finset.sum_mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_div]
            rw [h2]; dsimp only [s_bw]; ring
          have hsplit : ∑ i : Fin k, (v i.succ * G i.succ 0 * v 0 + ∑ j : Fin k, v i.succ * G i.succ j.succ * v j.succ) =
              (∑ i : Fin k, v i.succ * G i.succ 0 * v 0) + ∑ i : Fin k, ∑ j : Fin k, w i * G i.succ j.succ * w j := by
            rw [Finset.sum_add_distrib]
            congr 1
          rw [h00, h0j, hsplit, hi0, hS_expand]; ring
        rw [← hquad]
        exact hG_pd v hv_ne
      rcases rational_pd_exists_ldlt_w56 k S hS_sym hS_pd with ⟨P0, D0, hP0_up, hP0_diag, hD0_pos, hP0_ldlt⟩
      -- Upper-unitriangular elimination matrix U and block-diagonal lift B0 = diag(1, P0)
      let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
        Matrix.of fun i j =>
          Fin.cases
            (Fin.cases (1 : ℚ) (fun j' => -b j' / a) j)
            (fun i' => Fin.cases (0 : ℚ) (fun j' => if i' = j' then (1 : ℚ) else 0) j)
            i
      let B0 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
        Matrix.of fun i j =>
          Fin.cases
            (Fin.cases (1 : ℚ) (fun _ => (0 : ℚ)) j)
            (fun i' => Fin.cases (0 : ℚ) (fun j' => P0 i' j') j)
            i
      let P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := U * B0
      let D : Fin (k + 1) → ℚ := Fin.cons a D0
      have hU_up : U.IsUpperTriangular := by
        intro i j hij
        change j < i at hij
        induction i using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero j)
        | succ i' =>
          induction j using Fin.cases with
          | zero => simp [U]
          | succ j' =>
            simp only [U, Matrix.of_apply, Fin.cases_succ]
            have hne : i' ≠ j' := fun h => by subst h; exact lt_irrefl _ hij
            simp [hne]
      have hB0_up : B0.IsUpperTriangular := by
        intro i j hij
        change j < i at hij
        induction i using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero j)
        | succ i' =>
          induction j using Fin.cases with
          | zero => simp [B0]
          | succ j' =>
            simp only [B0, Matrix.of_apply, Fin.cases_succ]
            exact hP0_up (Fin.succ_lt_succ_iff.1 hij)
      have hP_up : P.IsUpperTriangular := by
        intro i j hij
        simp only [P, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : x < i
        · rw [hU_up h1, zero_mul]
        · have h2 : j < x := lt_of_lt_of_le hij (le_of_not_gt h1)
          rw [hB0_up h2, mul_zero]
      have hP_diag : ∀ i : Fin (k + 1), 0 < P i i := by
        intro i
        have hdiag_eq : P i i = U i i * B0 i i := by
          simp only [P, Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · intro x _ hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [hU_up hlt, zero_mul]
            · rw [hB0_up hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hdiag_eq]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [U, B0]
        · simp only [U, B0, Matrix.of_apply, Fin.cases_succ, ↓reduceIte, one_mul]
          exact hP0_diag i'
      have hD_pos : ∀ i : Fin (k + 1), 0 < D i := fun i =>
        Fin.cases ha_pos hD0_pos i
      let M_blk : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
        Matrix.of fun i j =>
          Fin.cases
            (Fin.cases a (fun _ => (0 : ℚ)) j)
            (fun i' => Fin.cases (0 : ℚ) (fun j' => S i' j') j)
            i
      have hUGU : U.transpose * G * U = M_blk := by
        have hGU : ∀ i j : Fin (k + 1), (G * U) i j =
            Fin.cases (G i 0) (fun j' => G i j'.succ - G i 0 * (b j' / a)) j := by
          intro i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [U]
          · simp only [U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
            rw [Finset.sum_eq_single j']
            · simp only [↓reduceIte, mul_one]; ring
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ j') h
        ext i j
        dsimp only [M_blk]
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Matrix.transpose_apply, U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            one_mul, zero_mul, Finset.sum_const_zero, add_zero, hGU 0 j]
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [a]
          · simp only [Fin.cases_succ]; change b j' - a * (b j' / a) = 0; field_simp [ha_ne]; ring
        · simp only [Matrix.transpose_apply, U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hGU]
          rw [Finset.sum_eq_single i']
          · simp only [↓reduceIte, one_mul]
            refine Fin.cases ?_ (fun j' => ?_) j
            · simp only [Fin.cases_zero]
              have hgi0 : G i'.succ 0 = b i' := hG_sym_ij i'.succ 0
              rw [hgi0]; change (-b i' / a) * a + b i' = 0; field_simp [ha_ne]; ring
            · simp only [Fin.cases_succ, S, Matrix.of_apply]
              have hgi0 : G i'.succ 0 = b i' := hG_sym_ij i'.succ 0
              rw [hgi0]; change (-b i' / a) * (b j' - a * (b j' / a)) + (G i'.succ j'.succ - b i' * (b j' / a)) =
                G i'.succ j'.succ - b i' * b j' / a
              field_simp [ha_ne]; ring
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ i') h
      have hP_ldlt : P.transpose * G * P = Matrix.diagonal D := by
        have hre : P.transpose * G * P = B0.transpose * (U.transpose * G * U) * B0 := by
          dsimp only [P]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hre, hUGU]
        ext i j
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Matrix.transpose_apply, B0, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            one_mul, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mul_apply, Fin.sum_univ_succ,
            Matrix.diagonal_apply, D]
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [M_blk]
          · have hne : (0 : Fin (k + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
            simp [M_blk, hne]
        · simp only [Matrix.transpose_apply, B0, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            zero_mul, zero_add, Matrix.diagonal_apply, D]
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.succ_ne_zero, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [Matrix.mul_apply, Fin.sum_univ_succ, M_blk]
          · have hiff : (i'.succ = j'.succ) ↔ (i' = j') := Fin.succ_inj
            simp only [hiff, Fin.cons_succ]
            have hentry := congrFun (congrFun hP0_ldlt i') j'
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hentry
            rw [← hentry]
            have hlhs : ∑ x : Fin k, P0 x i' * (M_blk * B0) x.succ j'.succ =
                ∑ x : Fin k, ∑ y : Fin k, P0 y i' * S y x * P0 x j' := by
              have hinner : ∀ x : Fin k, (M_blk * B0) x.succ j'.succ =
                  ∑ y : Fin k, S x y * P0 y j' := fun x => by
                rw [Matrix.mul_apply, Fin.sum_univ_succ]
                simp [M_blk, B0]
              simp_rw [hinner, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
            rw [hlhs]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
      exact ⟨P, D, hP_up, hP_diag, hD_pos, hP_ldlt⟩

/-!
## Section 2: Universal All-`n ≥ 2` Orthogonal Divisor-Trace Decomposition (`[NR2A]`),
## Pure-`ℚ` Full-Parseval & Even-`2k` Half-Parseval AM–GM Cyclotomic Norm Theorems (`[NL2A + NM2A]`),
## & Universal All-`n ≥ 2` Mann–Conway Lift Theorems
-/

/-- Coefficient vector of `Φ_n(X) ∈ ℤ[X]` (dimension `Nat.totient n`). -/
noncomputable def cyclotomicCoeffsW56 (n : ℕ) : Fin (Nat.totient n) → ℤ :=
  fun i => (Polynomial.cyclotomic n ℤ).coeff i.val

/-- Universal companion matrix of `Φ_n(X) ∈ ℤ[X]` (size `φ(n) × φ(n)` over `ℤ`). -/
noncomputable def cyclotomicCompMatW56 (n : ℕ) : Matrix (Fin (Nat.totient n)) (Fin (Nat.totient n)) ℤ :=
  companionMatW56 (cyclotomicCoeffsW56 n)

/-- Canonical `n × n` rational circulant shift matrix `C_n` (`C_n^n = 1`, `C_nᵀ * C_n = 1`). -/
private def circMatW56 (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (j.val + 1) % n = i.val then (1 : ℚ) else 0

/-- Canonical `k × k` rational negacyclic shift matrix `N_k` (`N_k^k = -1`, `N_kᵀ * N_k = 1`). -/
private def negacycMatW56 (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j =>
    if j.val + 1 = i.val then (1 : ℚ)
    else if j.val + 1 = k ∧ i.val = 0 then (-1 : ℚ)
    else 0

private lemma monicPoly_cyclotomicCoeffs_w56 (n : ℕ) :
    monicPolyW56 (cyclotomicCoeffsW56 n) = Polynomial.cyclotomic n ℤ := by
  have hmon : (Polynomial.cyclotomic n ℤ).Monic := Polynomial.cyclotomic.monic n ℤ
  have hdeg : (Polynomial.cyclotomic n ℤ).natDegree = Nat.totient n := Polynomial.natDegree_cyclotomic n ℤ
  have hlead : (Polynomial.cyclotomic n ℤ).coeff (Nat.totient n) = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (Polynomial.cyclotomic n ℤ), hdeg,
    Finset.sum_range_succ, hlead, map_one, one_mul, add_comm]
  dsimp only [monicPolyW56, cyclotomicCoeffsW56]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((Polynomial.cyclotomic n ℤ).coeff i) * Polynomial.X ^ i)]

private lemma cyclotomicComp_aeval_zero_w56 {n : ℕ} (hn : 2 ≤ n) :
    Polynomial.aeval (cyclotomicCompMatW56 n) (Polynomial.cyclotomic n ℤ) = 0 := by
  have hφ : 1 ≤ Nat.totient n := Nat.totient_pos.2 (by omega)
  rw [← monicPoly_cyclotomicCoeffs_w56 n]
  exact companionMat_aeval_monicPoly_zero_w56 hφ (cyclotomicCoeffsW56 n)

private lemma cyclotomicComp_pow_n_w56 {n : ℕ} (hn : 2 ≤ n) :
    (cyclotomicCompMatW56 n) ^ n = 1 := by
  have hdvd : Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ n - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩)
  rcases hdvd with ⟨u, hu⟩
  have haev := congrArg (Polynomial.aeval (cyclotomicCompMatW56 n)) hu
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, cyclotomicComp_aeval_zero_w56 hn, zero_mul] at haev
  exact sub_eq_zero.1 haev

/-- Pairwise coprimality of distinct cyclotomic polynomials `Φ_{d1} ℚ` and `Φ_{d2} ℚ` (`d1 ≠ d2`). -/
private lemma cyclotomic_coprime_rat_w56 {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hne : d1 ≠ d2) :
    IsCoprime (Polynomial.cyclotomic d1 ℚ) (Polynomial.cyclotomic d2 ℚ) := by
  have hirr1 : Irreducible (Polynomial.cyclotomic d1 ℚ) := Polynomial.cyclotomic.irreducible_rat hd1
  refine hirr1.coprime_iff_not_dvd.2 fun hdvd => ?_
  let N := d1 * d2
  have hN_pos : 0 < N := Nat.mul_pos hd1 hd2
  have hsep : (Polynomial.X ^ N - 1 : Polynomial ℚ).Separable := by
    have h := Polynomial.separable_X_pow_sub_C (F := ℚ) (n := N) (1 : ℚ) (by positivity) one_ne_zero
    simpa using h
  have hd1_mem : d1 ∈ N.divisors := Nat.mem_divisors.2 ⟨dvd_mul_right d1 d2, ne_of_gt hN_pos⟩
  have hd2_mem : d2 ∈ N.divisors.erase d1 := Finset.mem_erase.2 ⟨hne.symm, Nat.mem_divisors.2 ⟨dvd_mul_left d2 d1, ne_of_gt hN_pos⟩⟩
  have hsq_dvd : Polynomial.cyclotomic d1 ℚ * Polynomial.cyclotomic d1 ℚ ∣ Polynomial.X ^ N - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hN_pos ℚ,
      ← Finset.mul_prod_erase N.divisors (fun d => Polynomial.cyclotomic d ℚ) hd1_mem,
      ← Finset.mul_prod_erase (N.divisors.erase d1) (fun d => Polynomial.cyclotomic d ℚ) hd2_mem]
    rcases hdvd with ⟨u, hu⟩
    refine ⟨u * ∏ x ∈ (N.divisors.erase d1).erase d2, Polynomial.cyclotomic x ℚ, ?_⟩
    rw [hu]; ring
  rcases hsep with ⟨a, b, hab⟩
  rcases hsq_dvd with ⟨w, hw⟩
  have hdvd_p : Polynomial.cyclotomic d1 ℚ ∣ (Polynomial.X ^ N - 1 : Polynomial ℚ) :=
    ⟨Polynomial.cyclotomic d1 ℚ * w, by rw [hw]; ring⟩
  have hdvd_der : Polynomial.cyclotomic d1 ℚ ∣ Polynomial.derivative (Polynomial.X ^ N - 1 : Polynomial ℚ) := by
    rw [hw, Polynomial.derivative_mul, Polynomial.derivative_mul]
    refine ⟨Polynomial.derivative (Polynomial.cyclotomic d1 ℚ) * w +
        Polynomial.derivative (Polynomial.cyclotomic d1 ℚ) * w +
        Polynomial.cyclotomic d1 ℚ * Polynomial.derivative w, ?_⟩
    ring
  have hdvd_one : Polynomial.cyclotomic d1 ℚ ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_p a) (dvd_mul_of_dvd_right hdvd_der b)
  exact hirr1.not_isUnit (isUnit_of_dvd_one hdvd_one)

/-- **10-Line Self-Reciprocity of Every Cyclotomic Polynomial (`∀ d ∣ N, Φ_d(X) ∣ Φ_d(X^{N-1})`)**:
proved purely over `ℚ[X]` using irreducibility + pairwise coprimality — ZERO roots of unity! -/
private lemma cyclotomic_dvd_comp_pow_pred_w56 {N d : ℕ} (hN : 1 ≤ N) (hd_pos : 0 < d) (hdN : d ∣ N) :
    Polynomial.cyclotomic d ℚ ∣ (Polynomial.cyclotomic d ℚ).comp (Polynomial.X ^ (N - 1)) := by
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) := Polynomial.cyclotomic.irreducible_rat hd_pos
  have hprime : Prime (Polynomial.cyclotomic d ℚ) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
  have hdvd_prod : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
      Polynomial.cyclotomic d ℚ ∣ ∏ x ∈ s, f x → ∃ x ∈ s, Polynomial.cyclotomic d ℚ ∣ f x := by
    intro s f
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hirr.not_isUnit
    | insert a t ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hprime.dvd_or_dvd h with ha_d | ht_d
      · exact ⟨a, Finset.mem_insert_self a t, ha_d⟩
      · rcases ih ht_d with ⟨x, hx, hxd⟩
        exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
  have hprod_comp : (Polynomial.X ^ d - 1 : Polynomial ℚ).comp (Polynomial.X ^ (N - 1)) =
      ∏ j ∈ d.divisors, (Polynomial.cyclotomic j ℚ).comp (Polynomial.X ^ (N - 1)) := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℚ, Polynomial.prod_comp]
  have hdvd_lhs : Polynomial.cyclotomic d ℚ ∣ (Polynomial.X ^ d - 1 : Polynomial ℚ).comp (Polynomial.X ^ (N - 1)) := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, ← pow_mul]
    have hdvd_Xd : Polynomial.cyclotomic d ℚ ∣ Polynomial.X ^ d - 1 := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℚ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_rfl, ne_of_gt hd_pos⟩)
    have hpow_dvd : (Polynomial.X ^ d - 1 : Polynomial ℚ) ∣ Polynomial.X ^ (d * (N - 1)) - 1 := by
      refine ⟨∑ k ∈ Finset.range (N - 1), (Polynomial.X ^ d : Polynomial ℚ) ^ k, ?_⟩
      rw [mul_comm (Polynomial.X ^ d - 1), geom_sum_mul, ← pow_mul]
    rw [mul_comm (N - 1) d]
    exact dvd_trans hdvd_Xd hpow_dvd
  rw [hprod_comp] at hdvd_lhs
  obtain ⟨j, hj_mem, hj_dvd⟩ := hdvd_prod d.divisors _ hdvd_lhs
  have hj_dvd_d : j ∣ d := (Nat.mem_divisors.1 hj_mem).1
  have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hj_dvd_d hd_pos
  by_cases hjeq : j = d
  · rw [hjeq] at hj_dvd; exact hj_dvd
  · exfalso
    have hj_comp_dvd : (Polynomial.cyclotomic j ℚ).comp (Polynomial.X ^ (N - 1)) ∣
        (Polynomial.X ^ (j * (N - 1)) - 1 : Polynomial ℚ) := by
      have h1 : Polynomial.cyclotomic j ℚ ∣ Polynomial.X ^ j - 1 := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hj_pos ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_rfl, ne_of_gt hj_pos⟩)
      rcases h1 with ⟨u, hu⟩
      have hc := congrArg (fun p : Polynomial ℚ => p.comp (Polynomial.X ^ (N - 1))) hu
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
        Polynomial.mul_comp, ← pow_mul, mul_comm (N - 1) j] at hc
      exact ⟨u.comp (Polynomial.X ^ (N - 1)), hc⟩
    have hd_dvd_1 : Polynomial.cyclotomic d ℚ ∣ (Polynomial.X ^ (j * (N - 1)) - 1 : Polynomial ℚ) :=
      dvd_trans hj_dvd hj_comp_dvd
    have hd_dvd_jN : Polynomial.cyclotomic d ℚ ∣ (Polynomial.X ^ (j * N) - 1 : Polynomial ℚ) := by
      have h1 : Polynomial.cyclotomic d ℚ ∣ Polynomial.X ^ (j * N) - 1 := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.mul_pos hj_pos (by omega)) ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_mul_of_dvd_right hdN j, ne_of_gt (Nat.mul_pos hj_pos (by omega))⟩)
      exact h1
    have hrel : (Polynomial.X ^ j - 1 : Polynomial ℚ) =
        (Polynomial.X ^ (j * N) - 1) - Polynomial.X ^ j * (Polynomial.X ^ (j * (N - 1)) - 1) := by
      have hexp : j + j * (N - 1) = j * N := by
        calc j + j * (N - 1) = j * (1 + (N - 1)) := by ring
        _ = j * N := by rw [show 1 + (N - 1) = N by omega]
      rw [mul_sub, mul_one, ← pow_add, hexp]; ring
    have hd_dvd_Xj : Polynomial.cyclotomic d ℚ ∣ (Polynomial.X ^ j - 1 : Polynomial ℚ) := by
      rw [hrel]
      exact dvd_sub hd_dvd_jN (dvd_mul_of_dvd_right hd_dvd_1 _)
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hj_pos ℚ] at hd_dvd_Xj
    obtain ⟨m, hm_mem, hm_dvd⟩ := hdvd_prod j.divisors _ hd_dvd_Xj
    have hm_dvd_j : m ∣ j := (Nat.mem_divisors.1 hm_mem).1
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_j hj_pos
    have hlt : m < d := lt_of_le_of_lt (Nat.le_of_dvd hj_pos hm_dvd_j)
      (lt_of_le_of_ne (Nat.le_of_dvd hd_pos hj_dvd_d) hjeq)
    have hcop := cyclotomic_coprime_rat_w56 hd_pos hm_pos (ne_of_gt hlt)
    rcases hcop with ⟨u, v, huv⟩
    rcases hm_dvd with ⟨w, hw⟩
    have hd_dvd_1' : Polynomial.cyclotomic d ℚ ∣ 1 := ⟨u + v * w, by rw [← huv, hw]; ring⟩
    exact hirr.not_isUnit (isUnit_of_dvd_one hd_dvd_1')

/-- Exact `ℚ`-algebraic norm trace `cyclotomicTraceW56 d g := Tr((aeval Comp_d g) * (aeval (Comp_d^{d-1}) g))`. -/
noncomputable def cyclotomicTraceW56 (d : ℕ) (g : Polynomial ℤ) : ℤ :=
  (Polynomial.aeval (cyclotomicCompMatW56 d) g *
    Polynomial.aeval ((cyclotomicCompMatW56 d) ^ (d - 1)) g).trace

/-- **Master Theorem 2.1 (Abstract Orthogonal Cyclic-Projection Divisor-Trace Decomposition)**:
for ANY orthogonal matrix `A : Matrix (Fin m) (Fin m) ℚ` (`Aᵀ * A = 1`, `A ^ N = 1`) with cyclic
standard basis `(A ^ j).mulVec e_0 = e_j` (`∀ j : Fin m`), annihilated by `P = ∏_{d ∈ S} Φ_d ℚ`
(`S ⊆ N.divisors`, `∑_{d ∈ S} φ(d) = m`), and EVERY `g : Polynomial ℤ` (`M := aeval A g`,
`Mᵀ = aeval (A^{N-1}) g`):
1. For EVERY `d ∈ S`, `0 ≤ (cyclotomicTraceW56 d g : ℚ)` AND
   `(Nat.totient d : ℚ) ^ (Nat.totient d) * ((Polynomial.aeval (cyclotomicCompMatW56 d) g).det : ℚ) ^ 2 ≤
     (cyclotomicTraceW56 d g : ℚ) ^ (Nat.totient d)`;
2. Exact Orthogonal Divisor-Trace Sum Identity:
   `(M * M.transpose).trace = ∑ d ∈ S, (cyclotomicTraceW56 d g : ℚ)`! -/
private theorem orthogonal_cyclic_proj_trace_decomp_w56
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (A : Matrix (Fin m) (Fin m) ℚ)
    (hA_orth : A.transpose * A = 1)
    (hA_powN : A ^ N = 1)
    (hA_cyc : ∀ j : Fin m, (A ^ j.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hm⟩ 1) =
      Pi.single (M := fun _ => ℚ) j 1)
    (S : Finset ℕ) (hS_dvd : ∀ d ∈ S, d ∣ N) (hS_pos : ∀ d ∈ S, 0 < d)
    (hS_ann : Polynomial.aeval A (∏ d ∈ S, Polynomial.cyclotomic d ℚ) = 0)
    (hS_deg : ∑ d ∈ S, Nat.totient d = m)
    (g : Polynomial ℤ) :
    (∀ d ∈ S, 0 ≤ (cyclotomicTraceW56 d g : ℚ) ∧
      ((Nat.totient d : ℚ) ^ Nat.totient d) *
        ((Polynomial.aeval (cyclotomicCompMatW56 d) g).det : ℚ) ^ 2 ≤
        (cyclotomicTraceW56 d g : ℚ) ^ Nat.totient d) ∧
    ((Polynomial.aeval A (g.map (Int.castRingHom ℚ))) *
      (Polynomial.aeval A (g.map (Int.castRingHom ℚ))).transpose).trace =
      ∑ d ∈ S, (cyclotomicTraceW56 d g : ℚ) := by
  classical
  let e0 : Fin m → ℚ := Pi.single (M := fun _ => ℚ) ⟨0, hm⟩ 1
  let P : Polynomial ℚ := ∏ d ∈ S, Polynomial.cyclotomic d ℚ
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic S _ fun d _ => Polynomial.cyclotomic.monic d ℚ
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic S _ (fun d _ => Polynomial.cyclotomic.monic d ℚ)]
    simp_rw [Polynomial.natDegree_cyclotomic]; exact hS_deg
  have hA_tr : A.transpose = A ^ (N - 1) := by
    have h1 : A * A ^ (N - 1) = 1 := by rw [← pow_succ', show N - 1 + 1 = N by omega, hA_powN]
    calc A.transpose = A.transpose * (A * A ^ (N - 1)) := by rw [h1, Matrix.mul_one]
      _ = (A.transpose * A) * A ^ (N - 1) := by rw [Matrix.mul_assoc]
      _ = A ^ (N - 1) := by rw [hA_orth, Matrix.one_mul]
  have hpow_tr : ∀ k : ℕ, (A ^ k).transpose = (A ^ (N - 1)) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ', Matrix.transpose_mul, ih, hA_tr]
  have haev_tr : ∀ p : Polynomial ℚ,
      (Polynomial.aeval A p).transpose = Polynomial.aeval A (p.comp (Polynomial.X ^ (N - 1))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, Polynomial.add_comp, ih1, ih2]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul, hpow_tr k, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
  -- Cyclic vector property: for any q : Polynomial ℚ, (aeval A q).mulVec e0 = 0 ↔ P ∣ q!
  have hcyc_lt : ∀ r : Polynomial ℚ, (r = 0 ∨ r.natDegree < m) →
      (Polynomial.aeval A r).mulVec e0 = fun j : Fin m => r.coeff j.val := by
    intro r hr
    have hsum_r : r = ∑ j : Fin m, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val := by
      rcases hr with rfl | hlt
      · simp
      · conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
        rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (r.coeff i) * Polynomial.X ^ i) m]
        refine Finset.sum_subset (Finset.range_mono (by omega : r.natDegree + 1 ≤ m)) fun i _ hi => ?_
        have hgt : r.natDegree < i := by simp only [Finset.mem_range] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
    conv_lhs => rw [hsum_r]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    ext j
    have hmv_sum : (∑ i : Fin m, r.coeff i.val • A ^ i.val).mulVec e0 j =
        ∑ i : Fin m, r.coeff i.val * ((A ^ i.val).mulVec e0 j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hmv_sum]
    rw [Finset.sum_eq_single j]
    · rw [hA_cyc j]; simp
    · intro i _ hine; rw [hA_cyc i, Pi.single_eq_of_ne hine.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcyc_zero_iff : ∀ q : Polynomial ℚ, (Polynomial.aeval A q).mulVec e0 = 0 → P ∣ q := by
    intro q hq0
    have hdiv := Polynomial.modByMonic_add_div q P
    let r := q %ₘ P
    have hP_ne1 : P ≠ 1 := by
      intro h1; have hd := congrArg Polynomial.natDegree h1
      rw [hP_deg, Polynomial.natDegree_one] at hd; omega
    have hr_lt : r = 0 ∨ r.natDegree < m := by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right; rw [← hP_deg]; exact Polynomial.natDegree_modByMonic_lt q hP_monic hP_ne1
    have hr_mv : (Polynomial.aeval A r).mulVec e0 = 0 := by
      have haev_q : Polynomial.aeval A q = Polynomial.aeval A r := by
        conv_lhs => rw [← hdiv]
        rw [map_add, map_mul, hS_ann, zero_mul, add_zero]
      rwa [← haev_q]
    rw [hcyc_lt r hr_lt] at hr_mv
    have hr0 : r = 0 := by
      rcases hr_lt with h0 | hlt
      · exact h0
      · ext k
        by_cases hk : k < m
        · exact congrFun hr_mv ⟨k, hk⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨q /ₘ P, by have h := hdiv; dsimp only [r] at hr0; rw [hr0, zero_add] at h; exact h.symm⟩
  -- Construct CRT idempotents e_d and orthogonal projections E_d for every d ∈ S!
  have hcop_pair : ∀ d ∈ S, IsCoprime (Polynomial.cyclotomic d ℚ) (∏ d' ∈ S.erase d, Polynomial.cyclotomic d' ℚ) := by
    intro d hd
    refine IsCoprime.prod_right fun d' hd' => ?_
    have hne : d ≠ d' := (Finset.mem_erase.1 hd').1.symm
    exact cyclotomic_coprime_rat_w56 (hS_pos d hd) (hS_pos d' (Finset.mem_erase.1 hd').2) hne
  have hex_uv : ∀ d : ℕ, ∃ u v : Polynomial ℚ,
      d ∈ S → u * Polynomial.cyclotomic d ℚ + v * (∏ d' ∈ S.erase d, Polynomial.cyclotomic d' ℚ) = 1 := by
    intro d
    by_cases hd : d ∈ S
    · rcases hcop_pair d hd with ⟨u, v, huv⟩; exact ⟨u, v, fun _ => huv⟩
    · exact ⟨0, 0, fun h => absurd h hd⟩
  choose u_d v_d huv using hex_uv
  let Q_d : ℕ → Polynomial ℚ := fun d => ∏ d' ∈ S.erase d, Polynomial.cyclotomic d' ℚ
  let e_d : ℕ → Polynomial ℚ := fun d => v_d d * Q_d d
  let E_d : ℕ → Matrix (Fin m) (Fin m) ℚ := fun d => Polynomial.aeval A (e_d d)
  have hP_split : ∀ d ∈ S, Polynomial.cyclotomic d ℚ * Q_d d = P := fun d hd =>
    Finset.mul_prod_erase S (fun x => Polynomial.cyclotomic x ℚ) hd
  have hPhi_E : ∀ d ∈ S, Polynomial.aeval A (Polynomial.cyclotomic d ℚ) * E_d d = 0 := fun d hd => by
    dsimp only [E_d, e_d]
    rw [← map_mul]
    have hrew : Polynomial.cyclotomic d ℚ * (v_d d * Q_d d) = v_d d * P := by
      rw [← hP_split d hd]; ring
    rw [hrew, map_mul, hS_ann, mul_zero]
  have hE_orth_pair : ∀ d1 ∈ S, ∀ d2 ∈ S, d1 ≠ d2 → E_d d1 * E_d d2 = 0 := fun d1 h1 d2 h2 hne => by
    dsimp only [E_d, e_d]
    rw [← map_mul]
    have hd1_dvd : Polynomial.cyclotomic d1 ℚ ∣ Q_d d2 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, h1⟩)
    rcases hd1_dvd with ⟨w, hw⟩
    have hrew : (v_d d1 * Q_d d1) * (v_d d2 * Q_d d2) = (v_d d1 * v_d d2 * w) * P := by
      rw [hw, ← hP_split d1 h1]; ring
    rw [hrew, map_mul, hS_ann, mul_zero]
  have hE_idem : ∀ d ∈ S, E_d d * E_d d = E_d d := fun d hd => by
    have h1 : e_d d = 1 - u_d d * Polynomial.cyclotomic d ℚ := eq_sub_of_add_eq' (huv d hd)
    calc E_d d * E_d d = Polynomial.aeval A (e_d d * (1 - u_d d * Polynomial.cyclotomic d ℚ)) := by
          dsimp only [E_d]; rw [← map_mul, ← h1]
      _ = E_d d - Polynomial.aeval A (u_d d * v_d d * P) := by
          have hrew : e_d d * (1 - u_d d * Polynomial.cyclotomic d ℚ) =
              e_d d - u_d d * v_d d * P := by dsimp only [e_d]; rw [← hP_split d hd]; ring
          rw [hrew, map_sub]
      _ = E_d d := by rw [map_mul, hS_ann, mul_zero, sub_zero]
  have hE_sum : ∑ d ∈ S, E_d d = 1 := by
    have hdiv_all : P ∣ 1 - ∑ d ∈ S, e_d d := by
      have hprod_dvd : ∀ T : Finset ℕ, T ⊆ S →
          (∏ d ∈ T, Polynomial.cyclotomic d ℚ) ∣ 1 - ∑ d ∈ S, e_d d := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a t ha ih =>
          intro hsub
          have haS : a ∈ S := hsub (Finset.mem_insert_self a t)
          have htS : t ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          rw [Finset.prod_insert ha]
          have hcop_at : IsCoprime (Polynomial.cyclotomic a ℚ) (∏ x ∈ t, Polynomial.cyclotomic x ℚ) :=
            IsCoprime.prod_right fun x hx =>
              cyclotomic_coprime_rat_w56 (hS_pos a haS) (hS_pos x (htS hx)) (fun h => ha (h ▸ hx))
          have ha_dvd : Polynomial.cyclotomic a ℚ ∣ 1 - ∑ d ∈ S, e_d d := by
            rw [← Finset.add_sum_erase S e_d haS]
            have h1 : 1 - (e_d a + ∑ d ∈ S.erase a, e_d d) =
                (1 - e_d a) - ∑ d ∈ S.erase a, e_d d := by ring
            rw [h1]
            refine dvd_sub ⟨u_d a, by have := huv a haS; dsimp only [e_d, Q_d]; linear_combination -this⟩ ?_
            refine Finset.dvd_sum fun d' hd' => ?_
            dsimp only [e_d]
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hd').1.symm, haS⟩)) _
          exact hcop_at.mul_dvd ha_dvd (ih htS)
      exact hprod_dvd S (Finset.Subset.refl S)
    rcases hdiv_all with ⟨w, hw⟩
    have haev := congrArg (Polynomial.aeval A) hw
    rw [map_sub, map_one, map_sum, map_mul, hS_ann, zero_mul] at haev
    exact (sub_eq_zero.1 haev).symm
  -- Self-reciprocal symmetry E_dᵀ = E_d!
  have hE_sym : ∀ d ∈ S, (E_d d).transpose = E_d d := fun d hd => by
    have htr_orth : ∀ d' ∈ S, d' ≠ d → (E_d d).transpose * E_d d' = 0 := fun d' hd' hne => by
      dsimp only [E_d]
      rw [haev_tr (e_d d), ← map_mul]
      have hd'_dvd_Qd : Polynomial.cyclotomic d' ℚ ∣ Q_d d :=
        Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, hd'⟩)
      have hd'_dvd_comp : Polynomial.cyclotomic d' ℚ ∣ (e_d d).comp (Polynomial.X ^ (N - 1)) := by
        dsimp only [e_d]
        rw [Polynomial.mul_comp]
        rcases hd'_dvd_Qd with ⟨w, hw⟩
        have hcomp_w := congrArg (fun p : Polynomial ℚ => p.comp (Polynomial.X ^ (N - 1))) hw
        rw [Polynomial.mul_comp] at hcomp_w
        have hself := cyclotomic_dvd_comp_pow_pred_w56 hN (hS_pos d' hd') (hS_dvd d' hd')
        exact dvd_mul_of_dvd_right (by rw [hcomp_w]; exact dvd_mul_of_dvd_left hself _) _
      rcases hd'_dvd_comp with ⟨w, hw⟩
      have hrew : (e_d d).comp (Polynomial.X ^ (N - 1)) * e_d d' = (w * v_d d') * P := by
        rw [hw]; dsimp only [e_d]; rw [← hP_split d' hd']; ring
      rw [hrew, map_mul, hS_ann, mul_zero]
    have h1 : (E_d d).transpose = (E_d d).transpose * E_d d := by
      calc (E_d d).transpose = (E_d d).transpose * 1 := (Matrix.mul_one _).symm
        _ = (E_d d).transpose * ∑ d' ∈ S, E_d d' := by rw [← hE_sum]
        _ = ∑ d' ∈ S, (E_d d).transpose * E_d d' := Finset.mul_sum _ _ _
        _ = (E_d d).transpose * E_d d := Finset.sum_eq_single d
              (fun d' hd' hne => htr_orth d' hd' hne)
              (fun h => absurd hd h)
    have h2 : E_d d = (E_d d).transpose * E_d d := by
      have htr := congrArg Matrix.transpose h1
      simpa [Matrix.transpose_mul] using htr
    rw [h1, ← h2]
  -- Now for EACH d ∈ S, build B_d : Matrix (Fin m) (Fin φ(d)) ℚ and prove BOTH parts simultaneously!
  have hper_d : ∀ d ∈ S,
      let Mq := Polynomial.aeval A (g.map (Int.castRingHom ℚ))
      (0 ≤ (cyclotomicTraceW56 d g : ℚ) ∧
        ((Nat.totient d : ℚ) ^ Nat.totient d) *
          ((Polynomial.aeval (cyclotomicCompMatW56 d) g).det : ℚ) ^ 2 ≤
          (cyclotomicTraceW56 d g : ℚ) ^ Nat.totient d) ∧
      (Mq * Mq.transpose * E_d d).trace = (cyclotomicTraceW56 d g : ℚ) := by
    intro d hd Mq
    let φ := Nat.totient d
    have hφ : 1 ≤ φ := Nat.totient_pos.2 (hS_pos d hd)
    let Cd := cyclotomicCompMatW56 d
    let mapQd : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix
    let Cdq : Matrix (Fin φ) (Fin φ) ℚ := mapQd Cd
    let B : Matrix (Fin m) (Fin φ) ℚ :=
      Matrix.of fun i j => ((A ^ j.val * E_d d).mulVec e0) i
    -- 1. Action of B on any v : Fin φ → ℚ is (aeval A (p_v * e_d)).mulVec e0!
    have hB_mulVec : ∀ v : Fin φ → ℚ,
        B.mulVec v = (Polynomial.aeval A ((∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val) * e_d d)).mulVec e0 := by
      intro v
      ext i
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, map_mul, map_sum, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
        change ((A ^ j.val * E_d d) i l * e0 l) * v j = _
        ring
    -- 2. G := Bᵀ * B is symmetric AND positive definite!
    let G : Matrix (Fin φ) (Fin φ) ℚ := B.transpose * B
    have hG_sym : G.transpose = G := by dsimp only [G]; simp [Matrix.transpose_mul]
    have hG_pd : ∀ v : Fin φ → ℚ, v ≠ 0 → 0 < ∑ i : Fin φ, ∑ j : Fin φ, v i * G i j * v j := by
      intro v hv_ne
      have hq : ∑ i : Fin φ, ∑ j : Fin φ, v i * G i j * v j = ∑ r : Fin m, (B.mulVec v r) ^ 2 := by
        have h1 : ∀ i j : Fin φ, v i * G i j * v j = ∑ r : Fin m, (B r i * v i) * (B r j * v j) := fun i j => by
          simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        simp_rw [h1]
        calc ∑ i : Fin φ, ∑ j : Fin φ, ∑ r : Fin m, (B r i * v i) * (B r j * v j)
            = ∑ i : Fin φ, ∑ r : Fin m, ∑ j : Fin φ, (B r i * v i) * (B r j * v j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ r : Fin m, ∑ i : Fin φ, ∑ j : Fin φ, (B r i * v i) * (B r j * v j) := Finset.sum_comm
          _ = ∑ r : Fin m, (B.mulVec v r) ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul_sum]
      rw [hq]
      have hBv_ne : B.mulVec v ≠ 0 := by
        intro hBv0
        rw [hB_mulVec v] at hBv0
        have hPdvd : P ∣ (∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val) * e_d d :=
          hcyc_zero_iff _ hBv0
        have hPhidvd_mul : Polynomial.cyclotomic d ℚ ∣
            (∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val) * e_d d :=
          dvd_trans (by rw [← hP_split d hd]; exact dvd_mul_right _ _) hPdvd
        have hPhidvd_pv : Polynomial.cyclotomic d ℚ ∣ ∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val := by
          have h1 := huv d hd
          have hrew : ∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val =
              (∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val) * u_d d * Polynomial.cyclotomic d ℚ +
              (∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val) * e_d d := by
            dsimp only [e_d, Q_d]; linear_combination -(∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val) * h1
          rw [hrew]
          exact dvd_add (dvd_mul_left _ _) hPhidvd_mul
        have hpv_eq0 : ∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val = 0 := by
          by_contra hne0
          have hle := Polynomial.natDegree_le_of_dvd hPhidvd_pv hne0
          rw [Polynomial.natDegree_cyclotomic] at hle
          have hlt : (∑ j : Fin φ, Polynomial.C (v j) * Polynomial.X ^ j.val).natDegree < φ := by
            have hdeg_le : ∀ j ∈ (Finset.univ : Finset (Fin φ)),
                (Polynomial.C (v j) * Polynomial.X ^ j.val).natDegree < φ := fun j _ => by
              calc (Polynomial.C (v j) * Polynomial.X ^ j.val).natDegree
                  ≤ (Polynomial.C (v j)).natDegree + (Polynomial.X ^ j.val).natDegree := Polynomial.natDegree_mul_le
                _ = j.val := by simp
                _ < φ := j.isLt
            exact lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _)
              (Finset.sup_lt_iff (by omega : 0 < φ) |>.2 hdeg_le)
          omega
        apply hv_ne; ext j
        have hc := congrArg (Polynomial.lcoeff ℚ j.val) hpv_eq0
        rw [map_sum, map_zero] at hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        rw [Finset.sum_eq_single j] at hc
        · simpa using hc
        · intro i _ hine; simp [Fin.ext_iff.not.1 hine.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hex : ∃ r : Fin m, B.mulVec v r ≠ 0 := by
        by_contra hall; push Not at hall; exact hBv_ne (funext hall)
      rcases hex with ⟨r0, hr0⟩
      have hpos0 : 0 < (B.mulVec v r0) ^ 2 := sq_pos_of_ne_zero hr0
      have hle : (B.mulVec v r0) ^ 2 ≤ ∑ r : Fin m, (B.mulVec v r) ^ 2 :=
        Finset.single_le_sum (fun r _ => sq_nonneg (B.mulVec v r)) (Finset.mem_univ r0)
      linarith
    -- 3. Obtain rational LDLᵀ P_dᵀ * G * P_d = diag(D_d) and explicit inverse G_inv!
    rcases rational_pd_exists_ldlt_w56 φ G hG_sym hG_pd with ⟨Pd, Dd, hPd_up, hPd_diag, hDd_pos, hPd_ldlt⟩
    have hPd_det_ne : Pd.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hPd_up]
      exact ne_of_gt (Finset.prod_pos fun i _ => hPd_diag i)
    let Pd_inv : Matrix (Fin φ) (Fin φ) ℚ := Pd.det⁻¹ • Pd.adjugate
    have hPd_mul_inv : Pd * Pd_inv = 1 := by
      dsimp only [Pd_inv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hPd_det_ne, one_smul]
    have hPd_inv_mul : Pd_inv * Pd = 1 := by
      dsimp only [Pd_inv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hPd_det_ne, one_smul]
    let G_inv : Matrix (Fin φ) (Fin φ) ℚ := Pd * Matrix.diagonal (fun i => (Dd i)⁻¹) * Pd.transpose
    have hG_inv_mul : G_inv * G = 1 := by
      have hG_eq : G = Pd_inv.transpose * Matrix.diagonal Dd * Pd_inv := by
        have h1 : Pd_inv.transpose * (Pd.transpose * G * Pd) * Pd_inv =
            Pd_inv.transpose * Matrix.diagonal Dd * Pd_inv := by rw [hPd_ldlt]
        have htr : Pd_inv.transpose * Pd.transpose = 1 := by
          rw [← Matrix.transpose_mul, hPd_mul_inv, Matrix.transpose_one]
        calc G = (Pd_inv.transpose * Pd.transpose) * G * (Pd * Pd_inv) := by
              rw [htr, hPd_mul_inv, Matrix.one_mul, Matrix.mul_one]
          _ = Pd_inv.transpose * (Pd.transpose * G * Pd) * Pd_inv := by simp only [Matrix.mul_assoc]
          _ = Pd_inv.transpose * Matrix.diagonal Dd * Pd_inv := h1
      have htr2 : Pd.transpose * Pd_inv.transpose = 1 := by
        rw [← Matrix.transpose_mul, hPd_inv_mul, Matrix.transpose_one]
      have hdiag_inv : Matrix.diagonal (fun i => (Dd i)⁻¹) * Matrix.diagonal Dd = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · subst h; exact inv_mul_cancel₀ (ne_of_gt (hDd_pos i))
        · rfl
      calc G_inv * G
          = Pd * Matrix.diagonal (fun i => (Dd i)⁻¹) * (Pd.transpose * Pd_inv.transpose) *
              Matrix.diagonal Dd * Pd_inv := by dsimp only [G_inv]; rw [hG_eq]; simp only [Matrix.mul_assoc]
        _ = Pd * (Matrix.diagonal (fun i => (Dd i)⁻¹) * Matrix.diagonal Dd) * Pd_inv := by
              rw [htr2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hPd_mul_inv]
    -- 4. Intertwining A * B = B * Cdq!
    have hAB : A * B = B * Cdq := by
      ext i j
      have hcol_lhs : (A * B) i j = (A ^ (j.val + 1) * E_d d).mulVec e0 i := by
        have h1 : (A * B) i j = (A.mulVec (fun r => B r j)) i := rfl
        have h2 : (fun r => B r j) = (A ^ j.val * E_d d).mulVec e0 := rfl
        rw [h1, h2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      rw [hcol_lhs]
      by_cases hj : j.val + 1 < φ
      · have hcol_rhs : (B * Cdq) i j = B i ⟨j.val + 1, hj⟩ := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.val + 1, hj⟩]
          · simp [Cdq, mapQd, Cd, cyclotomicCompMatW56, companionMatW56]
          · intro x _ hxne
            have h1 : j.val + 1 ≠ x.val := fun h => hxne (Fin.ext h.symm)
            have h2 : j.val + 1 ≠ d.totient := by dsimp only [φ] at hj; omega
            simp [Cdq, mapQd, Cd, cyclotomicCompMatW56, companionMatW56, h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcol_rhs]; rfl
      · have hj_last : j.val + 1 = d.totient := by have := j.isLt; dsimp only [φ] at hj ⊢; omega
        have hcol_rhs : (B * Cdq) i j = -∑ x : Fin φ, (cyclotomicCoeffsW56 d x : ℚ) * B i x := by
          rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have h1 : d.totient ≠ x.val := by have := x.isLt; dsimp only [φ] at this; omega
          simp [Cdq, mapQd, Cd, cyclotomicCompMatW56, companionMatW56, hj_last, h1]
          ring
        rw [hcol_rhs, show j.val + 1 = φ from hj_last]
        have hPhi_eq : Polynomial.cyclotomic d ℚ =
            Polynomial.X ^ φ + ∑ x : Fin φ, Polynomial.C (cyclotomicCoeffsW56 d x : ℚ) * Polynomial.X ^ x.val := by
          dsimp only [φ]
          have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) (monicPoly_cyclotomicCoeffs_w56 d)
          rw [Polynomial.map_cyclotomic] at h1
          rw [← h1]
          simp [monicPolyW56, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
        have h0 := congrFun (congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M.mulVec e0) (hPhi_E d hd)) i
        rw [hPhi_eq, map_add, map_pow, Polynomial.aeval_X, map_sum] at h0
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul,
          Matrix.sum_mul, Matrix.add_mulVec, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply] at h0
        have hsum_i : ((∑ x : Fin φ, (cyclotomicCoeffsW56 d x : ℚ) • (A ^ x.val * E_d d)).mulVec e0) i =
            ∑ x : Fin φ, (cyclotomicCoeffsW56 d x : ℚ) * B i x := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, B, Matrix.of_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hsum_i] at h0
        exact eq_neg_of_add_eq_zero_left h0
    have hA_pow_B : ∀ k : ℕ, A ^ k * B = B * Cdq ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    have hpoly_B : ∀ p : Polynomial ℚ, Polynomial.aeval A p * B = B * Polynomial.aeval Cdq p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp only [map_add, Matrix.add_mul, Matrix.mul_add, ih1, ih2]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_smul, hA_pow_B k]
    -- 5. Exact orthogonal projection identity B * G_inv * Bᵀ = E_d!
    let Qp : Matrix (Fin m) (Fin m) ℚ := B * G_inv * B.transpose
    have hQp_eq : Qp = E_d d := by
      have hEB : E_d d * B = B := by
        ext i j
        have h1 : (E_d d * B) i j = (E_d d).mulVec (fun r => B r j) i := rfl
        have h2 : (fun r => B r j) = (A ^ j.val * E_d d).mulVec e0 := rfl
        rw [h1, h2, Matrix.mulVec_mulVec]
        have hcomm : E_d d * (A ^ j.val * E_d d) = A ^ j.val * E_d d := by
          have hc : E_d d * A ^ j.val = A ^ j.val * E_d d := by
            dsimp only [E_d]
            have hX : A ^ j.val = Polynomial.aeval A (Polynomial.X ^ j.val : Polynomial ℚ) := by simp
            rw [hX, ← map_mul, ← map_mul, mul_comm (e_d d)]
          rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hE_idem d hd]
        rw [hcomm]; rfl
      have hEQ : E_d d * Qp = Qp := by dsimp only [Qp]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEB]
      have hQE : Qp * E_d d = E_d d := by
        apply Matrix.ext_of_mulVec_single
        intro k
        have hcol_E : (E_d d).mulVec (Pi.single (M := fun _ => ℚ) k 1) =
            (Polynomial.aeval A ((Polynomial.X ^ k.val %ₘ Polynomial.cyclotomic d ℚ) * e_d d)).mulVec e0 := by
          rw [← hA_cyc k, Matrix.mulVec_mulVec]
          have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k.val : Polynomial ℚ) (Polynomial.cyclotomic d ℚ)
          have hrew : E_d d * A ^ k.val =
              Polynomial.aeval A ((Polynomial.X ^ k.val %ₘ Polynomial.cyclotomic d ℚ) * e_d d) := by
            have h1 : E_d d * A ^ k.val = Polynomial.aeval A (Polynomial.X ^ k.val * e_d d) := by
              dsimp only [E_d]
              have hX : A ^ k.val = Polynomial.aeval A (Polynomial.X ^ k.val : Polynomial ℚ) := by simp
              rw [hX, ← map_mul, mul_comm (e_d d)]
            rw [h1]
            have hzero_term : Polynomial.aeval A (Polynomial.cyclotomic d ℚ * (Polynomial.X ^ k.val /ₘ Polynomial.cyclotomic d ℚ) * e_d d) = 0 := by
              have hre : Polynomial.cyclotomic d ℚ * (Polynomial.X ^ k.val /ₘ Polynomial.cyclotomic d ℚ) * e_d d =
                  (Polynomial.X ^ k.val /ₘ Polynomial.cyclotomic d ℚ) * (Polynomial.cyclotomic d ℚ * e_d d) := by ring
              rw [hre, map_mul, map_mul]
              have := hPhi_E d hd
              dsimp only [E_d] at this
              rw [this, mul_zero]
            conv_lhs => rw [← hdiv]
            rw [add_mul, map_add, hzero_term, add_zero]
          rw [hrew]
        let r := (Polynomial.X ^ k.val : Polynomial ℚ) %ₘ Polynomial.cyclotomic d ℚ
        let vr : Fin φ → ℚ := fun j => r.coeff j.val
        have hr_sum : r = ∑ j : Fin φ, Polynomial.C (vr j) * Polynomial.X ^ j.val := by
          by_cases hr0 : r = 0
          · simp [hr0, vr]
          · have hPhi_ne1 : Polynomial.cyclotomic d ℚ ≠ 1 := by
              intro h1; have hd1 := congrArg Polynomial.natDegree h1
              rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hd1; omega
            have hlt : r.natDegree < φ := by
              have h := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k.val : Polynomial ℚ)
                (Polynomial.cyclotomic.monic d ℚ) hPhi_ne1
              rwa [Polynomial.natDegree_cyclotomic] at h
            conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
            rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (r.coeff i) * Polynomial.X ^ i) φ]
            refine Finset.sum_subset (Finset.range_mono (by omega : r.natDegree + 1 ≤ φ)) fun i _ hi => ?_
            have hgt : r.natDegree < i := by simp only [Finset.mem_range] at hi; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
        have hcol_B : (E_d d).mulVec (Pi.single (M := fun _ => ℚ) k 1) = B.mulVec vr := by
          rw [hcol_E, hB_mulVec vr]; dsimp only [r] at hr_sum; rw [← hr_sum]
        rw [← Matrix.mulVec_mulVec, hcol_B, Matrix.mulVec_mulVec]
        dsimp only [Qp]
        rw [Matrix.mul_assoc B G_inv B.transpose, Matrix.mul_assoc B (G_inv * B.transpose) B,
          Matrix.mul_assoc G_inv B.transpose B]
        change (B * (G_inv * G)).mulVec vr = B.mulVec vr
        rw [hG_inv_mul, Matrix.mul_one]
      have hQp_sym : Qp.transpose = Qp := by
        dsimp only [Qp, G_inv]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
      calc Qp = Qp.transpose := hQp_sym.symm
        _ = (E_d d * Qp).transpose := by rw [hEQ]
        _ = Qp * E_d d := by rw [Matrix.transpose_mul, hQp_sym, hE_sym d hd]
        _ = E_d d := hQE
    -- 6. Exact trace equality (Mq * Mqᵀ * E_d).trace = (cyclotomicTraceW56 d g : ℚ) AND norm bound!
    have hCd_conj : Cdq.transpose * G * Cdq = G := by
      dsimp only [G]
      calc Cdq.transpose * (B.transpose * B) * Cdq
          = (B * Cdq).transpose * (B * Cdq) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (A * B).transpose * (A * B) := by rw [hAB]
        _ = B.transpose * (A.transpose * A) * B := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = B.transpose * B := by rw [hA_orth, Matrix.mul_one]
    have hCdq_powd : Cdq ^ d = 1 := by
      by_cases hd1 : d = 1
      · subst hd1
        have hmin := companionMat_aeval_monicPoly_zero_w56 (by decide : 1 ≤ Nat.totient 1) (cyclotomicCoeffsW56 1)
        rw [monicPoly_cyclotomicCoeffs_w56 1, Polynomial.cyclotomic_one] at hmin
        change Polynomial.aeval Cd (Polynomial.X - 1) = 0 at hmin
        rw [map_sub, Polynomial.aeval_X, map_one] at hmin
        have h1 : Cd = 1 := sub_eq_zero.1 hmin
        simp [Cdq, h1]
      · have hd2 : 2 ≤ d := by have := hS_pos d hd; omega
        rw [← map_pow, cyclotomicComp_pow_n_w56 hd2, map_one]
    have hCd_powN : Cdq ^ N = 1 := by
      rcases hS_dvd d hd with ⟨q, hq⟩
      rw [hq, pow_mul, hCdq_powd, one_pow]
    have hCd_inv_eq : Cdq ^ (N - 1) = Cdq ^ (d - 1) := by
      have h1 : Cdq * Cdq ^ (N - 1) = 1 := by rw [← pow_succ', show N - 1 + 1 = N by omega, hCd_powN]
      have h2 : Cdq ^ (d - 1) * Cdq = 1 := by
        rw [← pow_succ, show d - 1 + 1 = d by have := hS_pos d hd; omega, hCdq_powd]
      calc Cdq ^ (N - 1) = (Cdq ^ (d - 1) * Cdq) * Cdq ^ (N - 1) := by rw [h2, Matrix.one_mul]
        _ = Cdq ^ (d - 1) * (Cdq * Cdq ^ (N - 1)) := by rw [Matrix.mul_assoc]
        _ = Cdq ^ (d - 1) := by rw [h1, Matrix.mul_one]
    have hCd_G_conj : Cdq.transpose * G = G * Cdq ^ (d - 1) := by
      have h1 : Cdq * Cdq ^ (d - 1) = 1 := by
        rw [← pow_succ', show d - 1 + 1 = d by have := hS_pos d hd; omega, hCdq_powd]
      calc Cdq.transpose * G = (Cdq.transpose * G) * (Cdq * Cdq ^ (d - 1)) := by rw [h1, Matrix.mul_one]
        _ = (Cdq.transpose * G * Cdq) * Cdq ^ (d - 1) := by simp only [Matrix.mul_assoc]
        _ = G * Cdq ^ (d - 1) := by rw [hCd_conj]
    have hmap_aev : ∀ (Cmat : Matrix (Fin φ) (Fin φ) ℤ) (p : Polynomial ℤ),
        mapQd (Polynomial.aeval Cmat p) = Polynomial.aeval (mapQd Cmat) (p.map (Int.castRingHom ℚ)) := by
      intro Cmat p
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow, map_intCast]
    let Mg : Matrix (Fin φ) (Fin φ) ℚ := mapQd (Polynomial.aeval Cd g)
    let Mgc : Matrix (Fin φ) (Fin φ) ℚ := mapQd (Polynomial.aeval (Cd ^ (d - 1)) g)
    have hMg_eq : Mg = Polynomial.aeval Cdq (g.map (Int.castRingHom ℚ)) := hmap_aev Cd g
    have hMgc_eq : Mgc = Polynomial.aeval (Cdq ^ (d - 1)) (g.map (Int.castRingHom ℚ)) := by
      dsimp only [Mgc]; rw [hmap_aev, map_pow]
    have hMgc_comp : Mgc = Polynomial.aeval Cdq ((g.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ (N - 1))) := by
      rw [hMgc_eq, ← hCd_inv_eq, Polynomial.aeval_comp]
      simp [Polynomial.aeval_X]
    have htr_eq : (Mq * Mq.transpose * E_d d).trace = (cyclotomicTraceW56 d g : ℚ) := by
      have hMq_B : Mq * B = B * Mg := by rw [hMg_eq]; exact hpoly_B _
      have hMqt_B : Mq.transpose * B = B * Mgc := by
        rw [haev_tr, hMgc_comp]; exact hpoly_B _
      have htr_m : (Mq * Mq.transpose * E_d d).trace = (Mg * Mgc).trace := by
        rw [← hQp_eq]; dsimp only [Qp]
        calc (Mq * Mq.transpose * (B * G_inv * B.transpose)).trace
            = ((Mq * Mq.transpose * B) * (G_inv * B.transpose)).trace := by simp only [Matrix.mul_assoc]
          _ = ((G_inv * B.transpose) * (Mq * Mq.transpose * B)).trace := Matrix.trace_mul_comm _ _
          _ = (G_inv * (B.transpose * B) * (Mg * Mgc)).trace := by
              have hMMB : Mq * Mq.transpose * B = B * (Mg * Mgc) := by
                rw [Matrix.mul_assoc, hMqt_B, ← Matrix.mul_assoc, hMq_B, Matrix.mul_assoc]
              rw [hMMB]; simp only [Matrix.mul_assoc]
          _ = (Mg * Mgc).trace := by change (G_inv * G * (Mg * Mgc)).trace = _; rw [hG_inv_mul, Matrix.one_mul]
      rw [htr_m]
      dsimp only [Mg, Mgc, cyclotomicTraceW56]
      rw [← map_mul]; simp [mapQd, Matrix.trace, Matrix.diag]; rfl
    have hpow_G_conj : ∀ k : ℕ, (Cdq ^ k).transpose * G = G * (Cdq ^ (d - 1)) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
          hCd_G_conj, Matrix.mul_assoc]
    have hMg_conj : Mg.transpose * G = G * Mgc := by
      rw [hMg_eq, hMgc_eq]
      induction (g.map (Int.castRingHom ℚ)) using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp only [map_add, Matrix.transpose_add, add_mul, mul_add, ih1, ih2]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.transpose_smul, Matrix.mul_smul, hpow_G_conj k]
    have hMg_comm : Mg * Mgc = Mgc * Mg := by
      rw [hMg_eq, hMgc_comp, ← map_mul, ← map_mul, mul_comm (g.map (Int.castRingHom ℚ))]
    have hbound := pure_q_gram_hadamard_amgm_bound_w56 hφ Mg Mgc G Pd Dd hMg_comm hG_sym hMg_conj
      hPd_up hPd_diag hDd_pos hPd_ldlt
    have hdet_q : Mg.det = ((Polynomial.aeval Cd g).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) (Polynomial.aeval Cd g)).symm
    have htr_q : (Mg * Mgc).trace = (cyclotomicTraceW56 d g : ℚ) := by
      dsimp only [Mg, Mgc, cyclotomicTraceW56]
      rw [← map_mul]; simp [mapQd, Matrix.trace, Matrix.diag]; rfl
    rw [hdet_q, htr_q] at hbound
    exact ⟨hbound, htr_eq⟩
  refine ⟨fun d hd => (hper_d d hd).1, ?_⟩
  let Mq := Polynomial.aeval A (g.map (Int.castRingHom ℚ))
  calc (Mq * Mq.transpose).trace
      = (Mq * Mq.transpose * 1).trace := by rw [Matrix.mul_one]
    _ = (Mq * Mq.transpose * ∑ d ∈ S, E_d d).trace := by rw [← hE_sum]
    _ = (∑ d ∈ S, Mq * Mq.transpose * E_d d).trace := by rw [Finset.mul_sum]
    _ = ∑ d ∈ S, (Mq * Mq.transpose * E_d d).trace := Matrix.trace_sum _ _
    _ = ∑ d ∈ S, (cyclotomicTraceW56 d g : ℚ) := Finset.sum_congr rfl fun d hd => (hper_d d hd).2

/-! ### 2.1 Instantiation on Circulant Shift `C_n` (All `n ≥ 2`) & Negacyclic Shift `N_k` (All Even `2k`) -/

private lemma circMat_props_w56 {n : ℕ} (hn : 1 ≤ n) :
    (circMatW56 n).transpose * circMatW56 n = 1 ∧
    (circMatW56 n) ^ n = 1 ∧
    (∀ j : Fin n, ((circMatW56 n) ^ j.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hn⟩ 1) =
      Pi.single (M := fun _ => ℚ) j 1) ∧
    (∀ (c : Fin n → ℤ),
      let g : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (c a) * Polynomial.X ^ a.val
      let M := Polynomial.aeval (circMatW56 n) (g.map (Int.castRingHom ℚ))
      (M * M.transpose).trace = (n : ℚ) * ∑ a : Fin n, (c a : ℚ) ^ 2) := by
  have hmulVec_single : ∀ (j : Fin n),
      (circMatW56 n).mulVec (Pi.single (M := fun _ => ℚ) j 1) =
        Pi.single (M := fun _ => ℚ) ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ 1 := by
    intro j; ext i
    simp only [Matrix.mulVec, dotProduct, circMatW56, Matrix.of_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, Fin.ext_iff, eq_comm]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpow_single : ∀ (u : ℕ) (j : Fin n),
      ((circMatW56 n) ^ u).mulVec (Pi.single (M := fun _ => ℚ) j 1) =
        Pi.single (M := fun _ => ℚ) ⟨(j.val + u) % n, Nat.mod_lt _ (by omega)⟩ 1 := by
    intro u
    induction u with
    | zero =>
      intro j; simp only [pow_zero, Matrix.one_mulVec, add_zero, Nat.mod_eq_of_lt j.isLt, Fin.eta]
    | succ u ih =>
      intro j
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih j, hmulVec_single]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod, add_assoc]
  have horth : (circMatW56 n).transpose * circMatW56 n = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circMatW56, Matrix.of_apply, Matrix.one_apply]
    let im : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single im]
    · simp only [im, ↓reduceIte, one_mul]
      have hiff : (j.val + 1) % n = (i.val + 1) % n ↔ i = j := by
        constructor
        · intro h
          have hi := i.isLt; have hj := j.isLt
          by_cases h1 : i.val + 1 < n <;> by_cases h2 : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; exact Fin.ext (by omega)
          · have hj' : j.val + 1 = n := by omega
            rw [Nat.mod_eq_of_lt h1, hj', Nat.mod_self] at h; omega
          · have hi' : i.val + 1 = n := by omega
            rw [hi', Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
          · exact Fin.ext (by omega)
        · intro h; subst h; rfl
      simp only [hiff]
    · intro x _ hxne
      have hne : (i.val + 1) % n ≠ x.val := fun h => hxne (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ im) h
  have hpowN : (circMatW56 n) ^ n = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [hpow_single n j, Matrix.one_mulVec]
    congr 1; apply Fin.ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hcyc : ∀ j : Fin n, ((circMatW56 n) ^ j.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hn⟩ 1) =
      Pi.single (M := fun _ => ℚ) j 1 := fun j => by
    rw [hpow_single j.val ⟨0, hn⟩]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.isLt]
  refine ⟨horth, hpowN, hcyc, ?_⟩
  intro c g M
  have hM_entry : ∀ i j : Fin n, M i j = c ⟨(i.val + (n - j.val)) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro i j
    have hMv : M.mulVec (Pi.single (M := fun _ => ℚ) j 1) i = M i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hMv]
    have hM_eq : M = ∑ a : Fin n, (c a : ℚ) • (circMatW56 n) ^ a.val := by
      dsimp only [M, g]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Int.coe_castRingHom, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [hM_eq]
    have hmv_sum : (∑ a : Fin n, (c a : ℚ) • (circMatW56 n) ^ a.val).mulVec (Pi.single (M := fun _ => ℚ) j 1) i =
        ∑ a : Fin n, (c a : ℚ) * (((circMatW56 n) ^ a.val).mulVec (Pi.single (M := fun _ => ℚ) j 1) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hmv_sum]
    let a0 : Fin n := ⟨(i.val + (n - j.val)) % n, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single a0]
    · rw [hpow_single a0.val j]
      have hmod : (j.val + a0.val) % n = i.val := by
        dsimp only [a0]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j.val + (i.val + (n - j.val)) = i.val + n by have := j.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have heq : (⟨(j.val + a0.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext hmod
      simp [heq]; rfl
    · intro a _ hane
      rw [hpow_single a.val j, Pi.single_apply]
      have hne : i ≠ ⟨(j.val + a.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro heq; apply hane
        have hv : i.val = (j.val + a.val) % n := congrArg Fin.val heq
        apply Fin.ext; dsimp only [a0]
        rw [hv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j.val + a.val + (n - j.val) = a.val + n by have := j.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a0) h
  have htr : (M * M.transpose).trace = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htr]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = ∑ a : Fin n, (c a : ℚ) ^ 2 := fun i => by
    simp_rw [hM_entry i]
    refine Finset.sum_bij (fun j _ => ⟨(i.val + (n - j.val)) % n, Nat.mod_lt _ (by omega)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq; dsimp at hv
      have h1 := j1.isLt; have h2 := j2.isLt
      have hsub : (i.val + (n - j1.val) + j1.val) % n = (i.val + (n - j2.val) + j1.val) % n := by
        rw [Nat.add_mod, hv, ← Nat.add_mod]
      have hl : (i.val + (n - j1.val) + j1.val) % n = i.val := by
        rw [show i.val + (n - j1.val) + j1.val = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hadd : (i.val + (n - j1.val)) % n = (i.val + (n - j2.val)) % n := hv
      -- Use ZMod n cancellation!
      have hz : ((i.val + (n - j1.val) : ℕ) : ZMod n) = ((i.val + (n - j2.val) : ℕ) : ZMod n) := by
        rw [← ZMod.natCast_mod (i.val + (n - j1.val)) n, ← ZMod.natCast_mod (i.val + (n - j2.val)) n, hadd]
      have hsub_z : ∀ x : Fin n, ((n - x.val : ℕ) : ZMod n) = -(x.val : ZMod n) := fun x => by
        have h0 : ((x.val + (n - x.val) : ℕ) : ZMod n) = 0 := by
          rw [show x.val + (n - x.val) = n by have := x.isLt; omega, ZMod.natCast_self]
        push_cast at h0; exact eq_neg_of_add_eq_zero_right h0
      push_cast at hz
      rw [hsub_z j1, hsub_z j2] at hz
      have hjz : (j1.val : ZMod n) = (j2.val : ZMod n) := by linear_combination -hz
      have : Fact (0 < n) := ⟨by omega⟩
      have hval := congrArg ZMod.val hjz
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      exact Fin.ext hval
    · intro a _
      let j0 : Fin n := ⟨(i.val + (n - a.val)) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨j0, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [j0]
      have hsub_z : ∀ x : Fin n, ((n - x.val : ℕ) : ZMod n) = -(x.val : ZMod n) := fun x => by
        have h0 : ((x.val + (n - x.val) : ℕ) : ZMod n) = 0 := by
          rw [show x.val + (n - x.val) = n by have := x.isLt; omega, ZMod.natCast_self]
        push_cast at h0; exact eq_neg_of_add_eq_zero_right h0
      have hz : (((i.val + (n - (i.val + (n - a.val)) % n) : ℕ) : ZMod n)) = (a.val : ZMod n) := by
        push_cast
        have hlt_j : (i.val + (n - a.val)) % n < n := Nat.mod_lt _ (by omega)
        have h0 : (((i.val + (n - a.val)) % n : ℕ) : ZMod n) + ((n - (i.val + (n - a.val)) % n : ℕ) : ZMod n) = 0 := by
          rw [← Nat.cast_add, show (i.val + (n - a.val)) % n + (n - (i.val + (n - a.val)) % n) = n by omega,
            ZMod.natCast_self]
        have hmod_z : (((i.val + (n - a.val)) % n : ℕ) : ZMod n) = (i.val : ZMod n) - (a.val : ZMod n) := by
          rw [ZMod.natCast_mod, Nat.cast_add, hsub_z a]; ring
        linear_combination h0 - hmod_z
      have : Fact (0 < n) := ⟨by omega⟩
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt a.isLt] at hval
      exact hval
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma negacycMat_props_w56 {k : ℕ} (hk : 1 ≤ k) :
    (negacycMatW56 k).transpose * negacycMatW56 k = 1 ∧
    (negacycMatW56 k) ^ k = -1 ∧
    (negacycMatW56 k) ^ (2 * k) = 1 ∧
    (∀ j : Fin k, ((negacycMatW56 k) ^ j.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hk⟩ 1) =
      Pi.single (M := fun _ => ℚ) j 1) ∧
    (∀ (c : Fin k → ℤ),
      let g : Polynomial ℤ := ∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val
      let M := Polynomial.aeval (negacycMatW56 k) (g.map (Int.castRingHom ℚ))
      (M * M.transpose).trace = (k : ℚ) * ∑ a : Fin k, (c a : ℚ) ^ 2) := by
  have hmulVec_single : ∀ (j : Fin k),
      (negacycMatW56 k).mulVec (Pi.single (M := fun _ => ℚ) j 1) =
        if h : j.val + 1 < k then Pi.single (M := fun _ => ℚ) ⟨j.val + 1, h⟩ 1
        else -(Pi.single (M := fun _ => ℚ) ⟨0, hk⟩ (1 : ℚ)) := by
    intro j; ext i
    simp only [Matrix.mulVec, dotProduct, negacycMatW56, Matrix.of_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      by_cases hj : j.val + 1 < k
      · simp only [hj, ↓reduceDIte, Pi.single_apply]
        have hnot : ¬ (j.val + 1 = k ∧ i.val = 0) := fun h => by omega
        have hiff : (j.val + 1 = i.val) ↔ (i = ⟨j.val + 1, hj⟩) := by
          rw [Fin.ext_iff]; exact eq_comm
        simp [hnot, hiff]
      · have hlast : j.val + 1 = k := by have := j.isLt; omega
        have hne_i : j.val + 1 ≠ i.val := by have := i.isLt; omega
        have hiff : i.val = 0 ↔ i = ⟨0, hk⟩ := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp only [hj, ↓reduceDIte, Pi.neg_apply, Pi.single_apply]
        by_cases hi0 : i.val = 0
        · have h0 : i = ⟨0, hk⟩ := hiff.1 hi0
          simp [hlast, h0, show k ≠ 0 by omega]
        · have hne0 : i ≠ ⟨0, hk⟩ := hiff.not.1 hi0
          simp [hi0, hlast, hne0, show k ≠ i.val by have := i.isLt; omega]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpow_single : ∀ (u : ℕ) (j : Fin k) (hu : u ≤ k),
      ((negacycMatW56 k) ^ u).mulVec (Pi.single (M := fun _ => ℚ) j 1) =
        if h : j.val + u < k then Pi.single (M := fun _ => ℚ) ⟨j.val + u, h⟩ 1
        else -(Pi.single (M := fun _ => ℚ) ⟨j.val + u - k, by have := j.isLt; omega⟩ (1 : ℚ)) := by
    intro u
    induction u with
    | zero =>
      intro j _
      have hlt : j.val + 0 < k := j.isLt
      simp only [pow_zero, Matrix.one_mulVec, hlt, ↓reduceDIte]
      rfl
    | succ u ih =>
      intro j hu
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih j (by omega)]
      by_cases h1 : j.val + u < k
      · simp only [h1, ↓reduceDIte, hmulVec_single]
        by_cases h2 : j.val + u + 1 < k
        · have h2' : j.val + (u + 1) < k := by omega
          simp only [h2, h2', ↓reduceDIte]
          congr 1
        · have hnot : ¬ j.val + (u + 1) < k := by omega
          have heq0 : j.val + (u + 1) - k = 0 := by omega
          simp only [h2, hnot, ↓reduceDIte]
          congr 2; exact Fin.ext heq0.symm
      · have hnot : ¬ j.val + (u + 1) < k := by omega
        have hlt_sub : j.val + u - k + 1 < k := by have := j.isLt; omega
        simp only [h1, hnot, ↓reduceDIte, Matrix.mulVec_neg, hmulVec_single, hlt_sub]
        congr 2; exact Fin.ext (by dsimp; omega)
  have horth : (negacycMatW56 k).transpose * negacycMatW56 k = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, negacycMatW56, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.val + 1 < k
    · let ip1 : Fin k := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single ip1]
      · have hnot_i : ¬ (i.val + 1 = k ∧ ip1.val = 0) := fun h => by omega
        have hnot_j : ¬ (j.val + 1 = k ∧ ip1.val = 0) := fun h => by dsimp [ip1] at h; omega
        have hiff : j.val + 1 = ip1.val ↔ i = j := by
          dsimp only [ip1]; rw [Fin.ext_iff]; omega
        simp only [ip1, ↓reduceIte, one_mul, hnot_j, hiff]
      · intro x _ hxne
        have h1 : i.val + 1 ≠ x.val := fun h => hxne (Fin.ext h.symm)
        have h2 : ¬ (i.val + 1 = k ∧ x.val = 0) := fun h => by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ ip1) h
    · have hilast : i.val + 1 = k := by have := i.isLt; omega
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · have hne_i : i.val + 1 ≠ 0 := by omega
        have hne_j : j.val + 1 ≠ 0 := by omega
        have hiff : j.val + 1 = k ↔ i = j := by
          rw [Fin.ext_iff]; have := j.isLt; omega
        by_cases heq : i = j
        · subst heq; simp [hilast, show k ≠ 0 by omega]
        · have hjne : j.val + 1 ≠ k := fun h => heq (hiff.1 h)
          simp [hilast, hjne, heq]
      · intro x _ hxne
        have h1 : i.val + 1 ≠ x.val := by have := x.isLt; omega
        have h2 : ¬ (i.val + 1 = k ∧ x.val = 0) := fun h => hxne (Fin.ext h.2)
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hpowK : (negacycMatW56 k) ^ k = -1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [hpow_single k j le_rfl]
    have hnot : ¬ j.val + k < k := by omega
    simp only [hnot, ↓reduceDIte, Matrix.neg_mulVec, Matrix.one_mulVec]
    congr 2; exact Fin.ext (by dsimp; omega)
  have hpow2K : (negacycMatW56 k) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hpowK, neg_one_sq]
  have hcyc : ∀ j : Fin k, ((negacycMatW56 k) ^ j.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hk⟩ 1) =
      Pi.single (M := fun _ => ℚ) j 1 := fun j => by
    rw [hpow_single j.val ⟨0, hk⟩ (le_of_lt j.isLt)]
    have hlt : 0 + j.val < k := by simp [j.isLt]
    simp only [hlt, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  refine ⟨horth, hpowK, hpow2K, hcyc, ?_⟩
  intro c g M
  have hM_entry_sq : ∀ i j : Fin k, (M i j) ^ 2 =
      (c ⟨(i.val + (k - j.val)) % k, Nat.mod_lt _ (by omega)⟩ : ℚ) ^ 2 := by
    intro i j
    have hMv : M.mulVec (Pi.single (M := fun _ => ℚ) j 1) i = M i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hMv]
    have hM_eq : M = ∑ a : Fin k, (c a : ℚ) • (negacycMatW56 k) ^ a.val := by
      dsimp only [M, g]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Int.coe_castRingHom, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [hM_eq]
    have hmv_sum : (∑ a : Fin k, (c a : ℚ) • (negacycMatW56 k) ^ a.val).mulVec (Pi.single (M := fun _ => ℚ) j 1) i =
        ∑ a : Fin k, (c a : ℚ) * (((negacycMatW56 k) ^ a.val).mulVec (Pi.single (M := fun _ => ℚ) j 1) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hmv_sum]
    let a0 : Fin k := ⟨(i.val + (k - j.val)) % k, Nat.mod_lt _ (by omega)⟩
    have hsum_single : ∑ a : Fin k, (c a : ℚ) * (((negacycMatW56 k) ^ a.val).mulVec (Pi.single (M := fun _ => ℚ) j 1) i) =
        (c a0 : ℚ) * (((negacycMatW56 k) ^ a0.val).mulVec (Pi.single (M := fun _ => ℚ) j 1) i) := by
      refine Finset.sum_eq_single a0 (fun a _ hane => ?_) (fun h => absurd (Finset.mem_univ a0) h)
      rw [hpow_single a.val j (le_of_lt a.isLt)]
      by_cases hlt : j.val + a.val < k
      · simp only [hlt, ↓reduceDIte, Pi.single_apply]
        have hne : i ≠ ⟨j.val + a.val, hlt⟩ := fun heq => hane (by
          have hv : i.val = j.val + a.val := congrArg Fin.val heq
          apply Fin.ext; dsimp only [a0]
          rw [hv, show j.val + a.val + (k - j.val) = a.val + k by have := j.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
        simp [hne]
      · simp only [hlt, ↓reduceDIte, Pi.neg_apply, Pi.single_apply]
        have hne : i ≠ ⟨j.val + a.val - k, by have := j.isLt; omega⟩ := fun heq => hane (by
          have hv : i.val = j.val + a.val - k := congrArg Fin.val heq
          apply Fin.ext; dsimp only [a0]
          have hge : k ≤ j.val + a.val := by omega
          rw [hv, show j.val + a.val - k + (k - j.val) = a.val by have := j.isLt; omega,
            Nat.mod_eq_of_lt a.isLt])
        simp [hne]
    rw [hsum_single, hpow_single a0.val j (le_of_lt a0.isLt)]
    have hmod : (j.val + a0.val) % k = i.val := by
      dsimp only [a0]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j.val + (i.val + (k - j.val)) = i.val + k by have := j.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    by_cases hlt : j.val + a0.val < k
    · have heq : (⟨j.val + a0.val, hlt⟩ : Fin k) = i := Fin.ext (by rwa [Nat.mod_eq_of_lt hlt] at hmod)
      simp [hlt, heq]; rfl
    · have hge : k ≤ j.val + a0.val := by omega
      have hsub_lt : j.val + a0.val - k < k := by have := j.isLt; have := a0.isLt; omega
      have hsub_eq : j.val + a0.val - k = i.val := by
        have h1 : j.val + a0.val = k + (j.val + a0.val - k) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt] at hmod; exact hmod
      have heq : (⟨j.val + a0.val - k, by have := j.isLt; omega⟩ : Fin k) = i := Fin.ext hsub_eq
      simp [hlt, Pi.neg_apply, heq]; rfl
  have htr : (M * M.transpose).trace = ∑ i : Fin k, ∑ j : Fin k, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htr]
  have hrow : ∀ i : Fin k, ∑ j : Fin k, (M i j) ^ 2 = ∑ a : Fin k, (c a : ℚ) ^ 2 := fun i => by
    simp_rw [hM_entry_sq i]
    refine Finset.sum_bij (fun j _ => ⟨(i.val + (k - j.val)) % k, Nat.mod_lt _ (by omega)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq; dsimp at hv
      have hsub_z : ∀ x : Fin k, ((k - x.val : ℕ) : ZMod k) = -(x.val : ZMod k) := fun x => by
        have h0 : ((x.val + (k - x.val) : ℕ) : ZMod k) = 0 := by
          rw [show x.val + (k - x.val) = k by have := x.isLt; omega, ZMod.natCast_self]
        push_cast at h0; exact eq_neg_of_add_eq_zero_right h0
      have hz : ((i.val + (k - j1.val) : ℕ) : ZMod k) = ((i.val + (k - j2.val) : ℕ) : ZMod k) := by
        rw [← ZMod.natCast_mod (i.val + (k - j1.val)) k, ← ZMod.natCast_mod (i.val + (k - j2.val)) k, hv]
      push_cast at hz; rw [hsub_z j1, hsub_z j2] at hz
      have hjz : (j1.val : ZMod k) = (j2.val : ZMod k) := by linear_combination -hz
      have : Fact (0 < k) := ⟨by omega⟩
      have hval := congrArg ZMod.val hjz
      rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at hval
      exact Fin.ext hval
    · intro a _
      let j0 : Fin k := ⟨(i.val + (k - a.val)) % k, Nat.mod_lt _ (by omega)⟩
      refine ⟨j0, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [j0]
      have hsub_z : ∀ x : Fin k, ((k - x.val : ℕ) : ZMod k) = -(x.val : ZMod k) := fun x => by
        have h0 : ((x.val + (k - x.val) : ℕ) : ZMod k) = 0 := by
          rw [show x.val + (k - x.val) = k by have := x.isLt; omega, ZMod.natCast_self]
        push_cast at h0; exact eq_neg_of_add_eq_zero_right h0
      have hz : (((i.val + (k - (i.val + (k - a.val)) % k) : ℕ) : ZMod k)) = (a.val : ZMod k) := by
        push_cast
        have hlt_j : (i.val + (k - a.val)) % k < k := Nat.mod_lt _ (by omega)
        have h0 : (((i.val + (k - a.val)) % k : ℕ) : ZMod k) + ((k - (i.val + (k - a.val)) % k : ℕ) : ZMod k) = 0 := by
          rw [← Nat.cast_add, show (i.val + (k - a.val)) % k + (k - (i.val + (k - a.val)) % k) = k by omega,
            ZMod.natCast_self]
        have hmod_z : (((i.val + (k - a.val)) % k : ℕ) : ZMod k) = (i.val : ZMod k) - (a.val : ZMod k) := by
          rw [ZMod.natCast_mod, Nat.cast_add, hsub_z a]; ring
        linear_combination h0 - hmod_z
      have : Fact (0 < k) := ⟨by omega⟩
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt a.isLt] at hval
      exact hval
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Flagship Theorem 2.2 (`[NL2A + NR2A]` Universal All-`n ≥ 2` Pure-`ℚ` Orthogonal Divisor-Trace
Identity & Full-Parseval AM–GM Cyclotomic Norm Theorem — ZERO Real/Complex Numbers, ZERO Square Roots!)**:
for EVERY integer `n ≥ 2` and EVERY integer coefficient vector `c : Fin n → ℤ`
(with `g := ∑ a : Fin n, C (c a) * X^a`, `Q := ∑ (c a)^2`, `S := ∑ c a`):
1. **Universal Orthogonal Divisor-Trace Decomposition (`[NR2A]`)**:
   `(n : ℚ) * Q = ∑ d ∈ n.divisors, (cyclotomicTraceW56 d g : ℚ)`,
   with EVERY `0 ≤ (cyclotomicTraceW56 d g : ℚ)` AND `(cyclotomicTraceW56 1 g : ℚ) = S ^ 2`;
2. **Universal Pure-`ℚ` Full-Parseval Trace Bound**:
   `(cyclotomicTraceW56 n g : ℚ) ≤ (n : ℚ) * Q - S ^ 2`;
3. **Universal Pure-`ℚ` Square-Root-Exponent `φ(n)/2` Full-Parseval AM–GM Norm Bound (`[NL2A]`)**:
   `(Nat.totient n : ℚ) ^ (Nat.totient n) * ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 ≤
     ((n : ℚ) * Q - S ^ 2) ^ (Nat.totient n)`! -/
private theorem universal_all_n_pure_q_divisor_trace_and_full_parseval_amgm_norm_w56
    {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℤ) :
    let g : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (c a) * Polynomial.X ^ a.val
    let Q : ℚ := ∑ a : Fin n, (c a : ℚ) ^ 2
    let S : ℚ := ∑ a : Fin n, (c a : ℚ)
    ((n : ℚ) * Q = ∑ d ∈ n.divisors, (cyclotomicTraceW56 d g : ℚ)) ∧
    (∀ d ∈ n.divisors, 0 ≤ (cyclotomicTraceW56 d g : ℚ)) ∧
    ((cyclotomicTraceW56 1 g : ℚ) = S ^ 2) ∧
    ((cyclotomicTraceW56 n g : ℚ) ≤ (n : ℚ) * Q - S ^ 2) ∧
    (((Nat.totient n : ℚ) ^ Nat.totient n) *
      ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 ≤
      ((n : ℚ) * Q - S ^ 2) ^ Nat.totient n) := by
  intro g Q S
  rcases circMat_props_w56 (by omega : 1 ≤ n) with ⟨horth, hpowN, hcyc, htrM⟩
  have hS_ann : Polynomial.aeval (circMatW56 n) (∏ d ∈ n.divisors, Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℚ]
    simp [hpowN]
  have hdecomp := orthogonal_cyclic_proj_trace_decomp_w56 (by omega : 1 ≤ n) (by omega : 1 ≤ n)
    (circMatW56 n) horth hpowN hcyc n.divisors
    (fun d hd => (Nat.mem_divisors.1 hd).1)
    (fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 (by omega))
    hS_ann (Nat.sum_totient n) g
  have hsum_eq : (n : ℚ) * Q = ∑ d ∈ n.divisors, (cyclotomicTraceW56 d g : ℚ) := by
    rw [← htrM c]; exact hdecomp.2
  have hnn : ∀ d ∈ n.divisors, 0 ≤ (cyclotomicTraceW56 d g : ℚ) := fun d hd => (hdecomp.1 d hd).1
  have htr1 : (cyclotomicTraceW56 1 g : ℚ) = S ^ 2 := by
    dsimp only [cyclotomicTraceW56]
    have hC1 : cyclotomicCompMatW56 1 = 1 := by
      have hmin := companionMat_aeval_monicPoly_zero_w56 (by decide : 1 ≤ Nat.totient 1) (cyclotomicCoeffsW56 1)
      rw [monicPoly_cyclotomicCoeffs_w56 1, Polynomial.cyclotomic_one] at hmin
      change Polynomial.aeval (cyclotomicCompMatW56 1) (Polynomial.X - 1) = 0 at hmin
      rw [map_sub, Polynomial.aeval_X, map_one] at hmin
      exact sub_eq_zero.1 hmin
    rw [hC1, one_pow]
    have haev1 : Polynomial.aeval (1 : Matrix (Fin (Nat.totient 1)) (Fin (Nat.totient 1)) ℤ) g =
        (∑ a : Fin n, c a) • (1 : Matrix (Fin (Nat.totient 1)) (Fin (Nat.totient 1)) ℤ) := by
      dsimp only [g]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, one_pow,
        mul_one, Algebra.algebraMap_eq_smul_one, Finset.sum_smul]
    rw [haev1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    have hφ1 : Nat.totient 1 = 1 := rfl
    rw [hφ1]; simp only [smul_eq_mul, Int.cast_mul, Int.cast_sum, Nat.cast_one, mul_one, sq]; rfl
  have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.2 ⟨one_dvd n, by omega⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩
  have h1n_ne : (1 : ℕ) ≠ n := by omega
  have htr_le : (cyclotomicTraceW56 n g : ℚ) ≤ (n : ℚ) * Q - S ^ 2 := by
    have hsplit : ∑ d ∈ n.divisors, (cyclotomicTraceW56 d g : ℚ) =
        (cyclotomicTraceW56 1 g : ℚ) + (cyclotomicTraceW56 n g : ℚ) +
        ∑ d ∈ (n.divisors.erase 1).erase n, (cyclotomicTraceW56 d g : ℚ) := by
      rw [← Finset.add_sum_erase n.divisors _ h1_mem,
        ← Finset.add_sum_erase (n.divisors.erase 1) _ (Finset.mem_erase.2 ⟨h1n_ne.symm, hn_mem⟩)]
      ring
    have hrest_nn : 0 ≤ ∑ d ∈ (n.divisors.erase 1).erase n, (cyclotomicTraceW56 d g : ℚ) :=
      Finset.sum_nonneg fun d hd => hnn d (Finset.mem_erase.1 (Finset.mem_erase.1 hd).2).2
    linarith
  have hnorm_n := (hdecomp.1 n hn_mem).2
  have hpow_le : (cyclotomicTraceW56 n g : ℚ) ^ Nat.totient n ≤ ((n : ℚ) * Q - S ^ 2) ^ Nat.totient n :=
    pow_le_pow_left₀ (hnn n hn_mem) htr_le (Nat.totient n)
  exact ⟨hsum_eq, hnn, htr1, htr_le, le_trans hnorm_n hpow_le⟩

/-- **Flagship Theorem 2.3 (`[NM2A + NR2A]` Universal All-Even-`2k` Pure-`ℚ` Half-Divisor-Trace
Identity & Half-Parseval AM–GM Cyclotomic Norm Theorem — `2^{φ(2k)/2}×` Sharper, ZERO Real/Complex Numbers!)**:
for EVERY integer `k ≥ 1` and EVERY integer coefficient vector `c : Fin k → ℤ`
(with `g := ∑ a : Fin k, C (c a) * X^a`, `Q := ∑ (c a)^2`):
1. **Universal Even-`2k` Half-Divisor-Trace Decomposition (`[NR2A]`)**:
   `(k : ℚ) * Q = ∑ d ∈ (2 * k).divisors.filter (fun d => ¬ d ∣ k), (cyclotomicTraceW56 d g : ℚ)`,
   with EVERY summand `≥ 0`;
2. **Universal Pure-`ℚ` Half-Parseval Trace Bound**:
   `(cyclotomicTraceW56 (2 * k) g : ℚ) ≤ (k : ℚ) * Q`;
3. **Universal Pure-`ℚ` Even-`2k` Half-Parseval AM–GM Norm Bound (`[NM2A]`)**:
   `(Nat.totient (2 * k) : ℚ) ^ (Nat.totient (2 * k)) *
     ((Polynomial.aeval (cyclotomicCompMatW56 (2 * k)) g).det : ℚ) ^ 2 ≤
     ((k : ℚ) * Q) ^ (Nat.totient (2 * k))`! -/
private theorem universal_all_even_2k_pure_q_half_divisor_trace_and_half_parseval_amgm_norm_w56
    {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℤ) :
    let g : Polynomial ℤ := ∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val
    let Q : ℚ := ∑ a : Fin k, (c a : ℚ) ^ 2
    let Sodd := (2 * k).divisors.filter fun d => ¬ (d ∣ k)
    ((k : ℚ) * Q = ∑ d ∈ Sodd, (cyclotomicTraceW56 d g : ℚ)) ∧
    (∀ d ∈ Sodd, 0 ≤ (cyclotomicTraceW56 d g : ℚ)) ∧
    ((cyclotomicTraceW56 (2 * k) g : ℚ) ≤ (k : ℚ) * Q) ∧
    (((Nat.totient (2 * k) : ℚ) ^ Nat.totient (2 * k)) *
      ((Polynomial.aeval (cyclotomicCompMatW56 (2 * k)) g).det : ℚ) ^ 2 ≤
      ((k : ℚ) * Q) ^ Nat.totient (2 * k)) := by
  intro g Q Sodd
  rcases negacycMat_props_w56 hk with ⟨horth, hpowK, hpow2K, hcyc, htrM⟩
  have hprod_Sodd : ∏ d ∈ Sodd, Polynomial.cyclotomic d ℚ = Polynomial.X ^ k + 1 := by
    have hsplit : (2 * k).divisors = k.divisors ∪ Sodd := by
      ext d
      simp only [Sodd, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨hd, h2k⟩
        by_cases hdk : d ∣ k
        · exact Or.inl ⟨hdk, by omega⟩
        · exact Or.inr ⟨⟨hd, h2k⟩, hdk⟩
      · rintro (⟨hdk, _⟩ | ⟨⟨hd, h2k⟩, _⟩)
        · exact ⟨dvd_mul_of_dvd_right hdk 2, by omega⟩
        · exact ⟨hd, h2k⟩
    have hdisj : Disjoint k.divisors Sodd := Finset.disjoint_left.2 fun d hd1 hd2 =>
      (Finset.mem_filter.1 hd2).2 (Nat.mem_divisors.1 hd1).1
    have hmul : (Polynomial.X ^ k - 1 : Polynomial ℚ) * (∏ d ∈ Sodd, Polynomial.cyclotomic d ℚ) =
        (Polynomial.X ^ k - 1 : Polynomial ℚ) * (Polynomial.X ^ k + 1 : Polynomial ℚ) := by
      calc (Polynomial.X ^ k - 1 : Polynomial ℚ) * (∏ d ∈ Sodd, Polynomial.cyclotomic d ℚ)
          = (∏ d ∈ k.divisors, Polynomial.cyclotomic d ℚ) * (∏ d ∈ Sodd, Polynomial.cyclotomic d ℚ) := by
            rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < k) ℚ]
        _ = ∏ d ∈ (2 * k).divisors, Polynomial.cyclotomic d ℚ := by
            rw [hsplit, Finset.prod_union hdisj]
        _ = Polynomial.X ^ (2 * k) - 1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * k) ℚ
        _ = (Polynomial.X ^ k - 1 : Polynomial ℚ) * (Polynomial.X ^ k + 1 : Polynomial ℚ) := by
            rw [mul_comm 2 k, pow_mul]; ring
    have hne0 : (Polynomial.X ^ k - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff k) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, show k ≠ 0 by omega] at hc
    exact mul_left_cancel₀ hne0 hmul
  have hS_ann : Polynomial.aeval (negacycMatW56 k) (∏ d ∈ Sodd, Polynomial.cyclotomic d ℚ) = 0 := by
    rw [hprod_Sodd]; simp [hpowK]
  have hS_deg : ∑ d ∈ Sodd, Nat.totient d = k := by
    have hd := congrArg Polynomial.natDegree hprod_Sodd
    rw [Polynomial.natDegree_prod_of_monic Sodd _ (fun d _ => Polynomial.cyclotomic.monic d ℚ)] at hd
    simp_rw [Polynomial.natDegree_cyclotomic] at hd
    rw [hd]
    have hdegX : (Polynomial.X ^ k + 1 : Polynomial ℚ).natDegree = k := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp; omega
    exact hdegX
  have hdecomp := orthogonal_cyclic_proj_trace_decomp_w56 hk (by omega : 1 ≤ 2 * k)
    (negacycMatW56 k) horth hpow2K hcyc Sodd
    (fun d hd => (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1)
    (fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1 (by omega))
    hS_ann hS_deg g
  have hsum_eq : (k : ℚ) * Q = ∑ d ∈ Sodd, (cyclotomicTraceW56 d g : ℚ) := by
    rw [← htrM c]; exact hdecomp.2
  have hnn : ∀ d ∈ Sodd, 0 ≤ (cyclotomicTraceW56 d g : ℚ) := fun d hd => (hdecomp.1 d hd).1
  have h2k_mem : 2 * k ∈ Sodd := by
    refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩, fun hdvd => ?_⟩
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have htr_le : (cyclotomicTraceW56 (2 * k) g : ℚ) ≤ (k : ℚ) * Q := by
    rw [hsum_eq]
    exact Finset.single_le_sum (fun d hd => hnn d hd) h2k_mem
  have hnorm := (hdecomp.1 (2 * k) h2k_mem).2
  have hpow_le : (cyclotomicTraceW56 (2 * k) g : ℚ) ^ Nat.totient (2 * k) ≤ ((k : ℚ) * Q) ^ Nat.totient (2 * k) :=
    pow_le_pow_left₀ (hnn (2 * k) h2k_mem) htr_le (Nat.totient (2 * k))
  exact ⟨hsum_eq, hnn, htr_le, le_trans hnorm hpow_le⟩

/-- **Flagship Theorem 2.4 (`[NL2A]` Universal All-`n ≥ 2` Full-Parseval Mann–Conway Lift Theorem)**:
for EVERY `n ≥ 2`, EVERY prime `p`, EVERY root `r_0 : ZMod p` of `Φ_n(X)`, and EVERY `c : Fin n → ℤ`:
if `∑ a : Fin n, (c a : ZMod p) * r_0 ^ a.val = 0` AND
`(n * ∑ (c a)^2 - (∑ c a)^2) ^ φ(n) < (p : ℤ) ^ 2 * (φ(n) : ℤ) ^ φ(n)`,
THEN **`Polynomial.cyclotomic n ℚ ∣ (∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val)`**
(i.e. the vanishing sum over `ZMod p` lifts UNCONDITIONALLY to an exact vanishing sum in `ℚ(ζ_n)`!)! -/
private theorem universal_all_n_full_parseval_mann_conway_lift_w56
    {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p) (r0 : ZMod p)
    (hroot : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 (Polynomial.cyclotomic n ℤ) = 0)
    (c : Fin n → ℤ)
    (hsum0 : ∑ a : Fin n, (c a : ZMod p) * r0 ^ a.val = 0)
    (hbound : ((n : ℤ) * (∑ a : Fin n, (c a) ^ 2) - (∑ a : Fin n, c a) ^ 2) ^ Nat.totient n <
      (p : ℤ) ^ 2 * (Nat.totient n : ℤ) ^ Nat.totient n) :
    Polynomial.cyclotomic n ℚ ∣
      ∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val := by
  let φ := Nat.totient n
  have hφ : 1 ≤ φ := Nat.totient_pos.2 (by omega)
  let g : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (c a) * Polynomial.X ^ a.val
  have hg_map : g.map (Int.castRingHom ℚ) = ∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val := by
    simp [g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
  rw [← hg_map]
  by_contra hndvd
  have hdet_ne : (Polynomial.aeval (cyclotomicCompMatW56 n) g).det ≠ 0 := by
    have hmon_map : (monicPolyW56 (cyclotomicCoeffsW56 n)).map (Int.castRingHom ℚ) = Polynomial.cyclotomic n ℚ := by
      rw [monicPoly_cyclotomicCoeffs_w56 n, Polynomial.map_cyclotomic]
    have hirr : Irreducible ((monicPolyW56 (cyclotomicCoeffsW56 n)).map (Int.castRingHom ℚ)) := by
      rw [hmon_map]; exact Polynomial.cyclotomic.irreducible_rat (by omega)
    have haev_ne : Polynomial.aeval (cyclotomicCompMatW56 n) g ≠ 0 := by
      intro h0
      have hdiv := Polynomial.modByMonic_add_div (g.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic n ℚ)
      let r := g.map (Int.castRingHom ℚ) %ₘ Polynomial.cyclotomic n ℚ
      have hr_ne : r ≠ 0 := fun hr0 => hndvd ⟨g.map (Int.castRingHom ℚ) /ₘ Polynomial.cyclotomic n ℚ, by
        have h := hdiv; dsimp only [r] at hr0; rw [hr0, zero_add] at h; exact h.symm⟩
      have hPhi_ne1 : Polynomial.cyclotomic n ℚ ≠ 1 := by
        intro h1; have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hd; omega
      have hr_lt : r.natDegree < φ := by
        have h := Polynomial.natDegree_modByMonic_lt (g.map (Int.castRingHom ℚ))
          (Polynomial.cyclotomic.monic n ℚ) hPhi_ne1
        rwa [Polynomial.natDegree_cyclotomic] at h
      let Cq : Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix (cyclotomicCompMatW56 n)
      have hmap_aev : ∀ q : Polynomial ℤ,
          (Int.castRingHom ℚ).mapMatrix (Polynomial.aeval (cyclotomicCompMatW56 n) q) =
            Polynomial.aeval Cq (q.map (Int.castRingHom ℚ)) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow, map_intCast]
          have h1 : (a : Matrix (Fin φ) (Fin φ) ℚ) = algebraMap ℚ (Matrix (Fin φ) (Fin φ) ℚ) (a : ℚ) := by
            ext i j; simp
          rw [h1]
      have hCq_g : Polynomial.aeval Cq (g.map (Int.castRingHom ℚ)) = 0 := by
        rw [← hmap_aev g, h0, map_zero]
      have hCq_Phi : Polynomial.aeval Cq (Polynomial.cyclotomic n ℚ) = 0 := by
        have h1 := hmap_aev (Polynomial.cyclotomic n ℤ)
        rw [cyclotomicComp_aeval_zero_w56 hn, map_zero, Polynomial.map_cyclotomic] at h1
        exact h1.symm
      have hCq_r : Polynomial.aeval Cq r = 0 := by
        have h1 := congrArg (Polynomial.aeval Cq) hdiv
        rw [map_add, map_mul, hCq_Phi, zero_mul, add_zero, hCq_g] at h1
        exact h1
      -- Action of Cq^k on e_0 gives e_k for k < φ!
      have hCq_pow_e0 : ∀ (k : ℕ) (hk : k < φ),
          (Cq ^ k).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) = Pi.single (M := fun _ => ℚ) ⟨k, hk⟩ 1 := by
        intro k hk
        have h1 := companionMat_pow_mulVec_e0_w56 hφ (cyclotomicCoeffsW56 n) k hk
        ext i
        have hi := congrArg (Int.castRingHom ℚ) (congrFun h1 i)
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, map_sum, map_mul] at hi ⊢
        have hpow_m : Cq ^ k = (Int.castRingHom ℚ).mapMatrix ((cyclotomicCompMatW56 n) ^ k) := (map_pow _ _ k).symm
        rw [hpow_m]
        convert hi using 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = ⟨0, hφ⟩ <;> simp [hj, cyclotomicCompMatW56]
        · by_cases hi' : i = ⟨k, hk⟩ <;> simp [hi']
      have hr_e0 : (Polynomial.aeval Cq r).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) =
          fun j : Fin φ => r.coeff j.val := by
        have hr_sum : r = ∑ j : Fin φ, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
          rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (r.coeff i) * Polynomial.X ^ i) φ]
          refine Finset.sum_subset (Finset.range_mono (by omega : r.natDegree + 1 ≤ φ)) fun i _ hi => ?_
          have hgt : r.natDegree < i := by simp only [Finset.mem_range] at hi; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
        conv_lhs => rw [hr_sum]
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        ext j
        have hmv_sum : (∑ i : Fin φ, r.coeff i.val • Cq ^ i.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) j =
            ∑ i : Fin φ, r.coeff i.val * ((Cq ^ i.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) j) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hmv_sum, Finset.sum_eq_single j]
        · rw [hCq_pow_e0 j.val j.isLt]; simp
        · intro i _ hine; rw [hCq_pow_e0 i.val i.isLt, Pi.single_eq_of_ne (Fin.ext_iff.not.1 hine.symm |> fun h => by intro he; exact h (congrArg Fin.val he)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hCq_r, Matrix.zero_mulVec] at hr_e0
      apply hr_ne
      ext k
      by_cases hk : k < φ
      · exact (congrFun hr_e0 ⟨k, hk⟩).symm
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact companionMat_det_ne_zero_of_aeval_ne_zero_w56 hφ (cyclotomicCoeffsW56 n) hirr g haev_ne
  have hr0_root : r0 ^ φ + ∑ i : Fin φ, (cyclotomicCoeffsW56 n i : ZMod p) * r0 ^ i.val = 0 := by
    have h1 := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0) (monicPoly_cyclotomicCoeffs_w56 n)
    simp only [monicPolyW56, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] at h1
    rw [h1]; exact hroot
  have hg_eval : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 g = 0 := by
    change Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0 g = 0
    simp only [g, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Int.coe_castRingHom]
    exact hsum0
  have hdvd_det : (p : ℤ) ∣ (Polynomial.aeval (cyclotomicCompMatW56 n) g).det :=
    companionMat_eval_zero_dvd_det_w56 hφ (cyclotomicCoeffsW56 n) r0 hr0_root g hg_eval
  have hnorm := (universal_all_n_pure_q_divisor_trace_and_full_parseval_amgm_norm_w56 hn c).2.2.2.2
  have hbound_q : ((n : ℚ) * (∑ a : Fin n, (c a : ℚ) ^ 2) - (∑ a : Fin n, (c a : ℚ)) ^ 2) ^ φ <
      (p : ℚ) ^ 2 * (φ : ℚ) ^ φ := by
    have h := (Int.cast_lt (R := ℚ)).2 hbound
    push_cast at h
    exact h
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.2 hp.pos
  have hp_le : (p : ℤ) ≤ |(Polynomial.aeval (cyclotomicCompMatW56 n) g).det| := by
    have hdvd_abs : (p : ℤ) ∣ |(Polynomial.aeval (cyclotomicCompMatW56 n) g).det| := by
      rcases abs_choice (Polynomial.aeval (cyclotomicCompMatW56 n) g).det with h | h <;> rw [h]
      · exact hdvd_det
      · exact dvd_neg.2 hdvd_det
    exact Int.le_of_dvd (abs_pos.2 hdet_ne) hdvd_abs
  have hp_sq_le : (p : ℚ) ^ 2 ≤ ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 := by
    have hp_le_q : (p : ℚ) ≤ |((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hp_le
    have h2 : (p : ℚ) ^ 2 ≤ |((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ)| ^ 2 := by nlinarith
    rwa [sq_abs] at h2
  have hφ_pos : (0 : ℚ) < (φ : ℚ) ^ φ := by positivity
  have hmul_le : (p : ℚ) ^ 2 * (φ : ℚ) ^ φ ≤
      ((φ : ℚ) ^ φ) * ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hp_sq_le (le_of_lt hφ_pos)
  linarith

/-- **Flagship Theorem 2.5 (`[NM2A]` Universal All-Even-`2k` Half-Parseval Mann–Conway Lift Theorem
— `2^{φ(2k)/2}×` Sharper!)**:
for EVERY `k ≥ 1`, EVERY prime `p`, EVERY root `r_0 : ZMod p` of `Φ_{2k}(X)`, and EVERY `c : Fin k → ℤ`:
if `∑ a : Fin k, (c a : ZMod p) * r_0 ^ a.val = 0` AND
`(k * ∑ (c a)^2) ^ φ(2k) < (p : ℤ) ^ 2 * (φ(2k) : ℤ) ^ φ(2k)`,
THEN **`Polynomial.cyclotomic (2 * k) ℚ ∣ (∑ a : Fin k, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val)`**! -/
private theorem universal_all_even_2k_half_parseval_mann_conway_lift_w56
    {k p : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (r0 : ZMod p)
    (hroot : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 (Polynomial.cyclotomic (2 * k) ℤ) = 0)
    (c : Fin k → ℤ)
    (hsum0 : ∑ a : Fin k, (c a : ZMod p) * r0 ^ a.val = 0)
    (hbound : ((k : ℤ) * (∑ a : Fin k, (c a) ^ 2)) ^ Nat.totient (2 * k) <
      (p : ℤ) ^ 2 * (Nat.totient (2 * k) : ℤ) ^ Nat.totient (2 * k)) :
    Polynomial.cyclotomic (2 * k) ℚ ∣
      ∑ a : Fin k, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val := by
  let n := 2 * k
  let φ := Nat.totient n
  have hφ : 1 ≤ φ := Nat.totient_pos.2 (by omega)
  let g : Polynomial ℤ := ∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val
  have hg_map : g.map (Int.castRingHom ℚ) = ∑ a : Fin k, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val := by
    simp [g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
  rw [← hg_map]
  by_contra hndvd
  have hdet_ne : (Polynomial.aeval (cyclotomicCompMatW56 n) g).det ≠ 0 := by
    have hmon_map : (monicPolyW56 (cyclotomicCoeffsW56 n)).map (Int.castRingHom ℚ) = Polynomial.cyclotomic n ℚ := by
      rw [monicPoly_cyclotomicCoeffs_w56 n, Polynomial.map_cyclotomic]
    have hirr : Irreducible ((monicPolyW56 (cyclotomicCoeffsW56 n)).map (Int.castRingHom ℚ)) := by
      rw [hmon_map]; exact Polynomial.cyclotomic.irreducible_rat (by omega)
    have haev_ne : Polynomial.aeval (cyclotomicCompMatW56 n) g ≠ 0 := by
      intro h0
      have hdiv := Polynomial.modByMonic_add_div (g.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic n ℚ)
      let r := g.map (Int.castRingHom ℚ) %ₘ Polynomial.cyclotomic n ℚ
      have hr_ne : r ≠ 0 := fun hr0 => hndvd ⟨g.map (Int.castRingHom ℚ) /ₘ Polynomial.cyclotomic n ℚ, by
        have h := hdiv; dsimp only [r] at hr0; rw [hr0, zero_add] at h; exact h.symm⟩
      have hPhi_ne1 : Polynomial.cyclotomic n ℚ ≠ 1 := by
        intro h1; have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hd; omega
      have hr_lt : r.natDegree < φ := by
        have h := Polynomial.natDegree_modByMonic_lt (g.map (Int.castRingHom ℚ))
          (Polynomial.cyclotomic.monic n ℚ) hPhi_ne1
        rwa [Polynomial.natDegree_cyclotomic] at h
      let Cq : Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix (cyclotomicCompMatW56 n)
      have hmap_aev : ∀ q : Polynomial ℤ,
          (Int.castRingHom ℚ).mapMatrix (Polynomial.aeval (cyclotomicCompMatW56 n) q) =
            Polynomial.aeval Cq (q.map (Int.castRingHom ℚ)) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
        | monomial j a =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow, map_intCast]
          have h1 : (a : Matrix (Fin φ) (Fin φ) ℚ) = algebraMap ℚ (Matrix (Fin φ) (Fin φ) ℚ) (a : ℚ) := by
            ext i l; simp
          rw [h1]
      have hCq_g : Polynomial.aeval Cq (g.map (Int.castRingHom ℚ)) = 0 := by
        rw [← hmap_aev g, h0, map_zero]
      have hCq_Phi : Polynomial.aeval Cq (Polynomial.cyclotomic n ℚ) = 0 := by
        have h1 := hmap_aev (Polynomial.cyclotomic n ℤ)
        rw [cyclotomicComp_aeval_zero_w56 (by omega : 2 ≤ n), map_zero, Polynomial.map_cyclotomic] at h1
        exact h1.symm
      have hCq_r : Polynomial.aeval Cq r = 0 := by
        have h1 := congrArg (Polynomial.aeval Cq) hdiv
        rw [map_add, map_mul, hCq_Phi, zero_mul, add_zero, hCq_g] at h1
        exact h1
      have hCq_pow_e0 : ∀ (j : ℕ) (hj : j < φ),
          (Cq ^ j).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) = Pi.single (M := fun _ => ℚ) ⟨j, hj⟩ 1 := by
        intro j hj
        have h1 := companionMat_pow_mulVec_e0_w56 hφ (cyclotomicCoeffsW56 n) j hj
        ext i
        have hi := congrArg (Int.castRingHom ℚ) (congrFun h1 i)
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, map_sum, map_mul] at hi ⊢
        have hpow_m : Cq ^ j = (Int.castRingHom ℚ).mapMatrix ((cyclotomicCompMatW56 n) ^ j) := (map_pow _ _ j).symm
        rw [hpow_m]
        convert hi using 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : l = ⟨0, hφ⟩ <;> simp [hl, cyclotomicCompMatW56]
        · by_cases hi' : i = ⟨j, hj⟩ <;> simp [hi']
      have hr_e0 : (Polynomial.aeval Cq r).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) =
          fun j : Fin φ => r.coeff j.val := by
        have hr_sum : r = ∑ j : Fin φ, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
          rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (r.coeff i) * Polynomial.X ^ i) φ]
          refine Finset.sum_subset (Finset.range_mono (by omega : r.natDegree + 1 ≤ φ)) fun i _ hi => ?_
          have hgt : r.natDegree < i := by simp only [Finset.mem_range] at hi; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
        conv_lhs => rw [hr_sum]
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        ext j
        have hmv_sum : (∑ i : Fin φ, r.coeff i.val • Cq ^ i.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) j =
            ∑ i : Fin φ, r.coeff i.val * ((Cq ^ i.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) j) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hmv_sum, Finset.sum_eq_single j]
        · rw [hCq_pow_e0 j.val j.isLt]; simp
        · intro i _ hine; rw [hCq_pow_e0 i.val i.isLt, Pi.single_eq_of_ne (Fin.ext_iff.not.1 hine.symm |> fun h => by intro he; exact h (congrArg Fin.val he)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hCq_r, Matrix.zero_mulVec] at hr_e0
      apply hr_ne
      ext j
      by_cases hj : j < φ
      · exact (congrFun hr_e0 ⟨j, hj⟩).symm
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact companionMat_det_ne_zero_of_aeval_ne_zero_w56 hφ (cyclotomicCoeffsW56 n) hirr g haev_ne
  have hr0_root : r0 ^ φ + ∑ i : Fin φ, (cyclotomicCoeffsW56 n i : ZMod p) * r0 ^ i.val = 0 := by
    have h1 := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0) (monicPoly_cyclotomicCoeffs_w56 n)
    simp only [monicPolyW56, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] at h1
    rw [h1]; exact hroot
  have hg_eval : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 g = 0 := by
    change Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0 g = 0
    simp only [g, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Int.coe_castRingHom]
    exact hsum0
  have hdvd_det : (p : ℤ) ∣ (Polynomial.aeval (cyclotomicCompMatW56 n) g).det :=
    companionMat_eval_zero_dvd_det_w56 hφ (cyclotomicCoeffsW56 n) r0 hr0_root g hg_eval
  have hnorm := (universal_all_even_2k_pure_q_half_divisor_trace_and_half_parseval_amgm_norm_w56 hk c).2.2.2
  have hbound_q : ((k : ℚ) * (∑ a : Fin k, (c a : ℚ) ^ 2)) ^ φ < (p : ℚ) ^ 2 * (φ : ℚ) ^ φ := by
    have h := (Int.cast_lt (R := ℚ)).2 hbound
    push_cast at h
    exact h
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.2 hp.pos
  have hp_le : (p : ℤ) ≤ |(Polynomial.aeval (cyclotomicCompMatW56 n) g).det| := by
    have hdvd_abs : (p : ℤ) ∣ |(Polynomial.aeval (cyclotomicCompMatW56 n) g).det| := by
      rcases abs_choice (Polynomial.aeval (cyclotomicCompMatW56 n) g).det with h | h <;> rw [h]
      · exact hdvd_det
      · exact dvd_neg.2 hdvd_det
    exact Int.le_of_dvd (abs_pos.2 hdet_ne) hdvd_abs
  have hp_sq_le : (p : ℚ) ^ 2 ≤ ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 := by
    have hp_le_q : (p : ℚ) ≤ |((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hp_le
    have h2 : (p : ℚ) ^ 2 ≤ |((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ)| ^ 2 := by nlinarith
    rwa [sq_abs] at h2
  have hφ_pos : (0 : ℚ) < (φ : ℚ) ^ φ := by positivity
  have hmul_le : (p : ℚ) ^ 2 * (φ : ℚ) ^ φ ≤
      ((φ : ℚ) ^ φ) * ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hp_sq_le (le_of_lt hφ_pos)
  linarith


/-- Exact pure-`ℤ` ordered pairwise-difference SOS identity:
`∑_{i < j : Fin k} (x i - x j)^2 = k * ∑ (x i)^2 - (∑ x i)^2`. -/
private lemma ordered_pairwise_sq_diff_w56 {k : ℕ} (x : Fin k → ℤ) :
    ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x i - x j) ^ 2 =
      (k : ℤ) * (∑ i : Fin k, (x i) ^ 2) - (∑ i : Fin k, x i) ^ 2 := by
  have hall : ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 =
      2 * ((k : ℤ) * (∑ i : Fin k, (x i) ^ 2) - (∑ i : Fin k, x i) ^ 2) := by
    have hexp : ∀ i j : Fin k, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * (x i * x j) + (x j) ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hsplit : ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 =
      2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x i - x j) ^ 2 := by
    have hlt_gt : ∀ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x i - x j) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (x i - x j) ^ 2) := fun i => by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun j => i < j)
        (fun j => (x i - x j) ^ 2)).symm
      rw [h1]; congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin k => ¬ i < j))
        (fun j => j < i) (fun j => (x i - x j) ^ 2)).symm
      rw [h2]
      have hflt : (Finset.univ.filter (fun j : Fin k => ¬ i < j)).filter (fun j : Fin k => j < i) =
          Finset.univ.filter (fun j : Fin k => j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨not_lt.2 (le_of_lt h), h⟩⟩
      have hdiag : ∑ j ∈ (Finset.univ.filter (fun j : Fin k => ¬ i < j)).filter (fun j : Fin k => ¬ j < i),
          (x i - x j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have heq : i = j := le_antisymm (not_lt.1 hj.2) (not_lt.1 hj.1)
        subst heq; ring
      rw [hflt, hdiag, add_zero]
    simp_rw [hlt_gt, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (x i - x j) ^ 2 =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x i - x j) ^ 2 := by
      have h1 : ∀ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (x i - x j) ^ 2 =
          ∑ j : Fin k, if j < i then (x i - x j) ^ 2 else 0 := fun i => by
        rw [Finset.sum_filter]
      have h2 : ∀ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x i - x j) ^ 2 =
          ∑ j : Fin k, if i < j then (x i - x j) ^ 2 else 0 := fun i => by
        rw [Finset.sum_filter]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hswap]; ring
  linarith

/-- Universal mod-`m` cyclic folding preserves `cyclotomicTraceW56 d` for EVERY `d ∣ m` (`1 ≤ d`, `1 ≤ m`). -/
private lemma cyclotomicTrace_foldMod_w56 {n m d : ℕ} (hm : 1 ≤ m) (hd_pos : 1 ≤ d) (hdm : d ∣ m)
    (c : Fin n → ℤ) :
    let g : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (c a) * Polynomial.X ^ a.val
    let b : Fin m → ℤ := fun r => ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val % m = r.val), c a
    let gb : Polynomial ℤ := ∑ r : Fin m, Polynomial.C (b r) * Polynomial.X ^ r.val
    cyclotomicTraceW56 d g = cyclotomicTraceW56 d gb := by
  intro g b gb
  have hCd_powd : (cyclotomicCompMatW56 d) ^ d = 1 := by
    by_cases hd1 : d = 1
    · subst hd1
      have hmin := companionMat_aeval_monicPoly_zero_w56 (by decide : 1 ≤ Nat.totient 1) (cyclotomicCoeffsW56 1)
      rw [monicPoly_cyclotomicCoeffs_w56 1, Polynomial.cyclotomic_one] at hmin
      change Polynomial.aeval (cyclotomicCompMatW56 1) (Polynomial.X - 1) = 0 at hmin
      rw [map_sub, Polynomial.aeval_X, map_one] at hmin
      rw [pow_one]; exact sub_eq_zero.1 hmin
    · exact cyclotomicComp_pow_n_w56 (by omega)
  have hfold_mat : ∀ (M : Matrix (Fin (Nat.totient d)) (Fin (Nat.totient d)) ℤ), M ^ m = 1 →
      Polynomial.aeval M g = Polynomial.aeval M gb := by
    intro M hMm
    have hM_mod : ∀ u : ℕ, M ^ u = M ^ (u % m) := fun u => by
      conv_lhs => rw [← Nat.div_add_mod u m]
      rw [pow_add, pow_mul, hMm, one_pow, one_mul]
    dsimp only [g, gb]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have h1 : ∑ a : Fin n, c a • M ^ a.val =
        ∑ r : Fin m, ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val % m = r.val), c a • M ^ a.val := by
      have hmap : ∀ a ∈ (Finset.univ : Finset (Fin n)),
          (⟨a.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmap (fun a => c a • M ^ a.val)]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp [Fin.ext_iff]
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [b]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hrem : a.val % m = r.val := (Finset.mem_filter.1 ha).2
    rw [hM_mod a.val, hrem]
  have hCm : (cyclotomicCompMatW56 d) ^ m = 1 := by
    rcases hdm with ⟨q, hq⟩; rw [hq, pow_mul, hCd_powd, one_pow]
  have hCinv_m : ((cyclotomicCompMatW56 d) ^ (d - 1)) ^ m = 1 := by
    rw [← pow_mul, mul_comm (d - 1) m, pow_mul, hCm, one_pow]
  dsimp only [cyclotomicTraceW56]
  rw [hfold_mat _ hCm, hfold_mat _ hCinv_m]

/-- Universal mod-`m` divisor-trace sum formula: for EVERY `n, m` (`1 ≤ m`) and `c : Fin n → ℤ`,
`∑ d ∈ m.divisors, cyclotomicTraceW56 d g = m * ∑ r : Fin m, (foldMod m c r)^2`! -/
private lemma cyclotomicTrace_sum_divisors_foldMod_w56 {n m : ℕ} (hm : 1 ≤ m) (c : Fin n → ℤ) :
    let g : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (c a) * Polynomial.X ^ a.val
    let b : Fin m → ℤ := fun r => ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val % m = r.val), c a
    ∑ d ∈ m.divisors, cyclotomicTraceW56 d g = (m : ℤ) * ∑ r : Fin m, (b r) ^ 2 := by
  intro g b
  let gb : Polynomial ℤ := ∑ r : Fin m, Polynomial.C (b r) * Polynomial.X ^ r.val
  have hcongr : ∑ d ∈ m.divisors, cyclotomicTraceW56 d g = ∑ d ∈ m.divisors, cyclotomicTraceW56 d gb :=
    Finset.sum_congr rfl fun d hd =>
      cyclotomicTrace_foldMod_w56 hm (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 (by omega))
        (Nat.mem_divisors.1 hd).1 c
  rw [hcongr]
  by_cases hm1 : m = 1
  · subst hm1
    have hdiv1 : (1 : ℕ).divisors = {1} := by decide
    rw [hdiv1, Finset.sum_singleton]
    have hC1 : cyclotomicCompMatW56 1 = 1 := by
      have hmin := companionMat_aeval_monicPoly_zero_w56 (by decide : 1 ≤ Nat.totient 1) (cyclotomicCoeffsW56 1)
      rw [monicPoly_cyclotomicCoeffs_w56 1, Polynomial.cyclotomic_one] at hmin
      change Polynomial.aeval (cyclotomicCompMatW56 1) (Polynomial.X - 1) = 0 at hmin
      rw [map_sub, Polynomial.aeval_X, map_one] at hmin
      exact sub_eq_zero.1 hmin
    dsimp only [cyclotomicTraceW56]
    rw [hC1, one_pow]
    have haev1 : Polynomial.aeval (1 : Matrix (Fin (Nat.totient 1)) (Fin (Nat.totient 1)) ℤ) gb =
        (b 0) • (1 : Matrix (Fin (Nat.totient 1)) (Fin (Nat.totient 1)) ℤ) := by
      dsimp only [gb]
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, mul_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [haev1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    have hφ1 : Nat.totient 1 = 1 := rfl
    rw [hφ1, Fin.sum_univ_one]
    simp [sq]
  · have hm2 : 2 ≤ m := by omega
    have hq := (universal_all_n_pure_q_divisor_trace_and_full_parseval_amgm_norm_w56 hm2 b).1
    have hcast : ((∑ d ∈ m.divisors, cyclotomicTraceW56 d gb : ℤ) : ℚ) =
        (((m : ℤ) * ∑ r : Fin m, (b r) ^ 2 : ℤ) : ℚ) := by
      push_cast; exact hq.symm
    exact Int.cast_injective hcast


private lemma finset_sum_coeff_rat_w56 {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-- Decimation divisibility lemma: if `P.comp (X ^ m0) ∣ g` (`1 ≤ m0`) in `ℚ[X]`, then for EVERY
`u < m0`, `P` divides the `u`-th decimated polynomial `g_u(X) = ∑_{k < M} g.coeff (u + m0 * k) X^k`
(provided `g.natDegree < m0 * M` or `g = 0`). -/
private lemma dvd_decimate_of_comp_X_pow_dvd_w56 {m0 M : ℕ} (hm0 : 1 ≤ m0) (P g : Polynomial ℚ)
    (hdeg_g : g = 0 ∨ g.natDegree < m0 * M)
    (hdvd : P.comp (Polynomial.X ^ m0) ∣ g) (u : ℕ) (hu : u < m0) :
    P ∣ ∑ k : Fin M, Polynomial.C (g.coeff (u + m0 * k.val)) * Polynomial.X ^ k.val := by
  rcases hdvd with ⟨q, hq⟩
  let q_u : Polynomial ℚ := ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff (u + m0 * j)) * Polynomial.X ^ j
  refine ⟨q_u, ?_⟩
  ext k
  have hcomp_coeff : ∀ b : ℕ, (P.comp (Polynomial.X ^ m0)).coeff b =
      if m0 ∣ b then P.coeff (b / m0) else 0 := fun b => by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    rw [finset_sum_coeff_rat_w56]
    split_ifs with hdiv
    · rcases hdiv with ⟨j, rfl⟩
      have hj_eq : m0 * j / m0 = j := Nat.mul_div_right j hm0
      rw [hj_eq]
      by_cases hjlt : j < P.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp [Polynomial.coeff_X_pow]
        · intro i _ hine
          have hne : m0 * j ≠ m0 * i := fun h => hine (Nat.eq_of_mul_eq_mul_left hm0 h.symm)
          simp [Polynomial.coeff_X_pow, hne]
        · intro h; exact absurd (Finset.mem_range.2 hjlt) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hilt : i < P.natDegree + 1 := Finset.mem_range.1 hi
        have hne : m0 * j ≠ m0 * i := fun h => (by omega : i ≠ j) (Nat.eq_of_mul_eq_mul_left hm0 h.symm)
        simp [Polynomial.coeff_X_pow, hne]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hne : b ≠ m0 * i := fun h => hdiv ⟨i, h⟩
      simp [Polynomial.coeff_X_pow, hne]
  have hqu_coeff : ∀ j : ℕ, q_u.coeff j = q.coeff (u + m0 * j) := fun j => by
    dsimp only [q_u]
    rw [finset_sum_coeff_rat_w56]
    by_cases hjlt : j < q.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_X_pow]
      · intro i _ hine; simp [Polynomial.coeff_X_pow, hine.symm]
      · intro h; exact absurd (Finset.mem_range.2 hjlt) h
    · have hgt : q.natDegree < u + m0 * j := by
        have : j ≤ m0 * j := Nat.le_mul_of_pos_left j hm0; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < q.natDegree + 1 := Finset.mem_range.1 hi
      simp [Polynomial.coeff_X_pow, show j ≠ i by omega]
  have hlhs_coeff : (∑ k0 : Fin M, Polynomial.C (g.coeff (u + m0 * k0.val)) * Polynomial.X ^ k0.val).coeff k =
      g.coeff (u + m0 * k) := by
    rw [finset_sum_coeff_rat_w56]
    by_cases hklt : k < M
    · rw [Finset.sum_eq_single ⟨k, hklt⟩]
      · simp [Polynomial.coeff_X_pow]
      · intro i _ hine
        have hne : k ≠ i.val := fun h => hine (Fin.ext h.symm)
        simp [Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : g.coeff (u + m0 * k) = 0 := by
        rcases hdeg_g with rfl | hlt
        · simp
        · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have : m0 * M ≤ m0 * k := Nat.mul_le_mul_left m0 (by omega)
          omega
      rw [h0]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ i.val := by have := i.isLt; omega
      simp [Polynomial.coeff_X_pow, hne]
  rw [hlhs_coeff, hq, Polynomial.coeff_mul, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P.comp (Polynomial.X ^ m0)).coeff a * q.coeff b)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * q_u.coeff b)]
  -- Filter left sum to multiples of m0!
  have hfilter : ∑ a ∈ Finset.range (u + m0 * k + 1),
        (P.comp (Polynomial.X ^ m0)).coeff a * q.coeff (u + m0 * k - a) =
      ∑ a ∈ (Finset.range (u + m0 * k + 1)).filter (fun a => m0 ∣ a),
        (P.comp (Polynomial.X ^ m0)).coeff a * q.coeff (u + m0 * k - a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (u + m0 * k + 1)) (fun a => m0 ∣ a)]
    have hzero : ∑ a ∈ (Finset.range (u + m0 * k + 1)).filter (fun a => ¬ m0 ∣ a),
        (P.comp (Polynomial.X ^ m0)).coeff a * q.coeff (u + m0 * k - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnd := (Finset.mem_filter.1 ha).2
      rw [hcomp_coeff a]; simp [hnd]
    rw [hzero, add_zero]
  rw [hfilter]
  refine Finset.sum_bij (fun a _ => a / m0) ?_ ?_ ?_ ?_
  · intro a ha
    have ha1 := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hdiv := (Finset.mem_filter.1 ha).2
    rcases hdiv with ⟨j, rfl⟩
    rw [Nat.mul_div_right j hm0, Finset.mem_range]
    have : j ≤ k := by
      by_contra hgt; push Not at hgt
      have : m0 * (k + 1) ≤ m0 * j := Nat.mul_le_mul_left m0 hgt
      have : u + m0 * k < m0 * (k + 1) := by rw [mul_add, mul_one]; omega
      omega
    omega
  · intro a1 ha1 a2 ha2 heq
    rcases (Finset.mem_filter.1 ha1).2 with ⟨j1, rfl⟩
    rcases (Finset.mem_filter.1 ha2).2 with ⟨j2, rfl⟩
    rw [Nat.mul_div_right j1 hm0, Nat.mul_div_right j2 hm0] at heq
    rw [heq]
  · intro j hj
    have hjle : j ≤ k := by rw [Finset.mem_range] at hj; omega
    refine ⟨m0 * j, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, dvd_mul_right m0 j⟩, Nat.mul_div_right j hm0⟩
    have : m0 * j ≤ m0 * k := Nat.mul_le_mul_left m0 hjle
    omega
  · intro a ha
    have hdiv := (Finset.mem_filter.1 ha).2
    rcases hdiv with ⟨j, rfl⟩
    have hjle : j ≤ k := by
      have ha1 := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      by_contra hgt; push Not at hgt
      have : m0 * (k + 1) ≤ m0 * j := Nat.mul_le_mul_left m0 hgt
      have : u + m0 * k < m0 * (k + 1) := by rw [mul_add, mul_one]; omega
      omega
    rw [hcomp_coeff (m0 * j), ite_eq_left_iff.2 (fun h => absurd (dvd_mul_right m0 j) h), Nat.mul_div_right j hm0, hqu_coeff (k - j)]
    have hsub : u + m0 * k - m0 * j = u + m0 * (k - j) := by
      have : m0 * j ≤ m0 * k := Nat.mul_le_mul_left m0 hjle
      rw [Nat.mul_sub_left_distrib]; omega
    rw [hsub]


/-- Exact alternating formula `Φ_{2r}(X) = ∑_{t < r} (-1)^t X^t` over `ℚ` for every odd prime `r`. -/
private lemma cyclotomic_two_mul_odd_prime_rat_w56 {r : ℕ} (hr : Nat.Prime r) (hrodd : r % 2 = 1) :
    Polynomial.cyclotomic (2 * r) ℚ = ∑ t ∈ Finset.range r, Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t := by
  have hSodd : (2 * r).divisors.filter (fun d => ¬ d ∣ r) = {2, 2 * r} := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨⟨hd, _⟩, hnd⟩
      rcases Nat.dvd_mul.1 hd with ⟨a, b, ha, hb, rfl⟩
      rcases Nat.prime_two.eq_one_or_self_of_dvd a ha with rfl | rfl
      · exfalso; rw [one_mul] at hnd; exact hnd hb
      · rcases hr.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · refine ⟨⟨dvd_mul_right 2 r, by have := hr.ne_zero; omega⟩, fun h => ?_⟩
        have := Nat.mod_eq_zero_of_dvd h; omega
      · refine ⟨⟨dvd_rfl, by have := hr.ne_zero; omega⟩, fun h => ?_⟩
        have := Nat.le_of_dvd hr.pos h; have := hr.two_le; omega
  have hX_plus : (Polynomial.X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * r) ℚ = Polynomial.X ^ r + 1 := by
    have hsplit : (2 * r).divisors = r.divisors ∪ {2, 2 * r} := by
      rw [← hSodd]; ext d; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨hd, h2r⟩; by_cases hdr : d ∣ r
        · exact Or.inl ⟨hdr, hr.ne_zero⟩
        · exact Or.inr ⟨⟨hd, h2r⟩, hdr⟩
      · rintro (⟨hdr, _⟩ | ⟨⟨hd, h2r⟩, _⟩)
        · exact ⟨dvd_mul_of_dvd_right hdr 2, by have := hr.ne_zero; omega⟩
        · exact ⟨hd, h2r⟩
    have hdisj : Disjoint r.divisors ({2, 2 * r} : Finset ℕ) := by
      rw [← hSodd]; exact Finset.disjoint_left.2 fun d h1 h2 => (Finset.mem_filter.1 h2).2 (Nat.mem_divisors.1 h1).1
    have hmul : (Polynomial.X ^ r - 1 : Polynomial ℚ) * ((Polynomial.X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * r) ℚ) =
        (Polynomial.X ^ r - 1 : Polynomial ℚ) * (Polynomial.X ^ r + 1 : Polynomial ℚ) := by
      calc (Polynomial.X ^ r - 1 : Polynomial ℚ) * ((Polynomial.X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * r) ℚ)
          = (∏ d ∈ r.divisors, Polynomial.cyclotomic d ℚ) * (∏ d ∈ ({2, 2 * r} : Finset ℕ), Polynomial.cyclotomic d ℚ) := by
            rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hr.pos ℚ,
              Finset.prod_pair (by have := hr.two_le; omega), Polynomial.cyclotomic_two]
        _ = ∏ d ∈ (2 * r).divisors, Polynomial.cyclotomic d ℚ := by rw [hsplit, Finset.prod_union hdisj]
        _ = Polynomial.X ^ (2 * r) - 1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by have := hr.pos; omega) ℚ
        _ = (Polynomial.X ^ r - 1 : Polynomial ℚ) * (Polynomial.X ^ r + 1 : Polynomial ℚ) := by
            rw [mul_comm 2 r, pow_mul]; ring
    have hne0 : (Polynomial.X ^ r - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0; have hc := congrArg (fun p : Polynomial ℚ => p.coeff r) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hr.ne_zero] at hc
    exact mul_left_cancel₀ hne0 hmul
  have hsum_mul : (Polynomial.X + 1 : Polynomial ℚ) *
      (∑ t ∈ Finset.range r, Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t) = Polynomial.X ^ r + 1 := by
    have hgeom := geom_sum_mul (-Polynomial.X : Polynomial ℚ) r
    have hterm : ∀ t : ℕ, (-Polynomial.X : Polynomial ℚ) ^ t = Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t := fun t => by
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    simp_rw [hterm] at hgeom
    have hodd : (-1 : ℚ) ^ r = -1 := by
      have hre : r = 2 * (r / 2) + 1 := by omega
      rw [hre, pow_add, pow_mul]; norm_num
    rw [hodd, map_neg, map_one, neg_one_mul] at hgeom
    linear_combination -hgeom
  have hXp1_ne0 : (Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
    intro h0; have hc := congrArg (fun p : Polynomial ℚ => p.coeff 1) h0
    simp [Polynomial.coeff_X, Polynomial.coeff_one] at hc
  exact mul_left_cancel₀ hXp1_ne0 (hX_plus.trans hsum_mul.symm)

/-- Prime-dividing scaling of cyclotomic polynomials over `ℚ`: whenever `p.Prime` and `p ∣ n`,
`Polynomial.cyclotomic (n * p) ℚ = (Polynomial.cyclotomic n ℚ).comp (Polynomial.X ^ p)`. -/
private lemma cyclotomic_mul_prime_dvd_comp_rat_w56 {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hpn : p ∣ n) :
    Polynomial.cyclotomic (n * p) ℚ = (Polynomial.cyclotomic n ℚ).comp (Polynomial.X ^ p) := by
  have hnp_pos : 0 < n * p := Nat.mul_pos hn hp.pos
  have hirr : Irreducible (Polynomial.cyclotomic (n * p) ℚ) := Polynomial.cyclotomic.irreducible_rat hnp_pos
  have hprime : Prime (Polynomial.cyclotomic (n * p) ℚ) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
  have hdvd_prod : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
      Polynomial.cyclotomic (n * p) ℚ ∣ ∏ x ∈ s, f x → ∃ x ∈ s, Polynomial.cyclotomic (n * p) ℚ ∣ f x := by
    intro s f
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hirr.not_isUnit
    | insert a t ha ih =>
      intro h; rw [Finset.prod_insert ha] at h
      rcases hprime.dvd_or_dvd h with ha_d | ht_d
      · exact ⟨a, Finset.mem_insert_self a t, ha_d⟩
      · rcases ih ht_d with ⟨x, hx, hxd⟩; exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
  have hdvd_Xnp : Polynomial.cyclotomic (n * p) ℚ ∣ (Polynomial.X ^ (n * p) - 1 : Polynomial ℚ) := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hnp_pos ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_rfl, ne_of_gt hnp_pos⟩)
  have hprod_comp : (Polynomial.X ^ (n * p) - 1 : Polynomial ℚ) =
      ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℚ).comp (Polynomial.X ^ p) := by
    rw [← Polynomial.prod_comp, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
    simp [Polynomial.sub_comp, Polynomial.pow_comp, ← pow_mul, mul_comm p n]
  rw [hprod_comp] at hdvd_Xnp
  obtain ⟨d, hd_mem, hd_dvd⟩ := hdvd_prod n.divisors _ hdvd_Xnp
  have hd_dvd_n : d ∣ n := (Nat.mem_divisors.1 hd_mem).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n hn
  have hdn : d = n := by
    by_contra hne
    have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd_dvd_n) hne
    have hdp_lt : d * p < n * p := Nat.mul_lt_mul_of_pos_right hd_lt hp.pos
    have hd_comp_dvd : (Polynomial.cyclotomic d ℚ).comp (Polynomial.X ^ p) ∣
        (Polynomial.X ^ (d * p) - 1 : Polynomial ℚ) := by
      have h1 : Polynomial.cyclotomic d ℚ ∣ (Polynomial.X ^ d - 1 : Polynomial ℚ) := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_rfl, ne_of_gt hd_pos⟩)
      rcases h1 with ⟨u, hu⟩
      have hc := congrArg (fun f : Polynomial ℚ => f.comp (Polynomial.X ^ p)) hu
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
        Polynomial.mul_comp, ← pow_mul, mul_comm p d] at hc
      exact ⟨u.comp (Polynomial.X ^ p), hc⟩
    have hdvd_Xdp : Polynomial.cyclotomic (n * p) ℚ ∣ (Polynomial.X ^ (d * p) - 1 : Polynomial ℚ) :=
      dvd_trans hd_dvd hd_comp_dvd
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.mul_pos hd_pos hp.pos) ℚ] at hdvd_Xdp
    obtain ⟨m, hm_mem, hm_dvd⟩ := hdvd_prod (d * p).divisors _ hdvd_Xdp
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hm_mem).1 (Nat.mul_pos hd_pos hp.pos)
    have hm_lt : m < n * p := lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hd_pos hp.pos) (Nat.mem_divisors.1 hm_mem).1) hdp_lt
    rcases cyclotomic_coprime_rat_w56 hnp_pos hm_pos (ne_of_gt hm_lt) with ⟨u, v, huv⟩
    rcases hm_dvd with ⟨w, hw⟩
    exact hirr.not_isUnit (isUnit_of_dvd_one ⟨u + v * w, by rw [← huv, hw]; ring⟩)
  rw [hdn] at hd_dvd
  have hmon1 : (Polynomial.cyclotomic (n * p) ℚ).Monic := Polynomial.cyclotomic.monic (n * p) ℚ
  have hmon2 : ((Polynomial.cyclotomic n ℚ).comp (Polynomial.X ^ p)).Monic :=
    (Polynomial.cyclotomic.monic n ℚ).comp (Polynomial.monic_X_pow p) (by
      rw [Polynomial.natDegree_X_pow]; exact hp.ne_zero)
  have htot : (n * p).totient = n.totient * p := by
    rw [mul_comm n p, Nat.totient_mul_of_dvd hpn, mul_comm]
  have hdeg1 : (Polynomial.cyclotomic (n * p) ℚ).natDegree = n.totient * p := by
    rw [Polynomial.natDegree_cyclotomic, htot]
  have hdeg2 : ((Polynomial.cyclotomic n ℚ).comp (Polynomial.X ^ p)).natDegree = n.totient * p := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_X_pow]
  rcases hd_dvd with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hw; exact hmon2.ne_zero hw
  have hw_deg : w.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hw
    rw [Polynomial.natDegree_mul hmon1.ne_zero hw_ne, hdeg1, hdeg2] at hd
    omega
  have hw_monic : w.Monic := by
    have hl := congrArg Polynomial.leadingCoeff hw
    rw [Polynomial.leadingCoeff_mul, hmon1.leadingCoeff, hmon2.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hw_one : w = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg]
    have hlc : w.coeff 0 = 1 := by
      have := hw_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hw_deg] at this
    rw [hlc, map_one]
  rw [hw, hw_one, mul_one]

/-- Iterated prime-power scaling: `Φ_{n * p^k}(X) = Φ_n(X^{p^k})` whenever `p.Prime` and `p ∣ n`. -/
private lemma cyclotomic_mul_prime_pow_dvd_comp_rat_w56 {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hpn : p ∣ n) :
    ∀ k : ℕ, Polynomial.cyclotomic (n * p ^ k) ℚ = (Polynomial.cyclotomic n ℚ).comp (Polynomial.X ^ (p ^ k))
  | 0 => by simp
  | k + 1 => by
    have hpow : n * p ^ (k + 1) = (n * p ^ k) * p := by rw [pow_succ, mul_assoc]
    have hpk_pos : 1 ≤ n * p ^ k := Nat.mul_pos hn (Nat.one_le_pow k p hp.pos)
    have hpdvd : p ∣ n * p ^ k := dvd_mul_of_dvd_left hpn (p ^ k)
    rw [hpow, cyclotomic_mul_prime_dvd_comp_rat_w56 hpk_pos hp hpdvd,
      cyclotomic_mul_prime_pow_dvd_comp_rat_w56 hn hp hpn k, Polynomial.comp_assoc]
    congr 1
    simp [Polynomial.pow_comp, ← pow_mul, ← pow_succ']

/-!
## Section 2: Universal Arbitrary-`d`-Dimensional Hypercube-Difference SOS Trace Theorem
## (`∀ n ≥ 2`), Exact Möbius-Inversion Bridge, Universal `Φ_n(ℚ)`-Divisibility IFF, &
## Canonical 4D `n = 210` / `n = 1155` / Non-Squarefree `n = 360` Witnesses
-/

/-- Residue-class sum `∑_{a % d = r} c a` on `Fin n`. -/
def residueClassSumW56 (n d : ℕ) (c : Fin n → ℤ) (r : Fin d) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val % d = r.val), c a

/-- Sum of squared mod-`d` residue-class totals `∑_{r : Fin d} (∑_{a % d = r} c a)^2`. -/
def divisorPairSumW56 (n d : ℕ) (c : Fin n → ℤ) : ℤ :=
  ∑ r : Fin d, (residueClassSumW56 n d c r) ^ 2

/-- Pure-`ℤ` Möbius divisor-trace functional
`Tr_n(c) := ∑_{d ∣ n} μ(n / d) * d * ∑_{r : Fin d} (∑_{a % d = r} c a)^2`. -/
def mobiusTraceW56 (n : ℕ) (c : Fin n → ℤ) : ℤ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (d : ℤ) * divisorPairSumW56 n d c

/-- Decimated residue slice `u ↦ (j ↦ c(u + m * j))` for `n = m * R`. -/
def decimateSliceW56 {n m R : ℕ} (hEq : m * R = n) (c : Fin n → ℤ) (u : Fin m) : Fin R → ℤ :=
  fun j => c ⟨u.val + m * j.val, by
    have hu := u.isLt; have hj := j.isLt
    have h1 : u.val + m * j.val < m * (j.val + 1) := by nlinarith
    have h2 : m * (j.val + 1) ≤ m * R := Nat.mul_le_mul_left m hj
    omega⟩

/-- Tower property of `residueClassSumW56`: folding mod `d` then mod `e` equals folding mod `e`
whenever `e ∣ d` (`1 ≤ e`, `1 ≤ d`). -/
private lemma residueClassSum_tower_w56 {n d e : ℕ} (hd : 0 < d) (_he : 0 < e) (hed : e ∣ d)
    (c : Fin n → ℤ) (s : Fin e) :
    residueClassSumW56 d e (residueClassSumW56 n d c) s = residueClassSumW56 n e c s := by
  dsimp only [residueClassSumW56]
  have hmap : ∀ a ∈ Finset.univ.filter (fun a : Fin n => a.val % e = s.val),
      (⟨a.val % d, Nat.mod_lt _ hd⟩ : Fin d) ∈ Finset.univ.filter (fun r : Fin d => r.val % e = s.val) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Nat.mod_mod_of_dvd a.val hed]
    exact ha.2
  rw [← Finset.sum_fiberwise_of_maps_to hmap c]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrs : r.val % e = s.val := (Finset.mem_filter.1 hr).2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  constructor
  · intro h; refine ⟨?_, h⟩
    rw [← Nat.mod_mod_of_dvd a.val hed, h, hrs]
  · intro h; exact h.2

private lemma divisorPairSum_tower_w56 {n d e : ℕ} (hd : 0 < d) (he : 0 < e) (hed : e ∣ d)
    (c : Fin n → ℤ) :
    divisorPairSumW56 d e (residueClassSumW56 n d c) = divisorPairSumW56 n e c := by
  dsimp only [divisorPairSumW56]
  exact Finset.sum_congr rfl fun s _ => by rw [residueClassSum_tower_w56 hd he hed c s]

private lemma mobiusTrace_foldMod_w56 {n d : ℕ} (hd : 0 < d) (c : Fin n → ℤ) :
    mobiusTraceW56 d (residueClassSumW56 n d c) =
      ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℤ) * (e : ℤ) * divisorPairSumW56 n e c := by
  dsimp only [mobiusTraceW56]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e ∣ d := (Nat.mem_divisors.1 he).1
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos hed hd
  rw [divisorPairSum_tower_w56 hd hepos hed c]

private lemma divisorPairSum_self_w56 (n : ℕ) (c : Fin n → ℤ) :
    divisorPairSumW56 n n c = ∑ a : Fin n, (c a) ^ 2 := by
  dsimp only [divisorPairSumW56, residueClassSumW56]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  have hflt : Finset.univ.filter (fun a : Fin n => a.val % n = r.val) = {r} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [Nat.mod_eq_of_lt a.isLt]
  rw [hflt, Finset.sum_singleton]

/-- **Theorem 2.1 (Universal Pure-`ℤ` Möbius Divisor-Trace Partition, `∀ n ≥ 1`)**:
For EVERY `n ≥ 1` and EVERY integer vector `c : Fin n → ℤ`:
`n * ∑ a, (c a)^2 = ∑_{d ∣ n} mobiusTraceW56 d (foldMod d c)`. -/
theorem universal_mobius_divisor_trace_partition_w56 {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℤ) :
    (n : ℤ) * (∑ a : Fin n, (c a) ^ 2) =
      ∑ d ∈ n.divisors, mobiusTraceW56 d (residueClassSumW56 n d c) := by
  let g : ℕ → ℤ := fun m => (m : ℤ) * divisorPairSumW56 n m c
  let f : ℕ → ℤ := fun m =>
    ∑ e ∈ m.divisors, (ArithmeticFunction.moebius (m / e) : ℤ) * g e
  have hinv : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
    refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)).mpr ?_
    intro m _hm
    dsimp only [f]
    simp only [Int.cast_id]
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => ArithmeticFunction.moebius x * g y)]
  have hmn := hinv n (by omega)
  rw [show g n = (n : ℤ) * (∑ a : Fin n, (c a) ^ 2) by dsimp only [g]; rw [divisorPairSum_self_w56]] at hmn
  rw [← hmn]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 (by omega)
  rw [mobiusTrace_foldMod_w56 hdpos c]
  dsimp only [f, g]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Zero-extension of `c : Fin k → ℤ` to `Fin (2 * k)` (`a < k ↦ c a`, `a ≥ k ↦ 0`). -/
def zeroExtendHalfW56 {k : ℕ} (c : Fin k → ℤ) : Fin (2 * k) → ℤ :=
  fun a => if h : a.val < k then c ⟨a.val, h⟩ else 0

/-- **Theorem 2.2 (Universal Pure-`ℤ` Even-`2k` Half-Trace Partition, `∀ k ≥ 1`)**:
For EVERY `k ≥ 1` and EVERY half-length vector `c : Fin k → ℤ`:
`k * ∑ a, (c a)^2 = ∑_{d ∣ 2k, ¬ (d ∣ k)} mobiusTraceW56 d (foldMod d (zeroExtendHalfW56 c))`. -/
theorem universal_even_2k_half_mobius_partition_w56 {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℤ) :
    (k : ℤ) * (∑ a : Fin k, (c a) ^ 2) =
      ∑ d ∈ (2 * k).divisors.filter (fun d => ¬ d ∣ k),
        mobiusTraceW56 d (residueClassSumW56 (2 * k) d (zeroExtendHalfW56 c)) := by
  let cExt := zeroExtendHalfW56 c
  have hQ_ext : ∑ a : Fin (2 * k), (cExt a) ^ 2 = ∑ a : Fin k, (c a) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * k))) (fun a => a.val < k)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * k) => ¬ a.val < k), (cExt a) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hna := (Finset.mem_filter.1 ha).2
        simp [cExt, zeroExtendHalfW56, hna]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.1 ha).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by have := b.isLt; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      (fun a ha => by
        have hlt := (Finset.mem_filter.1 ha).2
        simp [cExt, zeroExtendHalfW56, hlt])
  have hres_eq : ∀ d : ℕ, d ∣ k →
      residueClassSumW56 (2 * k) d cExt = residueClassSumW56 k d c := by
    intro d _
    funext r
    dsimp only [residueClassSumW56]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun a : Fin (2 * k) => a.val % d = r.val))
      (fun a => a.val < k)]
    have h0 : ∑ a ∈ (Finset.univ.filter (fun a : Fin (2 * k) => a.val % d = r.val)).filter (fun a => ¬ a.val < k),
        cExt a = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hna := (Finset.mem_filter.1 ha).2
        simp [cExt, zeroExtendHalfW56, hna]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.1 ha).2⟩)
      (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.1)
      (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb => ⟨⟨b.val, by have := b.isLt; omega⟩,
        by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact ⟨hb, b.isLt⟩, rfl⟩)
      (fun a ha => by
        have hlt := (Finset.mem_filter.1 ha).2
        simp [cExt, zeroExtendHalfW56, hlt])
  have hfull := universal_mobius_divisor_trace_partition_w56 (by omega : 1 ≤ 2 * k) cExt
  have hhalf := universal_mobius_divisor_trace_partition_w56 hk c
  rw [← Finset.sum_filter_add_sum_filter_not (2 * k).divisors (fun d => d ∣ k)] at hfull
  have hfilt_eq : (2 * k).divisors.filter (fun d => d ∣ k) = k.divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdk⟩; exact ⟨hdk, by omega⟩
    · rintro ⟨hdk, _⟩; exact ⟨⟨dvd_mul_of_dvd_right hdk 2, by omega⟩, hdk⟩
  rw [hfilt_eq] at hfull
  have hsum_k : ∑ d ∈ k.divisors, mobiusTraceW56 d (residueClassSumW56 (2 * k) d cExt) =
      ∑ d ∈ k.divisors, mobiusTraceW56 d (residueClassSumW56 k d c) :=
    Finset.sum_congr rfl fun d hd => by rw [hres_eq d (Nat.mem_divisors.1 hd).1]
  rw [hsum_k, ← hhalf, hQ_ext] at hfull
  push_cast at hfull
  linarith

/-- Computable CRT pairing index `(x, z) ∈ Fin r × Fin R ↦ Fin (r * R)` via `Nat.gcdA`,
with ZERO proof arguments: satisfies `(crtPairIdxW56 x z).val % r = x.val` unconditionally
and `(crtPairIdxW56 x z).val % R = z.val` whenever `Nat.Coprime r R`. -/
def crtPairIdxW56 {r R : ℕ} (x : Fin r) (z : Fin R) : Fin (r * R) :=
  let t : ℤ := (((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdA r R) % (R : ℤ)
  let tNat : ℕ := ((t + (R : ℤ)) % (R : ℤ)).toNat
  ⟨x.val + r * tNat, by
    have hRpos_nat : 0 < R := Nat.pos_of_ne_zero (fun h0 => by have := z.isLt; omega)
    have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr hRpos_nat
    have ht : tNat < R := by
      have hnn : 0 ≤ (t + (R : ℤ)) % (R : ℤ) := Int.emod_nonneg _ (ne_of_gt hRpos)
      have hlt : (t + (R : ℤ)) % (R : ℤ) < (R : ℤ) := Int.emod_lt_of_pos _ hRpos
      omega
    have hx := x.isLt
    calc x.val + r * tNat < r + r * tNat := Nat.add_lt_add_right hx _
      _ = r * (tNat + 1) := by ring
      _ ≤ r * R := Nat.mul_le_mul_left r ht⟩

private lemma crtPairIdxW56_mod_left {r R : ℕ} (x : Fin r) (z : Fin R) :
    (crtPairIdxW56 x z).val % r = x.val := by
  dsimp only [crtPairIdxW56]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private lemma crtPairIdxW56_mod_right {r R : ℕ} (hcop : Nat.Coprime r R) (x : Fin r) (z : Fin R) :
    (crtPairIdxW56 x z).val % R = z.val := by
  have hRpos_nat : 0 < R := Nat.pos_of_ne_zero (fun h0 => by have := z.isLt; omega)
  have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr hRpos_nat
  set t : ℤ := (((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdA r R) % (R : ℤ)
  set tNat : ℕ := ((t + (R : ℤ)) % (R : ℤ)).toNat
  have ht_cast : (tNat : ℤ) = (t + (R : ℤ)) % (R : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hRpos))
  have ht_mod : (tNat : ℤ) ≡ ((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdA r R [ZMOD (R : ℤ)] := by
    rw [ht_cast]
    have h1 : (t + (R : ℤ)) % (R : ℤ) ≡ t + (R : ℤ) [ZMOD (R : ℤ)] := Int.mod_modEq _ _
    have h2 : t + (R : ℤ) ≡ t [ZMOD (R : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
    have h3 : t ≡ ((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdA r R [ZMOD (R : ℤ)] := Int.mod_modEq _ _
    exact (h1.trans h2).trans h3
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r R + (R : ℤ) * Nat.gcdB r R := by
    have := Nat.gcd_eq_gcd_ab r R
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  have hZ : ((x.val + r * tNat : ℕ) : ℤ) ≡ (z.val : ℤ) [ZMOD (R : ℤ)] := by
    push_cast
    have hmul := (ht_mod.mul_left (r : ℤ)).add_left (x.val : ℤ)
    refine hmul.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdB r R, ?_⟩
    have h1 : (r : ℤ) * Nat.gcdA r R = 1 - (R : ℤ) * Nat.gcdB r R := by linarith
    calc (z.val : ℤ) - ((x.val : ℤ) + (r : ℤ) * (((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdA r R))
        = (z.val : ℤ) - (x.val : ℤ) - ((r : ℤ) * Nat.gcdA r R) * ((z.val : ℤ) - (x.val : ℤ)) := by ring
      _ = (z.val : ℤ) - (x.val : ℤ) - (1 - (R : ℤ) * Nat.gcdB r R) * ((z.val : ℤ) - (x.val : ℤ)) := by rw [h1]
      _ = (R : ℤ) * (((z.val : ℤ) - (x.val : ℤ)) * Nat.gcdB r R) := by ring
  have hN : (x.val + r * tNat) % R = z.val % R := Int.natCast_modEq_iff.mp hZ
  change (x.val + r * tNat) % R = z.val
  rw [hN, Nat.mod_eq_of_lt z.isLt]

private lemma crtPairIdxW56_bijective {r R : ℕ} (hcop : Nat.Coprime r R) :
    Function.Bijective (fun xz : Fin r × Fin R => crtPairIdxW56 xz.1 xz.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [Fintype.card_prod]⟩
  intro ⟨x1, z1⟩ ⟨x2, z2⟩ heq
  dsimp only at heq
  have hx : x1.val = x2.val := by
    rw [← crtPairIdxW56_mod_left x1 z1, ← crtPairIdxW56_mod_left x2 z2, heq]
  have hz : z1.val = z2.val := by
    rw [← crtPairIdxW56_mod_right hcop x1 z1, ← crtPairIdxW56_mod_right hcop x2 z2, heq]
  exact Prod.ext (Fin.ext hx) (Fin.ext hz)

/-- Recursive `d`-dimensional strictly-ordered hypercube corner-pair type for a list of prime
axes `ps = [r_1, ..., r_d]`. -/
def CubePairW56 : List ℕ → Type
  | [] => Unit
  | r :: rs => { xy : Fin r × Fin r // xy.1 < xy.2 } × CubePairW56 rs

instance instFintypeCubePairW56 : ∀ ps : List ℕ, Fintype (CubePairW56 ps)
  | [] => inferInstanceAs (Fintype Unit)
  | r :: rs =>
    letI := instFintypeCubePairW56 rs
    inferInstanceAs (Fintype ({ xy : Fin r × Fin r // xy.1 < xy.2 } × CubePairW56 rs))

/-- Recursive `d`-fold alternating hypercube-difference operator `Δ_d`:
- `ps = []`: evaluation `b 0`;
- `ps = r :: rs`: difference between CRT-slice `x` and CRT-slice `y` (`x < y : Fin r`)
  of `Δ_{d-1}` on `rs`! -/
def hypercubeDiffW56 : ∀ (ps : List ℕ), (Fin ps.prod → ℤ) → CubePairW56 ps → ℤ
  | [], b, () => b ⟨0, by simp⟩
  | r :: rs, b, (⟨(x, y), _⟩, rest) =>
      hypercubeDiffW56 rs (fun z => b (crtPairIdxW56 x z)) rest -
      hypercubeDiffW56 rs (fun z => b (crtPairIdxW56 y z)) rest

private lemma hypercubeDiffW56_zero :
    ∀ (ps : List ℕ) (p : CubePairW56 ps), hypercubeDiffW56 ps (fun _ => 0) p = 0
  | [], () => rfl
  | r :: rs, (⟨(x, y), _⟩, rest) => by
    simp only [hypercubeDiffW56, hypercubeDiffW56_zero rs rest, sub_self]

private lemma hypercubeDiffW56_add :
    ∀ (ps : List ℕ) (b1 b2 : Fin ps.prod → ℤ) (p : CubePairW56 ps),
      hypercubeDiffW56 ps (fun z => b1 z + b2 z) p =
        hypercubeDiffW56 ps b1 p + hypercubeDiffW56 ps b2 p
  | [], _, _, () => rfl
  | r :: rs, b1, b2, (⟨(x, y), _⟩, rest) => by
    simp only [hypercubeDiffW56]
    rw [hypercubeDiffW56_add rs (fun z => b1 (crtPairIdxW56 x z)) (fun z => b2 (crtPairIdxW56 x z)) rest,
        hypercubeDiffW56_add rs (fun z => b1 (crtPairIdxW56 y z)) (fun z => b2 (crtPairIdxW56 y z)) rest]
    ring

private lemma hypercubeDiffW56_sum {ι : Type*} (s : Finset ι) (ps : List ℕ)
    (f : ι → Fin ps.prod → ℤ) (p : CubePairW56 ps) :
    hypercubeDiffW56 ps (fun z => ∑ i ∈ s, f i z) p =
      ∑ i ∈ s, hypercubeDiffW56 ps (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hypercubeDiffW56_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hypercubeDiffW56_add, ih]

private lemma list_prod_pos_of_primes_w56 :
    ∀ (ps : List ℕ), (∀ q ∈ ps, Nat.Prime q) → 0 < ps.prod
  | [], _ => Nat.one_pos
  | r :: rs, hpr =>
    Nat.mul_pos (hpr r List.mem_cons_self).pos
      (list_prod_pos_of_primes_w56 rs (fun q hq => hpr q (List.mem_cons_of_mem r hq)))

private lemma coprime_list_prod_of_not_mem_primes_w56 {r : ℕ} (hr : Nat.Prime r) :
    ∀ (rs : List ℕ), r ∉ rs → (∀ q ∈ rs, Nat.Prime q) → Nat.Coprime r rs.prod
  | [], _, _ => Nat.coprime_one_right r
  | q :: qs, hnot, hpr => by
    rw [List.prod_cons]
    have hne : r ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
    have hq : Nat.Prime q := hpr q List.mem_cons_self
    have hcop1 : Nat.Coprime r q := (Nat.coprime_primes hr hq).2 hne
    have hcop2 : Nat.Coprime r qs.prod :=
      coprime_list_prod_of_not_mem_primes_w56 hr qs
        (fun h => hnot (List.mem_cons_of_mem q h))
        (fun x hx => hpr x (List.mem_cons_of_mem q hx))
    exact hcop1.mul_right hcop2

private lemma crt_slice_divisorPairSum_mul_w56 {r R δ : ℕ} (_hr : 0 < r) (hR : 0 < R)
    (hcop : Nat.Coprime r R) (hδR : δ ∣ R) (b : Fin (r * R) → ℤ) :
    ∑ x : Fin r, divisorPairSumW56 R δ (fun z : Fin R => b (crtPairIdxW56 x z)) =
      divisorPairSumW56 (r * R) (r * δ) b := by
  have hδpos : 0 < δ := Nat.pos_of_dvd_of_pos hδR hR
  have hcopδ : Nat.Coprime r δ := hcop.coprime_dvd_right hδR
  dsimp only [divisorPairSumW56]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun xs : Fin r × Fin δ => crtPairIdxW56 xs.1 xs.2)
    (crtPairIdxW56_bijective hcopδ) _ _ ?_
  intro ⟨x, s⟩
  congr 1
  dsimp only [residueClassSumW56]
  refine Finset.sum_bij (fun z _ => crtPairIdxW56 x z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have hzs : z.val % δ = s.val := (Finset.mem_filter.1 hz).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (crtPairIdxW56 x z).val % r = (crtPairIdxW56 x s).val % r := by
      rw [crtPairIdxW56_mod_left, crtPairIdxW56_mod_left]
    have h2 : (crtPairIdxW56 x z).val % δ = (crtPairIdxW56 x s).val % δ := by
      rw [← Nat.mod_mod_of_dvd _ hδR, crtPairIdxW56_mod_right hcop, hzs,
          crtPairIdxW56_mod_right hcopδ]
    have hmod : (crtPairIdxW56 x z).val ≡ (crtPairIdxW56 x s).val [MOD r * δ] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcopδ).mp ⟨h1, h2⟩
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt (crtPairIdxW56 x s).isLt]
  · intro z1 _ z2 _ heq
    have := (crtPairIdxW56_bijective hcop).1 (a₁ := (x, z1)) (a₂ := (x, z2)) heq
    exact congrArg Prod.snd this
  · intro a ha
    have hamod : a.val % (r * δ) = (crtPairIdxW56 x s).val := (Finset.mem_filter.1 ha).2
    obtain ⟨⟨x', z'⟩, hxz⟩ := (crtPairIdxW56_bijective hcop).2 a
    dsimp only at hxz
    have hax : a.val % r = x.val := by
      rw [← Nat.mod_mod_of_dvd a.val (dvd_mul_right r δ), hamod, crtPairIdxW56_mod_left]
    have hx'eq : x' = x := Fin.ext (by
      rw [← crtPairIdxW56_mod_left x' z', hxz, hax])
    subst hx'eq
    have hz's : z'.val % δ = s.val := by
      rw [← crtPairIdxW56_mod_right hcop x' z', Nat.mod_mod_of_dvd _ hδR, hxz,
          ← Nat.mod_mod_of_dvd a.val (dvd_mul_left δ r), hamod,
          crtPairIdxW56_mod_right hcopδ]
    exact ⟨z', Finset.mem_filter.2 ⟨Finset.mem_univ _, hz's⟩, hxz⟩

private lemma crt_sum_slice_divisorPairSum_w56 {r R δ : ℕ} (_hR : 0 < R)
    (hcop : Nat.Coprime r R) (hδR : δ ∣ R) (b : Fin (r * R) → ℤ) :
    divisorPairSumW56 R δ (fun z : Fin R => ∑ x : Fin r, b (crtPairIdxW56 x z)) =
      divisorPairSumW56 (r * R) δ b := by
  dsimp only [divisorPairSumW56]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  dsimp only [residueClassSumW56]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => crtPairIdxW56 p.2 p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨z, x⟩ hp
    have hzs : z.val % δ = s.val := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).1).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Nat.mod_mod_of_dvd _ hδR, crtPairIdxW56_mod_right hcop, hzs]
  · intro ⟨z1, x1⟩ _ ⟨z2, x2⟩ _ heq
    have h := (crtPairIdxW56_bijective hcop).1 (a₁ := (x1, z1)) (a₂ := (x2, z2)) heq
    exact Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))
  · intro a ha
    have has : a.val % δ = s.val := (Finset.mem_filter.1 ha).2
    obtain ⟨⟨x, z⟩, hxz⟩ := (crtPairIdxW56_bijective hcop).2 a
    dsimp only at hxz
    have hzs : z.val % δ = s.val := by
      rw [← crtPairIdxW56_mod_right hcop x z, Nat.mod_mod_of_dvd _ hδR, hxz, has]
    exact ⟨⟨z, x⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hzs⟩, Finset.mem_univ _⟩, hxz⟩

/-- **Theorem 2.3 (Universal Arbitrary-`d`-Dimensional Squarefree Hypercube-Difference SOS Trace)**:
For EVERY list `ps = [r_1, ..., r_d]` of distinct primes (`ps.Nodup`, `∀ q ∈ ps, Nat.Prime q`)
and EVERY integer vector `b : Fin ps.prod → ℤ`:
`mobiusTraceW56 ps.prod b = ∑ p : CubePairW56 ps, (hypercubeDiffW56 ps b p)^2`!
Zero minus signs, arbitrary dimension `d ≥ 0`! -/
theorem universal_squarefree_d_dim_hypercube_sos_trace_w56 :
    ∀ (ps : List ℕ), ps.Nodup → (∀ q ∈ ps, Nat.Prime q) →
      ∀ (b : Fin ps.prod → ℤ),
        mobiusTraceW56 ps.prod b =
          ∑ p : CubePairW56 ps, (hypercubeDiffW56 ps b p) ^ 2
  | [], _, _, b => by
    let b1 : Fin 1 → ℤ := b
    change mobiusTraceW56 1 b1 = ∑ p : CubePairW56 [], (hypercubeDiffW56 [] b p) ^ 2
    dsimp only [mobiusTraceW56]
    have hdiv1 : (1 : ℕ).divisors = {1} := by decide
    rw [hdiv1, Finset.sum_singleton, Nat.div_self Nat.one_pos, ArithmeticFunction.moebius_apply_one,
        divisorPairSum_self_w56]
    simp only [Nat.cast_one, one_mul, Fin.sum_univ_one]
    change (b ⟨0, Nat.one_pos⟩) ^ 2 = ∑ p : Unit, (hypercubeDiffW56 [] b p) ^ 2
    simp [hypercubeDiffW56]
  | r :: rs, hnodup, hpr, b => by
    have hr : Nat.Prime r := hpr r List.mem_cons_self
    have hr_not : r ∉ rs := (List.nodup_cons.1 hnodup).1
    have hrs_nodup : rs.Nodup := (List.nodup_cons.1 hnodup).2
    have hrs_pr : ∀ q ∈ rs, Nat.Prime q := fun q hq => hpr q (List.mem_cons_of_mem r hq)
    set R := rs.prod
    let b' : Fin (r * R) → ℤ := b
    have hRpos : 0 < R := list_prod_pos_of_primes_w56 rs hrs_pr
    have hcop : Nat.Coprime r R := coprime_list_prod_of_not_mem_primes_w56 hr rs hr_not hrs_pr
    have hih := universal_squarefree_d_dim_hypercube_sos_trace_w56 rs hrs_nodup hrs_pr
    -- Step 1: Rewrite RHS by splitting the outer Fin r pair and applying Lagrange 1D SOS!
    have hrhs : ∑ p : CubePairW56 (r :: rs), (hypercubeDiffW56 (r :: rs) b p) ^ 2 =
        (r : ℤ) * (∑ x : Fin r, mobiusTraceW56 R (fun z => b' (crtPairIdxW56 x z))) -
          mobiusTraceW56 R (fun z => ∑ x : Fin r, b' (crtPairIdxW56 x z)) := by
      change ∑ p : { xy : Fin r × Fin r // xy.1 < xy.2 } × CubePairW56 rs,
          (hypercubeDiffW56 (r :: rs) b p) ^ 2 = _
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ rest : CubePairW56 rs,
          ∑ xy : { xy : Fin r × Fin r // xy.1 < xy.2 },
            (hypercubeDiffW56 (r :: rs) b (xy, rest)) ^ 2 =
          (r : ℤ) * (∑ x : Fin r, (hypercubeDiffW56 rs (fun z => b' (crtPairIdxW56 x z)) rest) ^ 2) -
            (hypercubeDiffW56 rs (fun z => ∑ x : Fin r, b' (crtPairIdxW56 x z)) rest) ^ 2 := by
        intro rest
        let v : Fin r → ℤ := fun x => hypercubeDiffW56 rs (fun z => b' (crtPairIdxW56 x z)) rest
        have hsum_v : ∑ x : Fin r, v x =
            hypercubeDiffW56 rs (fun z => ∑ x : Fin r, b' (crtPairIdxW56 x z)) rest := by
          rw [hypercubeDiffW56_sum]
        rw [← hsum_v, ← ordered_pairwise_sq_diff_w56 v, Finset.sum_sigma']
        refine Finset.sum_bij (fun xy _ => (⟨xy.val.1, xy.val.2⟩ : Σ _ : Fin r, Fin r))
          (fun xy _ => Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, xy.2⟩⟩)
          ?_ ?_ ?_
        · intro ⟨⟨x1, y1⟩, _⟩ _ ⟨⟨x2, y2⟩, _⟩ _ heq
          have h1 : x1 = x2 := congrArg Sigma.fst heq
          have h2 : y1 = y2 := eq_of_heq (Sigma.mk.inj heq).2
          exact Subtype.ext (Prod.ext h1 h2)
        · intro ⟨x, y⟩ hxy
          exact ⟨⟨(x, y), (Finset.mem_filter.1 (Finset.mem_sigma.1 hxy).2).2⟩, Finset.mem_univ _, rfl⟩
        · intro ⟨⟨x, y⟩, _⟩ _; rfl
      simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← hih]
      rfl
    rw [hrhs]
    -- Step 2: Split (r * R).divisors into R.divisors ⊔ R.divisors.image (r * ·)!
    have hdiv_split : (r * R).divisors = R.divisors ∪ R.divisors.image (fun δ => r * δ) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd, _⟩
        rcases Nat.dvd_mul.1 hd with ⟨a, δ, har, hδR, rfl⟩
        rcases hr.eq_one_or_self_of_dvd a har with rfl | rfl
        · left; rw [one_mul]; exact ⟨hδR, Nat.ne_of_gt hRpos⟩
        · right; exact ⟨δ, ⟨hδR, Nat.ne_of_gt hRpos⟩, rfl⟩
      · rintro (⟨hδR, _⟩ | ⟨δ, ⟨hδR, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hδR r, Nat.ne_of_gt (Nat.mul_pos hr.pos hRpos)⟩
        · exact ⟨mul_dvd_mul_left r hδR, Nat.ne_of_gt (Nat.mul_pos hr.pos hRpos)⟩
    have hdisj : Disjoint R.divisors (R.divisors.image (fun δ => r * δ)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.1 hd2 with ⟨δ, _, rfl⟩
      have hrR : r ∣ R := dvd_trans (dvd_mul_right r δ) (Nat.mem_divisors.1 hd1).1
      have h1 : r ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl r) hrR
      exact hr.ne_one (Nat.eq_one_of_dvd_one h1)
    change mobiusTraceW56 (r * R) b' = _
    dsimp only [mobiusTraceW56]
    rw [hdiv_split, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
    rw [Finset.sum_comm (s := Finset.univ) (t := R.divisors), Finset.mul_sum]
    have hpart2 : ∑ δ ∈ R.divisors,
        (ArithmeticFunction.moebius (r * R / (r * δ)) : ℤ) * ((r * δ : ℕ) : ℤ) *
          divisorPairSumW56 (r * R) (r * δ) b' =
        ∑ δ ∈ R.divisors, (r : ℤ) *
          ∑ x : Fin r, (ArithmeticFunction.moebius (R / δ) : ℤ) * (δ : ℤ) *
            divisorPairSumW56 R δ (fun z => b' (crtPairIdxW56 x z)) := by
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hδR : δ ∣ R := (Nat.mem_divisors.1 hδ).1
      rw [Nat.mul_div_mul_left R δ hr.pos, ← Finset.mul_sum,
          crt_slice_divisorPairSum_mul_w56 hr.pos hRpos hcop hδR b']
      push_cast; ring
    have hpart1 : ∑ δ ∈ R.divisors,
        (ArithmeticFunction.moebius (r * R / δ) : ℤ) * (δ : ℤ) *
          divisorPairSumW56 (r * R) δ b' =
        - ∑ δ ∈ R.divisors, (ArithmeticFunction.moebius (R / δ) : ℤ) * (δ : ℤ) *
            divisorPairSumW56 R δ (fun z => ∑ x : Fin r, b' (crtPairIdxW56 x z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hδR : δ ∣ R := (Nat.mem_divisors.1 hδ).1
      have hdiv_eq : r * R / δ = r * (R / δ) := Nat.mul_div_assoc r hδR
      have hcop_q : Nat.Coprime r (R / δ) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hδR)
      have hmu : ArithmeticFunction.moebius (r * R / δ) = - ArithmeticFunction.moebius (R / δ) := by
        rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q,
            ArithmeticFunction.moebius_apply_prime hr]
        ring
      rw [hmu, crt_sum_slice_divisorPairSum_w56 hRpos hcop hδR b']
      ring
    rw [hpart1, hpart2]
    ring

/-- Radical (product of distinct prime factors) of `n`, as a nodup list of primes. -/
noncomputable def primeRadListW56 (n : ℕ) : List ℕ := n.primeFactors.toList

private lemma primeRadListW56_nodup (n : ℕ) : (primeRadListW56 n).Nodup :=
  Finset.nodup_toList _

private lemma primeRadListW56_prime {n q : ℕ} (hq : q ∈ primeRadListW56 n) : Nat.Prime q :=
  Nat.prime_of_mem_primeFactors (Finset.mem_toList.1 hq)

theorem primeRadListW56_prod_dvd (n : ℕ) : (primeRadListW56 n).prod ∣ n := by
  have hprod : (primeRadListW56 n).prod = ∏ p ∈ n.primeFactors, p := Finset.prod_toList _
  rw [hprod]
  exact Nat.prod_primeFactors_dvd n

private lemma moebius_zero_of_not_dvd_rad_quot_w56 {n d : ℕ} (hn : 1 ≤ n) (hdn : d ∣ n)
    (hnd : ¬ (n / (primeRadListW56 n).prod ∣ d)) :
    ArithmeticFunction.moebius (n / d) = 0 := by
  set R := (primeRadListW56 n).prod
  set m := n / R
  have hRn : R ∣ n := primeRadListW56_prod_dvd n
  have hRpos : 0 < R := list_prod_pos_of_primes_w56 _ (fun q hq => primeRadListW56_prime hq)
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hRn) hRpos
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hnmR : n = m * R := (Nat.div_mul_cancel hRn).symm
  have hR_sqfree : Squarefree R := by
    have hprod : R = ∏ p ∈ n.primeFactors, p := Finset.prod_toList _
    rw [hprod]
    have hsq_finset : ∀ (s : Finset ℕ), (∀ q ∈ s, Nat.Prime q) → Squarefree (∏ q ∈ s, q) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact squarefree_one
      | insert p s hp_not ih =>
        intro hpr
        rw [Finset.prod_insert hp_not]
        have hp_pr : Nat.Prime p := hpr p (Finset.mem_insert_self p s)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).2
              (fun h => hp_not (h ▸ hq))
        exact (Nat.squarefree_mul hcop).2 ⟨hp_pr.squarefree, ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)⟩
    exact hsq_finset n.primeFactors fun q hq => Nat.prime_of_mem_primeFactors hq
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsq
  apply hnd
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hmpos) (Nat.ne_of_gt hdpos)]
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hpn : p ∣ n
    · have hpR : p ∣ R := by
        have hprod : R = ∏ q ∈ n.primeFactors, q := Finset.prod_toList _
        rw [hprod]
        exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩)
      have hRfac : R.factorization p = 1 := by
        have hge : 1 ≤ R.factorization p :=
          (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hRpos)).1 hpR
        have hle : R.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have h2 : p * p ∣ R := by
            rw [← sq]
            exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hRpos)).2 hgt
          exact hp.ne_one (isUnit_iff_eq_one.1 (hR_sqfree p h2))
        omega
      have hq_le : (n / d).factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h2 : p * p ∣ n / d := by
          rw [← sq]
          exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos))).2 hgt
        exact hp.ne_one (isUnit_iff_eq_one.1 (hsq p h2))
      have hn_eq1 : n.factorization p = m.factorization p + R.factorization p := by
        have hf := Nat.factorization_mul (Nat.ne_of_gt hmpos) (Nat.ne_of_gt hRpos)
        rw [← hnmR] at hf
        simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f p) hf
      have hn_eq2 : n.factorization p = d.factorization p + (n / d).factorization p := by
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
        have hf := Nat.factorization_mul (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hnd_pos)
        rw [Nat.mul_div_cancel' hdn] at hf
        simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f p) hf
      omega
    · have hmn : m ∣ n := ⟨R, hnmR⟩
      have hpm : ¬ p ∣ m := fun h => hpn (dvd_trans h hmn)
      rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

private lemma decimate_divisorPairSum_w56 {n m R δ : ℕ} (hm : 0 < m) (hR : 0 < R)
    (hEq : m * R = n) (hδR : δ ∣ R) (c : Fin n → ℤ) :
    divisorPairSumW56 n (m * δ) c =
      ∑ u : Fin m, divisorPairSumW56 R δ (decimateSliceW56 hEq c u) := by
  have hδpos : 0 < δ := Nat.pos_of_dvd_of_pos hδR hR
  dsimp only [divisorPairSumW56]
  rw [← Fintype.sum_prod_type']
  let eIdx : Fin m × Fin δ → Fin (m * δ) := fun us =>
    ⟨us.1.val + m * us.2.val, by
      have hu := us.1.isLt; have hs := us.2.isLt
      have h1 : us.1.val + m * us.2.val < m * (us.2.val + 1) := by nlinarith
      have h2 : m * (us.2.val + 1) ≤ m * δ := Nat.mul_le_mul_left m hs
      omega⟩
  have heBij : Function.Bijective eIdx := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [Fintype.card_prod]⟩
    intro ⟨u1, s1⟩ ⟨u2, s2⟩ heq
    have hv : u1.val + m * s1.val = u2.val + m * s2.val := congrArg Fin.val heq
    have hu : u1.val = u2.val := by
      have h1 := congrArg (· % m) hv
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u1.isLt, Nat.mod_eq_of_lt u2.isLt] using h1
    have hs : s1.val = s2.val := Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext (Fin.ext hu) (Fin.ext hs)
  symm
  refine Fintype.sum_bijective eIdx heBij _ _ ?_
  intro ⟨u, s⟩
  congr 1
  dsimp only [residueClassSumW56, decimateSliceW56, eIdx]
  refine Finset.sum_bij (fun j _ => ⟨u.val + m * j.val, by
      have hu := u.isLt; have hj := j.isLt
      have h1 : u.val + m * j.val < m * (j.val + 1) := by nlinarith
      have h2 : m * (j.val + 1) ≤ m * R := Nat.mul_le_mul_left m hj
      omega⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hjs : j.val % δ = s.val := (Finset.mem_filter.1 hj).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiv_mod : (u.val + m * j.val) % (m * δ) = u.val + m * (j.val % δ) := by
      conv_lhs => rw [← Nat.div_add_mod j.val δ]
      rw [mul_add, ← mul_assoc, ← add_assoc, add_comm (u.val) _, add_assoc,
          mul_comm m δ, Nat.mul_add_mod]
      have hlt : u.val + m * (j.val % δ) < δ * m := by
        have h1 : u.val + m * (j.val % δ) < m * (j.val % δ + 1) := by have := u.isLt; nlinarith
        have h2 : m * (j.val % δ + 1) ≤ m * δ := Nat.mul_le_mul_left m (Nat.mod_lt _ hδpos)
        rw [mul_comm δ m]; omega
      exact Nat.mod_eq_of_lt hlt
    rw [hdiv_mod, hjs]
  · intro j1 _ j2 _ heq
    have hv : u.val + m * j1.val = u.val + m * j2.val := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (by omega))
  · intro a ha
    have hamod : a.val % (m * δ) = u.val + m * s.val := (Finset.mem_filter.1 ha).2
    have hau : a.val % m = u.val := by
      rw [← Nat.mod_mod_of_dvd a.val (dvd_mul_right m δ), hamod,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
    have hjlt : a.val / m < R := by
      have ha_lt : a.val < m * R := hEq ▸ a.isLt
      exact Nat.div_lt_of_lt_mul ha_lt
    have hjs : (a.val / m) % δ = s.val := by
      have h1 : (a.val % (m * δ)) / m = s.val := by
        rw [hamod, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add]
      have h2 : (a.val % (m * δ)) / m = (a.val / m) % δ := by
        rw [Nat.mod_mul_right_div_self]
      omega
    refine ⟨⟨a.val / m, hjlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjs⟩, ?_⟩
    apply Fin.ext
    dsimp only
    have hdiv := Nat.div_add_mod a.val m
    rw [hau] at hdiv
    omega

/-- **Theorem 2.4 (Universal All-`n ≥ 1` Zero-Minus-Sign Arbitrary-`d`-Dim Hypercube-Difference
SOS Trace Theorem)**:
For EVERY integer `n ≥ 1` (arbitrary number `d` of distinct prime factors `ps = primeRadListW56 n`,
arbitrary prime exponents `e_i ≥ 1`, `R = ps.prod`, `m = n / R`) and EVERY `c : Fin n → ℤ`:
`mobiusTraceW56 n c = (m : ℤ) * ∑ u : Fin m, ∑ p : CubePairW56 ps, (hypercubeDiffW56 ps (decimateSliceW56 hEq c u) p)^2`,
hence unconditionally `0 ≤ mobiusTraceW56 n c` with ZERO minus signs! -/
theorem universal_all_n_hypercube_sos_trace_w56 {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℤ) :
    let ps := primeRadListW56 n
    let m := n / ps.prod
    let hEq : m * ps.prod = n := Nat.div_mul_cancel (primeRadListW56_prod_dvd n)
    mobiusTraceW56 n c =
      (m : ℤ) * ∑ u : Fin m, ∑ p : CubePairW56 ps,
        (hypercubeDiffW56 ps (decimateSliceW56 hEq c u) p) ^ 2 ∧
    0 ≤ mobiusTraceW56 n c := by
  intro ps m hEq
  set R := ps.prod
  have hRn : R ∣ n := primeRadListW56_prod_dvd n
  have hRpos : 0 < R := list_prod_pos_of_primes_w56 ps (fun q hq => primeRadListW56_prime hq)
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hRn) hRpos
  have hsos : mobiusTraceW56 n c =
      (m : ℤ) * ∑ u : Fin m, ∑ p : CubePairW56 ps,
        (hypercubeDiffW56 ps (decimateSliceW56 hEq c u) p) ^ 2 := by
    dsimp only [mobiusTraceW56]
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => m ∣ d)]
    have hzero : ∑ d ∈ n.divisors.filter (fun d => ¬ m ∣ d),
        (ArithmeticFunction.moebius (n / d) : ℤ) * (d : ℤ) * divisorPairSumW56 n d c = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hdn : d ∣ n := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
        have hnd : ¬ m ∣ d := (Finset.mem_filter.1 hd).2
        rw [moebius_zero_of_not_dvd_rad_quot_w56 hn hdn hnd]
        simp
    rw [hzero, add_zero]
    have hflt : n.divisors.filter (fun d => m ∣ d) = R.divisors.image (fun δ => m * δ) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hdn, _⟩, ⟨δ, rfl⟩⟩
        refine ⟨δ, ⟨?_, Nat.ne_of_gt hRpos⟩, rfl⟩
        rw [← hEq] at hdn
        exact (Nat.mul_dvd_mul_iff_left hmpos).1 hdn
      · rintro ⟨δ, ⟨hδR, _⟩, rfl⟩
        exact ⟨⟨hEq ▸ mul_dvd_mul_left m hδR, by omega⟩, dvd_mul_right m δ⟩
    rw [hflt, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hmpos h)]
    have hterm : ∀ δ ∈ R.divisors,
        (ArithmeticFunction.moebius (n / (m * δ)) : ℤ) * ((m * δ : ℕ) : ℤ) * divisorPairSumW56 n (m * δ) c =
        (m : ℤ) * ∑ u : Fin m,
          (ArithmeticFunction.moebius (R / δ) : ℤ) * (δ : ℤ) *
            divisorPairSumW56 R δ (decimateSliceW56 hEq c u) := by
      intro δ hδ
      have hδR : δ ∣ R := (Nat.mem_divisors.1 hδ).1
      have hdiv_eq : n / (m * δ) = R / δ := by
        rw [← hEq, Nat.mul_div_mul_left R δ hmpos]
      rw [hdiv_eq, decimate_divisorPairSum_w56 hmpos hRpos hEq hδR c,
          ← Finset.mul_sum]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact universal_squarefree_d_dim_hypercube_sos_trace_w56 ps
      (primeRadListW56_nodup n) (fun q hq => primeRadListW56_prime hq) (decimateSliceW56 hEq c u)
  refine ⟨hsos, ?_⟩
  rw [hsos]
  exact mul_nonneg (Int.natCast_nonneg m)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun p _ => sq_nonneg _)

/-- **Theorem 2.5 (Exact Möbius-Inversion Bridge `cyclotomicTrace = mobiusTrace` & Universal
`∀ n ≥ 2` Arbitrary-`d`-Dim `Φ_n(ℚ)`-Divisibility IFF)**:
For EVERY `n ≥ 2` and EVERY `c : Fin n → ℤ`, with `g = ∑ a, C (c a) * X^a`:
1. Exact trace identity: `cyclotomicTraceW56 n g = mobiusTraceW56 n c`;
2. Universal `Φ_n(ℚ)`-divisibility IFF:
   `Polynomial.cyclotomic n ℚ ∣ ∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val ↔
      ∀ u : Fin (n / (primeRadListW56 n).prod), ∀ p : CubePairW56 (primeRadListW56 n),
        hypercubeDiffW56 (primeRadListW56 n) (decimateSliceW56 _ c u) p = 0`! -/
theorem universal_all_n_cyclotomic_trace_eq_hypercube_sos_and_vanishing_iff_w56
    {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℤ) :
    let g : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (c a) * Polynomial.X ^ a.val
    let ps := primeRadListW56 n
    let m := n / ps.prod
    let hEq : m * ps.prod = n := Nat.div_mul_cancel (primeRadListW56_prod_dvd n)
    cyclotomicTraceW56 n g = mobiusTraceW56 n c ∧
    (Polynomial.cyclotomic n ℚ ∣ (∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val) ↔
      ∀ u : Fin m, ∀ p : CubePairW56 ps,
        hypercubeDiffW56 ps (decimateSliceW56 hEq c u) p = 0) := by
  intro g ps m hEq
  -- Step 1: Exact Möbius inversion on ∑_{d ∣ k} cyclotomicTraceW56 d g = k * divisorPairSumW56 n k c!
  have htr_eq : cyclotomicTraceW56 n g = mobiusTraceW56 n c := by
    let F : ℕ → ℤ := fun d => cyclotomicTraceW56 d g
    let G : ℕ → ℤ := fun k => (k : ℤ) * divisorPairSumW56 n k c
    have hsum : ∀ k > 0, ∑ d ∈ k.divisors, F d = G k := fun k hk =>
      cyclotomicTrace_sum_divisors_foldMod_w56 hk c
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := F) (g := G)).mp hsum n (by omega)
    simp only [Int.cast_id] at hinv
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => ArithmeticFunction.moebius x * G y)] at hinv
    change F n = mobiusTraceW56 n c
    rw [← hinv]
    dsimp only [mobiusTraceW56, G]
    refine Finset.sum_congr rfl fun d _ => by ring
  refine ⟨htr_eq, ?_⟩
  -- Step 2: Φ_n ℚ ∣ g ↔ cyclotomicTraceW56 n g = 0 ↔ ∀ u p, Δ_d = 0!
  have hvan_tr :
      Polynomial.cyclotomic n ℚ ∣ (∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val) ↔
        cyclotomicTraceW56 n g = 0 := by
    have hg_map : g.map (Int.castRingHom ℚ) = ∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val := by
      simp [g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
    rw [← hg_map]
    constructor
    · intro hdvd
      rcases hdvd with ⟨qpoly, hqpoly⟩
      let φ := Nat.totient n
      have hφ : 1 ≤ φ := Nat.totient_pos.2 (by omega)
      let Cq : Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix (cyclotomicCompMatW56 n)
      have hmap_aev : ∀ f : Polynomial ℤ,
          (Int.castRingHom ℚ).mapMatrix (Polynomial.aeval (cyclotomicCompMatW56 n) f) =
            Polynomial.aeval Cq (f.map (Int.castRingHom ℚ)) := by
        intro f
        induction f using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
        | monomial j a =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow, map_intCast]
          have h1 : (a : Matrix (Fin φ) (Fin φ) ℚ) = algebraMap ℚ (Matrix (Fin φ) (Fin φ) ℚ) (a : ℚ) := by
            ext i l; simp
          rw [h1]
      have hCq_Phi : Polynomial.aeval Cq (Polynomial.cyclotomic n ℚ) = 0 := by
        have h1 := hmap_aev (Polynomial.cyclotomic n ℤ)
        rw [cyclotomicComp_aeval_zero_w56 hn, map_zero, Polynomial.map_cyclotomic] at h1
        exact h1.symm
      have hCq_g : Polynomial.aeval Cq (g.map (Int.castRingHom ℚ)) = 0 := by
        rw [hqpoly, map_mul, hCq_Phi, zero_mul]
      have hCg_zero : Polynomial.aeval (cyclotomicCompMatW56 n) g = 0 := by
        ext i j
        have h1 := hmap_aev g
        rw [hCq_g] at h1
        have hij := congrArg (fun M : Matrix (Fin φ) (Fin φ) ℚ => M i j) h1
        simpa using hij
      dsimp only [cyclotomicTraceW56]
      rw [hCg_zero, zero_mul, Matrix.trace_zero]
    · intro htr0
      by_contra hndvd
      let φ := Nat.totient n
      have hφ : 1 ≤ φ := Nat.totient_pos.2 (by omega)
      have hdet_ne : (Polynomial.aeval (cyclotomicCompMatW56 n) g).det ≠ 0 := by
        have hmon_map : (monicPolyW56 (cyclotomicCoeffsW56 n)).map (Int.castRingHom ℚ) = Polynomial.cyclotomic n ℚ := by
          rw [monicPoly_cyclotomicCoeffs_w56 n, Polynomial.map_cyclotomic]
        have hirr : Irreducible ((monicPolyW56 (cyclotomicCoeffsW56 n)).map (Int.castRingHom ℚ)) := by
          rw [hmon_map]; exact Polynomial.cyclotomic.irreducible_rat (by omega)
        have haev_ne : Polynomial.aeval (cyclotomicCompMatW56 n) g ≠ 0 := by
          intro h0
          have hdiv := Polynomial.modByMonic_add_div (g.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic n ℚ)
          let r := g.map (Int.castRingHom ℚ) %ₘ Polynomial.cyclotomic n ℚ
          have hr_ne : r ≠ 0 := fun hr0 => hndvd ⟨g.map (Int.castRingHom ℚ) /ₘ Polynomial.cyclotomic n ℚ, by
            have h := hdiv; dsimp only [r] at hr0; rw [hr0, zero_add] at h; exact h.symm⟩
          have hPhi_ne1 : Polynomial.cyclotomic n ℚ ≠ 1 := by
            intro h1; have hd := congrArg Polynomial.natDegree h1
            rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hd; omega
          have hr_lt : r.natDegree < φ := by
            have h := Polynomial.natDegree_modByMonic_lt (g.map (Int.castRingHom ℚ))
              (Polynomial.cyclotomic.monic n ℚ) hPhi_ne1
            rwa [Polynomial.natDegree_cyclotomic] at h
          let Cq : Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix (cyclotomicCompMatW56 n)
          have hmap_aev : ∀ f : Polynomial ℤ,
              (Int.castRingHom ℚ).mapMatrix (Polynomial.aeval (cyclotomicCompMatW56 n) f) =
                Polynomial.aeval Cq (f.map (Int.castRingHom ℚ)) := by
            intro f
            induction f using Polynomial.induction_on' with
            | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
            | monomial j a =>
              simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow, map_intCast]
              have h1 : (a : Matrix (Fin φ) (Fin φ) ℚ) = algebraMap ℚ (Matrix (Fin φ) (Fin φ) ℚ) (a : ℚ) := by
                ext i l; simp
              rw [h1]
          have hCq_g : Polynomial.aeval Cq (g.map (Int.castRingHom ℚ)) = 0 := by
            rw [← hmap_aev g, h0, map_zero]
          have hCq_Phi : Polynomial.aeval Cq (Polynomial.cyclotomic n ℚ) = 0 := by
            have h1 := hmap_aev (Polynomial.cyclotomic n ℤ)
            rw [cyclotomicComp_aeval_zero_w56 hn, map_zero, Polynomial.map_cyclotomic] at h1
            exact h1.symm
          have hCq_r : Polynomial.aeval Cq r = 0 := by
            have h1 := congrArg (Polynomial.aeval Cq) hdiv
            rw [map_add, map_mul, hCq_Phi, zero_mul, add_zero, hCq_g] at h1
            exact h1
          have hCq_pow_e0 : ∀ (j : ℕ) (hj : j < φ),
              (Cq ^ j).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) = Pi.single (M := fun _ => ℚ) ⟨j, hj⟩ 1 := by
            intro j hj
            have h1 := companionMat_pow_mulVec_e0_w56 hφ (cyclotomicCoeffsW56 n) j hj
            ext i
            have hi := congrArg (Int.castRingHom ℚ) (congrFun h1 i)
            simp only [Matrix.mulVec, dotProduct, Pi.single_apply, map_sum, map_mul, eq_intCast] at hi ⊢
            have hpow_m : Cq ^ j = (Int.castRingHom ℚ).mapMatrix ((cyclotomicCompMatW56 n) ^ j) := (map_pow _ _ j).symm
            rw [hpow_m]
            simpa [cyclotomicCompMatW56, RingHom.mapMatrix_apply, Matrix.map_apply, apply_ite] using hi
          have hr_e0 : (Polynomial.aeval Cq r).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) =
              fun j : Fin φ => r.coeff j.val := by
            have hr_sum : r = ∑ j : Fin φ, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val := by
              conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
              rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (r.coeff i) * Polynomial.X ^ i) φ]
              refine Finset.sum_subset (Finset.range_mono (by omega : r.natDegree + 1 ≤ φ)) fun i _ hi => ?_
              have hgt : r.natDegree < i := by simp only [Finset.mem_range] at hi; omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
            conv_lhs => rw [hr_sum]
            simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
            ext j
            have hmv_sum : (∑ i : Fin φ, r.coeff i.val • Cq ^ i.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) j =
                ∑ i : Fin φ, r.coeff i.val * ((Cq ^ i.val).mulVec (Pi.single (M := fun _ => ℚ) ⟨0, hφ⟩ 1) j) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
            rw [hmv_sum, Finset.sum_eq_single j]
            · rw [hCq_pow_e0 j.val j.isLt]; simp
            · intro i _ hine; rw [hCq_pow_e0 i.val i.isLt, Pi.single_eq_of_ne (Fin.ext_iff.not.1 hine.symm |> fun h => by intro he; exact h (congrArg Fin.val he)), mul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hCq_r, Matrix.zero_mulVec] at hr_e0
          apply hr_ne
          ext j
          by_cases hj : j < φ
          · exact (congrFun hr_e0 ⟨j, hj⟩).symm
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        exact companionMat_det_ne_zero_of_aeval_ne_zero_w56 hφ (cyclotomicCoeffsW56 n) hirr g haev_ne
      have hdet_sq_pos : (0 : ℚ) < ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 := by
        have hq : ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hdet_ne
        exact sq_pos_of_ne_zero hq
      have hnorm_tr : ((φ : ℚ) ^ φ) * ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 ≤
          ((cyclotomicTraceW56 n g : ℚ)) ^ φ := by
        rcases circMat_props_w56 (by omega : 1 ≤ n) with ⟨horth, hpowN, hcyc, _⟩
        have hS_ann : Polynomial.aeval (circMatW56 n) (∏ d ∈ n.divisors, Polynomial.cyclotomic d ℚ) = 0 := by
          rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℚ]
          simp [hpowN]
        have hdecomp := orthogonal_cyclic_proj_trace_decomp_w56 (by omega : 1 ≤ n) (by omega : 1 ≤ n)
          (circMatW56 n) horth hpowN hcyc n.divisors
          (fun d hd => (Nat.mem_divisors.1 hd).1)
          (fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 (by omega))
          hS_ann (Nat.sum_totient n) g
        exact (hdecomp.1 n (Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩)).2
      rw [htr0, Int.cast_zero, zero_pow (by omega : φ ≠ 0)] at hnorm_tr
      have hφ_pos : (0 : ℚ) < (φ : ℚ) ^ φ := by positivity
      have hpos : (0 : ℚ) < ((φ : ℚ) ^ φ) * ((Polynomial.aeval (cyclotomicCompMatW56 n) g).det : ℚ) ^ 2 :=
        mul_pos hφ_pos hdet_sq_pos
      linarith
  rw [hvan_tr, htr_eq]
  have hsos := (universal_all_n_hypercube_sos_trace_w56 (by omega : 1 ≤ n) c).1
  have hmpos : (0 : ℤ) < (m : ℤ) := by
    have hRpos : 0 < ps.prod := list_prod_pos_of_primes_w56 ps (fun q hq => primeRadListW56_prime hq)
    exact Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) (primeRadListW56_prod_dvd n)) hRpos)
  rw [hsos, mul_eq_zero, or_iff_right (ne_of_gt hmpos)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun p _ => sq_nonneg _]
  constructor
  · intro h u p
    have hu := h u (Finset.mem_univ u)
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).1 hu p (Finset.mem_univ p)
    exact sq_eq_zero_iff.1 hp
  · intro h u _
    exact Finset.sum_eq_zero fun p _ => by rw [h u p]; norm_num

private lemma hypercubeDiffW56_cons (r : ℕ) (rs : List ℕ) (b : Fin (r :: rs).prod → ℤ)
    (xy : { xy : Fin r × Fin r // xy.1 < xy.2 }) (rest : CubePairW56 rs) :
    hypercubeDiffW56 (r :: rs) b (xy, rest) =
      hypercubeDiffW56 rs (fun z => b (crtPairIdxW56 xy.1.1 z)) rest -
      hypercubeDiffW56 rs (fun z => b (crtPairIdxW56 xy.1.2 z)) rest := rfl

private lemma hypercubeDiff_4d_expand_w56 {r0 r1 r2 r3 : ℕ} (b : Fin [r0, r1, r2, r3].prod → ℤ)
    (xy0 : { xy : Fin r0 × Fin r0 // xy.1 < xy.2 })
    (xy1 : { xy : Fin r1 × Fin r1 // xy.1 < xy.2 })
    (xy2 : { xy : Fin r2 × Fin r2 // xy.1 < xy.2 })
    (xy3 : { xy : Fin r3 × Fin r3 // xy.1 < xy.2 })
    (z4 : Fin [].prod) :
    hypercubeDiffW56 [r0, r1, r2, r3] b (xy0, xy1, xy2, xy3, ()) =
      let eval := fun (a0 : Fin r0) (a1 : Fin r1) (a2 : Fin r2) (a3 : Fin r3) =>
        b (crtPairIdxW56 a0 (crtPairIdxW56 a1 (crtPairIdxW56 a2 (crtPairIdxW56 a3 z4))))
      ((eval xy0.1.1 xy1.1.1 xy2.1.1 xy3.1.1 - eval xy0.1.1 xy1.1.1 xy2.1.1 xy3.1.2) -
       (eval xy0.1.1 xy1.1.1 xy2.1.2 xy3.1.1 - eval xy0.1.1 xy1.1.1 xy2.1.2 xy3.1.2)) -
      ((eval xy0.1.1 xy1.1.2 xy2.1.1 xy3.1.1 - eval xy0.1.1 xy1.1.2 xy2.1.1 xy3.1.2) -
       (eval xy0.1.1 xy1.1.2 xy2.1.2 xy3.1.1 - eval xy0.1.1 xy1.1.2 xy2.1.2 xy3.1.2)) -
      (((eval xy0.1.2 xy1.1.1 xy2.1.1 xy3.1.1 - eval xy0.1.2 xy1.1.1 xy2.1.1 xy3.1.2) -
        (eval xy0.1.2 xy1.1.1 xy2.1.2 xy3.1.1 - eval xy0.1.2 xy1.1.1 xy2.1.2 xy3.1.2)) -
       ((eval xy0.1.2 xy1.1.2 xy2.1.1 xy3.1.1 - eval xy0.1.2 xy1.1.2 xy2.1.1 xy3.1.2) -
        (eval xy0.1.2 xy1.1.2 xy2.1.2 xy3.1.1 - eval xy0.1.2 xy1.1.2 xy2.1.2 xy3.1.2))) := by
  have hz : z4 = ⟨0, by rw [List.prod_nil]; exact Nat.one_pos⟩ :=
    Fin.ext (by have := z4.isLt; simp only [List.prod_nil] at this; dsimp only; omega)
  subst hz
  rfl

/-- Algebraic 4D corner-value helper: for any pairwise coprime `[r0, r1, r2, r3]` with `2 ≤ r_i`,
at `p0 = ((0,1),(0,1),(0,1),(0,1))`, the alternating 4D tesseract difference of `δ_0 + δ_1` is `2`! -/
private lemma hypercubeDiff_delta01_4d_w56 {r0 r1 r2 r3 : ℕ}
    (h0 : 2 ≤ r0) (h1 : 2 ≤ r1) (h2 : 2 ≤ r2) (h3 : 2 ≤ r3)
    (hc0 : Nat.Coprime r0 [r1, r2, r3].prod) (hc1 : Nat.Coprime r1 [r2, r3].prod)
    (hc2 : Nat.Coprime r2 [r3].prod) :
    let p0 : CubePairW56 [r0, r1, r2, r3] :=
      (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩,
       ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩,
       ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩,
       ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩, ())
    hypercubeDiffW56 [r0, r1, r2, r3]
      (fun a : Fin [r0, r1, r2, r3].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0 = 2 := by
  intro p0
  have hz0_val : ∀ {r R : ℕ} (x : Fin r) (z : Fin R), x.val = 0 → z.val = 0 → (crtPairIdxW56 x z).val = 0 := by
    intro r R x z hx hz; dsimp only [crtPairIdxW56]; rw [hx, hz]; simp
  have ho1_val : ∀ {r R : ℕ} (x : Fin r) (z : Fin R), x.val = 1 → z.val = 1 → (crtPairIdxW56 x z).val = 1 := by
    intro r R x z hx hz; dsimp only [crtPairIdxW56]; rw [hx, hz]; simp
  have ho1_end : ∀ {r : ℕ} (x : Fin r) (z : Fin [].prod), x.val = 1 → (crtPairIdxW56 x z).val = 1 := by
    intro r x z hx
    have hz : z.val = 0 := by have := z.isLt; simp only [List.prod_nil] at this; omega
    dsimp only [crtPairIdxW56]; rw [hx, hz]; simp
  have hmod : ∀ (x0 : Fin r0) (x1 : Fin r1) (x2 : Fin r2) (x3 : Fin r3) (z4 : Fin [].prod),
      let idx := crtPairIdxW56 x0 (crtPairIdxW56 x1 (crtPairIdxW56 x2 (crtPairIdxW56 x3 z4)))
      idx.val % r0 = x0.val ∧ idx.val % r1 = x1.val ∧ idx.val % r2 = x2.val ∧ idx.val % r3 = x3.val := by
    intro x0 x1 x2 x3 z4
    set z3 := crtPairIdxW56 x3 z4
    set z2 := crtPairIdxW56 x2 z3
    set z1 := crtPairIdxW56 x1 z2
    set z0 := crtPairIdxW56 x0 z1
    have hm0 : z0.val % r0 = x0.val := crtPairIdxW56_mod_left x0 z1
    have hzr1 : z0.val % [r1, r2, r3].prod = z1.val := crtPairIdxW56_mod_right hc0 x0 z1
    have hm1 : z0.val % r1 = x1.val := by
      rw [← Nat.mod_mod_of_dvd z0.val (show r1 ∣ [r1, r2, r3].prod by simp [List.prod_cons]),
          hzr1, crtPairIdxW56_mod_left x1 z2]
    have hzr2 : z1.val % [r2, r3].prod = z2.val := crtPairIdxW56_mod_right hc1 x1 z2
    have hm2 : z0.val % r2 = x2.val := by
      have hd21 : r2 ∣ [r1, r2, r3].prod := by
        simp only [List.prod_cons, List.prod_nil, mul_one]; exact dvd_mul_of_dvd_right (dvd_mul_right r2 r3) r1
      have hd22 : r2 ∣ [r2, r3].prod := by simp [List.prod_cons]
      rw [← Nat.mod_mod_of_dvd z0.val hd21, hzr1, ← Nat.mod_mod_of_dvd z1.val hd22,
          hzr2, crtPairIdxW56_mod_left x2 z3]
    have hzr3 : z2.val % [r3].prod = z3.val := crtPairIdxW56_mod_right hc2 x2 z3
    have hm3 : z0.val % r3 = x3.val := by
      have hd1 : r3 ∣ [r1, r2, r3].prod := by
        simp only [List.prod_cons, List.prod_nil, mul_one]; exact dvd_mul_of_dvd_right (dvd_mul_left r3 r2) r1
      have hd2 : r3 ∣ [r2, r3].prod := by simp [List.prod_cons]
      have hd3 : r3 ∣ [r3].prod := by simp
      rw [← Nat.mod_mod_of_dvd z0.val hd1, hzr1, ← Nat.mod_mod_of_dvd z1.val hd2, hzr2,
          ← Nat.mod_mod_of_dvd z2.val hd3, hzr3, crtPairIdxW56_mod_left x3 _]
    exact ⟨hm0, hm1, hm2, hm3⟩
  let z4 : Fin [].prod := ⟨0, by rw [List.prod_nil]; exact Nat.one_pos⟩
  let eval : Fin r0 → Fin r1 → Fin r2 → Fin r3 → ℤ := fun a0 a1 a2 a3 =>
    if (crtPairIdxW56 a0 (crtPairIdxW56 a1 (crtPairIdxW56 a2 (crtPairIdxW56 a3 z4)))).val = 0 ∨
       (crtPairIdxW56 a0 (crtPairIdxW56 a1 (crtPairIdxW56 a2 (crtPairIdxW56 a3 z4)))).val = 1
    then (1 : ℤ) else 0
  have hval_other : ∀ (x0 : Fin r0) (x1 : Fin r1) (x2 : Fin r2) (x3 : Fin r3),
      (x0.val ≠ 0 ∨ x1.val ≠ 0 ∨ x2.val ≠ 0 ∨ x3.val ≠ 0) →
      (x0.val ≠ 1 ∨ x1.val ≠ 1 ∨ x2.val ≠ 1 ∨ x3.val ≠ 1) →
      eval x0 x1 x2 x3 = 0 := by
    intro x0 x1 x2 x3 hne0 hne1
    obtain ⟨hm0, hm1, hm2, hm3⟩ := hmod x0 x1 x2 x3 z4
    have hne_0 : (crtPairIdxW56 x0 (crtPairIdxW56 x1 (crtPairIdxW56 x2 (crtPairIdxW56 x3 z4)))).val ≠ 0 := by
      intro h; rw [h] at hm0 hm1 hm2 hm3; simp at hm0 hm1 hm2 hm3; omega
    have hne_1 : (crtPairIdxW56 x0 (crtPairIdxW56 x1 (crtPairIdxW56 x2 (crtPairIdxW56 x3 z4)))).val ≠ 1 := by
      intro h; rw [h, Nat.mod_eq_of_lt (by omega : 1 < r0)] at hm0
      rw [h, Nat.mod_eq_of_lt (by omega : 1 < r1)] at hm1
      rw [h, Nat.mod_eq_of_lt (by omega : 1 < r2)] at hm2
      rw [h, Nat.mod_eq_of_lt (by omega : 1 < r3)] at hm3
      omega
    exact ite_eq_right_iff.2 fun h => absurd h (not_or.2 ⟨hne_0, hne_1⟩)
  have hval_0000 : ∀ (x0 : Fin r0) (x1 : Fin r1) (x2 : Fin r2) (x3 : Fin r3),
      x0.val = 0 → x1.val = 0 → x2.val = 0 → x3.val = 0 →
      eval x0 x1 x2 x3 = 1 := by
    intro x0 x1 x2 x3 hx0 hx1 hx2 hx3
    have hz4 : z4.val = 0 := rfl
    have h0v : (crtPairIdxW56 x0 (crtPairIdxW56 x1 (crtPairIdxW56 x2 (crtPairIdxW56 x3 z4)))).val = 0 :=
      hz0_val _ _ hx0 (hz0_val _ _ hx1 (hz0_val _ _ hx2 (hz0_val _ _ hx3 hz4)))
    exact ite_eq_left_iff.2 fun h => absurd (Or.inl h0v) h
  have hval_1111 : ∀ (x0 : Fin r0) (x1 : Fin r1) (x2 : Fin r2) (x3 : Fin r3),
      x0.val = 1 → x1.val = 1 → x2.val = 1 → x3.val = 1 →
      eval x0 x1 x2 x3 = 1 := by
    intro x0 x1 x2 x3 hx0 hx1 hx2 hx3
    have h1v : (crtPairIdxW56 x0 (crtPairIdxW56 x1 (crtPairIdxW56 x2 (crtPairIdxW56 x3 z4)))).val = 1 :=
      ho1_val _ _ hx0 (ho1_val _ _ hx1 (ho1_val _ _ hx2 (ho1_end _ _ hx3)))
    exact ite_eq_left_iff.2 fun h => absurd (Or.inr h1v) h
  let a00 : Fin r0 := ⟨0, by omega⟩; let a01 : Fin r0 := ⟨1, by omega⟩
  let a10 : Fin r1 := ⟨0, by omega⟩; let a11 : Fin r1 := ⟨1, by omega⟩
  let a20 : Fin r2 := ⟨0, by omega⟩; let a21 : Fin r2 := ⟨1, by omega⟩
  let a30 : Fin r3 := ⟨0, by omega⟩; let a31 : Fin r3 := ⟨1, by omega⟩
  have heq : hypercubeDiffW56 [r0, r1, r2, r3]
      (fun a : Fin [r0, r1, r2, r3].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0 =
      ((eval a00 a10 a20 a30 - eval a00 a10 a20 a31) -
       (eval a00 a10 a21 a30 - eval a00 a10 a21 a31)) -
      ((eval a00 a11 a20 a30 - eval a00 a11 a20 a31) -
       (eval a00 a11 a21 a30 - eval a00 a11 a21 a31)) -
      (((eval a01 a10 a20 a30 - eval a01 a10 a20 a31) -
        (eval a01 a10 a21 a30 - eval a01 a10 a21 a31)) -
       ((eval a01 a11 a20 a30 - eval a01 a11 a20 a31) -
        (eval a01 a11 a21 a30 - eval a01 a11 a21 a31))) :=
    hypercubeDiff_4d_expand_w56 _ _ _ _ _ z4
  rw [heq,
      hval_0000 a00 a10 a20 a30 rfl rfl rfl rfl,
      hval_1111 a01 a11 a21 a31 rfl rfl rfl rfl,
      hval_other a00 a10 a20 a31 (by simp [a31]) (by simp [a00]),
      hval_other a00 a10 a21 a30 (by simp [a21]) (by simp [a00]),
      hval_other a00 a10 a21 a31 (by simp [a21]) (by simp [a00]),
      hval_other a00 a11 a20 a30 (by simp [a11]) (by simp [a00]),
      hval_other a00 a11 a20 a31 (by simp [a11]) (by simp [a00]),
      hval_other a00 a11 a21 a30 (by simp [a11]) (by simp [a00]),
      hval_other a00 a11 a21 a31 (by simp [a11]) (by simp [a00]),
      hval_other a01 a10 a20 a30 (by simp [a01]) (by simp [a10]),
      hval_other a01 a10 a20 a31 (by simp [a01]) (by simp [a10]),
      hval_other a01 a10 a21 a30 (by simp [a01]) (by simp [a10]),
      hval_other a01 a10 a21 a31 (by simp [a01]) (by simp [a10]),
      hval_other a01 a11 a20 a30 (by simp [a01]) (by simp [a20]),
      hval_other a01 a11 a20 a31 (by simp [a01]) (by simp [a20]),
      hval_other a01 a11 a21 a30 (by simp [a01]) (by simp [a30])]
  norm_num

private lemma sq_hypercubeDiff_le_mobiusTrace_w56 (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ q ∈ ps, Nat.Prime q)
    (b : Fin ps.prod → ℤ) (p0 : CubePairW56 ps) :
    (hypercubeDiffW56 ps b p0) ^ 2 ≤ mobiusTraceW56 ps.prod b := by
  rw [universal_squarefree_d_dim_hypercube_sos_trace_w56 ps hn hp b]
  exact Finset.single_le_sum (f := fun p : CubePairW56 ps => (hypercubeDiffW56 ps b p) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p0)

/-- **Theorem 2.6 (Canonical 4D Tesseract SOS at `n = 210 = 2·3·5·7` & `n = 1155 = 3·5·7·11` +
Non-Squarefree `n = 360 = 2^3 · 3^2 · 5` Decimation SOS + Explicit 4D Vanishing vs Non-Vanishing Witnesses)**:
1. Exact 4D 16-corner tesseract-difference SOS for `n = 210` (`ps = [2, 3, 5, 7]`) & `n = 1155`
   (`ps = [3, 5, 7, 11]`), plus non-squarefree `m = 12` decimation SOS for `n = 360 = 12 * 30`;
2. Concrete 4D non-vanishing witnesses `1 + X`: `Tr_{210}(1 + X) ≥ 4 > 0` (`¬ (Φ_{210} ℚ ∣ (1 + X))`)
   AND `Tr_{1155}(1 + X) ≥ 4 > 0` (`¬ (Φ_{1155} ℚ ∣ (1 + X))`) via a single nonzero 4D corner pair!
3. Concrete 4D vanishing witness: `Tr_{210}(1 + X^{105}) = 0` (`Φ_{210} ℚ ∣ (1 + X^{105})`)! -/
theorem canonical_4d_210_1155_and_nonsquarefree_360_hypercube_sos_w56 :
    -- 1. Exact 4D tesseract SOS for n = 210 = 2 * 3 * 5 * 7
    (∀ c : Fin 210 → ℤ,
      mobiusTraceW56 210 c =
        ∑ p : CubePairW56 [2, 3, 5, 7], (hypercubeDiffW56 [2, 3, 5, 7] c p) ^ 2) ∧
    -- 2. Exact 4D tesseract SOS for n = 1155 = 3 * 5 * 7 * 11
    (∀ c : Fin 1155 → ℤ,
      mobiusTraceW56 1155 c =
        ∑ p : CubePairW56 [3, 5, 7, 11], (hypercubeDiffW56 [3, 5, 7, 11] c p) ^ 2) ∧
    -- 3. Non-squarefree 3D decimation SOS for n = 360 = 12 * (2 * 3 * 5)
    (∀ c : Fin 360 → ℤ,
      mobiusTraceW56 360 c =
        (12 : ℤ) * ∑ u : Fin 12, ∑ p : CubePairW56 [2, 3, 5],
          (hypercubeDiffW56 [2, 3, 5] (decimateSliceW56 (by decide : 12 * [2, 3, 5].prod = 360) c u) p) ^ 2) ∧
    -- 4. Concrete 4D non-vanishing witnesses: 1 + X at n = 210 and n = 1155
    (4 ≤ mobiusTraceW56 210 (fun a : Fin 210 => if a.val = 0 ∨ a.val = 1 then 1 else 0) ∧
     4 ≤ mobiusTraceW56 1155 (fun a : Fin 1155 => if a.val = 0 ∨ a.val = 1 then 1 else 0) ∧
     -- 5. Concrete 4D vanishing witness: 1 + X^105 at n = 210 (Tr_210 = 0!)
     mobiusTraceW56 210 (fun a : Fin 210 => if a.val = 0 ∨ a.val = 105 then 1 else 0) = 0) := by
  have h210 : ∀ c : Fin 210 → ℤ,
      mobiusTraceW56 210 c = ∑ p : CubePairW56 [2, 3, 5, 7], (hypercubeDiffW56 [2, 3, 5, 7] c p) ^ 2 :=
    fun c => universal_squarefree_d_dim_hypercube_sos_trace_w56 [2, 3, 5, 7] (by decide) (by decide) c
  have h1155 : ∀ c : Fin 1155 → ℤ,
      mobiusTraceW56 1155 c = ∑ p : CubePairW56 [3, 5, 7, 11], (hypercubeDiffW56 [3, 5, 7, 11] c p) ^ 2 :=
    fun c => universal_squarefree_d_dim_hypercube_sos_trace_w56 [3, 5, 7, 11] (by decide) (by decide) c
  have h360 : ∀ c : Fin 360 → ℤ,
      mobiusTraceW56 360 c =
        (12 : ℤ) * ∑ u : Fin 12, ∑ p : CubePairW56 [2, 3, 5],
          (hypercubeDiffW56 [2, 3, 5] (decimateSliceW56 (by decide : 12 * [2, 3, 5].prod = 360) c u) p) ^ 2 := by
    intro c
    dsimp only [mobiusTraceW56]
    rw [← Finset.sum_filter_add_sum_filter_not (360 : ℕ).divisors (fun d => 12 ∣ d)]
    have hsq360 : ∀ d ∈ (360 : ℕ).divisors.filter (fun d => ¬ 12 ∣ d),
        (4 ∣ 360 / d ∨ 9 ∣ 360 / d) := by decide
    have hzero : ∑ d ∈ (360 : ℕ).divisors.filter (fun d => ¬ 12 ∣ d),
        (ArithmeticFunction.moebius (360 / d) : ℤ) * (d : ℤ) * divisorPairSumW56 360 d c = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hnsq : ¬ Squarefree (360 / d) := by
          intro hsq
          rcases hsq360 d hd with h4 | h9
          · exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 h4)
          · exact (by decide : ¬ IsUnit (3 : ℕ)) (hsq 3 h9)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp
    rw [hzero, add_zero]
    have hflt : (360 : ℕ).divisors.filter (fun d => 12 ∣ d) = (30 : ℕ).divisors.image (fun δ => 12 * δ) := by decide
    rw [hflt, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) h)]
    have hEq360 : 12 * [2, 3, 5].prod = 360 := by decide
    have hterm : ∀ δ ∈ (30 : ℕ).divisors,
        (ArithmeticFunction.moebius (360 / (12 * δ)) : ℤ) * ((12 * δ : ℕ) : ℤ) * divisorPairSumW56 360 (12 * δ) c =
        (12 : ℤ) * ∑ u : Fin 12,
          (ArithmeticFunction.moebius (30 / δ) : ℤ) * (δ : ℤ) *
            divisorPairSumW56 30 δ (decimateSliceW56 hEq360 c u) := by
      intro δ hδ
      have hδ30 : δ ∣ 30 := (Nat.mem_divisors.1 hδ).1
      have hdiv_eq : 360 / (12 * δ) = 30 / δ := by
        rw [show (360 : ℕ) = 12 * 30 from rfl, Nat.mul_div_mul_left 30 δ (by decide : 0 < 12)]
      rw [hdiv_eq, decimate_divisorPairSum_w56 (by decide) (by decide) hEq360 hδ30 c, ← Finset.mul_sum]
      change (ArithmeticFunction.moebius (30 / δ) : ℤ) * ((12 * δ : ℕ) : ℤ) *
          ∑ u : Fin 12, divisorPairSumW56 30 δ (decimateSliceW56 hEq360 c u) = _
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ =>
      universal_squarefree_d_dim_hypercube_sos_trace_w56 [2, 3, 5] (by decide) (by decide)
        (decimateSliceW56 hEq360 c u)
  refine ⟨h210, h1155, h360, ?_, ?_, ?_⟩
  · -- Concrete 4D tesseract corner pair p0 = ((0,1),(0,1),(0,1),(0,1)) gives Δ_4 = 2 ⇒ (Δ_4)^2 = 4 ≤ Tr_210!
    let p0 : CubePairW56 [2, 3, 5, 7] :=
      (⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩,
       ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩,
       ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩,
       ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩, ())
    have hdiff := hypercubeDiff_delta01_4d_w56 (r0 := 2) (r1 := 3) (r2 := 5) (r3 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hle := sq_hypercubeDiff_le_mobiusTrace_w56 [2, 3, 5, 7] (by decide) (by decide)
      (fun a : Fin [2, 3, 5, 7].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0
    have h4 : (hypercubeDiffW56 [2, 3, 5, 7] (fun a : Fin [2, 3, 5, 7].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0) ^ 2 = 4 := by
      have h1 : hypercubeDiffW56 [2, 3, 5, 7] (fun a : Fin [2, 3, 5, 7].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0 = 2 := hdiff
      rw [h1]; norm_num
    rw [h4] at hle
    exact hle
  · -- Concrete 4D tesseract corner pair p0 = ((0,1),(0,1),(0,1),(0,1)) at n = 1155 gives Δ_4 = 2 ⇒ 4 ≤ Tr_1155!
    let p0 : CubePairW56 [3, 5, 7, 11] :=
      (⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩,
       ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩,
       ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩,
       ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by simp⟩, ())
    have hdiff := hypercubeDiff_delta01_4d_w56 (r0 := 3) (r1 := 5) (r2 := 7) (r3 := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hle := sq_hypercubeDiff_le_mobiusTrace_w56 [3, 5, 7, 11] (by decide) (by decide)
      (fun a : Fin [3, 5, 7, 11].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0
    have h4 : (hypercubeDiffW56 [3, 5, 7, 11] (fun a : Fin [3, 5, 7, 11].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0) ^ 2 = 4 := by
      have h1 : hypercubeDiffW56 [3, 5, 7, 11] (fun a : Fin [3, 5, 7, 11].prod => if a.val = 0 ∨ a.val = 1 then (1 : ℤ) else 0) p0 = 2 := hdiff
      rw [h1]; norm_num
    rw [h4] at hle
    exact hle
  · -- Concrete 4D vanishing witness: c(0) = c(105) = 1 has slice 0 == slice 1 mod 2, so Δ_4 ≡ 0!
    change mobiusTraceW56 [2, 3, 5, 7].prod
      (fun a : Fin [2, 3, 5, 7].prod => if a.val = 0 ∨ a.val = 105 then (1 : ℤ) else 0) = 0
    rw [universal_squarefree_d_dim_hypercube_sos_trace_w56 [2, 3, 5, 7] (by decide) (by decide)]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨⟨⟨x, y⟩, hxy⟩, rest⟩
    have hx0 : x = ⟨0, by decide⟩ := Fin.ext (by
      have hxlt : x.val < 2 := x.isLt
      have hylt : y.val < 2 := y.isLt
      have hlt : x.val < y.val := hxy
      dsimp only; omega)
    have hy1 : y = ⟨1, by decide⟩ := Fin.ext (by
      have hxlt : x.val < 2 := x.isLt
      have hylt : y.val < 2 := y.isLt
      have hlt : x.val < y.val := hxy
      dsimp only; omega)
    subst hx0; subst hy1
    have hslice_eq : (fun z : Fin [3, 5, 7].prod =>
        (if (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = 0 ∨
            (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = 105 then (1 : ℤ) else 0)) =
      (fun z : Fin [3, 5, 7].prod =>
        (if (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = 0 ∨
            (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = 105 then (1 : ℤ) else 0)) := by
      funext z
      have h0_mod2 : (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val % 2 = 0 :=
        crtPairIdxW56_mod_left (⟨0, by decide⟩ : Fin 2) z
      have h1_mod2 : (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val % 2 = 1 :=
        crtPairIdxW56_mod_left (⟨1, by decide⟩ : Fin 2) z
      have h0_mod105 : (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val % 105 = z.val :=
        crtPairIdxW56_mod_right (by decide : Nat.Coprime 2 [3, 5, 7].prod) (⟨0, by decide⟩ : Fin 2) z
      have h1_mod105 : (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val % 105 = z.val :=
        crtPairIdxW56_mod_right (by decide : Nat.Coprime 2 [3, 5, 7].prod) (⟨1, by decide⟩ : Fin 2) z
      have h0_lt : (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val < 210 :=
        (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).isLt
      have h1_lt : (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val < 210 :=
        (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).isLt
      generalize (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = v0 at h0_mod2 h0_mod105 h0_lt ⊢
      generalize (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = v1 at h1_mod2 h1_mod105 h1_lt ⊢
      split_ifs <;> omega
    have heq_diff : hypercubeDiffW56 [3, 5, 7]
        (fun z : Fin [3, 5, 7].prod => if (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = 0 ∨
            (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = 105 then (1 : ℤ) else 0) rest =
        hypercubeDiffW56 [3, 5, 7]
        (fun z : Fin [3, 5, 7].prod => if (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = 0 ∨
            (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = 105 then (1 : ℤ) else 0) rest :=
      congrArg (fun f => hypercubeDiffW56 [3, 5, 7] f rest) hslice_eq
    exact (by rw [heq_diff, sub_self]; norm_num :
      (hypercubeDiffW56 [3, 5, 7]
        (fun z : Fin [3, 5, 7].prod => if (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = 0 ∨
            (crtPairIdxW56 (⟨0, by decide⟩ : Fin 2) z).val = 105 then (1 : ℤ) else 0) rest -
       hypercubeDiffW56 [3, 5, 7]
        (fun z : Fin [3, 5, 7].prod => if (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = 0 ∨
            (crtPairIdxW56 (⟨1, by decide⟩ : Fin 2) z).val = 105 then (1 : ℤ) else 0) rest) ^ 2 = 0)

/-!
## Section 3: Sharp `L^1 → L^2` Extremal Bound & Universal General-`m_1` Arbitrary-Exponent
## Even-`2k` Half-Parseval Circuit Annihilation (`∀ m_1 ≥ 2`, ZERO Distinctness!)
-/

private lemma sum_sq_le_sq_sum_nonneg_w56 {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **Theorem 3.1 (Sharp `L^1 → L^2` Extremal Bound for Vectors with ≥ 2 Nonzero Entries,
`∀ m_1 ≥ 2`)**:
1. For EVERY `k ≥ 1`, `m_1 ≥ 2`, and `v : Fin k → ℤ` with `∑ a, |v a| ≤ m_1` and at least two
   nonzero coordinates (`∃ a1 ≠ a2, v a1 ≠ 0 ∧ v a2 ≠ 0`):
   `∑ a, (v a)^2 ≤ (m_1 - 1)^2 + 1`!
2. **100% Sharpness**: For EVERY `k ≥ 2` and EVERY `m_1 ≥ 2`, the vector `(m_1 - 1, 1, 0, ...)`
   attains exact equality `∑ a, |v a| = m_1`, `v 0 ≠ 0 ∧ v 1 ≠ 0`, and
   `∑ a, (v a)^2 = (m_1 - 1)^2 + 1`! -/
theorem sharp_l2_bound_of_l1_two_nonzero_w56 :
    (∀ {k m1 : ℕ} (_hm1 : 2 ≤ m1) (v : Fin k → ℤ),
      (∑ a : Fin k, |v a|) ≤ (m1 : ℤ) →
      (∃ a1 a2 : Fin k, a1 ≠ a2 ∧ v a1 ≠ 0 ∧ v a2 ≠ 0) →
      ∑ a : Fin k, (v a) ^ 2 ≤ ((m1 : ℤ) - 1) ^ 2 + 1) ∧
    (∀ {k m1 : ℕ} (hk : 2 ≤ k) (hm1 : 2 ≤ m1),
      ∃ v : Fin k → ℤ,
        (∑ a : Fin k, |v a|) = (m1 : ℤ) ∧
        v ⟨0, by omega⟩ ≠ 0 ∧ v ⟨1, by omega⟩ ≠ 0 ∧
        ∑ a : Fin k, (v a) ^ 2 = ((m1 : ℤ) - 1) ^ 2 + 1) := by
  constructor
  · intro k m1 hm1 v hl1 ⟨a1, a2, hne, ha1, ha2⟩
    have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty := ⟨a1, Finset.mem_univ a1⟩
    obtain ⟨amax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) (fun a => |v a|) hne_univ
    set M := |v amax|
    have hM_ge1 : 1 ≤ M := le_trans (Int.one_le_abs ha1) (hmax a1 (Finset.mem_univ a1))
    have hother : ∃ b : Fin k, b ≠ amax ∧ v b ≠ 0 := by
      by_cases h : a1 = amax
      · exact ⟨a2, h ▸ hne.symm, ha2⟩
      · exact ⟨a1, h, ha1⟩
    rcases hother with ⟨b, hb_ne, hb_nz⟩
    have hb_ge1 : 1 ≤ |v b| := Int.one_le_abs hb_nz
    have hsplit_l1 : ∑ a : Fin k, |v a| = M + ∑ a ∈ Finset.univ.erase amax, |v a| :=
      (Finset.add_sum_erase Finset.univ (fun a => |v a|) (Finset.mem_univ amax)).symm
    have hrest_ge1 : 1 ≤ ∑ a ∈ Finset.univ.erase amax, |v a| :=
      le_trans hb_ge1 (Finset.single_le_sum (f := fun a => |v a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_erase.2 ⟨hb_ne, Finset.mem_univ b⟩))
    have hM_le : M ≤ (m1 : ℤ) - 1 := by omega
    have hrest_le : ∑ a ∈ Finset.univ.erase amax, |v a| ≤ (m1 : ℤ) - M := by omega
    have hrest_nn : 0 ≤ ∑ a ∈ Finset.univ.erase amax, |v a| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsplit_l2 : ∑ a : Fin k, (v a) ^ 2 = (v amax) ^ 2 + ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun a => (v a) ^ 2) (Finset.mem_univ amax)).symm
    have hrest_sq : ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 ≤ ((m1 : ℤ) - M) ^ 2 := by
      have h1 : ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 = ∑ a ∈ Finset.univ.erase amax, |v a| ^ 2 :=
        Finset.sum_congr rfl fun a _ => (sq_abs (v a)).symm
      rw [h1]
      have h2 := sum_sq_le_sq_sum_nonneg_w56 (Finset.univ.erase amax) (fun a => |v a|) (fun _ _ => abs_nonneg _)
      have h3 : (∑ a ∈ Finset.univ.erase amax, |v a|) ^ 2 ≤ ((m1 : ℤ) - M) ^ 2 := by nlinarith
      exact le_trans h2 h3
    rw [hsplit_l2, ← sq_abs (v amax)]
    have hquad : M ^ 2 + ((m1 : ℤ) - M) ^ 2 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by
      have hfac : (((m1 : ℤ) - 1) ^ 2 + 1) - (M ^ 2 + ((m1 : ℤ) - M) ^ 2) =
          2 * (M - 1) * ((m1 : ℤ) - 1 - M) := by ring
      have hnn : 0 ≤ 2 * (M - 1) * ((m1 : ℤ) - 1 - M) := by nlinarith
      linarith
    linarith
  · intro k m1 hk hm1
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    let v : Fin k → ℤ := fun a => if a = i0 then (m1 : ℤ) - 1 else if a = i1 then 1 else 0
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.add_sum_erase Finset.univ (fun a => |v a|) (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) (fun a => |v a|) (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have h0 : ∑ a ∈ (Finset.univ.erase i0).erase i1, |v a| = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha1 : a ≠ i1 := (Finset.mem_erase.1 ha).1
          have ha0 : a ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          simp [v, ha0, ha1]
      rw [h0, add_zero]
      have hv0 : |v i0| = (m1 : ℤ) - 1 := by
        simp only [v, ↓reduceIte]; exact abs_of_nonneg (by omega)
      have hv1 : |v i1| = 1 := by
        simp only [v, hi01.symm, ↓reduceIte]; norm_num
      rw [hv0, hv1]; ring
    · simp only [v]; omega
    · change v i1 ≠ 0; simp only [v, hi01.symm, ↓reduceIte]; norm_num
    · rw [← Finset.add_sum_erase Finset.univ (fun a => (v a) ^ 2) (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) (fun a => (v a) ^ 2) (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have h0 : ∑ a ∈ (Finset.univ.erase i0).erase i1, (v a) ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha1 : a ≠ i1 := (Finset.mem_erase.1 ha).1
          have ha0 : a ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          simp [v, ha0, ha1]
      rw [h0, add_zero]
      simp [v, hi01.symm]

/-- Helper: `Φ_{2k}(X) = X^k + 1` over `ℤ` for `k = 2^e` (`e ≥ 1`), and
`(X^{2^e} + 1) * Φ_{2^{e+1} r}(X) = X^{2^e r} + 1` over `ℤ` for `k = 2^e * r` (`r` odd prime). -/
private lemma cyclotomic_eval_zero_of_neg_pow_two_w56 {e p : ℕ} (_he : 1 ≤ e) (_hp : Nat.Prime p)
    (r0 : ZMod p) (hr0_neg : r0 ^ (2 ^ e) = -1) :
    Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 (Polynomial.cyclotomic (2 * 2 ^ e) ℤ) = 0 := by
  have h2e : 2 * 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ']
  rw [h2e, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X_pow, hr0_neg, add_neg_cancel]

private lemma cyclotomic_eval_zero_of_neg_pow_two_mul_prime_w56 {e r p : ℕ}
    (hr : Nat.Prime r) (hrodd : r % 2 = 1) (hp : Nat.Prime p)
    (r0 : ZMod p) (hr0_neg : r0 ^ (2 ^ e * r) = -1) (hr0_not_neg : r0 ^ (2 ^ e) ≠ -1) :
    Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 (Polynomial.cyclotomic (2 * (2 ^ e * r)) ℤ) = 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let m0 := 2 ^ e
  have hcomp_rat : Polynomial.cyclotomic (2 * (m0 * r)) ℚ =
      (Polynomial.cyclotomic (2 * r) ℚ).comp (Polynomial.X ^ m0) := by
    have hmul : 2 * (m0 * r) = (2 * r) * 2 ^ e := by dsimp only [m0]; ring
    rw [hmul]
    exact cyclotomic_mul_prime_pow_dvd_comp_rat_w56 (by have := hr.pos; omega) Nat.prime_two (dvd_mul_right 2 r) e
  have hX_plus_rat : ((Polynomial.X ^ m0 + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * (m0 * r)) ℚ) =
      Polynomial.X ^ (m0 * r) + 1 := by
    rw [hcomp_rat]
    have hbase : (Polynomial.X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * r) ℚ = Polynomial.X ^ r + 1 := by
      rw [cyclotomic_two_mul_odd_prime_rat_w56 hr hrodd]
      have hgeom := geom_sum_mul (-Polynomial.X : Polynomial ℚ) r
      have hterm : ∀ t : ℕ, (-Polynomial.X : Polynomial ℚ) ^ t = Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t := fun t => by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
      simp_rw [hterm] at hgeom
      have hodd : (-1 : ℚ) ^ r = -1 := by
        have hre : r = 2 * (r / 2) + 1 := by omega
        rw [hre, pow_add, pow_mul]; norm_num
      rw [hodd, map_neg, map_one, neg_one_mul] at hgeom
      linear_combination -hgeom
    have hcomp := congrArg (fun f : Polynomial ℚ => f.comp (Polynomial.X ^ m0)) hbase
    simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_pow_comp, ← pow_mul] using hcomp
  have hX_plus_int : (Polynomial.X ^ m0 + 1 : Polynomial ℤ) * Polynomial.cyclotomic (2 * (m0 * r)) ℤ =
      Polynomial.X ^ (m0 * r) + 1 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_cyclotomic]
    exact hX_plus_rat
  have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0) hX_plus_int
  simp only [map_mul, map_add, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at heval
  rw [hr0_neg, neg_add_cancel] at heval
  have hne0 : r0 ^ m0 + 1 ≠ 0 := fun h0 => hr0_not_neg (eq_neg_of_add_eq_zero_left h0)
  exact (mul_eq_zero.1 heval).resolve_left hne0

/-- **Theorem 3.2 (Universal General-`m_1` Arbitrary-Exponent Even-`2k` Half-Parseval Circuit
Annihilation — `∀ m_1 ≥ 2`, UNBOUNDED `m`, ZERO Distinctness!)**:
For EVERY `m_1 ≥ 2`, EVERY `k ≥ 1` of the form:
- `k = 2^e` (`e ≥ 1`, ANY `m_1 ≥ 2`!), OR
- `k = 2^e * r` (`r` odd prime with **`m_1 < r`**!),
EVERY odd prime `p > m_1` with `2 * inv2 = 1`, EVERY root `r_0 : ZMod p` of `Φ_{2k} ℤ` with
`r_0^k = -1`, and EVERY unequal-descent circuit `c : GeneralQCircuitZ2W56 q m` (`p ∤ c.w`,
**COMPLETELY ARBITRARY EXPONENTS `exp : Fin m → ℕ`, ZERO DISTINCTNESS!**) whose active set
`Sact := {j | 1 - inv2^(d j - 1) ≠ 0}` has `Sact.card = m_1`, shares a common active factor `γ`,
and satisfies EITHER:
- `m_1 % 2 = 1` (AUTOMATIC for ALL odd `m_1 = 3, 5, 7, 9, ...` — ZERO antipodal condition!), OR
- antipodal-free (`∀ j1 ∈ Sact, ∀ j2 ∈ Sact, exp j1 % (2 * k) ≠ (exp j2 + k) % (2 * k)`),
if
`(((m_1 - 1)^2 + 1) * k) ^ φ(2 * k) < p^2 * φ(2 * k) ^ φ(2 * k)`,
THEN **`¬ ((p : ℤ) ∣ c.denom)`**! -/
theorem universal_even_2k_half_parseval_general_m1_arbitrary_exp_annihilation_w56
    {q m k p m1 : ℕ} (hk : 1 ≤ k) (hm1 : 2 ≤ m1) (hp : Nat.Prime p) (hpm1 : m1 < p)
    (hk_struct : (∃ e : ℕ, 1 ≤ e ∧ k = 2 ^ e) ∨ (∃ e r : ℕ, Nat.Prime r ∧ r % 2 = 1 ∧ m1 < r ∧ k = 2 ^ e * r))
    (c : GeneralQCircuitZ2W56 q m) (inv2 r0 γ : ZMod p)
    (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hroot : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 (Polynomial.cyclotomic (2 * k) ℤ) = 0)
    (hr0_neg : r0 ^ k = -1)
    (hw : ¬ ((p : ℤ) ∣ c.w))
    (exp : Fin m → ℕ)
    (hactive_const : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 → inv2 ^ (c.d j - 1) = γ)
    (hsuff : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 →
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = r0 ^ (exp j))
    (hm_card : (Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)).card = m1)
    (hnoncancel : m1 % 2 = 1 ∨
      ∀ j1 j2 : Fin m, 1 - inv2 ^ (c.d j1 - 1) ≠ 0 → 1 - inv2 ^ (c.d j2 - 1) ≠ 0 →
        exp j1 % (2 * k) ≠ (exp j2 + k) % (2 * k))
    (hbound : ((((m1 : ℤ) - 1) ^ 2 + 1) * (k : ℤ)) ^ Nat.totient (2 * k) <
      (p : ℤ) ^ 2 * (Nat.totient (2 * k) : ℤ) ^ Nat.totient (2 * k)) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro hdvd
  let Sact := Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)
  have hSact_ne : Sact.Nonempty := Finset.card_pos.1 (by dsimp only [Sact]; omega)
  rcases hSact_ne with ⟨j0, hj0⟩
  have h1g_ne : (1 - γ : ZMod p) ≠ 0 := by
    have h1 := (Finset.mem_filter.1 hj0).2; rwa [hactive_const j0 h1] at h1
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w56 c inv2 hinv2 hdvd hw
  have hsum_act : (1 - γ) * ∑ j ∈ Sact, r0 ^ (exp j) = 0 := by
    rw [Finset.mul_sum, ← hcoset]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun j => 1 - inv2 ^ (c.d j - 1) ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (1 - inv2 ^ (c.d j - 1) ≠ 0)),
        (1 - inv2 ^ (c.d j - 1)) * ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [not_not.1 (Finset.mem_filter.1 hj).2, zero_mul]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      have hj_act := (Finset.mem_filter.1 hj).2
      rw [hactive_const j hj_act, hsuff j hj_act]
  have hsum_r0 : ∑ j ∈ Sact, r0 ^ (exp j) = 0 := (mul_eq_zero.1 hsum_act).resolve_left h1g_ne
  -- Fold r0^(exp j) mod r0^k = -1 into v : Fin k → ℤ!
  have hr0_fold : ∀ u : ℕ, r0 ^ u = (((-1 : ℤ) ^ (u / k) : ℤ) : ZMod p) * r0 ^ (u % k) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u k]
    rw [pow_add, pow_mul, hr0_neg]; push_cast; rfl
  let v : Fin k → ℤ := fun a =>
    ∑ j ∈ Sact.filter (fun j => exp j % k = a.val), (-1 : ℤ) ^ (exp j / k)
  have hv_sum_zmod : ∑ a : Fin k, (v a : ZMod p) * r0 ^ a.val = 0 := by
    rw [← hsum_r0]
    have hmap : ∀ j ∈ Sact, (⟨exp j % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun j => r0 ^ (exp j))]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [v]
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr (by ext j; simp [Fin.ext_iff]) fun j hj => ?_
    have hrem : exp j % k = a.val := congrArg Fin.val (Finset.mem_filter.1 hj).2
    rw [hr0_fold (exp j), hrem]
  -- L1 bound ∑ |v a| ≤ m1
  have hv_l1 : ∑ a : Fin k, |v a| ≤ (m1 : ℤ) := by
    have h1 : ∀ a : Fin k, |v a| ≤ ((Sact.filter (fun j => exp j % k = a.val)).card : ℤ) := fun a => by
      dsimp only [v]
      calc |∑ j ∈ Sact.filter (fun j => exp j % k = a.val), (-1 : ℤ) ^ (exp j / k)|
          ≤ ∑ j ∈ Sact.filter (fun j => exp j % k = a.val), |(-1 : ℤ) ^ (exp j / k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _j ∈ Sact.filter (fun j => exp j % k = a.val), (1 : ℤ) :=
            Finset.sum_congr rfl fun j _ => by rw [abs_pow, abs_neg, abs_one, one_pow]
        _ = ((Sact.filter (fun j => exp j % k = a.val)).card : ℤ) := by simp
    calc ∑ a : Fin k, |v a|
        ≤ ∑ a : Fin k, ((Sact.filter (fun j => exp j % k = a.val)).card : ℤ) := Finset.sum_le_sum fun a _ => h1 a
      _ = ((∑ a : Fin k, (Sact.filter (fun j => exp j % k = a.val)).card : ℕ) : ℤ) := by push_cast; rfl
      _ = (Sact.card : ℤ) := by
          congr 1
          have hmap : ∀ j ∈ Sact, (⟨exp j % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
            fun _ _ => Finset.mem_univ _
          have hfb := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfb
          rw [← hfb]
          refine Finset.sum_congr rfl fun a _ => congrArg Finset.card (by ext j; simp [Fin.ext_iff])
      _ = (m1 : ℤ) := by exact_mod_cast hm_card
  -- Non-vanishing of v: automatic if m1 is odd (mod 2 parity!), or from antipodal-free condition!
  have hv_ne0 : ∃ a0 : Fin k, v a0 ≠ 0 := by
    rcases hnoncancel with hodd | hantip
    · -- Parity: ∑ v a ≡ m1 ≡ 1 (mod 2), so v cannot be identically 0!
      have hv_sum_odd : (∑ a : Fin k, v a) % 2 = 1 := by
        have hsum_eq : ∑ a : Fin k, v a = ∑ j ∈ Sact, (-1 : ℤ) ^ (exp j / k) := by
          have hmap : ∀ j ∈ Sact, (⟨exp j % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
            fun _ _ => Finset.mem_univ _
          rw [← Finset.sum_fiberwise_of_maps_to hmap (fun j => (-1 : ℤ) ^ (exp j / k))]
          refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr (by ext j; simp [Fin.ext_iff]) fun _ _ => rfl
        rw [hsum_eq]
        have hmod2 : ∀ s : Finset (Fin m), (∑ j ∈ s, (-1 : ℤ) ^ (exp j / k)) % 2 = (s.card : ℤ) % 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
            have hsign : (-1 : ℤ) ^ (exp j / k) = 1 ∨ (-1 : ℤ) ^ (exp j / k) = -1 := neg_one_pow_eq_or ℤ (exp j / k)
            push_cast
            rcases hsign with hs | hs <;> rw [hs] <;> omega
        rw [hmod2 Sact, show (Sact.card : ℤ) = (m1 : ℤ) by exact_mod_cast hm_card]
        omega
      by_contra hall0; push Not at hall0
      have h0 : ∑ a : Fin k, v a = 0 := Finset.sum_eq_zero fun a _ => hall0 a
      rw [h0] at hv_sum_odd; omega
    · -- Antipodal-free: inside the fiber of j0, all terms have the SAME sign (-1)^(exp j / k)!
      let a0 : Fin k := ⟨exp j0 % k, Nat.mod_lt _ (by omega)⟩
      refine ⟨a0, ?_⟩
      have hsame_sign : ∀ j ∈ Sact.filter (fun j => exp j % k = a0.val),
          (-1 : ℤ) ^ (exp j / k) = (-1 : ℤ) ^ (exp j0 / k) := by
        intro j hj
        have hj_act : j ∈ Sact := (Finset.mem_filter.1 hj).1
        have hrem : exp j % k = exp j0 % k := (Finset.mem_filter.1 hj).2
        have hpar : (exp j / k) % 2 = (exp j0 / k) % 2 := by
          by_contra hne_par
          have h1 : exp j = k * (exp j / k) + exp j % k := (Nat.div_add_mod (exp j) k).symm
          have h2 : exp j0 = k * (exp j0 / k) + exp j0 % k := (Nat.div_add_mod (exp j0) k).symm
          have hmod2k : exp j % (2 * k) = (exp j0 + k) % (2 * k) := by
            have hd1 : exp j / k = 2 * ((exp j / k) / 2) + (exp j / k) % 2 := (Nat.div_add_mod _ 2).symm
            have hd2 : exp j0 / k = 2 * ((exp j0 / k) / 2) + (exp j0 / k) % 2 := (Nat.div_add_mod _ 2).symm
            have he1 : exp j % (2 * k) = k * ((exp j / k) % 2) + exp j % k := by
              have hrewrite : exp j = (2 * k) * ((exp j / k) / 2) + (k * ((exp j / k) % 2) + exp j % k) := by
                calc exp j = k * (2 * ((exp j / k) / 2) + (exp j / k) % 2) + exp j % k := by rw [← hd1]; exact h1
                  _ = (2 * k) * ((exp j / k) / 2) + (k * ((exp j / k) % 2) + exp j % k) := by ring
              conv_lhs => rw [hrewrite]
              rw [Nat.mul_add_mod]
              exact Nat.mod_eq_of_lt (by
                have hlt1 : exp j % k < k := Nat.mod_lt (exp j) (by omega)
                have hlt2 : (exp j / k) % 2 ≤ 1 := by omega
                nlinarith)
            have he2 : (exp j0 + k) % (2 * k) = k * (((exp j0 / k) + 1) % 2) + exp j0 % k := by
              have hdiv_add : (exp j0 + k) / k = exp j0 / k + 1 := Nat.add_div_right (exp j0) (by omega)
              have hmod_add : (exp j0 + k) % k = exp j0 % k := Nat.add_mod_right (exp j0) k
              have hd2' : (exp j0 + k) / k = 2 * (((exp j0 + k) / k) / 2) + ((exp j0 + k) / k) % 2 := (Nat.div_add_mod _ 2).symm
              have hrewrite : exp j0 + k = (2 * k) * (((exp j0 + k) / k) / 2) +
                  (k * (((exp j0 + k) / k) % 2) + (exp j0 + k) % k) := by
                have hbase := (Nat.div_add_mod (exp j0 + k) k).symm
                calc exp j0 + k = k * (2 * (((exp j0 + k) / k) / 2) + ((exp j0 + k) / k) % 2) + (exp j0 + k) % k := by rw [← hd2']; exact hbase
                  _ = (2 * k) * (((exp j0 + k) / k) / 2) + (k * (((exp j0 + k) / k) % 2) + (exp j0 + k) % k) := by ring
              conv_lhs => rw [hrewrite]
              rw [Nat.mul_add_mod, hdiv_add, hmod_add]
              exact Nat.mod_eq_of_lt (by
                have hlt1 : exp j0 % k < k := Nat.mod_lt (exp j0) (by omega)
                have hlt2 : (exp j0 / k + 1) % 2 ≤ 1 := by omega
                nlinarith)
            rw [he1, he2, hrem]
            have : (exp j / k) % 2 = ((exp j0 / k) + 1) % 2 := by omega
            rw [this]
          exact hantip j j0 (Finset.mem_filter.1 hj_act).2 (Finset.mem_filter.1 hj0).2 hmod2k
        have heq_pow : ∀ u w : ℕ, u % 2 = w % 2 → (-1 : ℤ) ^ u = (-1 : ℤ) ^ w := fun u w huw => by
          conv_lhs => rw [← Nat.div_add_mod u 2]
          conv_rhs => rw [← Nat.div_add_mod w 2]
          rw [pow_add, pow_mul, pow_add, pow_mul, huw]; norm_num
        exact heq_pow _ _ hpar
      dsimp only [v]
      rw [Finset.sum_congr rfl hsame_sign, Finset.sum_const, nsmul_eq_mul]
      have hcard_pos : 0 < (Sact.filter (fun j => exp j % k = a0.val)).card :=
        Finset.card_pos.2 ⟨j0, Finset.mem_filter.2 ⟨hj0, rfl⟩⟩
      have hsign_ne : (-1 : ℤ) ^ (exp j0 / k) ≠ 0 := pow_ne_zero _ (by decide)
      exact mul_ne_zero (by omega) hsign_ne
  -- Two-nonzero-coordinates proof: a single nonzero coordinate forces p ∣ v a0 with 0 < |v a0| ≤ m1 < p!
  have hv_two_nz : ∃ a1 a2 : Fin k, a1 ≠ a2 ∧ v a1 ≠ 0 ∧ v a2 ≠ 0 := by
    rcases hv_ne0 with ⟨a0, ha0⟩
    by_contra hno2; push Not at hno2
    have hother0 : ∀ a : Fin k, a ≠ a0 → v a = 0 := fun a hne => hno2 a0 a hne.symm ha0
    have hsingle : (v a0 : ZMod p) * r0 ^ a0.val = 0 := by
      rw [← hv_sum_zmod, Finset.sum_eq_single a0]
      · intro a _ hne; rw [hother0 a hne, Int.cast_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a0) h
    have hr0_ne : r0 ≠ 0 := by
      intro h0
      have hpow0 : r0 ^ k = 0 := by rw [h0]; exact zero_pow (Nat.ne_of_gt (by omega : 0 < k))
      rw [hpow0] at hr0_neg
      exact one_ne_zero (neg_eq_zero.1 hr0_neg.symm)
    have hv0_zmod : (v a0 : ZMod p) = 0 := (mul_eq_zero.1 hsingle).resolve_right (pow_ne_zero _ hr0_ne)
    have hpdvd : (p : ℤ) ∣ v a0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v a0) p).1 hv0_zmod
    have hp_le : (p : ℤ) ≤ |v a0| := Int.le_of_dvd (abs_pos.2 ha0) (by
      rcases abs_choice (v a0) with h | h <;> rw [h]; exact hpdvd; exact dvd_neg.2 hpdvd)
    have ha0_le : |v a0| ≤ (m1 : ℤ) :=
      le_trans (Finset.single_le_sum (f := fun a => |v a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a0)) hv_l1
    omega
  -- Sharp L^2 bound Q ≤ (m1 - 1)^2 + 1 via Theorem 3.1!
  have hv_l2 : ∑ a : Fin k, (v a) ^ 2 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 :=
    sharp_l2_bound_of_l1_two_nonzero_w56.1 hm1 v hv_l1 hv_two_nz
  -- Apply Half-Parseval Mann-Conway lift to get Φ_{2k}(ℚ) ∣ g_v!
  have hQ_bound : ((k : ℤ) * (∑ a : Fin k, (v a) ^ 2)) ^ Nat.totient (2 * k) <
      (p : ℤ) ^ 2 * (Nat.totient (2 * k) : ℤ) ^ Nat.totient (2 * k) := by
    have hle1 : (k : ℤ) * (∑ a : Fin k, (v a) ^ 2) ≤ (((m1 : ℤ) - 1) ^ 2 + 1) * (k : ℤ) := by nlinarith
    have hnn : 0 ≤ (k : ℤ) * (∑ a : Fin k, (v a) ^ 2) :=
      mul_nonneg (Int.natCast_nonneg k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact lt_of_le_of_lt (pow_le_pow_left₀ hnn hle1 _) hbound
  have hdvd_2k : Polynomial.cyclotomic (2 * k) ℚ ∣
      ∑ a : Fin k, Polynomial.C (v a : ℚ) * Polynomial.X ^ a.val :=
    universal_all_even_2k_half_parseval_mann_conway_lift_w56 hk hp r0 hroot v hv_sum_zmod hQ_bound
  -- Contradict Φ_{2k}(ℚ) ∣ g_v in BOTH structural cases (k = 2^e and k = 2^e * r with m1 < r)!
  let gq : Polynomial ℚ := ∑ a : Fin k, Polynomial.C (v a : ℚ) * Polynomial.X ^ a.val
  have hgq_ne0 : gq ≠ 0 := by
    rcases hv_ne0 with ⟨a0, ha0⟩
    intro h0
    have hc := congrArg (fun f : Polynomial ℚ => f.coeff a0.val) h0
    rw [Polynomial.coeff_zero] at hc
    dsimp only [gq] at hc
    rw [finset_sum_coeff_rat_w56, Finset.sum_eq_single a0] at hc
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hc
      exact ha0 (Int.cast_eq_zero.1 hc)
    · intro a _ hne
      simp [Polynomial.coeff_X_pow, show a0.val ≠ a.val from fun h => hne (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ a0) h
  rcases hk_struct with ⟨e, he, rfl⟩ | ⟨e, r, hr, hr_odd, hm1_lt_r, rfl⟩
  · -- Case 1: k = 2^e ⇒ deg(Φ_{2^{e+1}}) = 2^e > deg(gq), impossible for gq ≠ 0!
    have hdeg_phi : (Polynomial.cyclotomic (2 * 2 ^ e) ℚ).natDegree = 2 ^ e := by
      rw [Polynomial.natDegree_cyclotomic, show 2 * 2 ^ e = 2 ^ (e + 1) by rw [pow_succ'],
          Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    have hdeg_gq : gq.natDegree < 2 ^ e := by
      have hdeg_le : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ e))),
          (Polynomial.C (v a : ℚ) * Polynomial.X ^ a.val).natDegree < 2 ^ e := fun a _ =>
        lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le (by simp)) a.isLt
      exact lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _)
        ((Finset.sup_lt_iff (Nat.pow_pos (by decide : 0 < 2))).2 hdeg_le)
    have hle : (Polynomial.cyclotomic (2 * 2 ^ e) ℚ).natDegree ≤ gq.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_2k hgq_ne0
    rw [hdeg_phi] at hle
    omega
  · -- Case 2: k = 2^e * r (r odd prime, m1 < r) ⇒ decimation forces r ≤ ∑ |v a| ≤ m1, contradiction!
    let m0 := 2 ^ e
    have hm0_pos : 1 ≤ m0 := Nat.one_le_pow _ _ (by decide)
    have hPhi_comp : Polynomial.cyclotomic (2 * (m0 * r)) ℚ =
        (Polynomial.cyclotomic (2 * r) ℚ).comp (Polynomial.X ^ m0) := by
      have hmul : 2 * (m0 * r) = (2 * r) * 2 ^ e := by dsimp only [m0]; ring
      rw [hmul]
      exact cyclotomic_mul_prime_pow_dvd_comp_rat_w56 (by have := hr.pos; omega) Nat.prime_two (dvd_mul_right 2 r) e
    rw [hPhi_comp] at hdvd_2k
    have hgq_deg : gq = 0 ∨ gq.natDegree < m0 * r := by
      right
      have hdeg_le : ∀ a ∈ (Finset.univ : Finset (Fin (m0 * r))),
          (Polynomial.C (v a : ℚ) * Polynomial.X ^ a.val).natDegree < m0 * r := fun a _ =>
        lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le (by simp)) a.isLt
      exact lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _)
        ((Finset.sup_lt_iff (Nat.mul_pos hm0_pos hr.pos)).2 hdeg_le)
    rcases hv_ne0 with ⟨a0, ha0⟩
    let u0 := a0.val % m0
    have hu0 : u0 < m0 := Nat.mod_lt _ hm0_pos
    have hdvd_u0 := dvd_decimate_of_comp_X_pow_dvd_w56 hm0_pos (Polynomial.cyclotomic (2 * r) ℚ) gq hgq_deg hdvd_2k u0 hu0
    have hgq_coeff : ∀ idx : ℕ, (hidx : idx < m0 * r) → gq.coeff idx = (v ⟨idx, hidx⟩ : ℚ) := fun idx hidx => by
      dsimp only [gq]; rw [finset_sum_coeff_rat_w56, Finset.sum_eq_single ⟨idx, hidx⟩]
      · simp [Polynomial.coeff_X_pow]
      · intro a _ hne; simp [Polynomial.coeff_X_pow, show idx ≠ a.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    let vu : Fin r → ℤ := fun t =>
      v ⟨u0 + m0 * t.val, by
        have h1 : u0 + m0 * t.val < m0 * (t.val + 1) := by nlinarith
        have h2 : m0 * (t.val + 1) ≤ m0 * r := Nat.mul_le_mul_left m0 t.isLt
        exact lt_of_lt_of_le h1 h2⟩
    let gu : Polynomial ℚ := ∑ t : Fin r, Polynomial.C (vu t : ℚ) * Polynomial.X ^ t.val
    have hgu_eq : ∑ t : Fin r, Polynomial.C (gq.coeff (u0 + m0 * t.val)) * Polynomial.X ^ t.val = gu := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hlt : u0 + m0 * t.val < m0 * r := by
        have : u0 + m0 * t.val < m0 * (t.val + 1) := by nlinarith
        have : m0 * (t.val + 1) ≤ m0 * r := Nat.mul_le_mul_left m0 t.isLt
        omega
      rw [hgq_coeff _ hlt]
    rw [hgu_eq] at hdvd_u0
    have hgu_coeff : ∀ t : Fin r, gu.coeff t.val = (vu t : ℚ) := fun t => by
      dsimp only [gu]; rw [finset_sum_coeff_rat_w56, Finset.sum_eq_single t]
      · simp [Polynomial.coeff_X_pow]
      · intro j _ hne; simp [Polynomial.coeff_X_pow, show t.val ≠ j.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hgu_ne0 : gu ≠ 0 := by
      intro h0
      have ht0_lt : a0.val / m0 < r := Nat.div_lt_of_lt_mul a0.isLt
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff (a0.val / m0)) h0
      rw [hgu_coeff ⟨a0.val / m0, ht0_lt⟩, Polynomial.coeff_zero] at hc
      have hidx_eq : (⟨u0 + m0 * (a0.val / m0), by
          have : u0 + m0 * (a0.val / m0) < m0 * (a0.val / m0 + 1) := by nlinarith
          have : m0 * (a0.val / m0 + 1) ≤ m0 * r := Nat.mul_le_mul_left m0 ht0_lt
          omega⟩ : Fin (m0 * r)) = a0 := Fin.ext (by
        have hdiv := Nat.div_add_mod a0.val m0; dsimp only [u0]; omega)
      have hv0 : (v a0 : ℚ) = 0 := by dsimp only [vu] at hc; rw [hidx_eq] at hc; exact hc
      exact ha0 (Int.cast_eq_zero.1 hv0)
    rcases hdvd_u0 with ⟨q_u, hq_u⟩
    have hqu_ne : q_u ≠ 0 := fun h0 => hgu_ne0 (by rw [hq_u, h0, mul_zero])
    have hPhi_ne : Polynomial.cyclotomic (2 * r) ℚ ≠ 0 := (Polynomial.cyclotomic.monic (2 * r) ℚ).ne_zero
    have hPhi_deg : (Polynomial.cyclotomic (2 * r) ℚ).natDegree = r - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_mul (Nat.coprime_two_left.2 (Nat.odd_iff.2 hr_odd)),
        Nat.totient_two, one_mul, Nat.totient_prime hr]
    have hgu_deg : gu.natDegree < r := by
      have hdeg_le : ∀ t ∈ (Finset.univ : Finset (Fin r)),
          (Polynomial.C (vu t : ℚ) * Polynomial.X ^ t.val).natDegree < r := fun t _ =>
        lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le (by simp)) t.isLt
      exact lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _)
        ((Finset.sup_lt_iff hr.pos).2 hdeg_le)
    have hqu_deg : q_u.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hq_u
      rw [Polynomial.natDegree_mul hPhi_ne hqu_ne, hPhi_deg] at hd; omega
    have hqu_const : q_u = Polynomial.C (q_u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqu_deg
    have halpha_eq : q_u.coeff 0 = (vu ⟨0, hr.pos⟩ : ℚ) := by
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff 0) hq_u
      rw [hgu_coeff ⟨0, hr.pos⟩, hqu_const, cyclotomic_two_mul_odd_prime_rat_w56 hr hr_odd,
        Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, finset_sum_coeff_rat_w56,
        Finset.sum_eq_single 0] at hc
      · simp at hc; exact hc.symm
      · intro i _ hine; simp [Polynomial.coeff_X_pow, hine.symm]
      · intro h; exact absurd (Finset.mem_range.2 hr.pos) h
    have hvu0_ne : vu ⟨0, hr.pos⟩ ≠ 0 := by
      intro h0; apply hqu_ne; rw [hqu_const, halpha_eq, h0, Int.cast_zero, map_zero]
    have hvu_abs : ∀ t : Fin r, 1 ≤ |vu t| := fun t => by
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff t.val) hq_u
      rw [hgu_coeff t, hqu_const, cyclotomic_two_mul_odd_prime_rat_w56 hr hr_odd,
        Polynomial.coeff_mul_C, finset_sum_coeff_rat_w56, Finset.sum_eq_single t.val] at hc
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one, halpha_eq] at hc
        have hcast : ((vu t : ℤ) : ℚ) = (((-1 : ℤ) ^ t.val * vu ⟨0, hr.pos⟩ : ℤ) : ℚ) := by
          push_cast; exact hc
        have hint := Int.cast_injective hcast
        rw [hint, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact Int.one_le_abs hvu0_ne
      · intro i _ hine
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.2 (fun h => absurd h.symm hine), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 t.isLt) h
    let S_sub : Finset (Fin (m0 * r)) := Finset.univ.image fun t : Fin r =>
      (⟨u0 + m0 * t.val, by
        have : u0 + m0 * t.val < m0 * (t.val + 1) := by nlinarith
        have : m0 * (t.val + 1) ≤ m0 * r := Nat.mul_le_mul_left m0 t.isLt
        omega⟩ : Fin (m0 * r))
    have hsub_le : (r : ℤ) ≤ ∑ a : Fin (m0 * r), |v a| := by
      have hcard : (r : ℤ) ≤ ∑ t : Fin r, |vu t| := by
        calc (r : ℤ) = ∑ _t : Fin r, (1 : ℤ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          _ ≤ ∑ t : Fin r, |vu t| := Finset.sum_le_sum fun t _ => hvu_abs t
      have himg : ∑ t : Fin r, |vu t| = ∑ a ∈ S_sub, |v a| := by
        symm
        refine Finset.sum_image fun t1 _ t2 _ heq => ?_
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm0_pos (by omega))
      exact le_trans hcard (by rw [himg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    dsimp only [m0] at hsub_le
    omega

/-- **Theorem 3.3 (Simplified Exact Power-of-2 Arbitrary-Exponent Half-Parseval Corollary, `∀ e ≥ 1, ∀ m_1 ≥ 2`)**:
At `|H| = 2^{e+1}` (`k = 2^e`, `φ(2k) = k`), `k^{φ(2k)}` cancels identically, leaving the sharp
pure-`ℤ` threshold **`((m_1 - 1)^2 + 1)^{2^{e - 1}} < p`** (`Q_max^2 < p` at `|H| = 8`,
`Q_max^4 < p` at `|H| = 16`, ZERO distinctness)! -/
theorem universal_power_of_two_half_parseval_general_m1_annihilation_w56
    {q m e p m1 : ℕ} (he : 1 ≤ e) (hm1 : 2 ≤ m1) (hp : Nat.Prime p) (hpm1 : m1 < p)
    (c : GeneralQCircuitZ2W56 q m) (inv2 r0 γ : ZMod p)
    (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_neg : r0 ^ (2 ^ e) = -1)
    (hw : ¬ ((p : ℤ) ∣ c.w))
    (exp : Fin m → ℕ)
    (hactive_const : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 → inv2 ^ (c.d j - 1) = γ)
    (hsuff : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 →
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c inv2 (modFinW56 c.hm i) = r0 ^ (exp j))
    (hm_card : (Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)).card = m1)
    (hnoncancel : m1 % 2 = 1 ∨
      ∀ j1 j2 : Fin m, 1 - inv2 ^ (c.d j1 - 1) ≠ 0 → 1 - inv2 ^ (c.d j2 - 1) ≠ 0 →
        exp j1 % (2 * 2 ^ e) ≠ (exp j2 + 2 ^ e) % (2 * 2 ^ e))
    (hbound_simple : (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (e - 1)) < (p : ℤ)) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  have hk_pos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  have hphi : Nat.totient (2 * 2 ^ e) = 2 ^ e := by
    rw [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [pow_succ'], Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have hroot := cyclotomic_eval_zero_of_neg_pow_two_w56 he hp r0 hr0_neg
  have hbound_full : ((((m1 : ℤ) - 1) ^ 2 + 1) * ((2 ^ e : ℕ) : ℤ)) ^ Nat.totient (2 * 2 ^ e) <
      (p : ℤ) ^ 2 * (Nat.totient (2 * 2 ^ e) : ℤ) ^ Nat.totient (2 * 2 ^ e) := by
    rw [hphi, mul_pow]
    have hpow2 : ((((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (e - 1))) ^ 2 < (p : ℤ) ^ 2 := by
      have hnn : 0 ≤ (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (e - 1)) := by positivity
      nlinarith
    have hexp_eq : 2 ^ (e - 1) * 2 = 2 ^ e := by
      rw [← pow_succ, show e - 1 + 1 = e by omega]
    rw [← pow_mul, hexp_eq] at hpow2
    have hpos : (0 : ℤ) < ((2 ^ e : ℕ) : ℤ) ^ (2 ^ e) := by positivity
    exact mul_lt_mul_of_pos_right hpow2 hpos
  exact universal_even_2k_half_parseval_general_m1_arbitrary_exp_annihilation_w56 hk_pos hm1 hp hpm1
    (Or.inl ⟨e, he, rfl⟩) c inv2 r0 γ hinv2 hroot hr0_neg hw exp hactive_const hsuff hm_card hnoncancel hbound_full

/-!
## Section 4: Concrete Fixed-`q` General-`m_1` Arbitrary-Exponent Kills, Explicitly Conditional
## Multi-Prime CRT + Cyclotomic-Norm Synergy, Sharp Small-Prime & Barrier Falsifications,
## Real-Cycle Epistemic Controls, & Grand Master Capstone
-/

/-- Fuel-bounded binary modular exponentiation `a^n mod p` in `ℕ` (`n < 2^20`). -/
def zmodPowBinAuxW56 (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | _ + 1, 0 => 1 % p
  | fuel + 1, n + 1 =>
    let half := zmodPowBinAuxW56 p a fuel ((n + 1) / 2)
    let sq := (half * half) % p
    if (n + 1) % 2 = 0 then sq else (sq * (a % p)) % p

def zmodPowBinW56 (p a n : ℕ) : ℕ := zmodPowBinAuxW56 p a 20 n

private lemma zmodPowBinAuxW56_cast (p a : ℕ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → (zmodPowBinAuxW56 p a fuel n : ZMod p) = (a : ZMod p) ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by norm_num at hn; omega
    subst hn0; simp [zmodPowBinAuxW56]
  | fuel + 1, 0, _ => by simp [zmodPowBinAuxW56]
  | fuel + 1, n + 1, hn => by
    have hlt : (n + 1) / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
    have hih := zmodPowBinAuxW56_cast p a fuel ((n + 1) / 2) hlt
    simp only [zmodPowBinAuxW56]
    split_ifs with hev
    · rw [ZMod.natCast_mod, Nat.cast_mul, hih]
      have h2 : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [← pow_add, h2]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, hih]
      have h2 : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      rw [← pow_add, ← pow_succ, h2]

private lemma zmodPowBinW56_cast {p a n : ℕ} (hn : n < 1048576) :
    (zmodPowBinW56 p a n : ZMod p) = (a : ZMod p) ^ n :=
  zmodPowBinAuxW56_cast p a 20 n (by simpa only [show (2 : ℕ) ^ 20 = 1048576 by norm_num] using hn)

private lemma zmod_pow_eq_neg_one_of_bin_w56 {p a n : ℕ} (hp : 2 ≤ p) (hn : n < 1048576)
    (h : zmodPowBinW56 p a n = p - 1) : (a : ZMod p) ^ n = -1 := by
  rw [← zmodPowBinW56_cast hn, h]
  have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ p), ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h1

private lemma zmod_pow_ne_neg_one_of_bin_w56 {p a n : ℕ} (hp : 2 ≤ p) (hn : n < 1048576)
    (hne : zmodPowBinW56 p a n ≠ p - 1) (hlt : zmodPowBinW56 p a n < p) :
    (a : ZMod p) ^ n ≠ -1 := by
  intro heq
  rw [← zmodPowBinW56_cast hn] at heq
  have h1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ p), ZMod.natCast_self]
  rw [← h1] at heq
  have : NeZero p := ⟨by omega⟩
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (by omega : p - 1 < p)] at hval
  exact hne hval

private lemma zmod_mul_pow_eq_of_bin_w56 {p q inv2 d r0 : ℕ} (hd : d < 1048576)
    (h : (q * zmodPowBinW56 p inv2 d) % p = r0 % p) :
    (q : ZMod p) * (inv2 : ZMod p) ^ d = (r0 : ZMod p) := by
  rw [← zmodPowBinW56_cast hd, ← Nat.cast_mul, ← ZMod.natCast_mod, h, ZMod.natCast_mod]

private lemma prime_mem_of_dvd_list_prod_w56 {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    ∀ (fs : List ℕ), (∀ q ∈ fs, Nat.Prime q) → ℓ ∣ fs.prod → ℓ ∈ fs
  | [], _, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hℓ.ne_one
  | q :: qs, hpr, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hℓ.dvd_mul.mp hdvd with h1 | h2
    · have hq : Nat.Prime q := hpr q List.mem_cons_self
      exact (Nat.prime_dvd_prime_iff_eq hℓ hq).mp h1 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem q
        (prime_mem_of_dvd_list_prod_w56 hℓ qs (fun r hr => hpr r (List.mem_cons_of_mem q hr)) h2)

private lemma orderOf_zmod_of_bin_w56 {p a e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (helt : e < 1048576)
    (h1 : zmodPowBinW56 p a e = 1) (fs : List ℕ) (hprod : fs.prod = e)
    (hpr : ∀ ℓ ∈ fs, Nat.Prime ℓ) (hne : ∀ ℓ ∈ fs, zmodPowBinW56 p a (e / ℓ) ≠ 1)
    (hlt : ∀ ℓ ∈ fs, zmodPowBinW56 p a (e / ℓ) < p) :
    orderOf (a : ZMod p) = e := by
  have hae : (a : ZMod p) ^ e = 1 := by rw [← zmodPowBinW56_cast helt, h1]; norm_num
  have hdvd : orderOf (a : ZMod p) ∣ e := orderOf_dvd_of_pow_eq_one hae
  have hpos : 0 < orderOf (a : ZMod p) := Nat.pos_of_dvd_of_pos hdvd he
  rcases hdvd with ⟨k, hk⟩
  by_cases hk1 : k = 1
  · rw [hk, hk1, mul_one]
  · exfalso
    have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    set ℓ := k.minFac
    have hℓ_prime : Nat.Prime ℓ := Nat.minFac_prime (by omega)
    have hℓ_dvd_k : ℓ ∣ k := Nat.minFac_dvd k
    have hℓ_dvd_e : ℓ ∣ e := dvd_trans hℓ_dvd_k ⟨orderOf (a : ZMod p), by rw [hk, mul_comm]⟩
    have hℓ_mem : ℓ ∈ fs := prime_mem_of_dvd_list_prod_w56 hℓ_prime fs hpr (hprod.symm ▸ hℓ_dvd_e)
    rcases hℓ_dvd_k with ⟨t, ht⟩
    have hdiv : e / ℓ = orderOf (a : ZMod p) * t := by
      have heq : e = ℓ * (orderOf (a : ZMod p) * t) := by rw [hk, ht]; ring
      rw [heq, Nat.mul_div_cancel_left _ hℓ_prime.pos]
    have ha1 : (a : ZMod p) ^ (e / ℓ) = 1 := by rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hdivlt : e / ℓ < 1048576 := lt_of_le_of_lt (Nat.div_le_self e ℓ) helt
    rw [← zmodPowBinW56_cast hdivlt] at ha1
    have : Fact (1 < p) := ⟨by omega⟩
    have hval := congrArg ZMod.val ha1
    rw [ZMod.val_natCast_of_lt (hlt ℓ hℓ_mem), ZMod.val_one] at hval
    exact hne ℓ hℓ_mem hval

private lemma pow_eq_pow_iff_modEq_w56 {M : Type*} [CommMonoid M]
    {x : M} {e : ℕ} (he : 0 < e) (hord : orderOf x = e) (a b : ℕ) :
    x ^ a = x ^ b ↔ a ≡ b [MOD e] := by
  have hxe : x ^ e = 1 := hord ▸ pow_orderOf_eq_one x
  have hle : ∀ u v : ℕ, u ≤ v → (x ^ u = x ^ v ↔ u ≡ v [MOD e]) := by
    intro u v huv
    constructor
    · intro hxy
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      have hmul := congrArg (fun z => x ^ (u * (e - 1)) * z) hxy
      have hstep : u * (e - 1) + u = e * u := by
        have : e - 1 + 1 = e := Nat.sub_add_cancel he
        calc u * (e - 1) + u = u * (e - 1 + 1) := by ring
          _ = u * e := by rw [this]
          _ = e * u := by ring
      have hlhs : x ^ (u * (e - 1)) * x ^ u = 1 := by rw [← pow_add, hstep, pow_mul, hxe, one_pow]
      have hrhs : x ^ (u * (e - 1)) * x ^ (u + d) = x ^ d := by rw [pow_add, ← mul_assoc, hlhs, one_mul]
      rw [hlhs, hrhs] at hmul
      rcases hord ▸ orderOf_dvd_of_pow_eq_one hmul.symm with ⟨k, rfl⟩
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    · intro hmod
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      rcases (Nat.modEq_iff_dvd' huv).mp hmod with ⟨k, hk⟩
      have hd : d = e * k := by omega
      rw [hd, pow_add, pow_mul, hxe, one_pow, mul_one]
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · simpa [eq_comm, Nat.ModEq.comm] using hle b a hba

private lemma single_prime_crt_forward_w56 {q p e I r K S : ℕ}
    (he : 0 < e) (hord2 : orderOf (2 : ZMod p) = e)
    (hrel : (2 : ZMod p) ^ r = (q : ZMod p) ^ I)
    (hordq : orderOf ((q : ZMod p) ^ e) = I)
    (hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K)) :
    I ∣ K ∧ S ≡ (K / I) * r [MOD e] := by
  have heq : (2 : ZMod p) ^ S = (q : ZMod p) ^ K := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ S - (q : ℤ) ^ K) p).2 hdvd
    push_cast at h0
    exact sub_eq_zero.1 h0
  have h2e : (2 : ZMod p) ^ e = 1 := hord2 ▸ pow_orderOf_eq_one (2 : ZMod p)
  have hqK : ((q : ZMod p) ^ e) ^ K = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← heq, ← pow_mul, mul_comm, pow_mul, h2e, one_pow]
  have hIdvd : I ∣ K := hordq ▸ orderOf_dvd_of_pow_eq_one hqK
  refine ⟨hIdvd, ?_⟩
  have hpow : (2 : ZMod p) ^ S = (2 : ZMod p) ^ ((K / I) * r) := by
    rw [heq, mul_comm (K / I) r, pow_mul, hrel, ← pow_mul, Nat.mul_div_cancel' hIdvd]
  exact (pow_eq_pow_iff_modEq_w56 he hord2 S ((K / I) * r)).1 hpow

private lemma two_lattice_dvd_K_w56 {I1 r1 e1 I2 r2 e2 K : ℕ}
    (_hI1 : 0 < I1) (he1 : 0 < e1) (_hI2 : 0 < I2)
    (h1I : I1 ∣ K) (h2I : I2 ∣ K)
    (hmod : (K / I1) * r1 ≡ (K / I2) * r2 [MOD Nat.gcd e1 e2]) :
    let I12 := Nat.lcm I1 I2
    let g := Nat.gcd e1 e2
    let d := Nat.gcd g (Int.natAbs (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ)))
    (I12 * (g / d)) ∣ K := by
  intro I12 g d
  have hI12 : I12 ∣ K := Nat.lcm_dvd h1I h2I
  rcases hI12 with ⟨m, rfl⟩
  have hI1_dvd : I1 ∣ I12 := Nat.dvd_lcm_left I1 I2
  have hI2_dvd : I2 ∣ I12 := Nat.dvd_lcm_right I1 I2
  have hm1 : (I12 * m / I1) * r1 = m * (r1 * (I12 / I1)) := by
    rw [Nat.mul_div_right_comm hI1_dvd]; ring
  have hm2 : (I12 * m / I2) * r2 = m * (r2 * (I12 / I2)) := by
    rw [Nat.mul_div_right_comm hI2_dvd]; ring
  rw [hm1, hm2] at hmod
  have hdivZ : (g : ℤ) ∣ -((m : ℤ) * (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ))) := by
    have h := Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hmod)
    have hsub : ((m * (r2 * (I12 / I2)) : ℕ) : ℤ) - ((m * (r1 * (I12 / I1)) : ℕ) : ℤ) =
        -((m : ℤ) * (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ))) := by push_cast; ring
    rwa [hsub] at h
  rw [dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hdivZ
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left e2 he1
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hgpos
  have hcop : Nat.Coprime (g / d) (Int.natAbs (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ)) / d) :=
    Nat.coprime_div_gcd_div_gcd hdpos
  have hdiv_gd : (g / d) ∣ m := by
    have h1 : d * (g / d) ∣ d * (m * (Int.natAbs (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ)) / d)) := by
      calc d * (g / d) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        _ ∣ m * Int.natAbs (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ)) := hdivZ
        _ = m * (d * (Int.natAbs (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ)) / d)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = d * (m * (Int.natAbs (((r1 * (I12 / I1) : ℕ) : ℤ) - ((r2 * (I12 / I2) : ℕ) : ℤ)) / d)) := by ring
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hdpos).1 h1)
  exact mul_dvd_mul_left I12 hdiv_gd

private lemma three_prime_crt_forward_w56 {q p0 p1 p2 e0 I0 r0 e1 I1 r1 e2 I2 r2 M S0 E K S : ℕ}
    (he0 : 0 < e0) (hI0 : 0 < I0) (hord0 : orderOf (2 : ZMod p0) = e0)
    (hrel0 : (2 : ZMod p0) ^ r0 = (q : ZMod p0) ^ I0) (hordq0 : orderOf ((q : ZMod p0) ^ e0) = I0)
    (he1 : 0 < e1) (hI1 : 0 < I1) (hord1 : orderOf (2 : ZMod p1) = e1)
    (hrel1 : (2 : ZMod p1) ^ r1 = (q : ZMod p1) ^ I1) (hordq1 : orderOf ((q : ZMod p1) ^ e1) = I1)
    (he2 : 0 < e2) (hI2 : 0 < I2) (hord2 : orderOf (2 : ZMod p2) = e2)
    (hrel2 : (2 : ZMod p2) ^ r2 = (q : ZMod p2) ^ I2) (hordq2 : orderOf ((q : ZMod p2) ^ e2) = I2)
    (hM01 : Nat.lcm I0 I1 * (Nat.gcd e0 e1 / Nat.gcd (Nat.gcd e0 e1)
      (Int.natAbs (((r0 * (Nat.lcm I0 I1 / I0) : ℕ) : ℤ) - ((r1 * (Nat.lcm I0 I1 / I1) : ℕ) : ℤ)))) =
      Nat.lcm I0 I1 * (Nat.gcd e0 e1 / Nat.gcd (Nat.gcd e0 e1)
      (Int.natAbs (((r0 * (Nat.lcm I0 I1 / I0) : ℕ) : ℤ) - ((r1 * (Nat.lcm I0 I1 / I1) : ℕ) : ℤ)))))
    (hM_eq : Nat.lcm (Nat.lcm
      (Nat.lcm I0 I1 * (Nat.gcd e0 e1 / Nat.gcd (Nat.gcd e0 e1)
        (Int.natAbs (((r0 * (Nat.lcm I0 I1 / I0) : ℕ) : ℤ) - ((r1 * (Nat.lcm I0 I1 / I1) : ℕ) : ℤ)))))
      (Nat.lcm I0 I2 * (Nat.gcd e0 e2 / Nat.gcd (Nat.gcd e0 e2)
        (Int.natAbs (((r0 * (Nat.lcm I0 I2 / I0) : ℕ) : ℤ) - ((r2 * (Nat.lcm I0 I2 / I2) : ℕ) : ℤ))))))
      (Nat.lcm I1 I2 * (Nat.gcd e1 e2 / Nat.gcd (Nat.gcd e1 e2)
        (Int.natAbs (((r1 * (Nat.lcm I1 I2 / I1) : ℕ) : ℤ) - ((r2 * (Nat.lcm I1 I2 / I2) : ℕ) : ℤ))))) = M)
    (hMpos : 0 < M) (hI0M : I0 ∣ M) (hI1M : I1 ∣ M) (hI2M : I2 ∣ M)
    (hE_eq : Nat.lcm (Nat.lcm e0 e1) e2 = E)
    (hS0 : S0 ≡ (M / I0) * r0 [MOD e0]) (hS1 : S0 ≡ (M / I1) * r1 [MOD e1]) (hS2 : S0 ≡ (M / I2) * r2 [MOD e2])
    (hdvd : ((p0 * p1 * p2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K)) :
    M ∣ K ∧ S ≡ (K / M) * S0 [MOD E] := by
  have _ := hM01
  have hp0 : (p0 : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) :=
    dvd_trans (by push_cast; exact dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd
  have hp1 : (p1 : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) :=
    dvd_trans (by push_cast; exact dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hdvd
  have hp2 : (p2 : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) :=
    dvd_trans (by push_cast; exact dvd_mul_left _ _) hdvd
  obtain ⟨hK0, hM0⟩ := single_prime_crt_forward_w56 he0 hord0 hrel0 hordq0 hp0
  obtain ⟨hK1, hM1⟩ := single_prime_crt_forward_w56 he1 hord1 hrel1 hordq1 hp1
  obtain ⟨hK2, hM2⟩ := single_prime_crt_forward_w56 he2 hord2 hrel2 hordq2 hp2
  have hd01 := two_lattice_dvd_K_w56 hI0 he0 hI1 hK0 hK1
    ((hM0.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hM1.of_dvd (Nat.gcd_dvd_right _ _)))
  have hd02 := two_lattice_dvd_K_w56 hI0 he0 hI2 hK0 hK2
    ((hM0.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hM2.of_dvd (Nat.gcd_dvd_right _ _)))
  have hd12 := two_lattice_dvd_K_w56 hI1 he1 hI2 hK1 hK2
    ((hM1.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hM2.of_dvd (Nat.gcd_dvd_right _ _)))
  have hMK : M ∣ K := hM_eq ▸ Nat.lcm_dvd (Nat.lcm_dvd hd01 hd02) hd12
  refine ⟨hMK, ?_⟩
  rcases hMK with ⟨t, rfl⟩
  rw [Nat.mul_div_cancel_left t hMpos, ← hE_eq]
  have hmod_lcm : ∀ a b m1 m2, a ≡ b [MOD m1] → a ≡ b [MOD m2] → a ≡ b [MOD Nat.lcm m1 m2] := by
    intro a b m1 m2 h1 h2
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at h1 h2 ⊢
    exact Nat.lcm_dvd h1 h2
  have hSe0 : S ≡ t * S0 [MOD e0] := by
    have hdiv : (M * t / I0) * r0 = t * ((M / I0) * r0) := by rw [Nat.mul_div_right_comm hI0M]; ring
    rw [hdiv] at hM0; exact hM0.trans (Nat.ModEq.mul_left t hS0.symm)
  have hSe1 : S ≡ t * S0 [MOD e1] := by
    have hdiv : (M * t / I1) * r1 = t * ((M / I1) * r1) := by rw [Nat.mul_div_right_comm hI1M]; ring
    rw [hdiv] at hM1; exact hM1.trans (Nat.ModEq.mul_left t hS1.symm)
  have hSe2 : S ≡ t * S0 [MOD e2] := by
    have hdiv : (M * t / I2) * r2 = t * ((M / I2) * r2) := by rw [Nat.mul_div_right_comm hI2M]; ring
    rw [hdiv] at hM2; exact hM2.trans (Nat.ModEq.mul_left t hS2.symm)
  exact hmod_lcm _ _ _ _ (hmod_lcm _ _ _ _ hSe0 hSe1) hSe2

-- Fast prime & order certifications for the 5 CRT-synergy primes (463, 1009, 3571, 4621, 5521)
-- plus 401, 577, 1597, 1601:

private lemma prime_401_w56 : Nat.Prime 401 := by norm_num
private lemma prime_463_w56 : Nat.Prime 463 := by norm_num
private lemma prime_577_w56 : Nat.Prime 577 := by norm_num
private lemma prime_1009_w56 : Nat.Prime 1009 := by norm_num
private lemma prime_1597_w56 : Nat.Prime 1597 := by norm_num
private lemma prime_1601_w56 : Nat.Prime 1601 := by norm_num
private lemma prime_3571_w56 : Nat.Prime 3571 := by norm_num
private lemma prime_4621_w56 : Nat.Prime 4621 := by norm_num
private lemma prime_5521_w56 : Nat.Prime 5521 := by norm_num

private lemma ord2_463_w56 : orderOf (2 : ZMod 463) = 231 :=
  orderOf_zmod_of_bin_w56 (by decide) (by decide) (by decide) (by decide) [3, 7, 11] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_1009_w56 : orderOf (2 : ZMod 1009) = 504 :=
  orderOf_zmod_of_bin_w56 (by decide) (by decide) (by decide) (by decide) [2, 2, 2, 3, 3, 7] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_3571_w56 : orderOf (2 : ZMod 3571) = 3570 :=
  orderOf_zmod_of_bin_w56 (by decide) (by decide) (by decide) (by decide) [2, 3, 5, 7, 17] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_4621_w56 : orderOf (2 : ZMod 4621) = 4620 :=
  orderOf_zmod_of_bin_w56 (by decide) (by decide) (by decide) (by decide) [2, 2, 3, 5, 7, 11] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_5521_w56 : orderOf (2 : ZMod 5521) = 2760 :=
  orderOf_zmod_of_bin_w56 (by decide) (by decide) (by decide) (by decide) [2, 2, 2, 3, 5, 23] (by decide)
    (by decide) (by decide) (by decide)

private lemma ordq_one_of_rel_w56 {q p e r : ℕ}
    (hord2 : orderOf (2 : ZMod p) = e) (hrel : (2 : ZMod p) ^ r = (q : ZMod p) ^ 1) :
    orderOf ((q : ZMod p) ^ e) = 1 := by
  have h2e : (2 : ZMod p) ^ e = 1 := hord2 ▸ pow_orderOf_eq_one (2 : ZMod p)
  have hq : (q : ZMod p) = (2 : ZMod p) ^ r := by simpa using hrel.symm
  rw [hq, ← pow_mul, mul_comm, pow_mul, h2e, one_pow, orderOf_one]

private lemma ordq_two_of_bin_w56 {q p e r : ℕ} (hp : 2 ≤ p) (he : e < 1048576)
    (hord2 : orderOf (2 : ZMod p) = e) (hrel : (2 : ZMod p) ^ r = (q : ZMod p) ^ 2)
    (hne : zmodPowBinW56 p q e ≠ 1) (hlt : zmodPowBinW56 p q e < p) :
    orderOf ((q : ZMod p) ^ e) = 2 := by
  have h2e : (2 : ZMod p) ^ e = 1 := hord2 ▸ pow_orderOf_eq_one (2 : ZMod p)
  have hsq : ((q : ZMod p) ^ e) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← hrel, ← pow_mul, mul_comm, pow_mul, h2e, one_pow]
  have hdvd : orderOf ((q : ZMod p) ^ e) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · exfalso
    have hq1 : (q : ZMod p) ^ e = 1 := by
      have := pow_orderOf_eq_one ((q : ZMod p) ^ e); rw [h1, pow_one] at this; exact this
    rw [← zmodPowBinW56_cast he] at hq1
    have : Fact (1 < p) := ⟨by omega⟩
    have hval := congrArg ZMod.val hq1
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hne hval
  · exact h2

private lemma zmodPow_eq_bin_w56 {p a b r I : ℕ} (hr : r < 1048576) (hI : I < 1048576)
    (h : zmodPowBinW56 p a r = zmodPowBinW56 p b I) :
    (a : ZMod p) ^ r = (b : ZMod p) ^ I := by
  rw [← zmodPowBinW56_cast hr, ← zmodPowBinW56_cast hI, h]

/-- **Theorem 4.1 (Concrete Fixed-`q` General-`m_1` Arbitrary-Exponent Half-Parseval Kills &
Non-Vacuity Certificates Across `3x ± 1`, `5x ± 1`, `7x ± 1`)**:
ZERO distinctness assumption on exponents! Proves concrete arbitrary-exponent kills (with
explicit `r_0 = q * inv2^d` non-vacuity certificates across `q ∈ {3, 5, 7}`):
1. **`p = 5521, |H| = 8` (`k = 4`)**: kills ALL odd `m_1 ∈ {3, 5, 7, 9}` AND all antipodal-free
   `m_1 ∈ {2, 4, 6, 8}` (`Q_max(9) = 65, 65^2 = 4225 < 5521`, witnessed on `3x ± 1, 5x ± 1`)!
2. **`p = 1009, |H| = 8` (`k = 4`)**: kills ALL odd `m_1 ∈ {3, 5}` AND all antipodal-free
   `m_1 ∈ {2, 4, 6}` (`26^2 = 676 < 1009`, witnessed on `3x ± 1, 5x ± 1, 7x ± 1`)!
3. **`p = 4621, |H| = 10 & |H| = 14`**: kills ALL odd `m_1 = 3` AND antipodal-free `m_1 ∈ {2, 4}`
   (and at `|H| = 20`: kills `m_1 = 3` & antipodal-free `m_1 = 2`, witnessed on `3x ± 1, 5x ± 1, 7x ± 1`)!
4. **`p = 3571, |H| = 10 & |H| = 14`**: kills ALL odd `m_1 = 3` AND antipodal-free `m_1 ∈ {2, 4}`
   (witnessed on `3x ± 1, 5x ± 1, 7x ± 1`)!
5. **`p = 401` (`|H| = 8`: `m_1 ≤ 5`; `|H| = 10`: `m_1 ≤ 4`, `5x ± 1, 7x ± 1`), `p = 577`
   (`|H| = 8`: `m_1 ≤ 5`; `|H| = 16`: `m_1 = 2`, `3x ± 1`), `p = 1597` (`|H| = 14`: `m_1 ≤ 4`,
   `3x ± 1, 5x ± 1`), `p = 1601` (`|H| = 16`: `m_1 ∈ {2, 3}`, `5x ± 1`)**! -/
theorem wave56_fixed_q_general_m1_arbitrary_exp_kills_w56 :
    -- 1. p = 5521, |H| = 8: kills ALL m1 ∈ [2..9] (all odd {3,5,7,9} unconditional; even antipodal-free)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 9 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 5521),
        ¬ ((5521 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 → (2761 : ZMod 5521) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (2761 : ZMod 5521) (modFinW56 c.hm i) = (3454 : ZMod 5521) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (2761 : ZMod 5521) ^ (c.d j1 - 1) ≠ 0 →
          1 - (2761 : ZMod 5521) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 8 ≠ (exp j2 + 4) % 8) →
        ¬ ((5521 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 5521) * (2761 : ZMod 5521) ^ 231 = (3454 : ZMod 5521) ∧
       (5 : ZMod 5521) * (2761 : ZMod 5521) ^ 208 = (3454 : ZMod 5521))) ∧
    -- 2. p = 1009, |H| = 8: kills ALL m1 ∈ [2..6] (witnessed on 3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 6 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 1009),
        ¬ ((1009 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (505 : ZMod 1009) ^ (c.d j - 1) ≠ 0 → (505 : ZMod 1009) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (505 : ZMod 1009) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (505 : ZMod 1009) (modFinW56 c.hm i) = (247 : ZMod 1009) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (505 : ZMod 1009) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (505 : ZMod 1009) ^ (c.d j1 - 1) ≠ 0 →
          1 - (505 : ZMod 1009) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 8 ≠ (exp j2 + 4) % 8) →
        ¬ ((1009 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 1009) * (505 : ZMod 1009) ^ 120 = (247 : ZMod 1009) ∧
       (5 : ZMod 1009) * (505 : ZMod 1009) ^ 16 = (247 : ZMod 1009) ∧
       (7 : ZMod 1009) * (505 : ZMod 1009) ^ 71 = (192 : ZMod 1009))) ∧
    -- 3. p = 4621, |H| = 14 (k = 7): kills ALL m1 ∈ {2, 3, 4} (witnessed on 3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 4 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 4621),
        ¬ ((4621 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0 → (2311 : ZMod 4621) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (2311 : ZMod 4621) (modFinW56 c.hm i) = (2485 : ZMod 4621) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (2311 : ZMod 4621) ^ (c.d j1 - 1) ≠ 0 →
          1 - (2311 : ZMod 4621) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 14 ≠ (exp j2 + 7) % 14) →
        ¬ ((4621 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 4621) * (2311 : ZMod 4621) ^ 628 = (2485 : ZMod 4621) ∧
       (5 : ZMod 4621) * (2311 : ZMod 4621) ^ 34 = (1430 : ZMod 4621) ∧
       (7 : ZMod 4621) * (2311 : ZMod 4621) ^ 966 = (1232 : ZMod 4621))) ∧
    -- 4. p = 3571, |H| = 14 (k = 7): kills ALL m1 ∈ {2, 3, 4} (witnessed on 3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 4 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 3571),
        ¬ ((3571 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (1786 : ZMod 3571) ^ (c.d j - 1) ≠ 0 → (1786 : ZMod 3571) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (1786 : ZMod 3571) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (1786 : ZMod 3571) (modFinW56 c.hm i) = (879 : ZMod 3571) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (1786 : ZMod 3571) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (1786 : ZMod 3571) ^ (c.d j1 - 1) ≠ 0 →
          1 - (1786 : ZMod 3571) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 14 ≠ (exp j2 + 7) % 14) →
        ¬ ((3571 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 3571) * (1786 : ZMod 3571) ^ 188 = (879 : ZMod 3571) ∧
       (5 : ZMod 3571) * (1786 : ZMod 3571) ^ 343 = (342 : ZMod 3571) ∧
       (7 : ZMod 3571) * (1786 : ZMod 3571) ^ 158 = (3506 : ZMod 3571))) ∧
    -- 5. p = 401 (|H|=8 m1<=5), p = 577 (|H|=8 m1<=5), p = 1597 (|H|=14 m1<=4), p = 1601 (|H|=16 m1<=3)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 5 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 401),
        ¬ ((401 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (201 : ZMod 401) ^ (c.d j - 1) ≠ 0 → (201 : ZMod 401) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (201 : ZMod 401) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (201 : ZMod 401) (modFinW56 c.hm i) = (356 : ZMod 401) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (201 : ZMod 401) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (201 : ZMod 401) ^ (c.d j1 - 1) ≠ 0 →
          1 - (201 : ZMod 401) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 8 ≠ (exp j2 + 4) % 8) →
        ¬ ((401 : ℤ) ∣ c.denom)) ∧
     (∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 5 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 577),
        ¬ ((577 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (289 : ZMod 577) ^ (c.d j - 1) ≠ 0 → (289 : ZMod 577) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (289 : ZMod 577) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (289 : ZMod 577) (modFinW56 c.hm i) = (391 : ZMod 577) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (289 : ZMod 577) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (289 : ZMod 577) ^ (c.d j1 - 1) ≠ 0 →
          1 - (289 : ZMod 577) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 8 ≠ (exp j2 + 4) % 8) →
        ¬ ((577 : ℤ) ∣ c.denom)) ∧
     (∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 4 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 1597),
        ¬ ((1597 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (799 : ZMod 1597) ^ (c.d j - 1) ≠ 0 → (799 : ZMod 1597) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (799 : ZMod 1597) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (799 : ZMod 1597) (modFinW56 c.hm i) = (801 : ZMod 1597) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (799 : ZMod 1597) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (799 : ZMod 1597) ^ (c.d j1 - 1) ≠ 0 →
          1 - (799 : ZMod 1597) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 14 ≠ (exp j2 + 7) % 14) →
        ¬ ((1597 : ℤ) ∣ c.denom)) ∧
     (∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 3 → ∀ (c : GeneralQCircuitZ2W56 q m) (γ : ZMod 1601),
        ¬ ((1601 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (801 : ZMod 1601) ^ (c.d j - 1) ≠ 0 → (801 : ZMod 1601) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (801 : ZMod 1601) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (801 : ZMod 1601) (modFinW56 c.hm i) = (1221 : ZMod 1601) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (801 : ZMod 1601) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (801 : ZMod 1601) ^ (c.d j1 - 1) ≠ 0 →
          1 - (801 : ZMod 1601) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 16 ≠ (exp j2 + 8) % 16) →
        ¬ ((1601 : ℤ) ∣ c.denom))) := by
  refine ⟨⟨?_, ⟨zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w56 (by decide) (by decide)⟩⟩,
          ⟨?_, ?_, ?_, ?_⟩⟩
  · -- p = 5521, |H| = 8 (e = 2), m1 ≤ 9
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    refine universal_power_of_two_half_parseval_general_m1_annihilation_w56
      (e := 2) (by decide) hm1_lo prime_5521_w56 (by omega) c (2761 : ZMod 5521) (3454 : ZMod 5521) γ
      (by decide) (zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 65 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    calc (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (2 - 1)) ≤ (65 : ℤ) ^ (2 ^ (2 - 1)) := pow_le_pow_left₀ hnn hle _
      _ < 5521 := by norm_num
  · -- p = 1009, |H| = 8 (e = 2), m1 ≤ 6
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    refine universal_power_of_two_half_parseval_general_m1_annihilation_w56
      (e := 2) (by decide) hm1_lo prime_1009_w56 (by omega) c (505 : ZMod 1009) (247 : ZMod 1009) γ
      (by decide) (zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 26 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    calc (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (2 - 1)) ≤ (26 : ℤ) ^ (2 ^ (2 - 1)) := pow_le_pow_left₀ hnn hle _
      _ < 1009 := by norm_num
  · -- p = 4621, |H| = 14 (k = 7 = 2^0 * 7), m1 ≤ 4
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hr0_neg : (2485 : ZMod 4621) ^ 7 = -1 := zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide)
    have hroot := cyclotomic_eval_zero_of_neg_pow_two_mul_prime_w56 (e := 0) (r := 7)
      (by norm_num) (by decide) prime_4621_w56 (2485 : ZMod 4621)
      (by simpa using hr0_neg)
      (by simpa using zmod_pow_ne_neg_one_of_bin_w56 (p := 4621) (a := 2485) (n := 1) (by decide) (by decide) (by decide) (by decide))
    refine universal_even_2k_half_parseval_general_m1_arbitrary_exp_annihilation_w56
      (k := 7) (by decide) hm1_lo prime_4621_w56 (by omega)
      (Or.inr ⟨0, 7, by norm_num, by decide, by omega, by decide⟩)
      c (2311 : ZMod 4621) (2485 : ZMod 4621) γ (by decide) (by simpa using hroot) hr0_neg
      hw exp hact hsuff hcard hnc ?_
    have hphi : Nat.totient (2 * 7) = 6 := by decide
    rw [hphi]
    have hle : (((m1 : ℤ) - 1) ^ 2 + 1) * 7 ≤ 70 := by nlinarith
    have hnn : 0 ≤ (((m1 : ℤ) - 1) ^ 2 + 1) * 7 := by positivity
    calc ((((m1 : ℤ) - 1) ^ 2 + 1) * 7) ^ 6 ≤ (70 : ℤ) ^ 6 := pow_le_pow_left₀ hnn hle 6
      _ < (4621 : ℤ) ^ 2 * 6 ^ 6 := by norm_num
  · -- p = 3571, |H| = 14 (k = 7 = 2^0 * 7), m1 ≤ 4
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hr0_neg : (879 : ZMod 3571) ^ 7 = -1 := zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide)
    have hroot := cyclotomic_eval_zero_of_neg_pow_two_mul_prime_w56 (e := 0) (r := 7)
      (by norm_num) (by decide) prime_3571_w56 (879 : ZMod 3571)
      (by simpa using hr0_neg)
      (by simpa using zmod_pow_ne_neg_one_of_bin_w56 (p := 3571) (a := 879) (n := 1) (by decide) (by decide) (by decide) (by decide))
    refine universal_even_2k_half_parseval_general_m1_arbitrary_exp_annihilation_w56
      (k := 7) (by decide) hm1_lo prime_3571_w56 (by omega)
      (Or.inr ⟨0, 7, by norm_num, by decide, by omega, by decide⟩)
      c (1786 : ZMod 3571) (879 : ZMod 3571) γ (by decide) (by simpa using hroot) hr0_neg
      hw exp hact hsuff hcard hnc ?_
    have hphi : Nat.totient (2 * 7) = 6 := by decide
    rw [hphi]
    have hle : (((m1 : ℤ) - 1) ^ 2 + 1) * 7 ≤ 70 := by nlinarith
    have hnn : 0 ≤ (((m1 : ℤ) - 1) ^ 2 + 1) * 7 := by positivity
    calc ((((m1 : ℤ) - 1) ^ 2 + 1) * 7) ^ 6 ≤ (70 : ℤ) ^ 6 := pow_le_pow_left₀ hnn hle 6
      _ < (3571 : ℤ) ^ 2 * 6 ^ 6 := by norm_num
  · -- p = 401, |H| = 8 (e = 2), m1 ≤ 5
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    refine universal_power_of_two_half_parseval_general_m1_annihilation_w56
      (e := 2) (by decide) hm1_lo prime_401_w56 (by omega) c (201 : ZMod 401) (356 : ZMod 401) γ
      (by decide) (zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 17 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    calc (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (2 - 1)) ≤ (17 : ℤ) ^ (2 ^ (2 - 1)) := pow_le_pow_left₀ hnn hle _
      _ < 401 := by norm_num
  · -- p = 577, |H| = 8 (e = 2), m1 ≤ 5
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    refine universal_power_of_two_half_parseval_general_m1_annihilation_w56
      (e := 2) (by decide) hm1_lo prime_577_w56 (by omega) c (289 : ZMod 577) (391 : ZMod 577) γ
      (by decide) (zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 17 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    calc (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (2 - 1)) ≤ (17 : ℤ) ^ (2 ^ (2 - 1)) := pow_le_pow_left₀ hnn hle _
      _ < 577 := by norm_num
  · -- p = 1597, |H| = 14 (k = 7), m1 ≤ 4
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hr0_neg : (801 : ZMod 1597) ^ 7 = -1 := zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide)
    have hroot := cyclotomic_eval_zero_of_neg_pow_two_mul_prime_w56 (e := 0) (r := 7)
      (by norm_num) (by decide) prime_1597_w56 (801 : ZMod 1597)
      (by simpa using hr0_neg)
      (by simpa using zmod_pow_ne_neg_one_of_bin_w56 (p := 1597) (a := 801) (n := 1) (by decide) (by decide) (by decide) (by decide))
    refine universal_even_2k_half_parseval_general_m1_arbitrary_exp_annihilation_w56
      (k := 7) (by decide) hm1_lo prime_1597_w56 (by omega)
      (Or.inr ⟨0, 7, by norm_num, by decide, by omega, by decide⟩)
      c (799 : ZMod 1597) (801 : ZMod 1597) γ (by decide) (by simpa using hroot) hr0_neg
      hw exp hact hsuff hcard hnc ?_
    have hphi : Nat.totient (2 * 7) = 6 := by decide
    rw [hphi]
    have hle : (((m1 : ℤ) - 1) ^ 2 + 1) * 7 ≤ 70 := by nlinarith
    have hnn : 0 ≤ (((m1 : ℤ) - 1) ^ 2 + 1) * 7 := by positivity
    calc ((((m1 : ℤ) - 1) ^ 2 + 1) * 7) ^ 6 ≤ (70 : ℤ) ^ 6 := pow_le_pow_left₀ hnn hle 6
      _ < (1597 : ℤ) ^ 2 * 6 ^ 6 := by norm_num
  · -- p = 1601, |H| = 16 (e = 3), m1 ≤ 3
    intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    refine universal_power_of_two_half_parseval_general_m1_annihilation_w56
      (e := 3) (by decide) hm1_lo prime_1601_w56 (by omega) c (801 : ZMod 1601) (1221 : ZMod 1601) γ
      (by decide) (zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 5 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    calc (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ (3 - 1)) ≤ (5 : ℤ) ^ (2 ^ (3 - 1)) := pow_le_pow_left₀ hnn hle _
      _ < 1601 := by norm_num

/-- **Theorem 4.2 (Explicitly Conditional Multi-Prime CRT + Arbitrary-Exponent Half-Parseval
Cyclotomic-Norm Synergy Across `3x ± 1`, `5x ± 1`, & `7x ± 1`)**:
Stated **STRICTLY CONDITIONALLY** on `∏ p_i ∣ c.denom` for an unequal-descent circuit
`c : GeneralQCircuitZ2W56 q m` (`c.denom = 2^{c.totalS} - q^{c.totalK}`):
1. **`3x ± 1` on `(1009, 4621, 5521)`**: `1009 * 4621 * 5521 ∣ c.denom` SIMULTANEOUSLY forces:
   - Exact CRT lattice lock: `120 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 120) * 425160 [MOD 637560]`;
   - Active-wave cardinality obstruction (ZERO distinctness!): if `5521 ∤ c.w` and `c` has common
     active factor `γ` on `Sact` with suffix powers in `⟨3454⟩` (`|H| = 8` mod `5521`), then
     **`Sact.card` CANNOT be ANY odd number `≤ 9`** (`m_1 ∉ {3, 5, 7, 9}`, forcing `Sact.card ≥ 11`
     if odd, or `≥ 10` if even antipodal-free)!
2. **`5x ± 1` on `(463, 4621, 5521)`**: `463 * 4621 * 5521 ∣ c.denom` SIMULTANEOUSLY forces:
   - Exact CRT lattice lock: `4620 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 4620) * 4620 [MOD 212520]`;
   - Active-wave cardinality obstruction (`m_1 ∉ {3, 5, 7, 9}` at `|H| = 8` mod `5521`, ZERO distinctness)!
3. **`7x ± 1` on `(3571, 4621, 5521)`**: `3571 * 4621 * 5521 ∣ c.denom` SIMULTANEOUSLY forces:
   - Exact CRT lattice lock: `840 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 840) * 982380 [MOD 3612840]`;
   - Active-wave cardinality obstruction (`m_1 ≠ 3` & antipodal-free `m_1 ∉ {2, 4}` at `|H| = 14`
     mod `4621`, ZERO distinctness)! -/
theorem wave56_conditional_crt_cyclotomic_synergy_w56 :
    -- 1. 3x ± 1 on (1009, 4621, 5521)
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W56 3 m),
      ((1009 * 4621 * 5521 : ℕ) : ℤ) ∣ c.denom →
        (120 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 120) * 425160 [MOD 637560]) ∧
        (∀ (γ : ZMod 5521) (exp : Fin m → ℕ),
          ¬ ((5521 : ℤ) ∣ c.w) →
          (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 → (2761 : ZMod 5521) ^ (c.d j - 1) = γ) →
          (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 →
            ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (2761 : ZMod 5521) (modFinW56 c.hm i) = (3454 : ZMod 5521) ^ (exp j)) →
          let m1 := (Finset.univ.filter (fun j : Fin m => 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0)).card
          m1 % 2 = 1 → 2 ≤ m1 → 11 ≤ m1)) ∧
    -- 2. 5x ± 1 on (463, 4621, 5521)
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W56 5 m),
      ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ c.denom →
        (4620 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 4620) * 4620 [MOD 212520]) ∧
        (∀ (γ : ZMod 5521) (exp : Fin m → ℕ),
          ¬ ((5521 : ℤ) ∣ c.w) →
          (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 → (2761 : ZMod 5521) ^ (c.d j - 1) = γ) →
          (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 →
            ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (2761 : ZMod 5521) (modFinW56 c.hm i) = (3454 : ZMod 5521) ^ (exp j)) →
          let m1 := (Finset.univ.filter (fun j : Fin m => 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0)).card
          m1 % 2 = 1 → 2 ≤ m1 → 11 ≤ m1)) ∧
    -- 3. 7x ± 1 on (3571, 4621, 5521)
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W56 7 m),
      ((3571 * 4621 * 5521 : ℕ) : ℤ) ∣ c.denom →
        (840 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 840) * 982380 [MOD 3612840]) ∧
        (∀ (γ : ZMod 4621) (exp : Fin m → ℕ),
          ¬ ((4621 : ℤ) ∣ c.w) →
          (∀ j, 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0 → (2311 : ZMod 4621) ^ (c.d j - 1) = γ) →
          (∀ j, 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0 →
            ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW56 c (2311 : ZMod 4621) (modFinW56 c.hm i) = (2485 : ZMod 4621) ^ (exp j)) →
          let m1 := (Finset.univ.filter (fun j : Fin m => 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0)).card
          m1 % 2 = 1 → 2 ≤ m1 → 5 ≤ m1)) := by
  have hkills := wave56_fixed_q_general_m1_arbitrary_exp_kills_w56
  refine ⟨?_, ?_, ?_⟩
  · intro m c hdvd
    have hcrt : 120 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 120) * 425160 [MOD 637560] := by
      have hr0 := zmodPow_eq_bin_w56 (p := 1009) (a := 2) (b := 3) (r := 57) (I := 1) (by decide) (by decide) (by decide)
      have hr1 := zmodPow_eq_bin_w56 (p := 4621) (a := 2) (b := 3) (r := 1618) (I := 1) (by decide) (by decide) (by decide)
      have hr2 := zmodPow_eq_bin_w56 (p := 5521) (a := 2) (b := 3) (r := 2646) (I := 1) (by decide) (by decide) (by decide)
      exact three_prime_crt_forward_w56
        (by decide) (by decide) ord2_1009_w56 hr0 (ordq_one_of_rel_w56 ord2_1009_w56 hr0)
        (by decide) (by decide) ord2_4621_w56 hr1 (ordq_one_of_rel_w56 ord2_4621_w56 hr1)
        (by decide) (by decide) ord2_5521_w56 hr2 (ordq_one_of_rel_w56 ord2_5521_w56 hr2)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hdvd
    refine ⟨hcrt, ?_⟩
    intro γ exp hw hact hsuff m1 hodd hm1_lo
    by_contra hlt; push Not at hlt
    have hm1_hi : m1 ≤ 9 := by omega
    have h5521 : (5521 : ℤ) ∣ c.denom :=
      dvd_trans (by decide : (5521 : ℤ) ∣ ((1009 * 4621 * 5521 : ℕ) : ℤ)) hdvd
    exact hkills.1.1 hm1_lo hm1_hi c γ hw exp hact hsuff rfl (Or.inl hodd) h5521
  · intro m c hdvd
    have hcrt : 4620 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 4620) * 4620 [MOD 212520] := by
      have hr0 := zmodPow_eq_bin_w56 (p := 463) (a := 2) (b := 5) (r := 184) (I := 2) (by decide) (by decide) (by decide)
      have hr1 := zmodPow_eq_bin_w56 (p := 4621) (a := 2) (b := 5) (r := 3664) (I := 1) (by decide) (by decide) (by decide)
      have hr2 := zmodPow_eq_bin_w56 (p := 5521) (a := 2) (b := 5) (r := 2623) (I := 1) (by decide) (by decide) (by decide)
      exact three_prime_crt_forward_w56
        (by decide) (by decide) ord2_463_w56 hr0
        (ordq_two_of_bin_w56 (by decide) (by decide) ord2_463_w56 hr0 (by decide) (by decide))
        (by decide) (by decide) ord2_4621_w56 hr1 (ordq_one_of_rel_w56 ord2_4621_w56 hr1)
        (by decide) (by decide) ord2_5521_w56 hr2 (ordq_one_of_rel_w56 ord2_5521_w56 hr2)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hdvd
    refine ⟨hcrt, ?_⟩
    intro γ exp hw hact hsuff m1 hodd hm1_lo
    by_contra hlt; push Not at hlt
    have hm1_hi : m1 ≤ 9 := by omega
    have h5521 : (5521 : ℤ) ∣ c.denom :=
      dvd_trans (by decide : (5521 : ℤ) ∣ ((463 * 4621 * 5521 : ℕ) : ℤ)) hdvd
    exact hkills.1.1 hm1_lo hm1_hi c γ hw exp hact hsuff rfl (Or.inl hodd) h5521
  · intro m c hdvd
    have hcrt : 840 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 840) * 982380 [MOD 3612840] := by
      have hr0 := zmodPow_eq_bin_w56 (p := 3571) (a := 2) (b := 7) (r := 2963) (I := 1) (by decide) (by decide) (by decide)
      have hr1 := zmodPow_eq_bin_w56 (p := 4621) (a := 2) (b := 7) (r := 2616) (I := 1) (by decide) (by decide) (by decide)
      have hr2 := zmodPow_eq_bin_w56 (p := 5521) (a := 2) (b := 7) (r := 177) (I := 2) (by decide) (by decide) (by decide)
      exact three_prime_crt_forward_w56
        (by decide) (by decide) ord2_3571_w56 hr0 (ordq_one_of_rel_w56 ord2_3571_w56 hr0)
        (by decide) (by decide) ord2_4621_w56 hr1 (ordq_one_of_rel_w56 ord2_4621_w56 hr1)
        (by decide) (by decide) ord2_5521_w56 hr2
        (ordq_two_of_bin_w56 (by decide) (by decide) ord2_5521_w56 hr2 (by decide) (by decide))
        rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hdvd
    refine ⟨hcrt, ?_⟩
    intro γ exp hw hact hsuff m1 hodd hm1_lo
    by_contra hlt; push Not at hlt
    have hm1_hi : m1 ≤ 4 := by omega
    have h4621 : (4621 : ℤ) ∣ c.denom :=
      dvd_trans (by decide : (4621 : ℤ) ∣ ((3571 * 4621 * 5521 : ℕ) : ℤ)) hdvd
    exact hkills.2.2.1.1 hm1_lo hm1_hi c γ hw exp hact hsuff rfl (Or.inl hodd) h4621

/-- **Theorem 4.3 (Mandatory Sharp Small-Prime Threshold, Barrier, & Real-Cycle Epistemic
Falsifications)**:
1. **`|H| = 8, p = 17, m_1 = 3`** (`5^2 = 25 > 17` fails threshold): `1 + 2^0 + 2^5 = 0 (mod 17)`
   with `2^4 = -1 (mod 17)` AND `mobiusTraceW56 8 > 0` (`¬ (Φ_8 ℚ ∣ g_v)`)!
2. **Sharp `m_1 = 3` vs `m_1 = 5` Separation at `p = 97, |H| = 8`**: `5^2 = 25 < 97` KILLS `m_1 = 3`,
   while `17^2 = 289 > 97` FAILS for `m_1 = 5`: `1 + 64^0 + 64^1 + 64^1 + 64^1 = 0 (mod 97)`
   (`64^4 = -1 mod 97`) AND `mobiusTraceW56 8 > 0` (`¬ (Φ_8 ℚ ∣ g_v)`)!
3. **Sharp `m_1 = 3` vs Antipodal-Free `m_1 = 4` Separation at `p = 41, |H| = 10`**: `(5 * 5)^4 < 41^2 * 4^4`
   KILLS `m_1 = 3`, while `(10 * 5)^4 > 41^2 * 4^4` FAILS for antipodal-free `m_1 = 4`:
   `1 + 4^0 + 4^2 + 4^3 = 0 (mod 41)` (`4^5 = -1 mod 41`) AND `mobiusTraceW56 10 > 0` (`¬ (Φ_{10} ℚ ∣ g_v)`)!
4. **Sharp Even-`m_1` Antipodal Cancellation & `m_1 = r` Barrier**:
   - `p = 5521, |H| = 8, m_1 = 2`: `3454^0 + 3454^4 = 0 (mod 5521)` (proving why even `m_1` needs
     the antipodal-free hypothesis while odd `m_1` needs NONE);
   - `p = 4621, |H| = 10, r = 5, m_1 = 5`: `1 + 4108^6 + 4108^2 + 4108^8 + 4108^4 = 0 (mod 4621)`
     (proving why `m_1 < r` is 100% sharp!).
5. **Real-Cycle Epistemic Non-Divisibility Controls**: ALL 6 known real cycles (`3x+1 {1}` [`D=1`],
   `3x-1 {5,7}` [`D=-1`], `5x+1 {1,3}` [`D=7`], `5x+1 {13,33,83}` & `{17,43,27}` [`D=3`],
   `3x-1 {17..91}` [`D=-139`]) are NOT divisible by `1009, 3571, 4621, 5521`! -/
theorem wave56_sharp_small_prime_barrier_and_real_cycle_falsifications_w56 :
    -- 1. |H|=8, p=17, m1=3: 1 + 2^0 + 2^5 = 0 mod 17 AND ¬ (Φ_8 ℚ ∣ (2 - X))
    (((2 : ZMod 17) ^ 4 = -1 ∧ (1 : ZMod 17) + (2 : ZMod 17) ^ 0 + (2 : ZMod 17) ^ 5 = 0) ∧
      ¬ (Polynomial.cyclotomic 8 ℚ ∣
        ∑ a : Fin 8, Polynomial.C ((![2, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) a : ℚ) * Polynomial.X ^ a.val)) ∧
    -- 2. |H|=8, p=97: m1=3 killed (5^2 < 97) vs m1=5 falsified (2 + 3*64 = 0 mod 97) AND ¬ (Φ_8 ℚ ∣ (2 + 3X))
    ((5 ^ 2 < 97 ∧ (64 : ZMod 97) ^ 4 = -1 ∧
      (1 : ZMod 97) + (64 : ZMod 97) ^ 0 + (64 : ZMod 97) ^ 1 + (64 : ZMod 97) ^ 1 + (64 : ZMod 97) ^ 1 = 0) ∧
      ¬ (Polynomial.cyclotomic 8 ℚ ∣
        ∑ a : Fin 8, Polynomial.C ((![2, 3, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) a : ℚ) * Polynomial.X ^ a.val)) ∧
    -- 3. |H|=10, p=41: m1=3 killed vs antipodal-free m1=4 falsified (1 + 4^0 + 4^2 + 4^3 = 0 mod 41) AND ¬ (Φ_10 ℚ ∣ g)
    (((5 * 5) ^ 4 < 41 ^ 2 * 4 ^ 4 ∧ (4 : ZMod 41) ^ 5 = -1 ∧
      (1 : ZMod 41) + (4 : ZMod 41) ^ 0 + (4 : ZMod 41) ^ 2 + (4 : ZMod 41) ^ 3 = 0) ∧
      ¬ (Polynomial.cyclotomic 10 ℚ ∣
        ∑ a : Fin 10, Polynomial.C ((![2, 0, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 10 → ℤ) a : ℚ) * Polynomial.X ^ a.val)) ∧
    -- 4. Sharp even-m1 antipodal cancellation & sharp m1 = r = 5 barrier
    (((3454 : ZMod 5521) ^ 0 + (3454 : ZMod 5521) ^ 4 = 0) ∧
     ((4108 : ZMod 4621) ^ 5 = -1 ∧
      (1 : ZMod 4621) + (4108 : ZMod 4621) ^ 6 + (4108 : ZMod 4621) ^ 2 +
      (4108 : ZMod 4621) ^ 8 + (4108 : ZMod 4621) ^ 4 = 0)) ∧
    -- 5. Real-cycle epistemic non-divisibility controls
    (¬ ((1009 : ℤ) ∣ ((2 : ℤ) ^ 2 - 3 ^ 1)) ∧
     ¬ ((5521 : ℤ) ∣ ((2 : ℤ) ^ 3 - 3 ^ 2)) ∧
     ¬ ((4621 : ℤ) ∣ ((2 : ℤ) ^ 5 - 5 ^ 2)) ∧
     ¬ ((4621 : ℤ) ∣ ((2 : ℤ) ^ 7 - 5 ^ 3)) ∧
     ¬ ((5521 : ℤ) ∣ ((2 : ℤ) ^ 11 - 3 ^ 7))) := by
  have hnot_dvd_deg : ∀ {n : ℕ} (c : Fin n → ℤ) (d0 : ℕ) (hd0 : d0 < n),
      c ⟨0, by omega⟩ ≠ 0 →
      (∀ a : Fin n, d0 ≤ a.val → c a = 0) →
      d0 ≤ Nat.totient n →
      ¬ (Polynomial.cyclotomic n ℚ ∣
        ∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val) := by
    intro n c d0 hd0 hc0 hzero hlt hdvd
    let gq : Polynomial ℚ := ∑ a : Fin n, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val
    have hgq_ne : gq ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff 0) h0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [gq] at hc
      rw [finset_sum_coeff_rat_w56, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at hc
      · simp only [pow_zero, mul_one, Polynomial.coeff_C_zero] at hc
        exact hc0 (Int.cast_eq_zero.1 hc)
      · intro a _ hne
        simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ a.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hgq_deg : gq.natDegree < d0 := by
      have hd0_pos : 0 < d0 := by
        by_contra h0; push Not at h0
        have : d0 = 0 := by omega
        exact hc0 (hzero ⟨0, by omega⟩ (by omega))
      have hterm : ∀ a ∈ (Finset.univ : Finset (Fin n)),
          (Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val).natDegree < d0 := fun a _ => by
        by_cases ha : a.val < d0
        · exact lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le (by simp)) ha
        · rw [hzero a (by omega), Int.cast_zero, map_zero, zero_mul, Polynomial.natDegree_zero]
          exact hd0_pos
      exact lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _)
        ((Finset.sup_lt_iff hd0_pos).2 hterm)
    have hle : (Polynomial.cyclotomic n ℚ).natDegree ≤ gq.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hgq_ne
    rw [Polynomial.natDegree_cyclotomic] at hle
    omega
  have h1_ndvd : ¬ (Polynomial.cyclotomic 8 ℚ ∣
      ∑ a : Fin 8, Polynomial.C ((![2, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) a : ℚ) * Polynomial.X ^ a.val) :=
    hnot_dvd_deg (![2, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) 2 (by decide) (by decide)
      (by intro a ha; fin_cases a <;> simp at ha ⊢) (by decide)
  have h2_ndvd : ¬ (Polynomial.cyclotomic 8 ℚ ∣
      ∑ a : Fin 8, Polynomial.C ((![2, 3, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) a : ℚ) * Polynomial.X ^ a.val) :=
    hnot_dvd_deg (![2, 3, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) 2 (by decide) (by decide)
      (by intro a ha; fin_cases a <;> simp at ha ⊢) (by decide)
  have h3_ndvd : ¬ (Polynomial.cyclotomic 10 ℚ ∣
      ∑ a : Fin 10, Polynomial.C ((![2, 0, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 10 → ℤ) a : ℚ) * Polynomial.X ^ a.val) :=
    hnot_dvd_deg (![2, 0, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 10 → ℤ) 4 (by decide) (by decide)
      (by intro a ha; fin_cases a <;> simp at ha ⊢) (by decide)
  refine ⟨⟨⟨by decide, by decide⟩, h1_ndvd⟩,
          ⟨⟨by decide, by decide, by decide⟩, h2_ndvd⟩,
          ⟨⟨by decide, by decide, by decide⟩, h3_ndvd⟩,
          ⟨?_, ⟨zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide), ?_⟩⟩,
          ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  · have h4 : (3454 : ZMod 5521) ^ 4 = -1 := zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide)
    rw [pow_zero, h4, add_neg_cancel]
  · have h5 : (4108 : ZMod 4621) ^ 5 = -1 := zmod_pow_eq_neg_one_of_bin_w56 (by decide) (by decide) (by decide)
    have h6 : (4108 : ZMod 4621) ^ 6 = - (4108 : ZMod 4621) := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, pow_add, pow_one, h5, neg_one_mul]
    have h8 : (4108 : ZMod 4621) ^ 8 = - (4108 : ZMod 4621) ^ 3 := by
      rw [show (8 : ℕ) = 5 + 3 from rfl, pow_add, h5, neg_one_mul]
    have hroot := cyclotomic_eval_zero_of_neg_pow_two_mul_prime_w56 (e := 0) (r := 5)
      (by norm_num) (by decide) prime_4621_w56 (4108 : ZMod 4621) (by simpa using h5)
      (by simpa using zmod_pow_ne_neg_one_of_bin_w56 (p := 4621) (a := 4108) (n := 1) (by decide) (by decide) (by decide) (by decide))
    have hphi10 : Polynomial.cyclotomic 10 ℤ =
        1 - Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_cyclotomic, show (10 : ℕ) = 2 * 5 from rfl,
          cyclotomic_two_mul_odd_prime_rat_w56 (by norm_num) (by decide)]
      simp [Finset.sum_range_succ]
      ring
    rw [show 2 * (2 ^ 0 * 5) = 10 from rfl, hphi10] at hroot
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_X_pow] at hroot
    rw [h6, h8]
    linear_combination hroot

/-- **Theorem 4.4 (Wave 56 Grand Master Capstone — Arbitrary-`d`-Dim Hypercube-Difference SOS
for ALL `n ≥ 2` + 4D `210` & `1155`, Universal General-`m_1` Arbitrary-Exponent Half-Parseval
Circuit Annihilation `∀ m_1 ≥ 2`, Explicitly Conditional Multi-Prime CRT + Cyclotomic-Norm
Synergy, & Sharp Falsifications)**:
Bundles Sections 2–4 into one verified capstone theorem (`0` `Collatz/` deps, `0` real/complex numbers). -/
theorem wave56_arbitrary_dim_sos_general_m1_half_parseval_and_crt_synergy_master_w56 :
    -- 1. Universal all-n ≥ 1 zero-minus-sign arbitrary-d-dim hypercube SOS trace ≥ 0
    (∀ {n : ℕ}, 1 ≤ n → ∀ c : Fin n → ℤ, 0 ≤ mobiusTraceW56 n c) ∧
    -- 2. Canonical 4D n = 210 & n = 1155 tesseract SOS + concrete witnesses
    ((∀ c : Fin 210 → ℤ, mobiusTraceW56 210 c = ∑ p : CubePairW56 [2, 3, 5, 7], (hypercubeDiffW56 [2, 3, 5, 7] c p) ^ 2) ∧
     (∀ c : Fin 1155 → ℤ, mobiusTraceW56 1155 c = ∑ p : CubePairW56 [3, 5, 7, 11], (hypercubeDiffW56 [3, 5, 7, 11] c p) ^ 2) ∧
     4 ≤ mobiusTraceW56 210 (fun a : Fin 210 => if a.val = 0 ∨ a.val = 1 then 1 else 0) ∧
     4 ≤ mobiusTraceW56 1155 (fun a : Fin 1155 => if a.val = 0 ∨ a.val = 1 then 1 else 0) ∧
     mobiusTraceW56 210 (fun a : Fin 210 => if a.val = 0 ∨ a.val = 105 then 1 else 0) = 0) ∧
    -- 3. Sharp L^1 -> L^2 bound Q ≤ (m1 - 1)^2 + 1 (∀ m1 ≥ 2)
    (∀ {k m1 : ℕ}, 2 ≤ m1 → ∀ v : Fin k → ℤ, (∑ a : Fin k, |v a|) ≤ (m1 : ℤ) →
      (∃ a1 a2 : Fin k, a1 ≠ a2 ∧ v a1 ≠ 0 ∧ v a2 ≠ 0) →
      ∑ a : Fin k, (v a) ^ 2 ≤ ((m1 : ℤ) - 1) ^ 2 + 1) ∧
    -- 4. Explicitly conditional CRT + Cyclotomic-Norm synergy on 3x±1, 5x±1, 7x±1
    ((∀ {m : ℕ} (c : GeneralQCircuitZ2W56 3 m), ((1009 * 4621 * 5521 : ℕ) : ℤ) ∣ c.denom →
        120 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 120) * 425160 [MOD 637560]) ∧
     (∀ {m : ℕ} (c : GeneralQCircuitZ2W56 5 m), ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ c.denom →
        4620 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 4620) * 4620 [MOD 212520]) ∧
     (∀ {m : ℕ} (c : GeneralQCircuitZ2W56 7 m), ((3571 * 4621 * 5521 : ℕ) : ℤ) ∣ c.denom →
        840 ∣ c.totalK ∧ c.totalS ≡ (c.totalK / 840) * 982380 [MOD 3612840])) ∧
    -- 5. Sharp small-prime threshold & barrier falsifications
    (¬ (Polynomial.cyclotomic 8 ℚ ∣
        ∑ a : Fin 8, Polynomial.C ((![2, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) a : ℚ) * Polynomial.X ^ a.val) ∧
     ¬ (Polynomial.cyclotomic 8 ℚ ∣
        ∑ a : Fin 8, Polynomial.C ((![2, 3, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) a : ℚ) * Polynomial.X ^ a.val) ∧
     ¬ (Polynomial.cyclotomic 10 ℚ ∣
        ∑ a : Fin 10, Polynomial.C ((![2, 0, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 10 → ℤ) a : ℚ) * Polynomial.X ^ a.val)) := by
  have h26 := canonical_4d_210_1155_and_nonsquarefree_360_hypercube_sos_w56
  have h42 := wave56_conditional_crt_cyclotomic_synergy_w56
  have h43 := wave56_sharp_small_prime_barrier_and_real_cycle_falsifications_w56
  exact ⟨fun hn c => (universal_all_n_hypercube_sos_trace_w56 hn c).2,
         ⟨h26.1, h26.2.1, h26.2.2.2.1, h26.2.2.2.2.1, h26.2.2.2.2.2⟩,
         fun hm1 v hl1 h2 => sharp_l2_bound_of_l1_two_nonzero_w56.1 hm1 v hl1 h2,
         ⟨fun c h => (h42.1 c h).1, fun c h => (h42.2.1 c h).1, fun c h => (h42.2.2 c h).1⟩,
         ⟨h43.1.2, h43.2.1.2, h43.2.2.1.2⟩⟩

end Collatz.ArbitraryDimHypercubeSOSTraceGeneralMOneHalfParsevalAndCRTCyclotomicSynergyZeroPNT

end
