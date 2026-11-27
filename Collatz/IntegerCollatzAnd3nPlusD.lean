module

public import Collatz.PNTRhinLog23
public import Collatz.RhinLog23
public import Collatz.LinearFormLog
public import Collatz.TaoQuantNaturalDensity
public import Collatz.TaoTheorem11
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Integer Collatz (`3n + 1` on `ℤ`) and Generalized `3n + d` Dynamics

This standalone capstone module develops the complete unconditional theory of Collatz
dynamics on all integers `ℤ` (including `3n - 1` on `ℕ_{>0}`) and generalized `3n + d`
maps on `ℤ`, using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **Part 1 — Canonical Integer `3n + d` Dynamics on `ℤ` & Exact Cycle Verifications**:
   - `collatzStepInt`, `collatzIterInt`, `compStepInt`, `compIterInt`,
     `genCollatzStep`, `genCollatzIter`, `genCompStep`, `genCompIter`, `genCompOddCount`,
     `genSyrVal`, `genSyrStep`, `genSyrIter`, `genSyrVals`, and `genCollatzMinAbs`.
   - Exact sign symmetry `genCollatzStep (-d) n = - genCollatzStep d (-n)` (and iterate,
     compressed, and Syracuse versions) linking `3n - 1` on `ℕ_{>0}` to `3n + 1` on `ℤ_{<0}`.
   - Pure-kernel `rfl` verifications of ALL FIVE known cycles of `3n + 1` on `ℤ`
     (`{0}`, `{1, 4, 2}`, `{-1, -2}`, `{-5, -14, -7, -20, -10}`, and the 18-step cycle
     starting at `-17`), plus concrete nontrivial positive cycles for `3n + 5` (`1, 5, 19, 23, 187`)
     and `3n + 7` (`5, 7`).
2. **Part 2 — Complete Unconditional Classification of ALL `1`-Cycles of `3n + 1` on `ℤ`**:
   - `complete_int_one_cycle_classification`: every compressed `1`-cycle `(n₀, k, l)` of
     `3n + 1` on `ℤ` is one of `{0}`, `{1, 2}`, `{-1}`, or `{-5, -7, -10}`, combining
     `LinearFormLog.steiner_theorem_unconditional` on `ℤ_{>0}` with
     `RhinLog23.rhin_linear_form_log2_log3` + a pure-kernel `rfl` range check on `ℤ_{<0}`.
3. **Part 3 — Universal `3n + d` Cycle Period Lower Bounds & Generalized `m`-Cycle Finiteness**:
   - `gen_syracuse_cycle_period_lower_749` (`κ = 7.49`, exponent `100 / 849` via `PNTRhinLog23`)
     and `gen_syracuse_cycle_period_lower_831` (explicit zero-PNT `κ = 8.31`, exponent `100 / 931`,
     constant `10^(-57)`) for every odd `d ≠ 0` and every cycle with `min_j |n_j| > |d|`.
   - `GenMCycle d m`, universal exponential height bound `genMCycle_height_bound`, and
     `gen_mCycle_set_finite`: for every odd `d ≠ 0` and every `m ≥ 1`, there are only finitely
     many `3n + d` `m`-cycles on `ℤ`.
4. **Part 4 — Full `ℤ` & Coprime-to-`6` `3n + d` Extension of Tao (2019/2022) Theorem 1.1 & Remark 1.16**:
   - `gen_collatz_natural_density_superpoly_rpow`: for every `d : ℤ` with `Nat.Coprime d.natAbs 6`,
     every `ε > 0`, and every `A : ℕ`, `O_{d, ε, A}(X / (Real.log X)^A)` natural-density savings
     for `n^ε ≤ min_k |genCollatzIter d k n|`.
   - `gen_collatz_tao_natDensityOne`: for every `d : ℤ` with `Nat.Coprime d.natAbs 6` and every
     diverging `f : ℕ → ℝ`, `HasNatDensityOne {n : ℕ | ∃ k, |(genCollatzIter d k n)| < f n}`.
   - Dedicated specializations `three_n_minus_one_natDensityOne`, `collatz_negative_integers_natDensityOne`,
     `collatz_negative_integers_superpoly_rpow`, and `collatz_all_integers_natDensityOne`.
-/

@[expose] public section

open scoped BigOperators

/-!
## Part 1: Canonical Integer `3n + d` Dynamics on `ℤ` & Exact Cycle Verifications
-/

section Part1Dynamics

/-- Standard `3n + 1` Collatz step on all integers `ℤ`. -/
def collatzStepInt (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k`-th iterate of `collatzStepInt` on `ℤ`. -/
def collatzIterInt (k : ℕ) (n : ℤ) : ℤ :=
  collatzStepInt^[k] n

/-- Compressed `3n + 1` Collatz step on `ℤ`: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def compStepInt (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `k`-th iterate of `compStepInt` on `ℤ`. -/
def compIterInt (k : ℕ) (n : ℤ) : ℤ :=
  compStepInt^[k] n

/-- Generalized `3n + d` Collatz step on `ℤ`. -/
def genCollatzStep (d n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else 3 * n + d

/-- `k`-th iterate of `genCollatzStep d` on `ℤ`. -/
def genCollatzIter (d : ℤ) (k : ℕ) (n : ℤ) : ℤ :=
  (genCollatzStep d)^[k] n

/-- Generalized compressed `3n + d` step on `ℤ`: `n / 2` if even, `(3 * n + d) / 2` if odd. -/
def genCompStep (d n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- `k`-th iterate of `genCompStep d` on `ℤ`. -/
def genCompIter (d : ℤ) (k : ℕ) (n : ℤ) : ℤ :=
  (genCompStep d)^[k] n

/-- Number of odd compressed steps among the first `k` steps of `genCompStep d` starting at `n`. -/
def genCompOddCount (d : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + genCompOddCount d k (genCompStep d n)

/-- `2`-adic valuation `v₂(|3 * n + d|)` of a `3n + d` Syracuse step on `ℤ`. -/
def genSyrVal (d n : ℤ) : ℕ :=
  twoVal (3 * n + d).natAbs

/-- Generalized `3n + d` Syracuse step on `ℤ`: `(3 * n + d) / 2^(v₂(|3 * n + d|))`. -/
def genSyrStep (d n : ℤ) : ℤ :=
  (3 * n + d) / ((2 : ℤ) ^ genSyrVal d n)

/-- `k`-th iterate of `genSyrStep d` on `ℤ`. -/
def genSyrIter (d : ℤ) (k : ℕ) (n : ℤ) : ℤ :=
  (genSyrStep d)^[k] n

/-- Valuation list `[a₀, ..., a_{k-1}]` along `k` steps of `genSyrStep d` starting at `n`. -/
def genSyrVals (d : ℤ) : ℕ → ℤ → List ℕ
  | 0, _ => []
  | k + 1, n => genSyrVal d n :: genSyrVals d k (genSyrStep d n)

/-- Minimum absolute value along the full `3n + d` orbit of `n : ℤ`. -/
noncomputable def genCollatzMinAbs (d n : ℤ) : ℕ :=
  sInf {m : ℕ | ∃ k : ℕ, (genCollatzIter d k n).natAbs = m}

@[simp] theorem collatzIterInt_zero (n : ℤ) : collatzIterInt 0 n = n := rfl
@[simp] theorem collatzIterInt_succ (k : ℕ) (n : ℤ) :
    collatzIterInt (k + 1) n = collatzIterInt k (collatzStepInt n) :=
  Function.iterate_succ_apply collatzStepInt k n
theorem collatzIterInt_succ' (k : ℕ) (n : ℤ) :
    collatzIterInt (k + 1) n = collatzStepInt (collatzIterInt k n) :=
  Function.iterate_succ_apply' collatzStepInt k n
theorem collatzIterInt_add (a b : ℕ) (n : ℤ) :
    collatzIterInt (a + b) n = collatzIterInt a (collatzIterInt b n) :=
  Function.iterate_add_apply collatzStepInt a b n

@[simp] theorem compIterInt_zero (n : ℤ) : compIterInt 0 n = n := rfl
@[simp] theorem compIterInt_succ (k : ℕ) (n : ℤ) :
    compIterInt (k + 1) n = compIterInt k (compStepInt n) :=
  Function.iterate_succ_apply compStepInt k n
theorem compIterInt_succ' (k : ℕ) (n : ℤ) :
    compIterInt (k + 1) n = compStepInt (compIterInt k n) :=
  Function.iterate_succ_apply' compStepInt k n
theorem compIterInt_add (a b : ℕ) (n : ℤ) :
    compIterInt (a + b) n = compIterInt a (compIterInt b n) :=
  Function.iterate_add_apply compStepInt a b n

@[simp] theorem genCollatzIter_zero (d n : ℤ) : genCollatzIter d 0 n = n := rfl
@[simp] theorem genCollatzIter_succ (d : ℤ) (k : ℕ) (n : ℤ) :
    genCollatzIter d (k + 1) n = genCollatzIter d k (genCollatzStep d n) :=
  Function.iterate_succ_apply (genCollatzStep d) k n
theorem genCollatzIter_succ' (d : ℤ) (k : ℕ) (n : ℤ) :
    genCollatzIter d (k + 1) n = genCollatzStep d (genCollatzIter d k n) :=
  Function.iterate_succ_apply' (genCollatzStep d) k n
theorem genCollatzIter_add (d : ℤ) (a b : ℕ) (n : ℤ) :
    genCollatzIter d (a + b) n = genCollatzIter d a (genCollatzIter d b n) :=
  Function.iterate_add_apply (genCollatzStep d) a b n

@[simp] theorem genCompIter_zero (d n : ℤ) : genCompIter d 0 n = n := rfl
@[simp] theorem genCompIter_succ (d : ℤ) (k : ℕ) (n : ℤ) :
    genCompIter d (k + 1) n = genCompIter d k (genCompStep d n) :=
  Function.iterate_succ_apply (genCompStep d) k n
theorem genCompIter_succ' (d : ℤ) (k : ℕ) (n : ℤ) :
    genCompIter d (k + 1) n = genCompStep d (genCompIter d k n) :=
  Function.iterate_succ_apply' (genCompStep d) k n
theorem genCompIter_add (d : ℤ) (a b : ℕ) (n : ℤ) :
    genCompIter d (a + b) n = genCompIter d a (genCompIter d b n) :=
  Function.iterate_add_apply (genCompStep d) a b n

@[simp] theorem genSyrIter_zero (d n : ℤ) : genSyrIter d 0 n = n := rfl
@[simp] theorem genSyrIter_succ (d : ℤ) (k : ℕ) (n : ℤ) :
    genSyrIter d (k + 1) n = genSyrIter d k (genSyrStep d n) :=
  Function.iterate_succ_apply (genSyrStep d) k n
theorem genSyrIter_succ' (d : ℤ) (k : ℕ) (n : ℤ) :
    genSyrIter d (k + 1) n = genSyrStep d (genSyrIter d k n) :=
  Function.iterate_succ_apply' (genSyrStep d) k n
theorem genSyrIter_add (d : ℤ) (a b : ℕ) (n : ℤ) :
    genSyrIter d (a + b) n = genSyrIter d a (genSyrIter d b n) :=
  Function.iterate_add_apply (genSyrStep d) a b n

@[simp] theorem genSyrVals_length (d : ℤ) (k : ℕ) (n : ℤ) :
    (genSyrVals d k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [genSyrVals, ih]

theorem genSyrVals_succ_right (d : ℤ) (k : ℕ) (n : ℤ) :
    genSyrVals d (k + 1) n = genSyrVals d k n ++ [genSyrVal d (genSyrIter d k n)] := by
  induction k generalizing n with
  | zero => simp [genSyrVals]
  | succ k ih =>
    conv_lhs => rw [genSyrVals]
    conv_rhs => rw [genSyrVals, List.cons_append]
    rw [genSyrIter_succ, ih (genSyrStep d n)]

theorem genCollatzStep_one (n : ℤ) : genCollatzStep 1 n = collatzStepInt n := rfl
theorem genCollatzIter_one (k : ℕ) (n : ℤ) : genCollatzIter 1 k n = collatzIterInt k n := rfl
theorem genCompStep_one (n : ℤ) : genCompStep 1 n = compStepInt n := rfl
theorem genCompIter_one (k : ℕ) (n : ℤ) : genCompIter 1 k n = compIterInt k n := rfl

theorem collatzStepInt_ofNat (n : ℕ) : collatzStepInt (n : ℤ) = (collatzStep n : ℤ) := by
  unfold collatzStepInt collatzStep
  by_cases h : n % 2 = 0
  · have hZ : (n : ℤ) % 2 = 0 := by omega
    simp only [hZ, h, ↓reduceIte]
    omega
  · have hZ : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [hZ, h, ↓reduceIte]
    push_cast; ring

theorem collatzIterInt_ofNat (k n : ℕ) : collatzIterInt k (n : ℤ) = (collatzIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [collatzIterInt_succ, collatzStepInt_ofNat, ih, collatzIter_succ]

theorem compStepInt_ofNat (n : ℕ) : compStepInt (n : ℤ) = (compStep n : ℤ) := by
  unfold compStepInt compStep
  by_cases h : n % 2 = 0
  · have hZ : (n : ℤ) % 2 = 0 := by omega
    simp only [hZ, h, ↓reduceIte]; omega
  · have hZ : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [hZ, h, ↓reduceIte]; omega

theorem compIterInt_ofNat (k n : ℕ) : compIterInt k (n : ℤ) = (compIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterInt_succ, compStepInt_ofNat, ih, compIter_succ]

/-! ### Exact Sign Symmetry (`3n - d` on `ℤ` ↔ `-(3(-n) + d)` on `ℤ`) -/

/-- Exact sign symmetry for `genCollatzStep`: `genCollatzStep (-d) n = - genCollatzStep d (-n)`. -/
theorem genCollatzStep_neg (d n : ℤ) :
    genCollatzStep (-d) n = - genCollatzStep d (-n) := by
  unfold genCollatzStep
  by_cases h : n % 2 = 0
  · have hn : (-n) % 2 = 0 := by omega
    simp only [h, hn, ↓reduceIte]; omega
  · have hn : (-n) % 2 ≠ 0 := by omega
    simp only [h, hn, ↓reduceIte]; ring

/-- Exact iterate sign symmetry: `genCollatzIter (-d) k n = - genCollatzIter d k (-n)`. -/
theorem genCollatzIter_neg (d : ℤ) (k : ℕ) (n : ℤ) :
    genCollatzIter (-d) k n = - genCollatzIter d k (-n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [genCollatzIter_succ, genCollatzIter_succ, genCollatzStep_neg]
    have h1 := ih (-genCollatzStep d (-n))
    simpa [neg_neg] using h1

/-- Exact `3n - 1` ↔ negative `3n + 1` sign symmetry (one step). -/
theorem genCollatzStep_neg_one (n : ℤ) :
    genCollatzStep (-1) n = - collatzStepInt (-n) :=
  genCollatzStep_neg 1 n

/-- Exact `3n - 1` ↔ negative `3n + 1` sign symmetry (`k` steps). -/
theorem genCollatzIter_neg_one (k : ℕ) (n : ℤ) :
    genCollatzIter (-1) k n = - collatzIterInt k (-n) :=
  genCollatzIter_neg 1 k n

/-- Exact sign symmetry for `genCompStep` when `d` is odd. -/
theorem genCompStep_neg {d : ℤ} (hd : Odd d) (n : ℤ) :
    genCompStep (-d) n = - genCompStep d (-n) := by
  unfold genCompStep
  rcases hd with ⟨r, rfl⟩
  by_cases h : n % 2 = 0
  · have hn : (-n) % 2 = 0 := by omega
    simp only [h, hn, ↓reduceIte]; omega
  · have hn : (-n) % 2 ≠ 0 := by omega
    simp only [h, hn, ↓reduceIte]; omega

/-- Exact iterate sign symmetry for `genCompIter` when `d` is odd. -/
theorem genCompIter_neg {d : ℤ} (hd : Odd d) (k : ℕ) (n : ℤ) :
    genCompIter (-d) k n = - genCompIter d k (-n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [genCompIter_succ, genCompIter_succ, genCompStep_neg hd]
    simpa [neg_neg] using ih (-genCompStep d (-n))

/-- Exact sign symmetry for `genSyrVal`. -/
theorem genSyrVal_neg (d n : ℤ) : genSyrVal (-d) n = genSyrVal d (-n) := by
  unfold genSyrVal
  have h : 3 * n + -d = -(3 * (-n) + d) := by ring
  rw [h, Int.natAbs_neg]

private theorem two_pow_twoVal_dvd_int (z : ℤ) : ((2 : ℤ) ^ twoVal z.natAbs) ∣ z := by
  have hdvd_nat : 2 ^ twoVal z.natAbs ∣ z.natAbs := by
    refine ⟨stripTwos z.natAbs, ?_⟩
    exact (twoVal_mul_stripTwos z.natAbs).symm
  rcases hdvd_nat with ⟨q, hq⟩
  have h1 : ((2 : ℤ) ^ twoVal z.natAbs) ∣ (z.natAbs : ℤ) := ⟨(q : ℤ), by exact_mod_cast hq⟩
  exact Int.dvd_natAbs.mp h1

/-- Exact sign symmetry for `genSyrStep`. -/
theorem genSyrStep_neg (d n : ℤ) : genSyrStep (-d) n = - genSyrStep d (-n) := by
  unfold genSyrStep
  rw [genSyrVal_neg]
  have harg : 3 * n + -d = -(3 * (-n) + d) := by ring
  rw [harg]
  have hdvd : ((2 : ℤ) ^ genSyrVal d (-n)) ∣ (3 * (-n) + d) := two_pow_twoVal_dvd_int _
  rcases hdvd with ⟨q, hq⟩
  have hpos : (2 : ℤ) ^ genSyrVal d (-n) ≠ 0 := by positivity
  rw [hq]
  have hneg : -((2 : ℤ) ^ genSyrVal d (-n) * q) = (2 : ℤ) ^ genSyrVal d (-n) * (-q) := by ring
  rw [hneg, Int.mul_ediv_cancel_left (-q) hpos, Int.mul_ediv_cancel_left q hpos]

/-- Exact iterate sign symmetry for `genSyrIter`. -/
theorem genSyrIter_neg (d : ℤ) (k : ℕ) (n : ℤ) :
    genSyrIter (-d) k n = - genSyrIter d k (-n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [genSyrIter_succ, genSyrIter_succ, genSyrStep_neg]
    simpa [neg_neg] using ih (-genSyrStep d (-n))

/-- Exact sign symmetry for `genCollatzMinAbs`. -/
theorem genCollatzMinAbs_neg (d n : ℤ) :
    genCollatzMinAbs (-d) n = genCollatzMinAbs d (-n) := by
  unfold genCollatzMinAbs
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, genCollatzIter_neg, Int.natAbs_neg]

/-! ### Exact `genSyrStep` Arithmetic & Affine Identity on `ℤ` -/

theorem genSyrVal_mul_genSyrStep (d n : ℤ) :
    (2 : ℤ) ^ genSyrVal d n * genSyrStep d n = 3 * n + d := by
  unfold genSyrStep
  exact Int.mul_ediv_cancel' (two_pow_twoVal_dvd_int (3 * n + d))

theorem genSyrVal_pos_of_odd_ne_zero {d n : ℤ} (hd : Odd d) (hn : Odd n) (hne : 3 * n + d ≠ 0) :
    1 ≤ genSyrVal d n := by
  unfold genSyrVal
  have hne_nat : (3 * n + d).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
  have hev : (3 * n + d).natAbs % 2 = 0 := by
    rcases hd with ⟨a, rfl⟩
    rcases hn with ⟨b, rfl⟩
    have : 3 * (2 * b + 1) + (2 * a + 1) = 2 * (3 * b + a + 2) := by ring
    omega
  rw [twoVal_even hne_nat hev]
  omega

theorem genSyrStep_odd_of_ne_zero {d n : ℤ} (hne : 3 * n + d ≠ 0) :
    Odd (genSyrStep d n) := by
  have hmul := genSyrVal_mul_genSyrStep d n
  have hnat_mul : 2 ^ genSyrVal d n * (genSyrStep d n).natAbs = (3 * n + d).natAbs := by
    have h1 := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa using h1
  have hstrip := twoVal_mul_stripTwos (3 * n + d).natAbs
  have heq : (genSyrStep d n).natAbs = stripTwos (3 * n + d).natAbs := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (genSyrVal d n))
    exact hnat_mul.trans hstrip.symm
  have hodd_nat : (genSyrStep d n).natAbs % 2 = 1 := by
    rw [heq]
    exact stripTwos_mod_two (Int.natAbs_pos.mpr hne)
  rw [Int.odd_iff]
  omega

theorem three_mul_add_ne_zero_of_coprime_six {d : ℤ} (hd : Nat.Coprime d.natAbs 6) (n : ℤ) :
    3 * n + d ≠ 0 := by
  intro h0
  have hd3 : (3 : ℤ) ∣ d := ⟨-n, by linarith⟩
  have hnat3 : 3 ∣ d.natAbs := Int.ofNat_dvd_left.mp hd3
  have hg : 3 ∣ Nat.gcd d.natAbs 6 := Nat.dvd_gcd hnat3 (by decide)
  rw [hd.gcd_eq_one] at hg
  omega

theorem odd_of_coprime_six {d : ℤ} (hd : Nat.Coprime d.natAbs 6) : Odd d := by
  have h2 : ¬ (2 ∣ d.natAbs) := by
    intro h
    have hg : 2 ∣ Nat.gcd d.natAbs 6 := Nat.dvd_gcd h (by decide)
    rw [hd.gcd_eq_one] at hg
    omega
  rw [Int.odd_iff]
  omega

theorem genSyrStep_odd {d : ℤ} (hd : Nat.Coprime d.natAbs 6) (n : ℤ) :
    Odd (genSyrStep d n) :=
  genSyrStep_odd_of_ne_zero (three_mul_add_ne_zero_of_coprime_six hd n)

theorem genSyrIter_odd {d : ℤ} (hd : Nat.Coprime d.natAbs 6) {k : ℕ} {n : ℤ} (hn : Odd n) :
    Odd (genSyrIter d k n) := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [genSyrIter_succ]
    exact ih (genSyrStep_odd hd n)

theorem genSyrIter_odd_of_pos {d : ℤ} (hd : Nat.Coprime d.natAbs 6) {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    Odd (genSyrIter d k n) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [genSyrIter_succ']
  exact genSyrStep_odd hd _

theorem genSyrVals_pos {d : ℤ} (hd : Nat.Coprime d.natAbs 6) {k : ℕ} {n : ℤ} (hn : Odd n) :
    ∀ a ∈ genSyrVals d k n, 1 ≤ a := by
  induction k generalizing n with
  | zero => intro a ha; simp [genSyrVals] at ha
  | succ k ih =>
    intro a ha
    simp only [genSyrVals, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact genSyrVal_pos_of_odd_ne_zero (odd_of_coprime_six hd) hn
        (three_mul_add_ne_zero_of_coprime_six hd n)
    · exact ih (genSyrStep_odd hd n) a hrest

theorem genSyrStep_pos_of_gt_natAbs {d n : ℤ} (hgt : (d.natAbs : ℤ) < n) :
    0 < genSyrStep d n := by
  have hmul := genSyrVal_mul_genSyrStep d n
  have h3d : 0 < 3 * n + d := by omega
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ genSyrVal d n := by positivity
  nlinarith

/-- **Exact Multi-Step Integer Affine Identity for `3n + d` on ALL of `ℤ`**:
`(2 : ℤ) ^ (genSyrVals d k n).sum * genSyrIter d k n = 3 ^ k * n + d * (syrAffineConst (genSyrVals d k n) : ℤ)`. -/
theorem genSyrIter_affine_eq (d : ℤ) (k : ℕ) (n : ℤ) :
    (2 : ℤ) ^ (genSyrVals d k n).sum * genSyrIter d k n =
      (3 : ℤ) ^ k * n + d * (syrAffineConst (genSyrVals d k n) : ℤ) := by
  induction k generalizing n with
  | zero =>
    simp [genSyrVals, syrAffineConst]
  | succ k ih =>
    rw [genSyrVals, List.sum_cons, pow_add, genSyrIter_succ, syrAffineConst, genSyrVals_length]
    push_cast
    have hih := ih (genSyrStep d n)
    have hmul := genSyrVal_mul_genSyrStep d n
    calc
      (2 : ℤ) ^ genSyrVal d n * (2 : ℤ) ^ (genSyrVals d k (genSyrStep d n)).sum *
          genSyrIter d k (genSyrStep d n)
          = (2 : ℤ) ^ genSyrVal d n *
              ((2 : ℤ) ^ (genSyrVals d k (genSyrStep d n)).sum *
                genSyrIter d k (genSyrStep d n)) := by ring
      _ = (2 : ℤ) ^ genSyrVal d n *
            ((3 : ℤ) ^ k * genSyrStep d n +
              d * (syrAffineConst (genSyrVals d k (genSyrStep d n)) : ℤ)) := by rw [hih]
      _ = (3 : ℤ) ^ k * ((2 : ℤ) ^ genSyrVal d n * genSyrStep d n) +
            d * ((2 : ℤ) ^ genSyrVal d n *
              (syrAffineConst (genSyrVals d k (genSyrStep d n)) : ℤ)) := by ring
      _ = (3 : ℤ) ^ k * (3 * n + d) +
            d * ((2 : ℤ) ^ genSyrVal d n *
              (syrAffineConst (genSyrVals d k (genSyrStep d n)) : ℤ)) := by rw [hmul]
      _ = (3 : ℤ) ^ (k + 1) * n +
            d * ((3 : ℤ) ^ k +
              (2 : ℤ) ^ genSyrVal d n *
                (syrAffineConst (genSyrVals d k (genSyrStep d n)) : ℤ)) := by
            rw [pow_succ]; ring

/-- Relation between `genCollatzIter` and `genSyrStep`: for odd `n` with `3 * n + d ≠ 0`,
`genSyrStep d n = genCollatzIter d (genSyrVal d n + 1) n`. -/
theorem genCollatzIter_genSyrStep {d n : ℤ} (hn : Odd n) (_hne : 3 * n + d ≠ 0) :
    genCollatzIter d (genSyrVal d n + 1) n = genSyrStep d n := by
  have h1 : genCollatzStep d n = 3 * n + d := by
    unfold genCollatzStep
    have : n % 2 ≠ 0 := by rcases hn with ⟨r, rfl⟩; omega
    simp only [this, ↓reduceIte]
  have hstep : genCollatzIter d (genSyrVal d n + 1) n =
      genCollatzIter d (genSyrVal d n) (3 * n + d) := by
    rw [genCollatzIter_add, genCollatzIter_succ, genCollatzIter_zero, h1]
  rw [hstep]
  have hdiv : ∀ (a : ℕ) (z : ℤ), ((2 : ℤ) ^ a) ∣ z →
      genCollatzIter d a z = z / (2 : ℤ) ^ a := by
    intro a
    induction a with
    | zero => intro z _; simp
    | succ a ih =>
      intro z hz
      rcases hz with ⟨q, rfl⟩
      have hev : ((2 : ℤ) ^ (a + 1) * q) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; omega
      have hdiv2 : ((2 : ℤ) ^ (a + 1) * q) / 2 = (2 : ℤ) ^ a * q := by
        rw [pow_succ', mul_assoc]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      rw [genCollatzIter_succ]
      change genCollatzIter d a (if ((2 : ℤ) ^ (a + 1) * q) % 2 = 0 then
          ((2 : ℤ) ^ (a + 1) * q) / 2 else 3 * ((2 : ℤ) ^ (a + 1) * q) + d) = _
      simp only [hev, ↓reduceIte]
      rw [hdiv2, ih _ ⟨q, rfl⟩]
      rw [Int.mul_ediv_cancel_left q (by positivity), Int.mul_ediv_cancel_left q (by positivity)]
  exact hdiv (genSyrVal d n) (3 * n + d) (two_pow_twoVal_dvd_int (3 * n + d))

theorem exists_genCollatzIter_eq_genSyrIter {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    (k : ℕ) {n : ℤ} (hn : Odd n) :
    ∃ t : ℕ, genCollatzIter d t n = genSyrIter d k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [genSyrIter_succ]
    rcases ih (genSyrStep_odd hd n) with ⟨t, ht⟩
    refine ⟨t + (genSyrVal d n + 1), ?_⟩
    rw [genCollatzIter_add, genCollatzIter_genSyrStep hn (three_mul_add_ne_zero_of_coprime_six hd n), ht]

theorem exists_genCollatzIter_eq_genCompIter {d : ℤ} (hd : Odd d) (k : ℕ) (n : ℤ) :
    ∃ t : ℕ, genCollatzIter d t n = genCompIter d k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [genCompIter_succ]
    rcases ih (genCompStep d n) with ⟨t, ht⟩
    by_cases hev : n % 2 = 0
    · refine ⟨t + 1, ?_⟩
      have h1 : genCollatzStep d n = genCompStep d n := by
        unfold genCollatzStep genCompStep; simp only [hev, ↓reduceIte]
      rw [genCollatzIter_add, genCollatzIter_succ, genCollatzIter_zero, h1, ht]
    · refine ⟨t + 2, ?_⟩
      have h1 : genCollatzIter d 2 n = genCompStep d n := by
        rw [genCollatzIter_succ, genCollatzIter_succ, genCollatzIter_zero]
        unfold genCollatzStep genCompStep
        simp only [hev, ↓reduceIte]
        have hev3 : (3 * n + d) % 2 = 0 := by rcases hd with ⟨r, rfl⟩; omega
        simp only [hev3, ↓reduceIte]
      rw [genCollatzIter_add, h1, ht]

theorem genCollatzMinAbs_le_iter (d : ℤ) (k : ℕ) (n : ℤ) :
    genCollatzMinAbs d n ≤ (genCollatzIter d k n).natAbs :=
  Nat.sInf_le ⟨k, rfl⟩

theorem le_genCollatzMinAbs_iff (d : ℤ) (n : ℤ) (B : ℕ) :
    B ≤ genCollatzMinAbs d n ↔ ∀ k : ℕ, B ≤ (genCollatzIter d k n).natAbs := by
  constructor
  · intro h k
    exact le_trans h (genCollatzMinAbs_le_iter d k n)
  · intro hall
    unfold genCollatzMinAbs
    exact le_csInf ⟨n.natAbs, 0, rfl⟩ (by rintro m ⟨k, rfl⟩; exact hall k)

theorem genCollatzMinAbs_le_genCollatzMinAbs_iter (d : ℤ) (k : ℕ) (n : ℤ) :
    genCollatzMinAbs d n ≤ genCollatzMinAbs d (genCollatzIter d k n) := by
  rw [le_genCollatzMinAbs_iff]
  intro j
  rw [← genCollatzIter_add]
  exact genCollatzMinAbs_le_iter d (j + k) n

theorem genCollatzMinAbs_le_genCompIter {d : ℤ} (hd : Odd d) (k : ℕ) (n : ℤ) :
    genCollatzMinAbs d n ≤ (genCompIter d k n).natAbs := by
  rcases exists_genCollatzIter_eq_genCompIter hd k n with ⟨t, ht⟩
  rw [← ht]
  exact genCollatzMinAbs_le_iter d t n

theorem genCollatzMinAbs_le_genCollatzMinAbs_syrIter {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    (k : ℕ) {n : ℤ} (hn : Odd n) :
    genCollatzMinAbs d n ≤ genCollatzMinAbs d (genSyrIter d k n) := by
  rcases exists_genCollatzIter_eq_genSyrIter hd k hn with ⟨t, ht⟩
  rw [← ht]
  exact genCollatzMinAbs_le_genCollatzMinAbs_iter d t n

/-! ### Exact Pure-Kernel `rfl` Verification of All Five `3n + 1` Cycles on `ℤ` and `3n + 5`, `3n + 7` Cycles -/

/-- Cycle 1 of `3n + 1` on `ℤ`: `{0}` (period `1`). -/
theorem collatzInt_cycle_zero : collatzIterInt 1 0 = 0 := rfl

/-- Cycle 2 of `3n + 1` on `ℤ`: `{1, 4, 2}` (period `3`, compressed period `2`). -/
theorem collatzInt_cycle_one :
    collatzIterInt 3 1 = 1 ∧ compIterInt 2 1 = 1 := ⟨rfl, rfl⟩

/-- Cycle 3 of `3n + 1` on `ℤ`: `{-1, -2}` (period `2`, compressed period `1`). -/
theorem collatzInt_cycle_neg_one :
    collatzIterInt 2 (-1) = -1 ∧ compIterInt 1 (-1) = -1 := ⟨rfl, rfl⟩

/-- Cycle 4 of `3n + 1` on `ℤ`: `{-5, -14, -7, -20, -10}` (period `5`, compressed period `3`). -/
theorem collatzInt_cycle_neg_five :
    collatzIterInt 5 (-5) = -5 ∧ compIterInt 3 (-5) = -5 := ⟨rfl, rfl⟩

/-- Cycle 5 of `3n + 1` on `ℤ`: the 18-step (`11` compressed steps, `7` odd Syracuse steps)
`2`-cycle `{-17, -50, -25, -74, -37, -110, -55, -164, -82, -41, -122, -61, -182, -91, -272, -136, -68, -34}`. -/
theorem collatzInt_cycle_neg_seventeen :
    collatzIterInt 18 (-17) = -17 ∧
    compIterInt 11 (-17) = -17 ∧
    genSyrIter 1 7 (-17) = -17 := ⟨rfl, rfl, rfl⟩

/-- Bundled pure-kernel verification of ALL FIVE known cycles of `3n + 1` on `ℤ`. -/
theorem collatzInt_five_known_cycles :
    collatzIterInt 1 0 = 0 ∧
    collatzIterInt 3 1 = 1 ∧
    collatzIterInt 2 (-1) = -1 ∧
    collatzIterInt 5 (-5) = -5 ∧
    collatzIterInt 18 (-17) = -17 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete nontrivial positive cycles of `3n + 5`:
`{1, 8, 4, 2}` (len 4), `{5, 20, 10}` (len 3), `{19, 62, 31, 98, 49, 152, 76, 38}` (len 8),
`{23, 74, 37, 116, 58, 29, 92, 46}` (len 8), and the 44-step cycle starting at `187`. -/
theorem three_n_plus_5_concrete_cycles :
    genCollatzIter 5 4 1 = 1 ∧
    genCollatzIter 5 3 5 = 5 ∧
    genCollatzIter 5 8 19 = 19 ∧
    genCollatzIter 5 8 23 = 23 ∧
    genCollatzIter 5 44 187 = 187 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have h1 : genCollatzIter 5 15 187 = 1639 := rfl
  have h2 : genCollatzIter 5 15 1639 = 2348 := rfl
  have h3 : genCollatzIter 5 14 2348 = 187 := rfl
  calc genCollatzIter 5 44 187
      = genCollatzIter 5 14 (genCollatzIter 5 15 (genCollatzIter 5 15 187)) := by
        rw [← genCollatzIter_add, ← genCollatzIter_add]
    _ = 187 := by rw [h1, h2, h3]

/-- Concrete nontrivial positive cycles of `3n + 7`:
`{5, 22, 11, 40, 20, 10}` (len 6) and `{7, 28, 14}` (len 3). -/
theorem three_n_plus_7_concrete_cycles :
    genCollatzIter 7 6 5 = 5 ∧
    genCollatzIter 7 3 7 = 7 :=
  ⟨rfl, rfl⟩

end Part1Dynamics

/-!
## Part 2: Complete Unconditional Classification of ALL `1`-Cycles of `3n + 1` on `ℤ`
-/

section Part2IntOneCycleClassification

/-- A compressed `1`-cycle (circuit) of `3n + 1` on `ℤ` starting at `n₀ : ℤ`:
`k` consecutive odd compressed steps followed by `l` consecutive even compressed steps
returning to `n₀`, with nontrivial total length `0 < k + l`. -/
def IsIntOneCycle (n₀ : ℤ) (k l : ℕ) : Prop :=
  0 < k + l ∧
  compIterInt (k + l) n₀ = n₀ ∧
  (∀ j < k, compIterInt j n₀ % 2 ≠ 0) ∧
  (∀ j < l, compIterInt (k + j) n₀ % 2 = 0)

private theorem compIterInt_odd_run {n₀ : ℤ} {k : ℕ}
    (hodd : ∀ j < k, compIterInt j n₀ % 2 ≠ 0) :
    ∀ j ≤ k, ((2 : ℤ) ^ j) ∣ (n₀ + 1) ∧
      (2 : ℤ) ^ j * (compIterInt j n₀ + 1) = (3 : ℤ) ^ j * (n₀ + 1) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < k := by omega
    rcases ih (by omega) with ⟨⟨q, hq⟩, heq⟩
    have hstep_odd : compIterInt j n₀ % 2 ≠ 0 := hodd j hj_lt
    have hcomp_succ : compIterInt (j + 1) n₀ = (3 * compIterInt j n₀ + 1) / 2 := by
      rw [compIterInt_succ']
      unfold compStepInt
      simp only [hstep_odd, ↓reduceIte]
    have hmul2 : 2 * compIterInt (j + 1) n₀ = 3 * compIterInt j n₀ + 1 := by
      rw [hcomp_succ]; omega
    have hnext_eq : (2 : ℤ) ^ (j + 1) * (compIterInt (j + 1) n₀ + 1) =
        (3 : ℤ) ^ (j + 1) * (n₀ + 1) := by
      calc
        (2 : ℤ) ^ (j + 1) * (compIterInt (j + 1) n₀ + 1)
            = (2 : ℤ) ^ j * (2 * compIterInt (j + 1) n₀ + 2) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ j * (3 * (compIterInt j n₀ + 1)) := by rw [hmul2]; ring
        _ = 3 * ((2 : ℤ) ^ j * (compIterInt j n₀ + 1)) := by ring
        _ = 3 * ((3 : ℤ) ^ j * (n₀ + 1)) := by rw [heq]
        _ = (3 : ℤ) ^ (j + 1) * (n₀ + 1) := by rw [pow_succ]; ring
    have hdvd_next : ((2 : ℤ) ^ (j + 1)) ∣ (n₀ + 1) := by
      have h1 : (2 : ℤ) ^ j * (compIterInt j n₀ + 1) = (2 : ℤ) ^ j * ((3 : ℤ) ^ j * q) := by
        rw [heq, hq]; ring
      have h2 : compIterInt j n₀ + 1 = (3 : ℤ) ^ j * q :=
        mul_left_cancel₀ (by positivity : (2 : ℤ) ^ j ≠ 0) h1
      have h3q_even : ((3 : ℤ) ^ j * q) % 2 = 0 := by rw [← h2]; omega
      have h3odd_all : ∀ r : ℕ, ((3 : ℤ) ^ r) % 2 = 1 := fun r => by
        induction r with
        | zero => rfl
        | succ m ihm => rw [pow_succ, Int.mul_emod, ihm]; decide
      have h3odd : ((3 : ℤ) ^ j) % 2 = 1 := h3odd_all j
      have hq_even : q % 2 = 0 := by
        rw [Int.mul_emod, h3odd, one_mul] at h3q_even
        exact Int.emod_emod_of_dvd q (dvd_refl 2) ▸ h3q_even
      refine ⟨q / 2, ?_⟩
      have hq2 : q = 2 * (q / 2) := by omega
      calc
        n₀ + 1 = (2 : ℤ) ^ j * q := hq
        _ = (2 : ℤ) ^ j * (2 * (q / 2)) := by rw [← hq2]
        _ = (2 : ℤ) ^ (j + 1) * (q / 2) := by rw [pow_succ]; ring
    exact ⟨hdvd_next, hnext_eq⟩

private theorem compIterInt_even_run {x : ℤ} {l : ℕ}
    (hev : ∀ j < l, compIterInt j x % 2 = 0) :
    ∀ j ≤ l, (2 : ℤ) ^ j * compIterInt j x = x := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < l := by omega
    have hstep_ev : compIterInt j x % 2 = 0 := hev j hj_lt
    have hcomp_succ : compIterInt (j + 1) x = compIterInt j x / 2 := by
      rw [compIterInt_succ']
      unfold compStepInt
      simp only [hstep_ev, ↓reduceIte]
    have hmul2 : 2 * compIterInt (j + 1) x = compIterInt j x := by
      rw [hcomp_succ]; omega
    calc
      (2 : ℤ) ^ (j + 1) * compIterInt (j + 1) x
          = (2 : ℤ) ^ j * (2 * compIterInt (j + 1) x) := by rw [pow_succ]; ring
      _ = (2 : ℤ) ^ j * compIterInt j x := by rw [hmul2]
      _ = x := ih (by omega)

/-- Exact unified `ℤ` Diophantine equation for every compressed `1`-cycle with `k ≥ 1, l ≥ 1`:
there exists `q : ℤ` such that `n₀ = 2^k * q - 1` and `(2^(k + l) - 3^k) * q = 2^l - 1`. -/
theorem intOneCycle_equation {n₀ : ℤ} {k l : ℕ} (hcyc : IsIntOneCycle n₀ k l) :
    ∃ q : ℤ, n₀ = (2 : ℤ) ^ k * q - 1 ∧
      ((2 : ℤ) ^ (k + l) - (3 : ℤ) ^ k) * q = (2 : ℤ) ^ l - 1 := by
  rcases hcyc with ⟨_, hret, hodd, hev⟩
  rcases compIterInt_odd_run hodd k le_rfl with ⟨⟨q, hq⟩, hodd_eq⟩
  have hev' : ∀ j < l, compIterInt j (compIterInt k n₀) % 2 = 0 := by
    intro j hj
    rw [← compIterInt_add, add_comm]
    exact hev j hj
  have hev_eq := compIterInt_even_run hev' l le_rfl
  rw [← compIterInt_add, add_comm l k, hret] at hev_eq
  have hcomp_k : compIterInt k n₀ = (3 : ℤ) ^ k * q - 1 := by
    have h1 : (2 : ℤ) ^ k * (compIterInt k n₀ + 1) = (2 : ℤ) ^ k * ((3 : ℤ) ^ k * q) := by
      rw [hodd_eq, hq]; ring
    have h2 : compIterInt k n₀ + 1 = (3 : ℤ) ^ k * q :=
      mul_left_cancel₀ (by positivity : (2 : ℤ) ^ k ≠ 0) h1
    linarith
  have hn0 : n₀ = (2 : ℤ) ^ k * q - 1 := by linarith
  refine ⟨q, hn0, ?_⟩
  rw [hcomp_k, hn0] at hev_eq
  have hpow : (2 : ℤ) ^ (k + l) = (2 : ℤ) ^ l * (2 : ℤ) ^ k := by rw [pow_add, mul_comm]
  rw [hpow]
  linarith

/-- Elementary growth bound: `10^13 * k^14 ≤ 2^k` for all `k ≥ 150`. -/
private theorem ten_pow13_mul_pow14_le_two_pow :
    ∀ k : ℕ, 150 ≤ k → 10 ^ 13 * k ^ 14 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    -- `(n + 1)^14 ≤ 2 * n^14` since `150 ≤ n` implies `(n + 1) * 150 ≤ 151 * n` and `151^14 ≤ 2 * 150^14`.
    have hstep : (n + 1) ^ 14 ≤ 2 * n ^ 14 := by
      have h1 : (n + 1) * 150 ≤ 151 * n := by omega
      have h14 : ((n + 1) * 150) ^ 14 ≤ (151 * n) ^ 14 := Nat.pow_le_pow_left h1 14
      rw [mul_pow, mul_pow] at h14
      have hcoef : 151 ^ 14 ≤ 2 * 150 ^ 14 := by norm_num
      have h2 : (n + 1) ^ 14 * 150 ^ 14 ≤ (2 * n ^ 14) * 150 ^ 14 := by
        calc
          (n + 1) ^ 14 * 150 ^ 14 ≤ 151 ^ 14 * n ^ 14 := h14
          _ ≤ (2 * 150 ^ 14) * n ^ 14 := Nat.mul_le_mul_right _ hcoef
          _ = (2 * n ^ 14) * 150 ^ 14 := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    calc
      10 ^ 13 * (n + 1) ^ 14 ≤ 10 ^ 13 * (2 * n ^ 14) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (10 ^ 13 * n ^ 14) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

/-- Pure-kernel checker for negative `1`-cycle equation `(3^k - 2^(k + l)) * m = 2^l - 1`:
verifies that for all `1 ≤ k ≤ N`, the ONLY solution with `l ≥ 1, m ≥ 1` has `k = 2`. -/
private def checkNegOneCycleK (k : ℕ) : Bool :=
  if k = 2 then true
  else
    let s := Nat.log 2 (3 ^ k)
    if s ≤ k then true
    else
      let l := s - k
      let diff := 3 ^ k - 2 ^ s
      let rhs := 2 ^ l - 1
      rhs % diff != 0

private def checkNegOneCycleRange : ℕ → Bool
  | 0 => true
  | n + 1 => checkNegOneCycleK (n + 1) && checkNegOneCycleRange n

private theorem checkNegOneCycleRange_150 : checkNegOneCycleRange 150 = true := by rfl

private theorem checkNegOneCycleRange_spec {N k : ℕ}
    (hcheck : checkNegOneCycleRange N = true) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    checkNegOneCycleK k = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [checkNegOneCycleRange, Bool.and_eq_true] at hcheck
    by_cases hEq : k = N + 1
    · rw [hEq]; exact hcheck.1
    · exact ih hcheck.2 (by omega)

/-- **Negative `1`-Cycle Classification (`3n - 1` on `ℕ_{>0}`)**:
the unique positive solution `(k, l, m)` to `(3^k - 2^(k + l)) * m = 2^l - 1` with `k, l, m ≥ 1`
is `(k, l, m) = (2, 1, 1)` (giving `n₀ = -5`, i.e., the cycle `{-5, -14, -7, -20, -10}`). -/
theorem neg_one_cycle_unique_solution {k l m : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (heq : (3 ^ k - 2 ^ (k + l)) * m = 2 ^ l - 1) :
    k = 2 ∧ l = 1 ∧ m = 1 := by
  have h2l_gt1 : 1 < 2 ^ l := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
  have hdiff_pos : 0 < 3 ^ k - 2 ^ (k + l) := by
    by_contra h0
    have hz : 3 ^ k - 2 ^ (k + l) = 0 := by omega
    rw [hz, zero_mul] at heq
    omega
  have hpow_gt : 2 ^ (k + l) < 3 ^ k := by omega
  have hdiff_lt : 3 ^ k - 2 ^ (k + l) < 2 ^ l := by
    have hle : 3 ^ k - 2 ^ (k + l) ≤ (3 ^ k - 2 ^ (k + l)) * m := Nat.le_mul_of_pos_right _ hm
    omega
  -- Hence `3^k < 2^(k + l) + 2^l < 2^(k + l + 1)`, so `Nat.log 2 (3^k) = k + l`.
  have hpow_lt_next : 3 ^ k < 2 ^ (k + l + 1) := by
    have h2l_le : 2 ^ l ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnext : 2 ^ (k + l + 1) = 2 ^ (k + l) + 2 ^ (k + l) := by rw [pow_succ]; ring
    omega
  have hlog_eq : Nat.log 2 (3 ^ k) = k + l := by
    exact Nat.log_eq_iff (by norm_num) |>.mpr ⟨le_of_lt hpow_gt, hpow_lt_next⟩
  -- Logarithmic gap bound: `0 < k * log 3 - (k + l) * log 2 < 2^(-k)`.
  have hgap_lt : (k : ℝ) * Real.log 3 - ((k + l : ℕ) : ℝ) * Real.log 2 < (1 : ℝ) / (2 : ℝ) ^ k := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + l) := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hdiv_lt : (3 : ℝ) ^ k / (2 : ℝ) ^ (k + l) < 1 + (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [div_lt_iff₀ h2pos]
      have hcast : ((3 ^ k : ℕ) : ℝ) < ((2 ^ (k + l) : ℕ) : ℝ) + ((2 ^ l : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ^ k < 2 ^ (k + l) + 2 ^ l)
      push_cast at hcast
      have hrhs : (1 + (1 : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k + l) =
          (2 : ℝ) ^ (k + l) + (2 : ℝ) ^ l := by
        rw [pow_add]
        field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      linarith
    have hlog := Real.log_lt_log (by positivity) hdiv_lt
    rw [Real.log_div (ne_of_gt h3pos) (ne_of_gt h2pos), Real.log_pow, Real.log_pow] at hlog
    have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (1 : ℝ) / (2 : ℝ) ^ k)
    linarith
  have hgap_pos : 0 < (k : ℝ) * Real.log 3 - ((k + l : ℕ) : ℝ) * Real.log 2 := by
    have hcast : (2 : ℝ) ^ (k + l) < (3 : ℝ) ^ k := by exact_mod_cast hpow_gt
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  -- Apply `RhinLog23.rhin_linear_form_log2_log3` to bound `k < 150`.
  have hk_lt_150 : k < 150 := by
    by_contra hge
    push Not at hge
    have hrhin := rhin_linear_form_log2_log3 k (k + l) hk (by omega)
    rw [abs_of_neg (by linarith : ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < 0)] at hrhin
    have hrhin' : (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) < (1 : ℝ) / (2 : ℝ) ^ k := by
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk14 : (k : ℝ) ^ (-(14 : ℝ)) ≤ (k : ℝ) ^ (-(133 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    have hlow : (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(14 : ℝ)) < (1 : ℝ) / (2 : ℝ) ^ k :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk14 (by positivity)) hrhin'
    have hrew : (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(14 : ℝ)) =
        1 / ((10 : ℝ) ^ 13 * (k : ℝ) ^ 14) := by
      rw [Real.rpow_neg (le_of_lt hk_pos), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show (10 : ℝ) ^ (-13 : ℤ) = ((10 : ℝ) ^ 13)⁻¹ by norm_num,
        one_div, mul_inv]
    rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hlow
    have hnat_ge := ten_pow13_mul_pow14_le_two_pow k hge
    have hR_ge : (10 : ℝ) ^ 13 * (k : ℝ) ^ 14 ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat_ge
    linarith
  -- Pure-kernel `rfl` elimination of all `1 ≤ k ≤ 150, k ≠ 2`.
  have hk_eq2 : k = 2 := by
    by_contra hne2
    have hchk := checkNegOneCycleRange_spec checkNegOneCycleRange_150 hk (by omega)
    unfold checkNegOneCycleK at hchk
    simp only [hne2, ↓reduceIte] at hchk
    rw [hlog_eq] at hchk
    have hnotle : ¬ (k + l ≤ k) := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hsub : k + l - k = l := by omega
    rw [hsub] at hchk
    have hmod0 : (2 ^ l - 1) % (3 ^ k - 2 ^ (k + l)) = 0 := by
      rw [← heq, Nat.mul_mod_right]
    simp [hmod0] at hchk
  subst hk_eq2
  -- For `k = 2`: `Nat.log 2 (3^2) = Nat.log 2 9 = 3 = 2 + l`, so `l = 1` and `m = 1`.
  have hl_eq1 : l = 1 := by
    have hlog9 : Nat.log 2 (3 ^ 2) = 3 := by decide
    omega
  subst hl_eq1
  norm_num at heq
  exact ⟨rfl, rfl, heq⟩

/-- **Complete Unconditional Classification of ALL `1`-Cycles of `3n + 1` on `ℤ`**:
for every integer `n₀ : ℤ` and lengths `k l : ℕ`, `IsIntOneCycle n₀ k l` holds if and only if
`(n₀, k, l)` is one of the four canonical circuits:
1. `{0}` (`n₀ = 0, k = 0, l ≥ 1`),
2. `{1, 2}` (`n₀ = 1, k = 1, l = 1`, standard `{1, 4, 2}`),
3. `{-1}` (`n₀ = -1, k ≥ 1, l = 0`, standard `{-1, -2}`),
4. `{-5, -7, -10}` (`n₀ = -5, k = 2, l = 1`, standard `{-5, -14, -7, -20, -10}`). -/
theorem complete_int_one_cycle_classification (n₀ : ℤ) (k l : ℕ) :
    IsIntOneCycle n₀ k l ↔
      (n₀ = 0 ∧ k = 0 ∧ 0 < l) ∨
      (n₀ = 1 ∧ k = 1 ∧ l = 1) ∨
      (n₀ = -1 ∧ 0 < k ∧ l = 0) ∨
      (n₀ = -5 ∧ k = 2 ∧ l = 1) := by
  constructor
  · intro hcyc
    rcases intOneCycle_equation hcyc with ⟨q, hn0, heq⟩
    rcases hcyc with ⟨hkl_pos, hret, hodd, hev⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hl_pos : 0 < l := by omega
      have h2l_gt1 : (1 : ℤ) < (2 : ℤ) ^ l := by
        have : 1 < 2 ^ l := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hl_pos)
        exact_mod_cast this
      simp only [zero_add, pow_zero, one_mul] at hn0 heq
      have hq1 : q = 1 := by nlinarith
      exact Or.inl ⟨by omega, rfl, hl_pos⟩
    · have hk_pos : 0 < k := by omega
      by_cases hl0 : l = 0
      · subst hl0
        simp only [add_zero, pow_zero, sub_self] at heq
        have h3gt2 : (2 : ℤ) ^ k < (3 : ℤ) ^ k := by
          exact_mod_cast (Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega))
        have hq0 : q = 0 := by nlinarith
        exact Or.inr (Or.inr (Or.inl ⟨by rw [hn0, hq0]; ring, hk_pos, rfl⟩))
      · have hl_pos : 0 < l := by omega
        by_cases hq0 : q = 0
        · rw [hq0, mul_zero] at heq
          have : (1 : ℤ) < (2 : ℤ) ^ l := by
            have : 1 < 2 ^ l := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hl_pos)
            exact_mod_cast this
          omega
        · by_cases hq_pos : 0 < q
          · -- Positive case `n₀ > 0`: invoke `LinearFormLog.steiner_theorem_unconditional`.
            have hn0_pos : 0 < n₀ := by
              have h2k : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
                exact_mod_cast (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk_pos))
              nlinarith
            set nNat : ℕ := n₀.toNat
            have hnNat_eq : (nNat : ℤ) = n₀ := Int.toNat_of_nonneg (le_of_lt hn0_pos)
            have hnNat_pos : 0 < nNat := by omega
            have hsteiner : IsSteinerOneCycle nNat k l := by
              rw [isSteinerOneCycle_iff_comp hnNat_pos hk_pos hl_pos]
              refine ⟨?_, ?_, ?_⟩
              · have h1 : (compIter (k + l) nNat : ℤ) = (nNat : ℤ) := by
                  rw [← compIterInt_ofNat, hnNat_eq, hret]
                exact_mod_cast h1
              · intro j hj
                have h1 := hodd j hj
                rw [← hnNat_eq, compIterInt_ofNat] at h1
                omega
              · intro j hj
                have h1 := hev j hj
                rw [← hnNat_eq, compIterInt_ofNat] at h1
                omega
            rcases steiner_theorem_unconditional hsteiner with ⟨hn1, hk1, hl1⟩
            exact Or.inr (Or.inl ⟨by omega, hk1, hl1⟩)
          · -- Negative case `q < 0`: reduce to `neg_one_cycle_unique_solution`.
            have hq_neg : q < 0 := by omega
            set m : ℕ := (-q).toNat
            have hm_eq : (m : ℤ) = -q := Int.toNat_of_nonneg (by omega)
            have hm_pos : 1 ≤ m := by omega
            have heq_nat : (3 ^ k - 2 ^ (k + l)) * m = 2 ^ l - 1 := by
              have hZ : ((3 : ℤ) ^ k - (2 : ℤ) ^ (k + l)) * (m : ℤ) = (2 : ℤ) ^ l - 1 := by
                rw [hm_eq]; linarith
              have h2l_ge1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
              have h3gt2 : 2 ^ (k + l) ≤ 3 ^ k := by
                have h2l_gt1 : (1 : ℤ) < (2 : ℤ) ^ l := by
                  have : 1 < 2 ^ l := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hl_pos)
                  exact_mod_cast this
                have hpos : (0 : ℤ) < ((3 : ℤ) ^ k - (2 : ℤ) ^ (k + l)) * (m : ℤ) := by linarith
                have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
                have : (0 : ℤ) < (3 : ℤ) ^ k - (2 : ℤ) ^ (k + l) := by nlinarith
                exact_mod_cast (by linarith : (2 : ℤ) ^ (k + l) ≤ (3 : ℤ) ^ k)
              zify [h3gt2, h2l_ge1]
              exact hZ
            rcases neg_one_cycle_unique_solution hk_pos hl_pos hm_pos heq_nat with ⟨rfl, rfl, hm1⟩
            have hq_neg1 : q = -1 := by omega
            exact Or.inr (Or.inr (Or.inr ⟨by rw [hn0, hq_neg1]; norm_num, rfl, rfl⟩))
  · rintro (⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, hk, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · -- `{0}`
      have hiter0 : ∀ j : ℕ, compIterInt j 0 = 0 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [compIterInt_succ', ih]; rfl
      exact ⟨by omega, by simpa using hiter0 l, fun j hj => by omega, fun j _ => by rw [hiter0]; rfl⟩
    · -- `{1, 2}`
      refine ⟨by omega, rfl, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; decide
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; decide
    · -- `{-1}`
      have hiter_neg1 : ∀ j : ℕ, compIterInt j (-1) = -1 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [compIterInt_succ', ih]; rfl
      exact ⟨by omega, hiter_neg1 k, fun j _ => by rw [hiter_neg1]; decide, fun j hj => by omega⟩
    · -- `{-5, -7, -10}`
      refine ⟨by omega, rfl, ?_, ?_⟩
      · intro j hj
        interval_cases j <;> decide
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; decide

/-- Corollary: the starting value `n₀` of ANY compressed `1`-cycle of `3n + 1` on `ℤ`
lies in `{0, 1, -1, -5}`. -/
theorem int_one_cycle_start_values {n₀ : ℤ} {k l : ℕ} (h : IsIntOneCycle n₀ k l) :
    n₀ = 0 ∨ n₀ = 1 ∨ n₀ = -1 ∨ n₀ = -5 := by
  rcases (complete_int_one_cycle_classification n₀ k l).mp h with
    ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨hm1, _⟩ | ⟨hm5, _⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl hm1))
  · exact Or.inr (Or.inr (Or.inr hm5))

end Part2IntOneCycleClassification

/-!
## Part 3: Universal `3n + d` Cycle Period Lower Bounds & Generalized `m`-Cycle Finiteness on `ℤ`
-/

section Part3CycleBoundsAndMCycles

/-- Minimum absolute value along a `k`-step `3n + d` Syracuse orbit on `ℤ`. -/
def genSyrCycleMinAbs (d n₀ : ℤ) (k : ℕ) : ℕ :=
  if h : (Finset.range k).Nonempty then
    ((Finset.range k).image (fun j => (genSyrIter d j n₀).natAbs)).min' (h.image _)
  else n₀.natAbs

theorem genSyrCycleMinAbs_le {d n₀ : ℤ} {k j : ℕ} (hj : j < k) :
    genSyrCycleMinAbs d n₀ k ≤ (genSyrIter d j n₀).natAbs := by
  have hne : (Finset.range k).Nonempty := ⟨j, Finset.mem_range.mpr hj⟩
  unfold genSyrCycleMinAbs
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))

theorem exists_genSyrCycleMinAbs {d n₀ : ℤ} {k : ℕ} (hk : 0 < k) :
    ∃ j < k, (genSyrIter d j n₀).natAbs = genSyrCycleMinAbs d n₀ k := by
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  unfold genSyrCycleMinAbs
  rw [dite_eq_left hne]
  have hmem := Finset.min'_mem ((Finset.range k).image (fun j => (genSyrIter d j n₀).natAbs)) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
  exact ⟨j, Finset.mem_range.mp hj, heq⟩

private theorem genSyrVals_sum_eq (d : ℤ) (k : ℕ) (n₀ : ℤ) :
    (genSyrVals d k n₀).sum = ∑ j ∈ Finset.range k, genSyrVal d (genSyrIter d j n₀) := by
  induction k with
  | zero => simp [genSyrVals]
  | succ r ih =>
    rw [genSyrVals_succ_right, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]

private theorem finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hprod_nn (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem genSyrIter_odd_of_cycle_gt_abs {d n₀ : ℤ} {k : ℕ}
    (hd : Odd d) (hn : Odd n₀) (_hcyc : genSyrIter d k n₀ = n₀)
    (hmin : d.natAbs < genSyrCycleMinAbs d n₀ k) :
    ∀ j < k, Odd (genSyrIter d j n₀) ∧ 3 * genSyrIter d j n₀ + d ≠ 0 ∧
      1 ≤ genSyrVal d (genSyrIter d j n₀) := by
  have hstep_all : ∀ j ≤ k, Odd (genSyrIter d j n₀) ∧
      (j < k → 3 * genSyrIter d j n₀ + d ≠ 0 ∧ 1 ≤ genSyrVal d (genSyrIter d j n₀)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨hn, fun h0 => ?_⟩
      have hgt : d.natAbs < n₀.natAbs := lt_of_lt_of_le hmin (genSyrCycleMinAbs_le h0)
      have hne : 3 * n₀ + d ≠ 0 := by omega
      exact ⟨hne, genSyrVal_pos_of_odd_ne_zero hd hn hne⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨hodd_j, hsub_j⟩
      have hne_j : 3 * genSyrIter d j n₀ + d ≠ 0 := (hsub_j (by omega)).1
      have hodd_succ : Odd (genSyrIter d (j + 1) n₀) := by
        rw [genSyrIter_succ']
        exact genSyrStep_odd_of_ne_zero hne_j
      refine ⟨hodd_succ, fun hlt => ?_⟩
      have hgt : d.natAbs < (genSyrIter d (j + 1) n₀).natAbs :=
        lt_of_lt_of_le hmin (genSyrCycleMinAbs_le hlt)
      have hne_s : 3 * genSyrIter d (j + 1) n₀ + d ≠ 0 := by omega
      exact ⟨hne_s, genSyrVal_pos_of_odd_ne_zero hd hodd_succ hne_s⟩
  intro j hj
  rcases hstep_all j (le_of_lt hj) with ⟨hodd, hrest⟩
  exact ⟨hodd, (hrest hj).1, (hrest hj).2⟩

/-- **Logarithmic Gap Upper Bound for Any `3n + d` Syracuse Cycle on `ℤ`**:
if `d` is odd, `d ≠ 0`, and `M = genSyrCycleMinAbs d n₀ k > |d|`, then letting
`S = (genSyrVals d k n₀).sum ≥ k`,
`|(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| ≤ (k : ℝ) * (d.natAbs : ℝ) / (2 * (M : ℝ))`. -/
theorem gen_syracuse_cycle_log_gap {d n₀ : ℤ} {k : ℕ}
    (hd : Odd d) (hd0 : d ≠ 0) (hn : Odd n₀) (hk : 0 < k)
    (hcyc : genSyrIter d k n₀ = n₀)
    (hmin : d.natAbs < genSyrCycleMinAbs d n₀ k) :
    let S := (genSyrVals d k n₀).sum
    k ≤ S ∧
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| ≤
        (k : ℝ) * (d.natAbs : ℝ) / (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) := by
  intro S
  set M : ℕ := genSyrCycleMinAbs d n₀ k
  have hD_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
  have hM_pos : 0 < M := lt_trans hD_pos hmin
  have hM_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hD_R : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_lt_M : (d.natAbs : ℝ) < (M : ℝ) := by exact_mod_cast hmin
  have hall := genSyrIter_odd_of_cycle_gt_abs hd hn hcyc hmin
  have hS_eq : S = ∑ j ∈ Finset.range k, genSyrVal d (genSyrIter d j n₀) :=
    genSyrVals_sum_eq d k n₀
  have hk_le_S : k ≤ S := by
    rw [hS_eq]
    calc k = ∑ _j ∈ Finset.range k, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range k, genSyrVal d (genSyrIter d j n₀) :=
        Finset.sum_le_sum fun j hj => (hall j (Finset.mem_range.mp hj)).2.2
  refine ⟨hk_le_S, ?_⟩
  -- Telescoping product of `|n_{j+1}| / |n_j|` over `j ∈ range k` equals `1`, while
  -- `1 - D/(3M) ≤ (2^{a_j} / 3) * (|n_{j+1}| / |n_j|) ≤ 1 + D/(3M)`.
  set u : ℝ := (d.natAbs : ℝ) / (3 * (M : ℝ))
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 / 3 := by
    dsimp only [u]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have hper_j : ∀ j ∈ Finset.range k,
      1 - u ≤ ((2 : ℝ) ^ genSyrVal d (genSyrIter d j n₀) *
          ((genSyrIter d (j + 1) n₀).natAbs : ℝ)) /
          (3 * ((genSyrIter d j n₀).natAbs : ℝ)) ∧
      ((2 : ℝ) ^ genSyrVal d (genSyrIter d j n₀) *
          ((genSyrIter d (j + 1) n₀).natAbs : ℝ)) /
          (3 * ((genSyrIter d j n₀).natAbs : ℝ)) ≤ 1 + u := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    set x := genSyrIter d j n₀
    have hx_ge_M : M ≤ x.natAbs := genSyrCycleMinAbs_le hj_lt
    have hx_pos : (0 : ℝ) < (x.natAbs : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos hx_ge_M)
    have hmul := genSyrVal_mul_genSyrStep d x
    have hnext : genSyrIter d (j + 1) n₀ = genSyrStep d x := genSyrIter_succ' d j n₀
    rw [hnext]
    have habs_eq : (2 : ℝ) ^ genSyrVal d x * ((genSyrStep d x).natAbs : ℝ) =
        ((3 * x + d).natAbs : ℝ) := by
      have hnat : 2 ^ genSyrVal d x * (genSyrStep d x).natAbs = (3 * x + d).natAbs := by
        have h1 := congrArg Int.natAbs hmul
        rw [Int.natAbs_mul, Int.natAbs_pow] at h1
        simpa using h1
      exact_mod_cast hnat
    have htri_hi : ((3 * x + d).natAbs : ℝ) ≤ 3 * (x.natAbs : ℝ) + (d.natAbs : ℝ) := by
      have h1 : (3 * x + d).natAbs ≤ 3 * x.natAbs + d.natAbs := by
        calc (3 * x + d).natAbs ≤ (3 * x).natAbs + d.natAbs := Int.natAbs_add_le _ _
          _ = 3 * x.natAbs + d.natAbs := by rw [Int.natAbs_mul]; rfl
      exact_mod_cast h1
    have htri_lo : 3 * (x.natAbs : ℝ) - (d.natAbs : ℝ) ≤ ((3 * x + d).natAbs : ℝ) := by
      have h1 : 3 * x.natAbs ≤ (3 * x + d).natAbs + d.natAbs := by
        have h2 : (3 * x).natAbs = ((3 * x + d) + (-d)).natAbs := by congr 1; ring
        calc 3 * x.natAbs = (3 * x).natAbs := by rw [Int.natAbs_mul]; rfl
          _ = ((3 * x + d) + (-d)).natAbs := h2
          _ ≤ (3 * x + d).natAbs + (-d).natAbs := Int.natAbs_add_le _ _
          _ = (3 * x + d).natAbs + d.natAbs := by rw [Int.natAbs_neg]
      have h1R : 3 * (x.natAbs : ℝ) ≤ ((3 * x + d).natAbs : ℝ) + (d.natAbs : ℝ) := by
        exact_mod_cast h1
      linarith
    have hMx : (M : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast hx_ge_M
    have hDx_le : (d.natAbs : ℝ) / (3 * (x.natAbs : ℝ)) ≤ u :=
      div_le_div_of_nonneg_left (le_of_lt hD_R) (by positivity) (by linarith)
    rw [habs_eq]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have h1 : (1 - (d.natAbs : ℝ) / (3 * (x.natAbs : ℝ))) * (3 * (x.natAbs : ℝ)) =
          3 * (x.natAbs : ℝ) - (d.natAbs : ℝ) := by
        field_simp [ne_of_gt hx_pos]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      have h1 : (1 + (d.natAbs : ℝ) / (3 * (x.natAbs : ℝ))) * (3 * (x.natAbs : ℝ)) =
          3 * (x.natAbs : ℝ) + (d.natAbs : ℝ) := by
        field_simp [ne_of_gt hx_pos]
      nlinarith
  -- Multiply the per-step inequalities over `j ∈ range k`.
  have hprod_eq :
      ∏ j ∈ Finset.range k,
        ((2 : ℝ) ^ genSyrVal d (genSyrIter d j n₀) *
          ((genSyrIter d (j + 1) n₀).natAbs : ℝ)) /
          (3 * ((genSyrIter d j n₀).natAbs : ℝ)) =
      (2 : ℝ) ^ S / (3 : ℝ) ^ k := by
    have hsplit : ∀ j ∈ Finset.range k,
        ((2 : ℝ) ^ genSyrVal d (genSyrIter d j n₀) *
          ((genSyrIter d (j + 1) n₀).natAbs : ℝ)) /
          (3 * ((genSyrIter d j n₀).natAbs : ℝ)) =
        ((2 : ℝ) ^ genSyrVal d (genSyrIter d j n₀) / 3) *
        (((genSyrIter d (j + 1) n₀).natAbs : ℝ) / ((genSyrIter d j n₀).natAbs : ℝ)) := by
      intro j _; ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, ← hS_eq, Finset.prod_const, Finset.card_range]
    have htele :
        ∏ j ∈ Finset.range k,
          (((genSyrIter d (j + 1) n₀).natAbs : ℝ) / ((genSyrIter d j n₀).natAbs : ℝ)) = 1 := by
      rw [Finset.prod_div_distrib]
      have hnum : ∏ j ∈ Finset.range k, ((genSyrIter d (j + 1) n₀).natAbs : ℝ) =
          ∏ j ∈ Finset.range k, ((genSyrIter d j n₀).natAbs : ℝ) := by
        have hshift := Finset.prod_range_succ' (fun j => ((genSyrIter d j n₀).natAbs : ℝ)) k
        have hlast := Finset.prod_range_succ (fun j => ((genSyrIter d j n₀).natAbs : ℝ)) k
        rw [hcyc] at hlast
        have h0_eq : ((genSyrIter d 0 n₀).natAbs : ℝ) = (n₀.natAbs : ℝ) := rfl
        rw [h0_eq] at hshift
        have hpos0 : (n₀.natAbs : ℝ) ≠ 0 := by
          have : 0 < n₀.natAbs := lt_of_lt_of_le hM_pos (genSyrCycleMinAbs_le hk)
          positivity
        exact mul_right_cancel₀ hpos0 (hshift.symm.trans hlast)
      rw [hnum, div_self]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have : 0 < (genSyrIter d j n₀).natAbs :=
        lt_of_lt_of_le hM_pos (genSyrCycleMinAbs_le (Finset.mem_range.mp hj))
      positivity
    rw [htele, mul_one]
  have hprod_lo : (1 - u) ^ k ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ k := by
    have hc : (1 - u) ^ k = ∏ _j ∈ Finset.range k, (1 - u) := by simp
    rw [← hprod_eq, hc]
    exact finset_prod_le_prod_real (Finset.range k) (fun _ _ => le_of_lt h1mu_pos)
      (fun j hj => (hper_j j hj).1)
  have hprod_hi : (2 : ℝ) ^ S / (3 : ℝ) ^ k ≤ (1 + u) ^ k := by
    have hc : (1 + u) ^ k = ∏ _j ∈ Finset.range k, (1 + u) := by simp
    rw [← hprod_eq, hc]
    exact finset_prod_le_prod_real (Finset.range k)
      (fun j hj => le_trans (le_of_lt h1mu_pos) (hper_j j hj).1)
      (fun j hj => (hper_j j hj).2)
  have hlog_hi : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ (k : ℝ) * u := by
    have h1 := Real.log_le_log (by positivity) hprod_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + u); linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hlog_lo : -((k : ℝ) * ((3 / 2 : ℝ) * u)) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have h1 := Real.log_le_log (pow_pos h1mu_pos k) hprod_lo
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    have h2 : -((3 / 2 : ℝ) * u) ≤ Real.log (1 - u) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
      rw [Real.log_inv] at hinv
      have hbound : (1 - u)⁻¹ - 1 ≤ (3 / 2 : ℝ) * u := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1mu_pos]
        nlinarith
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hrew : (k : ℝ) * ((3 / 2 : ℝ) * u) = (k : ℝ) * (d.natAbs : ℝ) / (2 * (M : ℝ)) := by
    dsimp only [u]; ring
  rw [abs_le]
  constructor
  · linarith
  · have : (k : ℝ) * u ≤ (k : ℝ) * ((3 / 2 : ℝ) * u) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith

/-- **Universal `3n + d` Cycle Period Lower Bound (`κ = 7.49`, Exponent `100 / 849 ≈ 0.11778`)**:
there exists a universal constant `c > 0` (independent of `d`!) such that for EVERY odd `d ≠ 0`
and EVERY `3n + d` Syracuse cycle on `ℤ` with `d.natAbs < genSyrCycleMinAbs d n₀ k`,
`c * ((genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ)) ^ ((100 : ℝ) / 849) ≤ (k : ℝ)`. -/
theorem gen_syracuse_cycle_period_lower_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n₀ : ℤ) (k : ℕ), Odd d → d ≠ 0 → Odd n₀ → 0 < k →
      genSyrIter d k n₀ = n₀ → d.natAbs < genSyrCycleMinAbs d n₀ k →
      c * ((genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ)) ^ ((100 : ℝ) / 849) ≤ (k : ℝ) := by
  rcases pnt_rhin_linear_form_log2_log3_749 with ⟨c0, hc0, hRhin⟩
  refine ⟨(2 * c0) ^ ((100 : ℝ) / 849), by positivity, fun d n₀ k hd hd0 hn hk hcyc hmin => ?_⟩
  rcases gen_syracuse_cycle_log_gap hd hd0 hn hk hcyc hmin with ⟨hk_le_S, hgap⟩
  have hlow := hRhin k (genSyrVals d k n₀).sum hk (le_trans hk hk_le_S)
  have hD_pos : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd0)
  have hM_pos : (0 : ℝ) < (genSyrCycleMinAbs d n₀ k : ℝ) :=
    lt_trans hD_pos (by exact_mod_cast hmin)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : c0 * (k : ℝ) ^ (-(749 / 100 : ℝ)) ≤
      (k : ℝ) * (d.natAbs : ℝ) / (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) :=
    le_trans hlow hgap
  have hpow : (2 * c0) * ((genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ)) ≤
      (k : ℝ) ^ ((849 : ℝ) / 100) := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (genSyrCycleMinAbs d n₀ k : ℝ))).mp hcomb
    have hsplit : (k : ℝ) ^ ((849 : ℝ) / 100) = (k : ℝ) * (k : ℝ) ^ ((749 : ℝ) / 100) := by
      conv_rhs => lhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    rw [hsplit]
    have hpos_rpow : 0 < (k : ℝ) ^ ((749 : ℝ) / 100) := Real.rpow_pos_of_pos hk_pos _
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hpos_rpow)
    have hcancel : (k : ℝ) ^ (-(749 / 100 : ℝ)) * (k : ℝ) ^ ((749 : ℝ) / 100) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hstep : 2 * c0 * (genSyrCycleMinAbs d n₀ k : ℝ) ≤
        (k : ℝ) * (k : ℝ) ^ ((749 : ℝ) / 100) * (d.natAbs : ℝ) := by
      calc 2 * c0 * (genSyrCycleMinAbs d n₀ k : ℝ)
          = c0 * ((k : ℝ) ^ (-(749 / 100 : ℝ)) * (k : ℝ) ^ ((749 : ℝ) / 100)) *
              (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) := by rw [hcancel]; ring
        _ = c0 * (k : ℝ) ^ (-(749 / 100 : ℝ)) * (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) *
              (k : ℝ) ^ ((749 : ℝ) / 100) := by ring
        _ ≤ (k : ℝ) * (d.natAbs : ℝ) * (k : ℝ) ^ ((749 : ℝ) / 100) := hmul2
        _ = (k : ℝ) * (k : ℝ) ^ ((749 : ℝ) / 100) * (d.natAbs : ℝ) := by ring
    rw [mul_div_assoc', div_le_iff₀ hD_pos]
    exact hstep
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 100 / 849)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (le_of_lt hk_pos),
    show ((849 : ℝ) / 100) * (100 / 849) = 1 by norm_num, Real.rpow_one] at hrpow
  exact hrpow

/-- **Explicit Zero-PNT Universal `3n + d` Cycle Period Lower Bound (`κ = 8.31`, Exponent `100 / 931`)**:
for EVERY odd `d ≠ 0` and EVERY `3n + d` Syracuse cycle on `ℤ` with `d.natAbs < genSyrCycleMinAbs d n₀ k`,
`(10 : ℝ) ^ (-57 : ℤ) * ((genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ)) ^ ((100 : ℝ) / 931) ≤ (k : ℝ)`. -/
theorem gen_syracuse_cycle_period_lower_831 (d n₀ : ℤ) (k : ℕ)
    (hd : Odd d) (hd0 : d ≠ 0) (hn : Odd n₀) (hk : 0 < k)
    (hcyc : genSyrIter d k n₀ = n₀) (hmin : d.natAbs < genSyrCycleMinAbs d n₀ k) :
    (10 : ℝ) ^ (-57 : ℤ) *
      ((genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ)) ^ ((100 : ℝ) / 931) ≤ (k : ℝ) := by
  rcases gen_syracuse_cycle_log_gap hd hd0 hn hk hcyc hmin with ⟨hk_le_S, hgap⟩
  have hlow := explicit_rhin_log2_log3_831 k (genSyrVals d k n₀).sum hk (le_trans hk hk_le_S)
  have hD_pos : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd0)
  have hM_pos : (0 : ℝ) < (genSyrCycleMinAbs d n₀ k : ℝ) :=
    lt_trans hD_pos (by exact_mod_cast hmin)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : (10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ)) ≤
      (k : ℝ) * (d.natAbs : ℝ) / (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) :=
    le_trans hlow hgap
  have hpow : (2 * (10 : ℝ) ^ (-526 : ℤ)) * ((genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ)) ≤
      (k : ℝ) ^ ((931 : ℝ) / 100) := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (genSyrCycleMinAbs d n₀ k : ℝ))).mp hcomb
    have hsplit : (k : ℝ) ^ ((931 : ℝ) / 100) = (k : ℝ) * (k : ℝ) ^ ((831 : ℝ) / 100) := by
      conv_rhs => lhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    rw [hsplit]
    have hpos_rpow : 0 < (k : ℝ) ^ ((831 : ℝ) / 100) := Real.rpow_pos_of_pos hk_pos _
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hpos_rpow)
    have hcancel : (k : ℝ) ^ (-(831 / 100 : ℝ)) * (k : ℝ) ^ ((831 : ℝ) / 100) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hstep : 2 * (10 : ℝ) ^ (-526 : ℤ) * (genSyrCycleMinAbs d n₀ k : ℝ) ≤
        (k : ℝ) * (k : ℝ) ^ ((831 : ℝ) / 100) * (d.natAbs : ℝ) := by
      calc 2 * (10 : ℝ) ^ (-526 : ℤ) * (genSyrCycleMinAbs d n₀ k : ℝ)
          = (10 : ℝ) ^ (-526 : ℤ) * ((k : ℝ) ^ (-(831 / 100 : ℝ)) * (k : ℝ) ^ ((831 : ℝ) / 100)) *
              (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) := by rw [hcancel]; ring
        _ = (10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ)) *
              (2 * (genSyrCycleMinAbs d n₀ k : ℝ)) * (k : ℝ) ^ ((831 : ℝ) / 100) := by ring
        _ ≤ (k : ℝ) * (d.natAbs : ℝ) * (k : ℝ) ^ ((831 : ℝ) / 100) := hmul2
        _ = (k : ℝ) * (k : ℝ) ^ ((831 : ℝ) / 100) * (d.natAbs : ℝ) := by ring
    rw [mul_div_assoc', div_le_iff₀ hD_pos]
    exact hstep
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 100 / 931)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (le_of_lt hk_pos),
    show ((931 : ℝ) / 100) * (100 / 931) = 1 by norm_num, Real.rpow_one] at hrpow
  have hc : (10 : ℝ) ^ (-57 : ℤ) ≤ (2 * (10 : ℝ) ^ (-526 : ℤ)) ^ ((100 : ℝ) / 931) := by
    have hpowc : ((10 : ℝ) ^ (-57 : ℤ)) ^ ((931 : ℝ) / 100) ≤ 2 * (10 : ℝ) ^ (-526 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      have hle : (10 : ℝ) ^ ((-57 : ℤ) * ((931 : ℝ) / 100)) ≤ (10 : ℝ) ^ (-526 : ℤ) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 10) (-526 : ℤ)]
    have h1 := Real.rpow_le_rpow (by positivity) hpowc (by norm_num : (0 : ℝ) ≤ 100 / 931)
    rw [← Real.rpow_mul (by positivity), show ((931 : ℝ) / 100) * (100 / 931) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  exact le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hrpow

/-! ### Generalized `3n + d` `m`-Cycle Structure & Finiteness on All of `ℤ` -/

/-- A generalized Simons–de Weger `m`-cycle of `3n + d` on ALL of `ℤ` (`m ≥ 1`),
covering BOTH positive and negative cycles: `m` rising runs of lengths `k i ≥ 1`
followed by `m` falling runs of lengths `ℓ i ≥ 1`, with odd multipliers `h i : ℤ`
and odd valleys `x i : ℤ` satisfying `x i + d = h i * 2^(k i)` and
`2^(ℓ i) * x (i + 1) = h i * 3^(k i) - d`. -/
structure GenMCycle (d : ℤ) (m : ℕ) where
  hm : 0 < m
  k : Fin m → ℕ
  ℓ : Fin m → ℕ
  h : Fin m → ℤ
  x : Fin m → ℤ
  hk : ∀ i, 0 < k i
  hℓ : ∀ i, 0 < ℓ i
  hh_odd : ∀ i, Odd (h i)
  hx_eq : ∀ i, x i + d = h i * (2 : ℤ) ^ (k i)
  hstep : ∀ i : Fin m,
    (2 : ℤ) ^ (ℓ i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = h i * (3 : ℤ) ^ (k i) - d

/-- Total number of odd compressed steps `K = ∑ i, k i` in a `GenMCycle d m`. -/
def GenMCycle.K {d : ℤ} {m : ℕ} (C : GenMCycle d m) : ℕ :=
  ∑ i : Fin m, C.k i

/-- Total number of divisions by `2`, `S = K + ∑ i, ℓ i`, in a `GenMCycle d m`. -/
def GenMCycle.S {d : ℤ} {m : ℕ} (C : GenMCycle d m) : ℕ :=
  C.K + ∑ i : Fin m, C.ℓ i

/-- Next cyclic index `(i + 1) % m` in `Fin m`. -/
def GenMCycle.nextIdx {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ C.hm⟩

theorem GenMCycle.K_pos {d : ℤ} {m : ℕ} (C : GenMCycle d m) : 0 < C.K := by
  unfold GenMCycle.K
  exact lt_of_lt_of_le (C.hk ⟨0, C.hm⟩)
    (Finset.single_le_sum (f := C.k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem GenMCycle.K_lt_S {d : ℤ} {m : ℕ} (C : GenMCycle d m) : C.K < C.S := by
  unfold GenMCycle.S
  have hℓ : 0 < ∑ i : Fin m, C.ℓ i :=
    lt_of_lt_of_le (C.hℓ ⟨0, C.hm⟩)
      (Finset.single_le_sum (f := C.ℓ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  omega

theorem GenMCycle.h_ne_zero {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i : Fin m) : C.h i ≠ 0 := by
  intro hz
  rcases C.hh_odd i with ⟨r, hr⟩
  omega

theorem GenMCycle.x_odd {d : ℤ} {m : ℕ} (hd : Odd d) (C : GenMCycle d m) (i : Fin m) :
    Odd (C.x i) := by
  have hx := C.hx_eq i
  have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ C.k i := dvd_pow_self 2 (by have := C.hk i; omega)
  rcases h2 with ⟨q, hq⟩
  rcases hd with ⟨r, rfl⟩
  rw [hq] at hx
  have hmul : C.h i * (2 * q) = 2 * (C.h i * q) := by ring
  rw [hmul] at hx
  rw [Int.odd_iff]
  omega

theorem GenMCycle.x_ne_zero {d : ℤ} {m : ℕ} (hd : Odd d) (C : GenMCycle d m) (i : Fin m) :
    C.x i ≠ 0 := by
  rcases C.x_odd hd i with ⟨r, hr⟩
  omega

/-- Cyclically rotate a `GenMCycle d m` so that index `i₀` moves to `0`. -/
def GenMCycle.rotate {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i₀ : Fin m) : GenMCycle d m where
  hm := C.hm
  k := fun i => C.k ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  ℓ := fun i => C.ℓ ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  h := fun i => C.h ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  x := fun i => C.x ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  hk := fun i => C.hk _
  hℓ := fun i => C.hℓ _
  hh_odd := fun i => C.hh_odd _
  hx_eq := fun i => C.hx_eq _
  hstep := fun i => by
    have hidx : ((i.val + 1) % m + i₀.val) % m = ((i.val + i₀.val) % m + 1) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hfin : (⟨((i.val + 1) % m + i₀.val) % m, Nat.mod_lt _ C.hm⟩ : Fin m) =
        ⟨((i.val + i₀.val) % m + 1) % m, Nat.mod_lt _ C.hm⟩ := Fin.ext hidx
    rw [hfin]
    exact C.hstep ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩

private theorem fin_rot_bij {m : ℕ} (hm : 0 < m) (i₀ : Fin m) :
    Function.Bijective (fun i : Fin m => (⟨(i.val + i₀.val) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro a b hab
  have hval : (a.val + i₀.val) % m = (b.val + i₀.val) % m := congrArg Fin.val hab
  have hmod : a.val ≡ b.val [MOD m] := Nat.ModEq.add_right_cancel' i₀.val hval
  rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  exact Fin.ext hmod

theorem GenMCycle.rotate_K {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i₀ : Fin m) :
    (C.rotate i₀).K = C.K := by
  unfold GenMCycle.K GenMCycle.rotate
  exact Fintype.sum_bijective _ (fin_rot_bij C.hm i₀) _ _ (fun _ => rfl)

theorem GenMCycle.rotate_x_zero {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i₀ : Fin m) :
    (C.rotate i₀).x ⟨0, C.hm⟩ = C.x i₀ := by
  dsimp [GenMCycle.rotate]
  congr 1
  exact Fin.ext (by simpa using Nat.mod_eq_of_lt i₀.isLt)

theorem GenMCycle.exists_minAbs {d : ℤ} {m : ℕ} (C : GenMCycle d m) :
    ∃ i₀ : Fin m, ∀ i : Fin m, (C.x i₀).natAbs ≤ (C.x i).natAbs := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun i => (C.x i).natAbs) hne with ⟨i₀, _, hmin⟩
  exact ⟨i₀, fun i => hmin i (Finset.mem_univ i)⟩

/-- Exponential height exponent `b(1) = 1`, `b(r + 1) = 3 * b(r) + 1` for universal `3n + d`
`m`-cycle height bounds on `ℤ`. -/
def genMCycleHeightExp : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | r + 1 => 3 * genMCycleHeightExp r + 1

private theorem genMCycleHeightExp_pos {m : ℕ} (hm : 1 ≤ m) : 0 < genMCycleHeightExp m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    cases r with
    | zero => omega
    | succ r =>
      change 0 < 3 * genMCycleHeightExp (r + 1) + 1
      omega

private theorem genMCycle_step_chain {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i : Fin m) :
    2 ^ C.k i * ((C.x (C.nextIdx i)).natAbs + d.natAbs) ≤
      2 * 3 ^ C.k i * ((C.x i).natAbs + d.natAbs) := by
  have h1 : 2 * (C.x (C.nextIdx i)).natAbs ≤ 2 ^ C.ℓ i * (C.x (C.nextIdx i)).natAbs := by
    have h2l : 2 ≤ 2 ^ C.ℓ i := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (C.hℓ i))
    exact Nat.mul_le_mul_right _ h2l
  have h2 : 2 ^ C.ℓ i * (C.x (C.nextIdx i)).natAbs ≤ (C.h i).natAbs * 3 ^ C.k i + d.natAbs := by
    have habs := congrArg Int.natAbs (C.hstep i)
    rw [Int.natAbs_mul, Int.natAbs_pow] at habs
    change 2 ^ C.ℓ i * (C.x (C.nextIdx i)).natAbs = (C.h i * (3 : ℤ) ^ C.k i - d).natAbs at habs
    rw [habs]
    calc (C.h i * (3 : ℤ) ^ C.k i - d).natAbs
        = (C.h i * (3 : ℤ) ^ C.k i + (-d)).natAbs := by rw [sub_eq_add_neg]
      _ ≤ (C.h i * (3 : ℤ) ^ C.k i).natAbs + (-d).natAbs := Int.natAbs_add_le _ _
      _ = (C.h i).natAbs * 3 ^ C.k i + d.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]; rfl
  have h3 : (C.h i).natAbs * 2 ^ C.k i ≤ (C.x i).natAbs + d.natAbs := by
    have habs := congrArg Int.natAbs (C.hx_eq i)
    rw [Int.natAbs_mul, Int.natAbs_pow] at habs
    have habs' : (C.x i + d).natAbs = (C.h i).natAbs * 2 ^ C.k i := by simpa using habs
    rw [← habs']
    exact Int.natAbs_add_le (C.x i) d
  have h2le3 : 2 ^ C.k i ≤ 3 ^ C.k i := Nat.pow_le_pow_left (by decide) (C.k i)
  have hdouble : 2 * (2 ^ C.k i * ((C.x (C.nextIdx i)).natAbs + d.natAbs)) ≤
      2 * (2 * 3 ^ C.k i * ((C.x i).natAbs + d.natAbs)) := by
    calc
      2 * (2 ^ C.k i * ((C.x (C.nextIdx i)).natAbs + d.natAbs))
          = 2 ^ C.k i * (2 * (C.x (C.nextIdx i)).natAbs + 2 * d.natAbs) := by ring
      _ ≤ 2 ^ C.k i * (((C.h i).natAbs * 3 ^ C.k i + d.natAbs) + 2 * d.natAbs) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_trans h1 h2) _)
      _ = 3 ^ C.k i * ((C.h i).natAbs * 2 ^ C.k i) + 3 * 2 ^ C.k i * d.natAbs := by ring
      _ ≤ 3 ^ C.k i * ((C.x i).natAbs + d.natAbs) + 3 * 3 ^ C.k i * ((C.x i).natAbs + d.natAbs) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h3)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2le3) (Nat.le_add_left _ _))
      _ = 2 * (2 * 3 ^ C.k i * ((C.x i).natAbs + d.natAbs)) := by ring
  omega

/-- **Universal Pure-ℕ Exponential Height Bound for ALL `3n + d` `m`-Cycles on `ℤ`**
(zero sign restriction, works for EVERY odd `d ≠ 0` and EVERY `m ≥ 1`!):
`2 ^ C.K ≤ ((C.x i₀).natAbs + d.natAbs) ^ (genMCycleHeightExp m)` AND
`∀ i, (C.x i).natAbs + d.natAbs ≤ 3 ^ C.K * ((C.x i₀).natAbs + d.natAbs)`. -/
theorem genMCycle_height_bound {d : ℤ} {m : ℕ} (C : GenMCycle d m) (i₀ : Fin m) :
    2 ^ C.K ≤ ((C.x i₀).natAbs + d.natAbs) ^ (genMCycleHeightExp m) ∧
    ∀ i : Fin m, (C.x i).natAbs + d.natAbs ≤ 3 ^ C.K * ((C.x i₀).natAbs + d.natAbs) := by
  set D := C.rotate i₀
  have hDK : D.K = C.K := C.rotate_K i₀
  have hDx0 : D.x ⟨0, C.hm⟩ = C.x i₀ := C.rotate_x_zero i₀
  set X₀ := (D.x ⟨0, C.hm⟩).natAbs + d.natAbs
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, if h : j < m then D.k ⟨j, h⟩ else 0
  have hP_succ : ∀ r (hr : r < m), P (r + 1) = P r + D.k ⟨r, hr⟩ := by
    intro r hr; dsimp only [P]; rw [Finset.sum_range_succ, dite_eq_left hr]
  have hP_m : P m = D.K := by
    unfold GenMCycle.K; dsimp only [P]
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then D.k ⟨j, h⟩ else 0)]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hr_le_P : ∀ r ≤ m, r ≤ P r := by
    intro r hr
    induction r with
    | zero => simp [P]
    | succ r ih =>
      rw [hP_succ r (by omega)]
      have := D.hk ⟨r, by omega⟩; have := ih (by omega); omega
  have hchain : ∀ j (hj : j < m),
      2 ^ P j * ((D.x ⟨j, hj⟩).natAbs + d.natAbs) ≤ 2 ^ j * 3 ^ P j * X₀ := by
    intro j hj
    induction j with
    | zero => simp [P, X₀]
    | succ j ih =>
      have hj_lt : j < m := by omega
      have hprev := ih hj_lt
      have hst := genMCycle_step_chain D ⟨j, hj_lt⟩
      have hnext : D.nextIdx ⟨j, hj_lt⟩ = ⟨j + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hnext] at hst
      rw [hP_succ j hj_lt]
      have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
      rw [h2j1, pow_add, pow_add]
      calc
        2 ^ P j * 2 ^ D.k ⟨j, hj_lt⟩ * ((D.x ⟨j + 1, hj⟩).natAbs + d.natAbs)
            = 2 ^ P j * (2 ^ D.k ⟨j, hj_lt⟩ * ((D.x ⟨j + 1, hj⟩).natAbs + d.natAbs)) := by ring
        _ ≤ 2 ^ P j * (2 * 3 ^ D.k ⟨j, hj_lt⟩ * ((D.x ⟨j, hj_lt⟩).natAbs + d.natAbs)) :=
            Nat.mul_le_mul_left _ hst
        _ = 2 * 3 ^ D.k ⟨j, hj_lt⟩ * (2 ^ P j * ((D.x ⟨j, hj_lt⟩).natAbs + d.natAbs)) := by ring
        _ ≤ 2 * 3 ^ D.k ⟨j, hj_lt⟩ * (2 ^ j * 3 ^ P j * X₀) := Nat.mul_le_mul_left _ hprev
        _ = 2 * 2 ^ j * (3 ^ P j * 3 ^ D.k ⟨j, hj_lt⟩) * X₀ := by ring
  have hval_le : ∀ j (hj : j < m), (D.x ⟨j, hj⟩).natAbs + d.natAbs ≤ 3 ^ P j * X₀ := by
    intro j hj
    have h1 := hchain j hj
    have h2 : 2 ^ j ≤ 2 ^ P j := Nat.pow_le_pow_right (by decide) (hr_le_P j (le_of_lt hj))
    have h3 : 2 ^ P j * ((D.x ⟨j, hj⟩).natAbs + d.natAbs) ≤ 2 ^ P j * (3 ^ P j * X₀) := by
      calc 2 ^ P j * ((D.x ⟨j, hj⟩).natAbs + d.natAbs) ≤ 2 ^ j * 3 ^ P j * X₀ := h1
        _ = 2 ^ j * (3 ^ P j * X₀) := by ring
        _ ≤ 2 ^ P j * (3 ^ P j * X₀) := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos _)
  have hind : ∀ r, 1 ≤ r → r ≤ m → 2 ^ P r ≤ X₀ ^ genMCycleHeightExp r := by
    intro r hr1 hrm
    induction r, hr1 using Nat.le_induction with
    | base =>
      have hP1 : P 1 = D.k ⟨0, C.hm⟩ := by simp [P, C.hm]
      rw [hP1]
      change 2 ^ D.k ⟨0, C.hm⟩ ≤ X₀ ^ 1
      rw [pow_one]
      have hne : 1 ≤ (D.h ⟨0, C.hm⟩).natAbs := Int.natAbs_pos.mpr (D.h_ne_zero _)
      have habs := congrArg Int.natAbs (D.hx_eq ⟨0, C.hm⟩)
      rw [Int.natAbs_mul, Int.natAbs_pow] at habs
      have hadd := Int.natAbs_add_le (D.x ⟨0, C.hm⟩) d
      calc 2 ^ D.k ⟨0, C.hm⟩ ≤ (D.h ⟨0, C.hm⟩).natAbs * 2 ^ D.k ⟨0, C.hm⟩ :=
            Nat.le_mul_of_pos_left _ hne
        _ = (D.x ⟨0, C.hm⟩ + d).natAbs := by simpa using habs.symm
        _ ≤ X₀ := hadd
    | succ r hr1 ih =>
      have hrm' : r < m := by omega
      have hih := ih (le_of_lt hrm')
      have hkr : 2 ^ D.k ⟨r, hrm'⟩ ≤ 3 ^ P r * X₀ := by
        have hne : 1 ≤ (D.h ⟨r, hrm'⟩).natAbs := Int.natAbs_pos.mpr (D.h_ne_zero _)
        have habs := congrArg Int.natAbs (D.hx_eq ⟨r, hrm'⟩)
        rw [Int.natAbs_mul, Int.natAbs_pow] at habs
        have hadd := Int.natAbs_add_le (D.x ⟨r, hrm'⟩) d
        have h1 : 2 ^ D.k ⟨r, hrm'⟩ ≤ (D.x ⟨r, hrm'⟩).natAbs + d.natAbs := by
          calc 2 ^ D.k ⟨r, hrm'⟩ ≤ (D.h ⟨r, hrm'⟩).natAbs * 2 ^ D.k ⟨r, hrm'⟩ :=
                Nat.le_mul_of_pos_left _ hne
            _ = (D.x ⟨r, hrm'⟩ + d).natAbs := by simpa using habs.symm
            _ ≤ (D.x ⟨r, hrm'⟩).natAbs + d.natAbs := hadd
        exact le_trans h1 (hval_le r hrm')
      have hexp_eq : genMCycleHeightExp (r + 1) = 3 * genMCycleHeightExp r + 1 := by
        cases r with | zero => omega | succ _ => rfl
      rw [hP_succ r hrm', pow_add, hexp_eq, pow_succ, mul_comm 3 (genMCycleHeightExp r), pow_mul]
      calc
        2 ^ P r * 2 ^ D.k ⟨r, hrm'⟩
            ≤ 2 ^ P r * (3 ^ P r * X₀) := Nat.mul_le_mul_left _ hkr
        _ = (2 * 3) ^ P r * X₀ := by rw [mul_pow]; ring
        _ ≤ (2 ^ 3) ^ P r * X₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ = (2 ^ P r) ^ 3 * X₀ := by rw [← pow_mul, mul_comm 3 (P r), pow_mul]
        _ ≤ (X₀ ^ genMCycleHeightExp r) ^ 3 * X₀ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hih 3)
  constructor
  · have h1 := hind m C.hm le_rfl
    rw [hP_m, hDK] at h1
    simpa [X₀, hDx0] using h1
  · intro i
    set jVal : ℕ := (i.val + m - i₀.val) % m
    have hj_lt : jVal < m := Nat.mod_lt _ C.hm
    have hrot_eq : D.x ⟨jVal, hj_lt⟩ = C.x i := by
      dsimp only [D, GenMCycle.rotate]
      congr 1
      apply Fin.ext
      have h1 : (jVal + i₀.val) % m = i.val := by
        dsimp only [jVal]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsub : i.val + m - i₀.val + i₀.val = i.val + m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      exact h1
    have hP_le : P jVal ≤ C.K := by
      rw [← hDK, ← hP_m]
      dsimp only [P]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_of_lt hj_lt))
    have h1 := hval_le jVal hj_lt
    rw [hrot_eq] at h1
    calc (C.x i).natAbs + d.natAbs
        ≤ 3 ^ P jVal * X₀ := h1
      _ ≤ 3 ^ C.K * X₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hP_le)
      _ = 3 ^ C.K * ((C.x i₀).natAbs + d.natAbs) := by simp [X₀, hDx0]

/-- Logarithmic gap bound for any `GenMCycle d m` with `4 * |d| < min_i |x i|`. -/
private theorem genMCycle_log_gap {d : ℤ} {m : ℕ} (hd0 : d ≠ 0) (C : GenMCycle d m)
    {i₀ : Fin m} (hmin : ∀ i, (C.x i₀).natAbs ≤ (C.x i).natAbs)
    (hbig : 4 * d.natAbs < (C.x i₀).natAbs) :
    |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3| ≤
      8 * (m : ℝ) * (d.natAbs : ℝ) / (((C.x i₀).natAbs + d.natAbs : ℕ) : ℝ) := by
  set M := (C.x i₀).natAbs
  have hD_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
  have hM_pos : 0 < M := by omega
  have hM_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hD_R : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr hD_pos
  set u : ℝ := 2 * (d.natAbs : ℝ) / (M : ℝ)
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 / 2 := by
    dsimp only [u]; rw [div_lt_div_iff₀ hM_R (by norm_num)]
    have : 4 * (d.natAbs : ℝ) < (M : ℝ) := by exact_mod_cast hbig
    linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have hper_i : ∀ i : Fin m,
      1 - u ≤ ((2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ)) /
        ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) ∧
      ((2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ)) /
        ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) ≤ 1 + u := by
    intro i
    have hxi_ge : M ≤ (C.x i).natAbs := hmin i
    have hxi_pos : (0 : ℝ) < ((C.x i).natAbs : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos hxi_ge)
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ C.k i := by positivity
    have h2le3 : (2 : ℝ) ^ C.k i ≤ (3 : ℝ) ^ C.k i :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (C.k i)
    -- `2^k * |h| = |x + d|` and `2^ℓ * |x'| = |h * 3^k - d|`.
    have hh_eq : ((C.h i).natAbs : ℝ) * (2 : ℝ) ^ C.k i = ((C.x i + d).natAbs : ℝ) := by
      have h1 := congrArg Int.natAbs (C.hx_eq i)
      rw [Int.natAbs_mul, Int.natAbs_pow] at h1
      exact_mod_cast h1.symm
    have hstep_eq : (2 : ℝ) ^ C.ℓ i * ((C.x (C.nextIdx i)).natAbs : ℝ) =
        ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ) := by
      have h1 := congrArg Int.natAbs (C.hstep i)
      rw [Int.natAbs_mul, Int.natAbs_pow] at h1
      exact_mod_cast h1
    have hx_hi : ((C.x i + d).natAbs : ℝ) ≤ ((C.x i).natAbs : ℝ) + (d.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_add_le (C.x i) d
    have hx_lo : ((C.x i).natAbs : ℝ) - (d.natAbs : ℝ) ≤ ((C.x i + d).natAbs : ℝ) := by
      have h1 : (C.x i).natAbs ≤ (C.x i + d).natAbs + d.natAbs := by
        have h2 : (C.x i).natAbs = ((C.x i + d) + (-d)).natAbs := by congr 1; ring
        rw [h2]; simpa [Int.natAbs_neg] using Int.natAbs_add_le (C.x i + d) (-d)
      have h1R : ((C.x i).natAbs : ℝ) ≤ ((C.x i + d).natAbs : ℝ) + (d.natAbs : ℝ) := by
        exact_mod_cast h1
      linarith
    have hs_hi : ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ) ≤
        ((C.h i).natAbs : ℝ) * (3 : ℝ) ^ C.k i + (d.natAbs : ℝ) := by
      have h1 : (C.h i * (3 : ℤ) ^ C.k i - d).natAbs ≤ (C.h i).natAbs * 3 ^ C.k i + d.natAbs := by
        calc (C.h i * (3 : ℤ) ^ C.k i - d).natAbs
            = (C.h i * (3 : ℤ) ^ C.k i + (-d)).natAbs := by rw [sub_eq_add_neg]
          _ ≤ (C.h i * (3 : ℤ) ^ C.k i).natAbs + (-d).natAbs := Int.natAbs_add_le _ _
          _ = (C.h i).natAbs * 3 ^ C.k i + d.natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]; rfl
      exact_mod_cast h1
    have hs_lo : ((C.h i).natAbs : ℝ) * (3 : ℝ) ^ C.k i - (d.natAbs : ℝ) ≤
        ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ) := by
      have h1 : (C.h i).natAbs * 3 ^ C.k i ≤ (C.h i * (3 : ℤ) ^ C.k i - d).natAbs + d.natAbs := by
        have h2 : (C.h i * (3 : ℤ) ^ C.k i).natAbs = ((C.h i * (3 : ℤ) ^ C.k i - d) + d).natAbs := by
          congr 1; ring
        calc (C.h i).natAbs * 3 ^ C.k i = (C.h i * (3 : ℤ) ^ C.k i).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_pow]; simp
          _ = ((C.h i * (3 : ℤ) ^ C.k i - d) + d).natAbs := h2
          _ ≤ (C.h i * (3 : ℤ) ^ C.k i - d).natAbs + d.natAbs := Int.natAbs_add_le _ _
      have h1R : ((C.h i).natAbs : ℝ) * (3 : ℝ) ^ C.k i ≤
          ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ) + (d.natAbs : ℝ) := by exact_mod_cast h1
      linarith
    have h2kl : (2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ) =
        (2 : ℝ) ^ C.k i * ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ) := by
      rw [pow_add, mul_assoc, hstep_eq]
    have hmul_hi : (2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ) ≤
        (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) + 2 * (d.natAbs : ℝ)) := by
      rw [h2kl]
      calc (2 : ℝ) ^ C.k i * ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ)
          ≤ (2 : ℝ) ^ C.k i * (((C.h i).natAbs : ℝ) * (3 : ℝ) ^ C.k i + (d.natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left hs_hi (by positivity)
        _ = (3 : ℝ) ^ C.k i * (((C.h i).natAbs : ℝ) * (2 : ℝ) ^ C.k i) + (2 : ℝ) ^ C.k i * (d.natAbs : ℝ) := by ring
        _ = (3 : ℝ) ^ C.k i * ((C.x i + d).natAbs : ℝ) + (2 : ℝ) ^ C.k i * (d.natAbs : ℝ) := by rw [hh_eq]
        _ ≤ (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) + (d.natAbs : ℝ)) + (3 : ℝ) ^ C.k i * (d.natAbs : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx_hi (le_of_lt h3_pos))
              (mul_le_mul_of_nonneg_right h2le3 (le_of_lt hD_R))
        _ = (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) + 2 * (d.natAbs : ℝ)) := by ring
    have hmul_lo : (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) - 2 * (d.natAbs : ℝ)) ≤
        (2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ) := by
      rw [h2kl]
      calc (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) - 2 * (d.natAbs : ℝ))
          = (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) - (d.natAbs : ℝ)) - (3 : ℝ) ^ C.k i * (d.natAbs : ℝ) := by ring
        _ ≤ (3 : ℝ) ^ C.k i * ((C.x i + d).natAbs : ℝ) - (2 : ℝ) ^ C.k i * (d.natAbs : ℝ) :=
            sub_le_sub (mul_le_mul_of_nonneg_left hx_lo (le_of_lt h3_pos))
              (mul_le_mul_of_nonneg_right h2le3 (le_of_lt hD_R))
        _ = (2 : ℝ) ^ C.k i * (((C.h i).natAbs : ℝ) * (3 : ℝ) ^ C.k i - (d.natAbs : ℝ)) := by
            rw [← hh_eq]; ring
        _ ≤ (2 : ℝ) ^ C.k i * ((C.h i * (3 : ℤ) ^ C.k i - d).natAbs : ℝ) :=
            mul_le_mul_of_nonneg_left hs_lo (by positivity)
    have h2Dx : 2 * (d.natAbs : ℝ) / ((C.x i).natAbs : ℝ) ≤ u :=
      div_le_div_of_nonneg_left (by positivity) hM_R (by exact_mod_cast hxi_ge)
    have h3xi_pos : (0 : ℝ) < (3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ) := by positivity
    constructor
    · rw [le_div_iff₀ h3xi_pos]
      have h1 : (1 - 2 * (d.natAbs : ℝ) / ((C.x i).natAbs : ℝ)) * ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) =
          (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) - 2 * (d.natAbs : ℝ)) := by
        field_simp [ne_of_gt hxi_pos]
      have h2 : (1 - u) * ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) ≤
          (1 - 2 * (d.natAbs : ℝ) / ((C.x i).natAbs : ℝ)) * ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h3xi_pos)
      linarith
    · rw [div_le_iff₀ h3xi_pos]
      have h1 : (1 + 2 * (d.natAbs : ℝ) / ((C.x i).natAbs : ℝ)) * ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) =
          (3 : ℝ) ^ C.k i * (((C.x i).natAbs : ℝ) + 2 * (d.natAbs : ℝ)) := by
        field_simp [ne_of_gt hxi_pos]
      have h2 : (1 + 2 * (d.natAbs : ℝ) / ((C.x i).natAbs : ℝ)) * ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) ≤
          (1 + u) * ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h3xi_pos)
      linarith
  have hprod_eq :
      ∏ i : Fin m,
        ((2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ)) /
          ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) =
      (2 : ℝ) ^ C.S / (3 : ℝ) ^ C.K := by
    have hsplit : ∀ i : Fin m,
        ((2 : ℝ) ^ (C.k i + C.ℓ i) * ((C.x (C.nextIdx i)).natAbs : ℝ)) /
          ((3 : ℝ) ^ C.k i * ((C.x i).natAbs : ℝ)) =
        ((2 : ℝ) ^ (C.k i + C.ℓ i) / (3 : ℝ) ^ C.k i) *
        (((C.x (C.nextIdx i)).natAbs : ℝ) / ((C.x i).natAbs : ℝ)) := fun _ => by ring
    rw [Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hS : ∑ i : Fin m, (C.k i + C.ℓ i) = C.S := by
      rw [Finset.sum_add_distrib]; rfl
    rw [hS]
    have hnext_prod :
        ∏ i : Fin m, (((C.x (C.nextIdx i)).natAbs : ℝ) / ((C.x i).natAbs : ℝ)) = 1 := by
      rw [Finset.prod_div_distrib]
      have hbij : ∏ i : Fin m, ((C.x (C.nextIdx i)).natAbs : ℝ) =
          ∏ i : Fin m, ((C.x i).natAbs : ℝ) :=
        Fintype.prod_bijective C.nextIdx (fin_rot_bij C.hm ⟨1 % m, Nat.mod_lt _ C.hm⟩ |> fun _ => by
          refine (Finite.injective_iff_bijective).mp ?_
          intro a b hab
          have hval : (a.val + 1) % m = (b.val + 1) % m := congrArg Fin.val hab
          have hmod : a.val ≡ b.val [MOD m] := Nat.ModEq.add_right_cancel' 1 hval
          rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
          exact Fin.ext hmod) _ _ (fun _ => rfl)
      rw [hbij, div_self]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have : 0 < (C.x i).natAbs := lt_of_lt_of_le hM_pos (hmin i)
      positivity
    rw [hnext_prod, mul_one]; rfl
  have hprod_lo : (1 - u) ^ m ≤ (2 : ℝ) ^ C.S / (3 : ℝ) ^ C.K := by
    have hc : (1 - u) ^ m = ∏ _i : Fin m, (1 - u) := by simp
    rw [← hprod_eq, hc]
    exact finset_prod_le_prod_real Finset.univ (fun _ _ => le_of_lt h1mu_pos) (fun i _ => (hper_i i).1)
  have hprod_hi : (2 : ℝ) ^ C.S / (3 : ℝ) ^ C.K ≤ (1 + u) ^ m := by
    have hc : (1 + u) ^ m = ∏ _i : Fin m, (1 + u) := by simp
    rw [← hprod_eq, hc]
    exact finset_prod_le_prod_real Finset.univ
      (fun i _ => le_trans (le_of_lt h1mu_pos) (hper_i i).1)
      (fun i _ => (hper_i i).2)
  have hlog_hi : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (m : ℝ) * u := by
    have h1 := Real.log_le_log (by positivity) hprod_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + u); linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hlog_lo : -((m : ℝ) * (2 * u)) ≤ (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 := by
    have h1 := Real.log_le_log (pow_pos h1mu_pos m) hprod_lo
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    have h2 : -(2 * u) ≤ Real.log (1 - u) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
      rw [Real.log_inv] at hinv
      have hbound : (1 - u)⁻¹ - 1 ≤ 2 * u := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1mu_pos]
        nlinarith
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have h2u_bound : (m : ℝ) * (2 * u) ≤ 8 * (m : ℝ) * (d.natAbs : ℝ) / ((M + d.natAbs : ℕ) : ℝ) := by
    dsimp only [u]
    have hrew : (m : ℝ) * (2 * (2 * (d.natAbs : ℝ) / (M : ℝ))) =
        4 * (m : ℝ) * (d.natAbs : ℝ) / (M : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hM_R (by positivity)]
    push_cast
    have hle : (d.natAbs : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : d.natAbs ≤ M)
    have hnn : (0 : ℝ) ≤ 4 * (m : ℝ) * (d.natAbs : ℝ) := by positivity
    nlinarith
  rw [abs_le]
  constructor
  · linarith
  · have : (m : ℝ) * u ≤ (m : ℝ) * (2 * u) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    linarith

/-- Elementary growth lemma: for every `B ≥ 1` and `b ≥ 1`, there exists `K₀ : ℕ` such that
for all `K ≥ K₀`, `B * (K : ℝ) ^ 14 < (2 : ℝ) ^ ((K : ℝ) / (b : ℝ))`. -/
private theorem exists_exp_beats_pow14 (B : ℝ) (hB : 0 < B) (b : ℕ) (hb : 1 ≤ b) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → B * (K : ℝ) ^ (14 : ℕ) < (2 : ℝ) ^ ((K : ℝ) / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hc_pos : 0 < Real.log 2 / (b : ℝ) := div_pos (Real.log_pos (by norm_num)) hb_pos
  -- Using `u^15 / 15! ≤ exp u` with `u = (K * log 2) / b`, `2^(K/b) ≥ ((log 2 / b)^15 / 15!) * K^15`.
  set α : ℝ := (Real.log 2 / (b : ℝ)) ^ 15 / (Nat.factorial 15 : ℝ)
  have hα_pos : 0 < α := by positivity
  refine ⟨⌈B / α⌉₊ + 1, fun K hK => ?_⟩
  have hK_gt : B / α < (K : ℝ) := by
    have h1 : B / α ≤ (⌈B / α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈B / α⌉₊ : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK_gt
  have hu_nn : 0 ≤ (K : ℝ) * (Real.log 2 / (b : ℝ)) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu_nn 16
  have hterm : ((K : ℝ) * (Real.log 2 / (b : ℝ))) ^ 15 / (Nat.factorial 15 : ℝ) ≤
      Real.exp ((K : ℝ) * (Real.log 2 / (b : ℝ))) := by
    refine le_trans (Finset.single_le_sum (f := fun j => ((K : ℝ) * (Real.log 2 / (b : ℝ))) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (by decide : 15 < 16))) hsum
  have hexp_eq : Real.exp ((K : ℝ) * (Real.log 2 / (b : ℝ))) = (2 : ℝ) ^ ((K : ℝ) / (b : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  have hlhs_eq : ((K : ℝ) * (Real.log 2 / (b : ℝ))) ^ 15 / (Nat.factorial 15 : ℝ) =
      α * (K : ℝ) * (K : ℝ) ^ (14 : ℕ) := by
    dsimp only [α]; rw [mul_pow, pow_succ']; ring
  rw [hexp_eq, hlhs_eq] at hterm
  have hB_lt : B < α * (K : ℝ) := (div_lt_iff₀ hα_pos).mp hK_gt |> fun h => by linarith
  have hpow14_pos : 0 < (K : ℝ) ^ (14 : ℕ) := by positivity
  nlinarith

/-- **Unconditional Uniform Bounds on `GenMCycle d m`**: for EVERY odd `d ≠ 0` and EVERY `m ≥ 1`,
there exist explicit finite bounds `Kmax, Xmax, Hmax, Lmax : ℕ` bounding `C.K`, `|C.x i|`,
`|C.h i|`, and `C.ℓ i` for EVERY `C : GenMCycle d m` on `ℤ` (both positive and negative cycles!). -/
theorem genMCycle_uniform_bounds (d : ℤ) (hd : Odd d) (hd0 : d ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ Kmax Xmax Hmax Lmax : ℕ, ∀ C : GenMCycle d m,
      C.K ≤ Kmax ∧
      (∀ i : Fin m, (C.x i).natAbs ≤ Xmax) ∧
      (∀ i : Fin m, (C.h i).natAbs ≤ Hmax) ∧
      (∀ i : Fin m, C.ℓ i ≤ Lmax) := by
  set b : ℕ := genMCycleHeightExp m
  have hb_pos : 1 ≤ b := genMCycleHeightExp_pos hm
  have hD_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd0
  set B_rhin : ℝ := 8 * (10 : ℝ) ^ 13 * (m : ℝ) * (d.natAbs : ℝ)
  have hB_pos : 0 < B_rhin := by positivity
  obtain ⟨K_big, hK_big⟩ := exists_exp_beats_pow14 B_rhin hB_pos b hb_pos
  -- Small-valley case (`minAbs ≤ 4 * |d|`) bounds `2^K ≤ (5 * |d|)^b`, so `K ≤ b * (5 * |d|)`.
  set K_small : ℕ := b * (5 * d.natAbs)
  set Kmax : ℕ := max K_big K_small
  -- Bound `M + |d|` uniformly by `max (5 * |d|) (⌈B_rhin * Kmax^14⌉₊)`.
  set MplusD_max : ℕ := max (5 * d.natAbs) (⌈B_rhin * (Kmax : ℝ) ^ (14 : ℕ)⌉₊ + 1)
  set Xmax : ℕ := 3 ^ Kmax * MplusD_max
  set Hmax : ℕ := Xmax + d.natAbs
  set Lmax : ℕ := Hmax * 3 ^ Kmax + d.natAbs
  refine ⟨Kmax, Xmax, Hmax, Lmax, fun C => ?_⟩
  rcases C.exists_minAbs with ⟨i₀, hmin⟩
  rcases genMCycle_height_bound C i₀ with ⟨hht, hall_x⟩
  set M := (C.x i₀).natAbs
  have hK_le : C.K ≤ Kmax ∧ M + d.natAbs ≤ MplusD_max := by
    by_cases hsmall : M ≤ 4 * d.natAbs
    · have hMD : M + d.natAbs ≤ 5 * d.natAbs := by omega
      have h2K : 2 ^ C.K ≤ (5 * d.natAbs) ^ b :=
        le_trans hht (Nat.pow_le_pow_left hMD b)
      have hK_lt : C.K ≤ K_small := by
        have h1 : C.K < 2 ^ C.K := Nat.lt_two_pow_self
        have h2 : 5 * d.natAbs ≤ 2 ^ (5 * d.natAbs) := le_of_lt Nat.lt_two_pow_self
        have h3 : (5 * d.natAbs) ^ b ≤ (2 ^ (5 * d.natAbs)) ^ b := Nat.pow_le_pow_left h2 b
        rw [← pow_mul, mul_comm (5 * d.natAbs) b] at h3
        have h4 : 2 ^ C.K ≤ 2 ^ K_small := le_trans h2K h3
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
      exact ⟨le_trans hK_lt (le_max_right _ _), le_trans hMD (le_max_left _ _)⟩
    · have hbig : 4 * d.natAbs < M := by omega
      have hgap := genMCycle_log_gap hd0 C hmin hbig
      have hK_pos : 1 ≤ C.K := C.K_pos
      have hS_pos : 1 ≤ C.S := lt_of_le_of_lt hK_pos C.K_lt_S |> le_of_lt
      have hrhin := rhin_linear_form_log2_log3 C.K C.S hK_pos hS_pos
      have hcomb := le_trans hrhin hgap
      have hMD_pos : (0 : ℝ) < ((M + d.natAbs : ℕ) : ℝ) := by positivity
      have hK_ge1 : (1 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK_pos
      have hK_posR : (0 : ℝ) < (C.K : ℝ) := by positivity
      have hK14 : (C.K : ℝ) ^ (-(14 : ℝ)) ≤ (C.K : ℝ) ^ (-(133 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hK_ge1 (by norm_num)
      have hlow : (10 : ℝ) ^ (-13 : ℤ) * (C.K : ℝ) ^ (-(14 : ℝ)) ≤
          8 * (m : ℝ) * (d.natAbs : ℝ) / ((M + d.natAbs : ℕ) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hK14 (by positivity)) hcomb
      have hMD_le_R : ((M + d.natAbs : ℕ) : ℝ) ≤ B_rhin * (C.K : ℝ) ^ (14 : ℕ) := by
        have hmul := (le_div_iff₀ hMD_pos).mp hlow
        have hrew : (10 : ℝ) ^ (-13 : ℤ) * (C.K : ℝ) ^ (-(14 : ℝ)) =
            1 / ((10 : ℝ) ^ 13 * (C.K : ℝ) ^ (14 : ℕ)) := by
          rw [Real.rpow_neg (le_of_lt hK_posR), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, show (10 : ℝ) ^ (-13 : ℤ) = ((10 : ℝ) ^ 13)⁻¹ by norm_num,
            one_div, mul_inv]
        rw [hrew, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hmul
        dsimp only [B_rhin]; linarith
      have hK_lt_big : C.K < K_big := by
        by_contra hge
        push Not at hge
        have h2pow_le : (2 : ℝ) ^ ((C.K : ℝ) / (b : ℝ)) ≤ ((M + d.natAbs : ℕ) : ℝ) := by
          have hhtR : (2 : ℝ) ^ C.K ≤ ((M + d.natAbs : ℕ) : ℝ) ^ b := by exact_mod_cast hht
          have hr := Real.rpow_le_rpow (by positivity) hhtR (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
          rw [← Real.rpow_natCast (2 : ℝ) C.K, ← Real.rpow_natCast ((M + d.natAbs : ℕ) : ℝ) b,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at hr
          have hb_ne : (b : ℝ) ≠ 0 := by positivity
          rw [mul_one_div, mul_one_div_cancel hb_ne, Real.rpow_one] at hr
          exact hr
        have hbeat := hK_big C.K hge
        linarith
      have hK_le_Kmax : C.K ≤ Kmax := le_trans (le_of_lt hK_lt_big) (le_max_left _ _)
      have hMD_le_max : M + d.natAbs ≤ MplusD_max := by
        have h1 : ((M + d.natAbs : ℕ) : ℝ) ≤ B_rhin * (Kmax : ℝ) ^ (14 : ℕ) :=
          le_trans hMD_le_R (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK_le_Kmax) 14) (le_of_lt hB_pos))
        have h2 : M + d.natAbs ≤ ⌈B_rhin * (Kmax : ℝ) ^ (14 : ℕ)⌉₊ := Nat.le_ceil _ |> fun hc =>
          by exact_mod_cast le_trans h1 hc
        exact le_trans (le_trans h2 (Nat.le_succ _)) (le_max_right _ _)
      exact ⟨hK_le_Kmax, hMD_le_max⟩
  refine ⟨hK_le.1, ?_, ?_, ?_⟩
  · intro i
    have hxi := hall_x i
    calc (C.x i).natAbs ≤ (C.x i).natAbs + d.natAbs := Nat.le_add_right _ _
      _ ≤ 3 ^ C.K * (M + d.natAbs) := hxi
      _ ≤ 3 ^ Kmax * MplusD_max := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hK_le.1) hK_le.2
  · intro i
    have hxi : (C.x i).natAbs ≤ Xmax := by
      calc (C.x i).natAbs ≤ (C.x i).natAbs + d.natAbs := Nat.le_add_right _ _
        _ ≤ 3 ^ C.K * (M + d.natAbs) := hall_x i
        _ ≤ 3 ^ Kmax * MplusD_max := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hK_le.1) hK_le.2
    have habs := congrArg Int.natAbs (C.hx_eq i)
    rw [Int.natAbs_mul, Int.natAbs_pow] at habs
    have h1 : (C.h i).natAbs ≤ (C.h i).natAbs * 2 ^ C.k i := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have h2 : (C.x i + d).natAbs ≤ (C.x i).natAbs + d.natAbs := Int.natAbs_add_le _ _
    have h3 : (C.h i).natAbs * 2 ^ C.k i = (C.x i + d).natAbs := by simpa using habs.symm
    omega
  · intro i
    have hki : C.k i ≤ Kmax :=
      le_trans (Finset.single_le_sum (f := C.k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hK_le.1
    have hhi : (C.h i).natAbs ≤ Hmax := by
      have hxi : (C.x i).natAbs ≤ Xmax := by
        calc (C.x i).natAbs ≤ (C.x i).natAbs + d.natAbs := Nat.le_add_right _ _
          _ ≤ 3 ^ C.K * (M + d.natAbs) := hall_x i
          _ ≤ 3 ^ Kmax * MplusD_max := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hK_le.1) hK_le.2
      have habs := congrArg Int.natAbs (C.hx_eq i)
      rw [Int.natAbs_mul, Int.natAbs_pow] at habs
      have h1 : (C.h i).natAbs ≤ (C.h i).natAbs * 2 ^ C.k i := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have h2 : (C.x i + d).natAbs ≤ (C.x i).natAbs + d.natAbs := Int.natAbs_add_le _ _
      have h3 : (C.h i).natAbs * 2 ^ C.k i = (C.x i + d).natAbs := by simpa using habs.symm
      omega
    have hx_next_pos : 1 ≤ (C.x (C.nextIdx i)).natAbs :=
      Int.natAbs_pos.mpr (C.x_ne_zero hd (C.nextIdx i))
    have habs := congrArg Int.natAbs (C.hstep i)
    rw [Int.natAbs_mul, Int.natAbs_pow] at habs
    have h2l_le : 2 ^ C.ℓ i ≤ (C.h i).natAbs * 3 ^ C.k i + d.natAbs := by
      calc 2 ^ C.ℓ i ≤ 2 ^ C.ℓ i * (C.x (C.nextIdx i)).natAbs := Nat.le_mul_of_pos_right _ hx_next_pos
        _ = (C.h i * (3 : ℤ) ^ C.k i - d).natAbs := by simpa [GenMCycle.nextIdx] using habs
        _ = (C.h i * (3 : ℤ) ^ C.k i + (-d)).natAbs := by rw [sub_eq_add_neg]
        _ ≤ (C.h i * (3 : ℤ) ^ C.k i).natAbs + (-d).natAbs := Int.natAbs_add_le _ _
        _ = (C.h i).natAbs * 3 ^ C.k i + d.natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]; rfl
    have hlt : C.ℓ i < 2 ^ C.ℓ i := Nat.lt_two_pow_self
    have hprod : (C.h i).natAbs * 3 ^ C.k i ≤ Hmax * 3 ^ Kmax :=
      Nat.mul_le_mul hhi (Nat.pow_le_pow_right (by decide) hki)
    omega

/-- **Unconditional Generalized `m`-Cycle Finiteness for ALL Odd `d ≠ 0` on ALL of `ℤ`**:
for every odd integer `d ≠ 0` and every `m ≥ 1`, the set of starting integers `x₀ : ℤ`
(positive OR negative!) of `3n + d` `m`-cycles is finite. -/
theorem gen_mCycle_set_finite (d : ℤ) (hd : Odd d) (hd0 : d ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    {x₀ : ℤ | ∃ C : GenMCycle d m, C.x ⟨0, C.hm⟩ = x₀}.Finite := by
  rcases genMCycle_uniform_bounds d hd hd0 m hm with ⟨_, Xmax, _, _, hbound⟩
  refine (Set.finite_Icc (-(Xmax : ℤ)) (Xmax : ℤ)).subset ?_
  rintro x₀ ⟨C, rfl⟩
  have hx := (hbound C).2.1 ⟨0, C.hm⟩
  simp only [Set.mem_Icc]
  omega

/-- **Unconditional Generalized `m`-Cycle Tuple Finiteness for ALL Odd `d ≠ 0` on ALL of `ℤ`**:
for every odd `d ≠ 0` and every `m ≥ 1`, the set of all full parameter tuples `(k, ℓ, h, x)`
of `GenMCycle d m` is finite. -/
theorem gen_mCycle_tuples_finite (d : ℤ) (hd : Odd d) (hd0 : d ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    {t : (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → ℤ) × (Fin m → ℤ) |
      ∃ C : GenMCycle d m, t = (C.k, C.ℓ, C.h, C.x)}.Finite := by
  rcases genMCycle_uniform_bounds d hd hd0 m hm with ⟨Kmax, Xmax, Hmax, Lmax, hbound⟩
  let Sk : Set (Fin m → ℕ) := Set.pi Set.univ (fun _ => Set.Icc 0 Kmax)
  let Sℓ : Set (Fin m → ℕ) := Set.pi Set.univ (fun _ => Set.Icc 0 Lmax)
  let Sh : Set (Fin m → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-(Hmax : ℤ)) (Hmax : ℤ))
  let Sx : Set (Fin m → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-(Xmax : ℤ)) (Xmax : ℤ))
  have hfin : (Sk ×ˢ (Sℓ ×ˢ (Sh ×ˢ Sx))).Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
      ((Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
        ((Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
          (Set.Finite.pi fun _ => Set.finite_Icc _ _)))
  refine hfin.subset ?_
  rintro t ⟨C, rfl⟩
  rcases hbound C with ⟨hK, hX, hH, hL⟩
  refine ⟨fun i _ => ⟨Nat.zero_le _, le_trans (Finset.single_le_sum (f := C.k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hK⟩,
    fun i _ => ⟨Nat.zero_le _, hL i⟩,
    fun i _ => by have := hH i; simp only [Set.mem_Icc]; omega,
    fun i _ => by have := hX i; simp only [Set.mem_Icc]; omega⟩

end Part3CycleBoundsAndMCycles

/-!
## Part 4A: `2`-Adic & `3`-Adic Conjugacy and Superpolynomial `n^ε` Descent for `3n + d` (`(d, 6) = 1`)
-/

section Part4AConjugacyAndSuperpoly

open scoped Classical

/-! ### 4A.1 Exact `2`-Adic and `3`-Adic Conjugacy of `3n + d` with `3n + 1` -/

private theorem isUnit_intCast_zmod_of_coprime {d : ℤ} {m : ℕ} (hcop : Nat.Coprime d.natAbs m) :
    IsUnit (d : ZMod m) := by
  have hu : IsUnit ((d.natAbs : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime d.natAbs m).mpr hcop
  rcases Int.natAbs_eq d with hpos | hneg
  · have hcast : (d : ZMod m) = ((d.natAbs : ℕ) : ZMod m) := by
      have h := congrArg (Int.cast : ℤ → ZMod m) hpos
      simpa using h
    rwa [hcast]
  · have hcast : (d : ZMod m) = -((d.natAbs : ℕ) : ZMod m) := by
      have h1 : d = -((d.natAbs : ℕ) : ℤ) := by linarith
      have h := congrArg (Int.cast : ℤ → ZMod m) h1
      simpa using h
    rw [hcast]; exact hu.neg

/-- Existence of an odd integer inverse `u < 2^M` of odd `d : ℤ` modulo `2^M`. -/
private theorem exists_odd_inv_mod_two_pow {d : ℤ} (hd : Odd d) (M : ℕ) (hM : 1 ≤ M) :
    ∃ u : ℕ, u < 2 ^ M ∧ Odd u ∧ ((2 : ℤ) ^ M) ∣ (d * (u : ℤ) - 1) := by
  have hcop : Nat.Coprime d.natAbs (2 ^ M) := by
    apply Nat.Coprime.pow_right
    have h2 : ¬ (2 ∣ d.natAbs) := by rcases hd with ⟨r, rfl⟩; omega
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
  have hunit : IsUnit (d : ZMod (2 ^ M)) := isUnit_intCast_zmod_of_coprime hcop
  rcases hunit with ⟨w, hw⟩
  have hne0 : NeZero (2 ^ M) := ⟨by positivity⟩
  set u : ℕ := (w⁻¹ : (ZMod (2 ^ M))ˣ).val.val
  have hu_lt : u < 2 ^ M := ZMod.val_lt _
  have hmul_mod : ((d * (u : ℤ) : ℤ) : ZMod (2 ^ M)) = ((1 : ℤ) : ZMod (2 ^ M)) := by
    push_cast
    change (d : ZMod (2 ^ M)) * (((w⁻¹ : (ZMod (2 ^ M))ˣ).val.val : ℕ) : ZMod (2 ^ M)) = 1
    rw [ZMod.natCast_zmod_val, ← hw]
    exact Units.mul_inv w
  have hdvd : ((2 : ℤ) ^ M) ∣ (d * (u : ℤ) - 1) := by
    have hmeq : (d * (u : ℤ)) ≡ 1 [ZMOD ((2 ^ M : ℕ) : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hmul_mod
    have h := Int.ModEq.dvd hmeq.symm
    simpa using h
  have hu_odd : Odd u := by
    have h2M : (2 : ℤ) ∣ (2 : ℤ) ^ M := dvd_pow_self 2 (by omega)
    rcases dvd_trans h2M hdvd with ⟨q, hq⟩
    rcases hd with ⟨r, rfl⟩
    have hmul : (2 * r + 1) * (u : ℤ) = 2 * (r * (u : ℤ)) + (u : ℤ) := by ring
    rw [hmul] at hq
    rw [Nat.odd_iff]; omega
  exact ⟨u, hu_lt, hu_odd, hdvd⟩

/-- Inverse of `d` in `ZMod (3 ^ n)` when `Nat.Coprime d.natAbs 6`. -/
noncomputable def invDModThreePow (d : ℤ) (n : ℕ) : ZMod (3 ^ n) :=
  (d : ZMod (3 ^ n))⁻¹

theorem mul_invDModThreePow {d : ℤ} (hd : Nat.Coprime d.natAbs 6) (n : ℕ) :
    (d : ZMod (3 ^ n)) * invDModThreePow d n = 1 := by
  unfold invDModThreePow
  have hcop3 : Nat.Coprime d.natAbs (3 ^ n) := by
    apply Nat.Coprime.pow_right
    have h3 : ¬ (3 ∣ d.natAbs) := by
      intro h
      have hg : 3 ∣ Nat.gcd d.natAbs 6 := Nat.dvd_gcd h (by decide)
      rw [hd.gcd_eq_one] at hg; omega
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  exact ZMod.mul_inv_of_unit _ (isUnit_intCast_zmod_of_coprime hcop3)

theorem invDModThreePow_mul {d : ℤ} (hd : Nat.Coprime d.natAbs 6) (n : ℕ) :
    invDModThreePow d n * (d : ZMod (3 ^ n)) = 1 := by
  rw [mul_comm, mul_invDModThreePow hd n]

theorem projThreePow_invDModThreePow {d : ℤ} (hd : Nat.Coprime d.natAbs 6) {m n : ℕ}
    (hmn : m ≤ n) :
    projThreePow m n hmn (invDModThreePow d n) = invDModThreePow d m := by
  have hmul : (d : ZMod (3 ^ m)) * projThreePow m n hmn (invDModThreePow d n) = 1 := by
    have hmap : projThreePow m n hmn ((d : ZMod (3 ^ n)) * invDModThreePow d n) = 1 := by
      rw [mul_invDModThreePow hd n, map_one]
    rw [map_mul] at hmap
    simpa [projThreePow] using hmap
  calc projThreePow m n hmn (invDModThreePow d n)
      = invDModThreePow d m * ((d : ZMod (3 ^ m)) * projThreePow m n hmn (invDModThreePow d n)) := by
        rw [← mul_assoc, invDModThreePow_mul hd m, one_mul]
    _ = invDModThreePow d m := by rw [hmul, mul_one]

/-- Exact `2`-adic valuation equality when `u` is odd and `2^M ∣ (y - u * x)`. -/
private theorem twoVal_eq_of_odd_mul_mod {M u : ℕ} {x : ℤ} {y : ℕ}
    (hu : Odd u) (hx : x ≠ 0) (hy : 0 < y)
    (hdvd : ((2 : ℤ) ^ M) ∣ ((y : ℤ) - (u : ℤ) * x))
    (hlt : twoVal x.natAbs < M ∨ twoVal y < M) :
    twoVal x.natAbs = twoVal y := by
  have hu_pos : 0 < u := by rcases hu with ⟨r, rfl⟩; omega
  have hux_val : twoVal ((u : ℤ) * x).natAbs = twoVal x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hmul := twoVal_mul_stripTwos x.natAbs
    set a := twoVal x.natAbs
    set s := stripTwos x.natAbs
    have hs_odd : s % 2 = 1 := stripTwos_mod_two (Int.natAbs_pos.mpr hx)
    have hus_odd : (u * s) % 2 = 1 := by rw [Nat.mul_mod, hs_odd, Nat.odd_iff.mp hu]
    have heq : u * x.natAbs = 2 ^ a * (u * s) := by rw [← hmul]; ring
    rw [heq]
    clear hmul heq hdvd hlt
    induction a with
    | zero => simpa using twoVal_odd hus_odd
    | succ a ih =>
      have hne : 2 ^ (a + 1) * (u * s) ≠ 0 := by
        have : 0 < s := by omega
        positivity
      have hev : (2 ^ (a + 1) * (u * s)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      rw [twoVal_even hne hev]
      have hdiv : 2 ^ (a + 1) * (u * s) / 2 = 2 ^ a * (u * s) := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
      rw [hdiv, ih]
  -- Helper: for any `z : ℤ`, `2^a ∣ z ↔ a ≤ twoVal z.natAbs` when `z ≠ 0`.
  have hdvd_iff : ∀ (z : ℤ) (a : ℕ), z ≠ 0 → (((2 : ℤ) ^ a) ∣ z ↔ a ≤ twoVal z.natAbs) := by
    intro z a hz
    constructor
    · intro h2a
      have hnat : 2 ^ a ∣ z.natAbs := by
        rcases Int.dvd_natAbs.mpr h2a with ⟨q, hq⟩
        exact ⟨q.natAbs, by
          have := congrArg Int.natAbs hq
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
          simpa using this⟩
      by_contra hgt
      push Not at hgt
      have hstrip := twoVal_mul_stripTwos z.natAbs
      set v := twoVal z.natAbs
      have hs_odd : stripTwos z.natAbs % 2 = 1 := stripTwos_mod_two (Int.natAbs_pos.mpr hz)
      have hpow_split : 2 ^ a = 2 ^ v * 2 ^ (a - v) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rcases hnat with ⟨q, hq⟩
      rw [← hstrip, hpow_split, mul_assoc] at hq
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hq
      have h2div : 2 ∣ 2 ^ (a - v) := dvd_pow_self 2 (by omega)
      rcases h2div with ⟨t, ht⟩
      rw [ht, mul_assoc] at hcancel
      omega
    · intro hle
      exact dvd_trans (pow_dvd_pow (2 : ℤ) hle) (two_pow_twoVal_dvd_int z)
  have hux_ne : (u : ℤ) * x ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : u ≠ 0)) hx
  have hy_ne : (y : ℤ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
  have hle_of_le : ∀ a : ℕ, a ≤ M → (a ≤ twoVal ((u : ℤ) * x).natAbs ↔ a ≤ twoVal y) := by
    intro a haM
    have h1 := hdvd_iff ((u : ℤ) * x) a hux_ne
    have h2 := hdvd_iff (y : ℤ) a hy_ne
    rw [Int.natAbs_natCast] at h2
    rw [← h1, ← h2]
    have h2aM : ((2 : ℤ) ^ a) ∣ ((2 : ℤ) ^ M) := pow_dvd_pow 2 haM
    rcases dvd_trans h2aM hdvd with ⟨q, hq⟩
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r + q, by linarith⟩
    · rintro ⟨r, hr⟩; exact ⟨r - q, by linarith⟩
  rw [← hux_val]
  rcases hlt with h1 | h2
  · rw [← hux_val] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := (hle_of_le (twoVal ((u : ℤ) * x).natAbs + 1) (by omega)).mpr (by omega)
      omega
    · have := (hle_of_le (twoVal y + 1) (by omega)).mp (by omega)
      omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := (hle_of_le (twoVal ((u : ℤ) * x).natAbs + 1) (by omega)).mpr (by omega)
      omega
    · have := (hle_of_le (twoVal y + 1) (by omega)).mp (by omega)
      omega

/-- **Exact `2`-Adic Conjugacy of `genSyrStep d` with `syracuseStep`**:
if `u` is odd with `2^M ∣ (d * u - 1)` and `2^M ∣ (m - u * N)`, and either valuation sum is `< M`,
then `genSyrVals d k N = syracuseVals k m`! -/
theorem genSyrVals_eq_syracuseVals_of_mod {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∀ (k M u : ℕ) (N : ℤ) (m : ℕ),
      Odd u → Odd N → Odd m →
      ((2 : ℤ) ^ M) ∣ (d * (u : ℤ) - 1) →
      ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (u : ℤ) * N) →
      ((genSyrVals d k N).sum < M ∨ (syracuseVals k m).sum < M) →
      genSyrVals d k N = syracuseVals k m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro M u N m hu hN hm hdu hmod hlt
    have hval_lt : genSyrVal d N < M ∨ syracuseVal m < M := by
      rcases hlt with h1 | h2
      · left; simp only [genSyrVals, List.sum_cons] at h1; omega
      · right; simp only [syracuseVals, List.sum_cons] at h2; omega
    have hdiff : ((2 : ℤ) ^ M) ∣ (((3 * m + 1 : ℕ) : ℤ) - (u : ℤ) * (3 * N + d)) := by
      rcases hmod with ⟨q1, hq1⟩
      rcases hdu with ⟨q2, hq2⟩
      refine ⟨3 * q1 - q2, ?_⟩
      push_cast; linarith
    have hne_d : 3 * N + d ≠ 0 := three_mul_add_ne_zero_of_coprime_six hd N
    have hv_eq : genSyrVal d N = syracuseVal m :=
      twoVal_eq_of_odd_mul_mod hu hne_d (by omega) hdiff hval_lt
    set a := genSyrVal d N
    have ha_lt_M : a < M := by
      rcases hval_lt with h1 | h2
      · exact h1
      · rw [hv_eq]; exact h2
    have hstep_dvd : ((2 : ℤ) ^ (M - a)) ∣ ((syracuseStep m : ℤ) - (u : ℤ) * genSyrStep d N) := by
      have h1 : (2 : ℤ) ^ a * (genSyrStep d N) = 3 * N + d := genSyrVal_mul_genSyrStep d N
      have h2 : (2 : ℤ) ^ a * (syracuseStep m : ℤ) = ((3 * m + 1 : ℕ) : ℤ) := by
        have hs := syracuseVal_mul_syracuseStep m
        rw [← hv_eq] at hs
        exact_mod_cast hs
      have hpow_M : (2 : ℤ) ^ M = (2 : ℤ) ^ a * (2 : ℤ) ^ (M - a) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt ha_lt_M)]
      rcases hdiff with ⟨q, hq⟩
      rw [hpow_M] at hq
      have hmul_eq : (2 : ℤ) ^ a * ((syracuseStep m : ℤ) - (u : ℤ) * genSyrStep d N) =
          (2 : ℤ) ^ a * ((2 : ℤ) ^ (M - a) * q) := by
        calc (2 : ℤ) ^ a * ((syracuseStep m : ℤ) - (u : ℤ) * genSyrStep d N)
            = (2 : ℤ) ^ a * (syracuseStep m : ℤ) - (u : ℤ) * ((2 : ℤ) ^ a * genSyrStep d N) := by ring
          _ = ((3 * m + 1 : ℕ) : ℤ) - (u : ℤ) * (3 * N + d) := by rw [h1, h2]
          _ = (2 : ℤ) ^ a * ((2 : ℤ) ^ (M - a) * q) := by rw [hq]; ring
      exact ⟨q, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a ≠ 0) hmul_eq⟩
    have hdu' : ((2 : ℤ) ^ (M - a)) ∣ (d * (u : ℤ) - 1) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.sub_le M a)) hdu
    have hlt_rest : (genSyrVals d k (genSyrStep d N)).sum < M - a ∨
        (syracuseVals k (syracuseStep m)).sum < M - a := by
      rcases hlt with h1 | h2
      · left; simp only [genSyrVals, List.sum_cons] at h1; omega
      · right; simp only [syracuseVals, List.sum_cons] at h2; rw [← hv_eq] at h2; omega
    have hih := ih (M - a) u (genSyrStep d N) (syracuseStep m) hu
      (genSyrStep_odd hd N) (Nat.odd_iff.mpr (syracuseStep_mod_two m)) hdu' hstep_dvd hlt_rest
    rw [genSyrVals, syracuseVals]
    exact congrArg₂ List.cons hv_eq hih

/-- **Exact Unique `2`-Adic Residue Cylinder for `genSyrVals d` (`(d, 6) = 1`)**:
for every positive valuation list `as`, there exists a unique odd residue `r < 2^(1 + as.sum)`
such that for all `N : ℕ`, `(Odd N ∧ genSyrVals d as.length N = as) ↔ N % 2^(1 + as.sum) = r`. -/
theorem genSyrVals_exists_unique_mod {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a) :
    ∃ r < 2 ^ (1 + as.sum), r % 2 = 1 ∧
      ∀ N : ℕ, (Odd N ∧ genSyrVals d as.length (N : ℤ) = as) ↔ N % 2 ^ (1 + as.sum) = r := by
  set M := 1 + as.sum
  have hM : 1 ≤ M := by omega
  rcases exists_unique_mod_of_syracuseVals as hpos with ⟨r₀, hr₀_lt, hr₀_odd, hr₀_iff⟩
  rcases exists_odd_inv_mod_two_pow (odd_of_coprime_six hd) M hM with ⟨u, hu_lt, hu_odd, hdu⟩
  set rZ : ℤ := (d * (r₀ : ℤ)) % ((2 : ℤ) ^ M)
  have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg _ (by positivity)
  have hrZ_lt : rZ < (2 : ℤ) ^ M := Int.emod_lt_of_pos _ (by positivity)
  set r : ℕ := rZ.toNat
  have hr_eq : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
  have hr_lt : r < 2 ^ M := by exact_mod_cast (by omega : (r : ℤ) < (2 : ℤ) ^ M)
  have hr_odd : r % 2 = 1 := by
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ M := dvd_pow_self 2 (by omega)
    have hmod2 : rZ % 2 = (d * (r₀ : ℤ)) % 2 := Int.emod_emod_of_dvd (d * (r₀ : ℤ)) h2dvd
    rcases odd_of_coprime_six hd with ⟨q, hq⟩
    have h1 : (d * (r₀ : ℤ)) % 2 = 1 := by
      rw [hq]
      have hmul : (2 * q + 1) * (r₀ : ℤ) = 2 * (q * (r₀ : ℤ)) + (r₀ : ℤ) := by ring
      rw [hmul]; omega
    omega
  refine ⟨r, hr_lt, hr_odd, fun N => ?_⟩
  set m : ℕ := (u * N) % 2 ^ M
  have hmod_uN : ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (u : ℤ) * (N : ℤ)) := by
    have hdiv := Nat.div_add_mod (u * N) (2 ^ M)
    refine ⟨-((u * N / 2 ^ M : ℕ) : ℤ), ?_⟩
    have hZ : (2 : ℤ) ^ M * ((u * N / 2 ^ M : ℕ) : ℤ) + (m : ℤ) = (u : ℤ) * (N : ℤ) := by
      exact_mod_cast hdiv
    linarith
  have hmod_equiv : N % 2 ^ M = r ↔ m = r₀ := by
    have hr_dvd : ((2 : ℤ) ^ M) ∣ ((r : ℤ) - d * (r₀ : ℤ)) := by
      rw [hr_eq]
      exact ⟨-(d * (r₀ : ℤ) / (2 : ℤ) ^ M), by linarith [Int.mul_ediv_add_emod (d * (r₀ : ℤ)) ((2 : ℤ) ^ M)]⟩
    constructor
    · intro hNr
      have hNr_dvd : ((2 : ℤ) ^ M) ∣ ((N : ℤ) - (r : ℤ)) := by
        refine ⟨(N / 2 ^ M : ℕ), ?_⟩
        have h1 := Nat.div_add_mod N (2 ^ M)
        rw [hNr] at h1
        have hZ : (2 : ℤ) ^ M * ((N / 2 ^ M : ℕ) : ℤ) + (r : ℤ) = (N : ℤ) := by exact_mod_cast h1
        linarith
      have hm_r0 : ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (r₀ : ℤ)) := by
        rcases hmod_uN with ⟨a1, ha1⟩
        rcases hNr_dvd with ⟨a2, ha2⟩
        rcases hr_dvd with ⟨a3, ha3⟩
        rcases hdu with ⟨a4, ha4⟩
        refine ⟨a1 + (u : ℤ) * a2 + (u : ℤ) * a3 + (r₀ : ℤ) * a4, ?_⟩
        nlinarith
      have hmeq : (m : ℤ) % ((2 : ℤ) ^ M) = (r₀ : ℤ) % ((2 : ℤ) ^ M) := by
        rcases hm_r0 with ⟨q, hq⟩
        have h1 : (m : ℤ) = (r₀ : ℤ) + (2 : ℤ) ^ M * q := by linarith
        rw [h1, Int.add_mul_emod_self_left]
      have hm_lt : m < 2 ^ M := Nat.mod_lt _ (Nat.two_pow_pos M)
      have h1 : (m : ℤ) % ((2 : ℤ) ^ M) = (m : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hm_lt)
      have h2 : (r₀ : ℤ) % ((2 : ℤ) ^ M) = (r₀ : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr₀_lt)
      omega
    · intro hm_eq
      have hN_r : ((2 : ℤ) ^ M) ∣ ((N : ℤ) - (r : ℤ)) := by
        rcases hmod_uN with ⟨a1, ha1⟩
        rcases hr_dvd with ⟨a3, ha3⟩
        rcases hdu with ⟨a4, ha4⟩
        rw [hm_eq] at ha1
        refine ⟨-(d * a1 + a3 + (N : ℤ) * a4), ?_⟩
        calc (N : ℤ) - (r : ℤ)
            = -(d * ((r₀ : ℤ) - (u : ℤ) * (N : ℤ)) + ((r : ℤ) - d * (r₀ : ℤ)) +
                (N : ℤ) * (d * (u : ℤ) - 1)) := by ring
          _ = (2 : ℤ) ^ M * -(d * a1 + a3 + (N : ℤ) * a4) := by rw [ha1, ha3, ha4]; ring
      have hmeq : (N : ℤ) % ((2 : ℤ) ^ M) = (r : ℤ) % ((2 : ℤ) ^ M) := by
        rcases hN_r with ⟨q, hq⟩
        have h1 : (N : ℤ) = (r : ℤ) + (2 : ℤ) ^ M * q := by linarith
        rw [h1, Int.add_mul_emod_self_left]
      have h1 : (r : ℤ) % ((2 : ℤ) ^ M) = (r : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr_lt)
      rw [h1] at hmeq
      have h2 : ((N % 2 ^ M : ℕ) : ℤ) = (N : ℤ) % ((2 : ℤ) ^ M) := by
        rw [Int.natCast_emod]; norm_cast
      omega
  rw [hmod_equiv]
  constructor
  · rintro ⟨hN_odd, hvals⟩
    have hm_odd : Odd m := by
      have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ M := dvd_pow_self 2 (by omega)
      rcases dvd_trans h2dvd hmod_uN with ⟨q, hq⟩
      rcases hu_odd with ⟨a, rfl⟩
      rcases hN_odd with ⟨b, rfl⟩
      have hmul : ((2 * a + 1 : ℕ) : ℤ) * ((2 * b + 1 : ℕ) : ℤ) =
          2 * (2 * (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ)) + 1 := by push_cast; ring
      rw [hmul] at hq
      rw [Nat.odd_iff]; omega
    have hN_oddZ : Odd (N : ℤ) := by rcases hN_odd with ⟨b, rfl⟩; exact ⟨(b : ℤ), by push_cast; ring⟩
    have hconj := genSyrVals_eq_syracuseVals_of_mod hd as.length M u (N : ℤ) m
      hu_odd hN_oddZ hm_odd hdu hmod_uN (Or.inl (by rw [hvals]; omega))
    have hsyr : syracuseVals as.length m = as := hconj.symm.trans hvals
    have hmod_m := (hr₀_iff m).mp ⟨hm_odd, hsyr⟩
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos M))] at hmod_m
  · intro hm_eq
    have hm_odd : Odd m := Nat.odd_iff.mpr (by rw [hm_eq]; exact hr₀_odd)
    have hN_odd : Odd N := by
      have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ M := dvd_pow_self 2 (by omega)
      rcases dvd_trans h2dvd hmod_uN with ⟨q, hq⟩
      rcases hu_odd with ⟨a, rfl⟩
      rcases hm_odd with ⟨b, hb⟩
      have hmul : ((2 * a + 1 : ℕ) : ℤ) * (N : ℤ) = 2 * ((a : ℤ) * (N : ℤ)) + (N : ℤ) := by push_cast; ring
      rw [hmul, hb] at hq
      push_cast at hq
      rw [Nat.odd_iff]; omega
    have hN_oddZ : Odd (N : ℤ) := by rcases hN_odd with ⟨b, rfl⟩; exact ⟨(b : ℤ), by push_cast; ring⟩
    have hsyr : syracuseVals as.length m = as := by
      have h1 : m % 2 ^ M = r₀ := by
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos M))]
        exact hm_eq
      exact ((hr₀_iff m).mpr h1).2
    have hconj := genSyrVals_eq_syracuseVals_of_mod hd as.length M u (N : ℤ) m
      hu_odd hN_oddZ hm_odd hdu hmod_uN (Or.inr (by rw [hsyr]; omega))
    exact ⟨hN_odd, hconj.trans hsyr⟩

/-- Exact `2`-adic conjugacy of `genCompOddCount d` with `compOddCount` for any odd `d`. -/
theorem genCompOddCount_eq_compOddCount_of_mod {d : ℤ} (hd : Odd d) :
    ∀ (k u : ℕ) (N : ℤ) (m : ℕ),
      Odd u →
      ((2 : ℤ) ^ k) ∣ (d * (u : ℤ) - 1) →
      ((2 : ℤ) ^ k) ∣ ((m : ℤ) - (u : ℤ) * N) →
      genCompOddCount d k N = compOddCount k m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro u N m hu hdu hmod
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k + 1) := dvd_pow_self 2 (by omega)
    have hdu_k : ((2 : ℤ) ^ k) ∣ (d * (u : ℤ) - 1) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ k)) hdu
    have hpar : (N % 2 = 0) ↔ (m % 2 = 0) := by
      rcases dvd_trans h2dvd hmod with ⟨q, hq⟩
      rcases hu with ⟨a, rfl⟩
      have hmul : ((2 * a + 1 : ℕ) : ℤ) * N = 2 * ((a : ℤ) * N) + N := by push_cast; ring
      rw [hmul] at hq
      omega
    simp only [genCompOddCount, compOddCount]
    by_cases hev : N % 2 = 0
    · have hm_ev : m % 2 = 0 := hpar.mp hev
      simp only [hev, hm_ev, ↓reduceIte]
      have hNstep : genCompStep d N = N / 2 := by unfold genCompStep; simp only [hev, ↓reduceIte]
      have hmstep : compStep m = m / 2 := compStep_even hm_ev
      rw [hNstep, hmstep]
      have hmod' : ((2 : ℤ) ^ k) ∣ (((m / 2 : ℕ) : ℤ) - (u : ℤ) * (N / 2)) := by
        rcases hmod with ⟨q, hq⟩
        rw [pow_succ'] at hq
        have h2m : 2 * ((m / 2 : ℕ) : ℤ) = (m : ℤ) := by omega
        have h2N : 2 * (N / 2) = N := by omega
        refine ⟨q, ?_⟩
        have h2eq : 2 * (((m / 2 : ℕ) : ℤ) - (u : ℤ) * (N / 2)) = 2 * ((2 : ℤ) ^ k * q) := by
          calc 2 * (((m / 2 : ℕ) : ℤ) - (u : ℤ) * (N / 2))
              = 2 * ((m / 2 : ℕ) : ℤ) - (u : ℤ) * (2 * (N / 2)) := by ring
            _ = (m : ℤ) - (u : ℤ) * N := by rw [h2m, h2N]
            _ = 2 * ((2 : ℤ) ^ k * q) := by rw [hq]; ring
        linarith
      exact congrArg (0 + ·) (ih u (N / 2) (m / 2) hu hdu_k hmod')
    · have hm_odd : m % 2 ≠ 0 := fun h => hev (hpar.mpr h)
      have hm_odd1 : m % 2 = 1 := by omega
      simp only [hev, hm_odd, ↓reduceIte]
      have hNstep : genCompStep d N = (3 * N + d) / 2 := by unfold genCompStep; simp only [hev, ↓reduceIte]
      have hmstep : compStep m = (3 * m + 1) / 2 := compStep_odd hm_odd1
      rw [hNstep, hmstep]
      have hmod' : ((2 : ℤ) ^ k) ∣ ((((3 * m + 1) / 2 : ℕ) : ℤ) - (u : ℤ) * ((3 * N + d) / 2)) := by
        rcases hmod with ⟨q1, hq1⟩
        rcases hdu with ⟨q2, hq2⟩
        rw [pow_succ'] at hq1 hq2
        have h2m : 2 * (((3 * m + 1) / 2 : ℕ) : ℤ) = 3 * (m : ℤ) + 1 := by omega
        have h2N : 2 * ((3 * N + d) / 2) = 3 * N + d := by rcases hd with ⟨r, rfl⟩; omega
        refine ⟨3 * q1 - q2, ?_⟩
        have h2eq : 2 * ((((3 * m + 1) / 2 : ℕ) : ℤ) - (u : ℤ) * ((3 * N + d) / 2)) =
            2 * ((2 : ℤ) ^ k * (3 * q1 - q2)) := by
          calc 2 * ((((3 * m + 1) / 2 : ℕ) : ℤ) - (u : ℤ) * ((3 * N + d) / 2))
              = 2 * (((3 * m + 1) / 2 : ℕ) : ℤ) - (u : ℤ) * (2 * ((3 * N + d) / 2)) := by ring
            _ = (3 * (m : ℤ) + 1) - (u : ℤ) * (3 * N + d) := by rw [h2m, h2N]
            _ = 3 * ((m : ℤ) - (u : ℤ) * N) - (d * (u : ℤ) - 1) := by ring
            _ = 3 * (2 * (2 : ℤ) ^ k * q1) - 2 * (2 : ℤ) ^ k * q2 := by rw [hq1, hq2]
            _ = 2 * ((2 : ℤ) ^ k * (3 * q1 - q2)) := by ring
        linarith
      exact congrArg (1 + ·) (ih u ((3 * N + d) / 2) ((3 * m + 1) / 2) hu hdu_k hmod')

/-- Exact `3`-adic affine identity for `genSyrIter d` modulo `3^n` (`(d, 6) = 1`). -/
theorem genSyrIter_mod_three_pow {d : ℤ} (hd : Nat.Coprime d.natAbs 6) (n : ℕ) (N : ℤ) :
    syrWalkMod n (genSyrVals d n N) 0 =
      invDModThreePow d n * (genSyrIter d n N : ZMod (3 ^ n)) := by
  set as := genSyrVals d n N
  set S := as.sum
  have haff := genSyrIter_affine_eq d n N
  have hcast : (((2 : ℤ) ^ S * genSyrIter d n N : ℤ) : ZMod (3 ^ n)) =
      (((3 : ℤ) ^ n * N + d * (syrAffineConst as : ℤ) : ℤ) : ZMod (3 ^ n)) := by
    rw [haff]
  push_cast at hcast
  have h3zero : ((3 : ZMod (3 ^ n)) ^ n) = 0 := by
    have h0 : ((3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := ZMod.natCast_self (3 ^ n)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h0; exact h0
  rw [h3zero, zero_mul, zero_add, syrAffineConst_mod_three_pow] at hcast
  have hmul := congrArg (fun z : ZMod (3 ^ n) => invDModThreePow d n * (inv2ModThreePow n ^ S * z)) hcast
  have hcancel2 : inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S = 1 := by
    rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
  have hcancelD : invDModThreePow d n * (d : ZMod (3 ^ n)) = 1 := invDModThreePow_mul hd n
  calc
    syrWalkMod n as 0
        = (invDModThreePow d n * (d : ZMod (3 ^ n))) *
            ((inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S) * syrWalkMod n as 0) := by
          rw [hcancelD, hcancel2, one_mul, one_mul]
    _ = invDModThreePow d n * (inv2ModThreePow n ^ S *
          ((d : ZMod (3 ^ n)) * ((2 : ZMod (3 ^ n)) ^ S * syrWalkMod n as 0))) := by ring
    _ = invDModThreePow d n * (inv2ModThreePow n ^ S *
          ((2 : ZMod (3 ^ n)) ^ S * (genSyrIter d n N : ZMod (3 ^ n)))) := hmul.symm
    _ = invDModThreePow d n *
          ((inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S) * (genSyrIter d n N : ZMod (3 ^ n))) := by ring
    _ = invDModThreePow d n * (genSyrIter d n N : ZMod (3 ^ n)) := by rw [hcancel2, one_mul]

/-- **Tao Lemma 2.1 for `3n + d` on `ℤ`**: for odd `N, M : ℤ` and positive `as : List ℕ`
with `Nat.Coprime d.natAbs 6`, `(genSyrVals d as.length N = as ∧ genSyrIter d as.length N = M)`
holds iff `(2 : ℤ) ^ as.sum * M = (3 : ℤ) ^ as.length * N + d * (syrAffineConst as : ℤ)`. -/
theorem gen_syracuseVals_eq_iff_affine {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {N M : ℤ} (hN : Odd N) (hM : Odd M) (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a) :
    (genSyrVals d as.length N = as ∧ genSyrIter d as.length N = M) ↔
      (2 : ℤ) ^ as.sum * M = (3 : ℤ) ^ as.length * N + d * (syrAffineConst as : ℤ) := by
  constructor
  · rintro ⟨hvals, hiter⟩
    have haff := genSyrIter_affine_eq d as.length N
    rwa [hvals, hiter] at haff
  · intro haff
    induction as generalizing N with
    | nil =>
      simp only [List.length_nil, List.sum_nil, pow_zero, one_mul, syrAffineConst,
        Nat.cast_zero, mul_zero, add_zero] at haff
      exact ⟨rfl, haff.symm⟩
    | cons a rest ih =>
      simp only [List.length_cons, List.sum_cons, pow_add, pow_succ, syrAffineConst,
        Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at haff
      have ha1 : 1 ≤ a := hpos a (by simp)
      have hrest_pos : ∀ b ∈ rest, 1 ≤ b := fun b hb => hpos b (by simp [hb])
      have h3N_eq : (3 : ℤ) ^ rest.length * (3 * N + d) =
          (2 : ℤ) ^ a * ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)) := by
        linarith
      -- Since `3^rest.length` is odd and `2^a * (...)` equals `3^rest.length * (3N + d)`,
      -- check whether `(2^rest.sum * M - d * syrAffineConst rest)` is odd!
      have h3odd : ((3 : ℤ) ^ rest.length) % 2 = 1 := by
        clear haff h3N_eq
        induction rest.length with
        | zero => rfl
        | succ r ihr => rw [pow_succ, Int.mul_emod, ihr]; decide
      have hrhs_odd : ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)) % 2 ≠ 0 := by
        cases rest with
        | nil =>
          simp only [List.sum_nil, pow_zero, one_mul, syrAffineConst, Nat.cast_zero, mul_zero, sub_zero]
          rcases hM with ⟨r, rfl⟩; omega
        | cons b rest' =>
          have hsum_pos : 1 ≤ (b :: rest').sum := by
            have := hrest_pos b (by simp); simp only [List.sum_cons]; omega
          have h2div : (2 : ℤ) ∣ (2 : ℤ) ^ (b :: rest').sum := dvd_pow_self 2 (by omega)
          have hsyr_odd : syrAffineConst (b :: rest') % 2 = 1 :=
            syrAffineConst_odd (List.cons_ne_nil _ _) hrest_pos
          rcases h2div with ⟨q, hq⟩
          rcases odd_of_coprime_six hd with ⟨rd, hrd⟩
          rw [hq, hrd]
          have h1 : 2 * q * M - (2 * rd + 1) * (syrAffineConst (b :: rest') : ℤ) =
              2 * (q * M - rd * (syrAffineConst (b :: rest') : ℤ)) - (syrAffineConst (b :: rest') : ℤ) := by ring
          rw [h1]; omega
      have ha_eq : genSyrVal d N = a := by
        have hmul_syr := genSyrVal_mul_genSyrStep d N
        have hstep_odd := genSyrStep_odd hd N
        have heq_abs : 2 ^ genSyrVal d N * (3 ^ rest.length * (genSyrStep d N).natAbs) =
            2 ^ a * ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)).natAbs := by
          have h1 : (2 : ℤ) ^ genSyrVal d N * ((3 : ℤ) ^ rest.length * genSyrStep d N) =
              (2 : ℤ) ^ a * ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)) := by
            calc (2 : ℤ) ^ genSyrVal d N * ((3 : ℤ) ^ rest.length * genSyrStep d N)
                = (3 : ℤ) ^ rest.length * ((2 : ℤ) ^ genSyrVal d N * genSyrStep d N) := by ring
              _ = (3 : ℤ) ^ rest.length * (3 * N + d) := by rw [hmul_syr]
              _ = (2 : ℤ) ^ a * ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)) := h3N_eq
          have h2 := congrArg Int.natAbs h1
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
            Int.natAbs_pow] at h2
          simpa using h2
        have hodd1 : (3 ^ rest.length * (genSyrStep d N).natAbs) % 2 = 1 := by
          have h1 : 3 ^ rest.length % 2 = 1 := by
            have : ((3 ^ rest.length : ℕ) : ℤ) % 2 = 1 := by push_cast; exact h3odd
            omega
          have h2 : (genSyrStep d N).natAbs % 2 = 1 := by rcases hstep_odd with ⟨r, hr⟩; omega
          rw [Nat.mul_mod, h1, h2]
        have hodd2 : ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)).natAbs % 2 = 1 := by omega
        have htv : ∀ (k x : ℕ), x % 2 = 1 → twoVal (2 ^ k * x) = k := by
          intro k x hx
          induction k with
          | zero => simpa using twoVal_odd hx
          | succ k ihk =>
            have hxpos : 0 < x := by omega
            have hne : 2 ^ (k + 1) * x ≠ 0 := by positivity
            have hev : (2 ^ (k + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
            rw [twoVal_even hne hev, show 2 ^ (k + 1) * x / 2 = 2 ^ k * x by
              rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega), ihk]
        have htv1 := congrArg twoVal heq_abs
        rw [htv _ _ hodd1, htv _ _ hodd2] at htv1
        exact htv1
      have haff_next : (2 : ℤ) ^ rest.sum * M =
          (3 : ℤ) ^ rest.length * genSyrStep d N + d * (syrAffineConst rest : ℤ) := by
        have hmul_syr := genSyrVal_mul_genSyrStep d N
        rw [ha_eq] at hmul_syr
        have h1 : (2 : ℤ) ^ a * ((3 : ℤ) ^ rest.length * genSyrStep d N) =
            (2 : ℤ) ^ a * ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)) := by
          calc (2 : ℤ) ^ a * ((3 : ℤ) ^ rest.length * genSyrStep d N)
              = (3 : ℤ) ^ rest.length * ((2 : ℤ) ^ a * genSyrStep d N) := by ring
            _ = (3 : ℤ) ^ rest.length * (3 * N + d) := by rw [hmul_syr]
            _ = (2 : ℤ) ^ a * ((2 : ℤ) ^ rest.sum * M - d * (syrAffineConst rest : ℤ)) := h3N_eq
        have h2 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a ≠ 0) h1
        linarith
      rcases ih (genSyrStep_odd hd N) hrest_pos haff_next with ⟨hvals_r, hiter_r⟩
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, genSyrVals, ha_eq, hvals_r]
      · simp only [List.length_cons, genSyrIter_succ, hiter_r]

/-! ### 4A.2 Power-Saving Korec Base Case at `θ₀ = 49/50` for Every Odd `d ≠ 0` -/

private theorem genComp_telescoping_bound {d : ℤ} (hd : Odd d) :
    ∀ (k : ℕ) (n : ℤ) (L0 : ℕ),
      (∀ i < k, L0 ≤ (genCompIter d i n).natAbs) →
      2 ^ k * L0 ^ genCompOddCount d k n * (genCompIter d k n).natAbs ≤
        (3 * L0 + d.natAbs) ^ genCompOddCount d k n * n.natAbs := by
  intro k
  induction k with
  | zero => intro n L0 _; simp [genCompOddCount]
  | succ k ih =>
    intro n L0 hL0
    have hL0_rest : ∀ i < k, L0 ≤ (genCompIter d i (genCompStep d n)).natAbs := by
      intro i hi
      rw [← genCompIter_succ]
      exact hL0 (i + 1) (by omega)
    have hih := ih (genCompStep d n) L0 hL0_rest
    rw [genCompIter_succ, genCompOddCount]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hstep : 2 * (genCompStep d n).natAbs = n.natAbs := by
        have h1 : genCompStep d n = n / 2 := by unfold genCompStep; simp only [hev, ↓reduceIte]
        rw [h1]; omega
      calc
        2 ^ (k + 1) * L0 ^ genCompOddCount d k (genCompStep d n) *
            (genCompIter d k (genCompStep d n)).natAbs
            = 2 * (2 ^ k * L0 ^ genCompOddCount d k (genCompStep d n) *
                (genCompIter d k (genCompStep d n)).natAbs) := by rw [pow_succ']; ring
        _ ≤ 2 * ((3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) *
              (genCompStep d n).natAbs) := Nat.mul_le_mul_left 2 hih
        _ = (3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) *
              (2 * (genCompStep d n).natAbs) := by ring
        _ = (3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) * n.natAbs := by rw [hstep]
    · simp only [hev, ↓reduceIte]
      have hstep_le : 2 * L0 * (genCompStep d n).natAbs ≤ (3 * L0 + d.natAbs) * n.natAbs := by
        have h1 : 2 * (genCompStep d n).natAbs = (3 * n + d).natAbs := by
          have h2 : genCompStep d n = (3 * n + d) / 2 := by
            unfold genCompStep; simp only [hev, ↓reduceIte]
          rcases hd with ⟨r, rfl⟩
          have h3 : 2 * genCompStep (2 * r + 1) n = 3 * n + (2 * r + 1) := by rw [h2]; omega
          have h4 := congrArg Int.natAbs h3
          rw [Int.natAbs_mul] at h4
          exact h4
        have htri : (3 * n + d).natAbs ≤ 3 * n.natAbs + d.natAbs := by
          calc (3 * n + d).natAbs ≤ (3 * n).natAbs + d.natAbs := Int.natAbs_add_le _ _
            _ = 3 * n.natAbs + d.natAbs := by rw [Int.natAbs_mul]; rfl
        have hL0_n : L0 ≤ n.natAbs := hL0 0 (by omega)
        calc
          2 * L0 * (genCompStep d n).natAbs
              = L0 * (2 * (genCompStep d n).natAbs) := by ring
          _ ≤ L0 * (3 * n.natAbs + d.natAbs) := Nat.mul_le_mul_left L0 (by omega)
          _ = 3 * L0 * n.natAbs + L0 * d.natAbs := by ring
          _ ≤ 3 * L0 * n.natAbs + n.natAbs * d.natAbs :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hL0_n) _
          _ = (3 * L0 + d.natAbs) * n.natAbs := by ring
      rw [pow_succ', pow_add, pow_one, pow_add, pow_one]
      calc
        2 * 2 ^ k * (L0 * L0 ^ genCompOddCount d k (genCompStep d n)) *
            (genCompIter d k (genCompStep d n)).natAbs
            = (2 * L0) * (2 ^ k * L0 ^ genCompOddCount d k (genCompStep d n) *
                (genCompIter d k (genCompStep d n)).natAbs) := by ring
        _ ≤ (2 * L0) * ((3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) *
              (genCompStep d n).natAbs) := Nat.mul_le_mul_left _ hih
        _ = (3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) *
              (2 * L0 * (genCompStep d n).natAbs) := by ring
        _ ≤ (3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) *
              ((3 * L0 + d.natAbs) * n.natAbs) := Nat.mul_le_mul_left _ hstep_le
        _ = (3 * L0 + d.natAbs) * (3 * L0 + d.natAbs) ^ genCompOddCount d k (genCompStep d n) *
              n.natAbs := by ring

private theorem three_mul_add_D_pow_le {L0 D m : ℕ} (hL0 : 0 < L0) (hDm : D * m ≤ L0) :
    (3 * L0 + D) ^ m ≤ 2 * (3 * L0) ^ m := by
  have hL0R : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hL0
  have h3L_pos : (0 : ℝ) < 3 * (L0 : ℝ) := by positivity
  have hdiv : ((3 * L0 + D : ℕ) : ℝ) / (3 * (L0 : ℝ)) = 1 + (D : ℝ) / (3 * (L0 : ℝ)) := by
    push_cast; field_simp [ne_of_gt hL0R]
  have hexp : (1 + (D : ℝ) / (3 * (L0 : ℝ))) ^ m ≤ Real.exp ((m : ℝ) * ((D : ℝ) / (3 * (L0 : ℝ)))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((D : ℝ) / (3 * (L0 : ℝ)))]) m
  have harg : (m : ℝ) * ((D : ℝ) / (3 * (L0 : ℝ))) ≤ 1 / 3 := by
    have hDmR : (D : ℝ) * (m : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hDm
    rw [mul_div_assoc', div_le_div_iff₀ h3L_pos (by norm_num)]
    linarith
  have he13 : Real.exp (1 / 3 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_contra hgt; push Not at hgt
    have h3 : (2 : ℝ) ^ 3 < Real.exp (1 / 3 : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    norm_num at h3; linarith
  have hpowR : (((3 * L0 + D : ℕ) : ℝ) / (3 * (L0 : ℝ))) ^ m ≤ 2 := by
    rw [hdiv]; exact le_trans hexp (le_trans (Real.exp_le_exp.mpr harg) he13)
  rw [div_pow, div_le_iff₀ (by positivity)] at hpowR
  exact_mod_cast (by simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hpowR :
    ((3 * L0 + D) ^ m : ℝ) ≤ (2 * (3 * L0) ^ m : ℝ))

private theorem gen_rhoHalf_lt_966 : rhoHalf < (966 / 1000 : ℝ) := by
  unfold rhoHalf
  rw [div_lt_iff₀ (by positivity)]
  have hsqrt3 : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < (17321 / 10000 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hsqrt2 : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : (14142 / 10000 : ℝ) ^ 2 < 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  nlinarith only [hsqrt3, hsqrt2]

private theorem gen_two_rpow_inv75_mul_rhoHalf_lt :
    (2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf < (98 / 100 : ℝ) := by
  have hrho_pos : 0 < rhoHalf := rhoHalf_pos
  have hpow75 : ((2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf) ^ (75 : ℕ) < ((98 / 100 : ℝ)) ^ (75 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 75 : ℝ)) 75, ← Real.rpow_mul (by norm_num),
      show (1 / 75 : ℝ) * (75 : ℕ) = 1 by norm_num, Real.rpow_one]
    have h2 : rhoHalf ^ (75 : ℕ) < (966 / 1000 : ℝ) ^ (75 : ℕ) :=
      pow_lt_pow_left₀ gen_rhoHalf_lt_966 (le_of_lt hrho_pos) (by decide)
    have h3 : (2 : ℝ) * (966 / 1000 : ℝ) ^ (75 : ℕ) < (98 / 100 : ℝ) ^ (75 : ℕ) := by norm_num
    linarith
  by_contra hge; push Not at hge
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 98 / 100) hge 75
  linarith

/-- **Power-Saving Korec Base Case at `θ₀ = 49/50` for Every Odd `d ≠ 0`**:
there exists `C₀ > 0` such that for all `X ≥ 1`,
`#{n ∈ [1, X] | (n : ℝ)^(49/50) ≤ (genCollatzMinAbs d n : ℝ)} ≤ C₀ * X^(49/50)`. -/
theorem gen_korec_power_saving_49_50 {d : ℤ} (hd : Odd d) (hd0 : d ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤
        C₀ * (X : ℝ) ^ ((49 : ℝ) / 50) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set D : ℕ := d.natAbs
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hd0
  set Xmin : ℕ := max (2 ^ 100) ((4 * D + 4) ^ 4)
  have hbig : ∀ X : ℕ, Xmin ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤
        7 * (X : ℝ) ^ ((49 : ℝ) / 50) := by
    intro X hX
    have hX_2100 : 2 ^ 100 ≤ X := le_trans (le_max_left _ _) hX
    have hX_D4 : (4 * D + 4) ^ 4 ≤ X := le_trans (le_max_right _ _) hX
    have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow 100 2 (by decide)) hX_2100
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    set L : ℝ := Real.log (X : ℝ) / Real.log 2
    have hL_ge100 : (100 : ℝ) ≤ L := by
      have h1 : ((2 ^ 100 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_2100
      have hlog := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      dsimp only [L]
      exact (le_div_iff₀ hlog2_pos).mpr (by push_cast at hlog; linarith)
    set k : ℕ := ⌊(3 / 4 : ℝ) * L⌋₊
    have hk_le : (k : ℝ) ≤ (3 / 4 : ℝ) * L := Nat.floor_le (by linarith)
    have hk_gt : (3 / 4 : ℝ) * L - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((3 / 4 : ℝ) * L); linarith
    have hk_ge74 : 74 ≤ k := by exact_mod_cast (by linarith : (74 : ℝ) ≤ (k : ℝ))
    have h2k_le_X34 : ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have hlhs : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hrhs : (X : ℝ) ^ ((3 : ℝ) / 4) = Real.exp (((3 / 4 : ℝ) * L) * Real.log 2) := by
        rw [Real.rpow_def_of_pos hX_pos]; congr 1; dsimp only [L]; field_simp [ne_of_gt hlog2_pos]
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog2_pos))
    have hX_le_2k : (X : ℝ) ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) * ((k : ℝ) + 1)) := by
      have hlhs : (X : ℝ) = Real.exp (L * Real.log 2) := by
        dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log hX_pos]
      have hrhs : (2 : ℝ) ^ ((4 / 3 : ℝ) * ((k : ℝ) + 1)) =
          Real.exp (((4 / 3 : ℝ) * ((k : ℝ) + 1)) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos))
    have hX150_le : (X : ℝ) ^ ((1 : ℝ) / 50) ≤ 2 * (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow (le_of_lt hX_pos) hX_le_2k (by norm_num : (0 : ℝ) ≤ 1 / 50)
      rw [← Real.rpow_mul (by norm_num),
        show (4 / 3 : ℝ) * ((k : ℝ) + 1) * (1 / 50 : ℝ) = (2 / 75 : ℝ) + (2 / 75 : ℝ) * (k : ℝ) by ring,
        Real.rpow_add (by norm_num)] at h1
      have h2_75 : (2 : ℝ) ^ (2 / 75 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 75 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by positivity
      nlinarith only [h1, h2_75, hnn]
    rcases exists_odd_inv_mod_two_pow hd k (by omega) with ⟨u, hu_lt, hu_odd, hdu⟩
    let Bbad : Finset (Fin (2 ^ k)) :=
      (Finset.univ : Finset (Fin (2 ^ k))).filter
        (fun r => (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) ≤
          Real.sqrt ((3 : ℝ) ^ compOddCount k ((u * r.1) % 2 ^ k) / (2 : ℝ) ^ k))
    set Xcut : ℕ := ⌊(X : ℝ) ^ ((49 : ℝ) / 50)⌋₊
    have hsub :
        (Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ)) ⊆
          Finset.Icc 1 Xcut ∪
          (Finset.Icc 1 X).filter (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_union]
      by_cases hsm : n ≤ Xcut
      · left; exact Finset.mem_Icc.mpr ⟨hn.1.1, hsm⟩
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ?_⟩
        simp only [Bbad, Finset.mem_filter, Finset.mem_univ, true_and]
        have hodd_cnt_eq : compOddCount k ((u * (n % 2 ^ k)) % 2 ^ k) = genCompOddCount d k (n : ℤ) := by
          have hmod_un : ((2 : ℤ) ^ k) ∣ ((((u * (n % 2 ^ k)) % 2 ^ k : ℕ) : ℤ) - (u : ℤ) * (n : ℤ)) := by
            have h1 : (u * (n % 2 ^ k)) % 2 ^ k = (u * n) % 2 ^ k := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            rw [h1]
            have h2 := Nat.div_add_mod (u * n) (2 ^ k)
            refine ⟨-((u * n / 2 ^ k : ℕ) : ℤ), ?_⟩
            have hZ : (2 : ℤ) ^ k * ((u * n / 2 ^ k : ℕ) : ℤ) + ((u * n % 2 ^ k : ℕ) : ℤ) =
                (u : ℤ) * (n : ℤ) := by exact_mod_cast h2
            linarith
          exact (genCompOddCount_eq_compOddCount_of_mod hd k u (n : ℤ) _ hu_odd hdu hmod_un).symm
        rw [hodd_cnt_eq]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1.1
        have hn_gt_cut : (X : ℝ) ^ ((49 : ℝ) / 50) < (n : ℝ) := by
          have h1 : Xcut + 1 ≤ n := by omega
          have h2 : (X : ℝ) ^ ((49 : ℝ) / 50) < (Xcut : ℝ) + 1 := Nat.lt_floor_add_one _
          have h3 : ((Xcut : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        set L0 : ℕ := ⌊(n : ℝ) ^ ((49 : ℝ) / 50)⌋₊
        have hL0_le : ∀ i < k, L0 ≤ (genCompIter d i (n : ℤ)).natAbs := fun i _ =>
          le_trans (Nat.floor_le_of_le hn.2) (genCollatzMinAbs_le_genCompIter hd i (n : ℤ))
        have hDk_le_L0 : D * k ≤ L0 := by
          have hn49 : (X : ℝ) ^ ((2401 : ℝ) / 2500) < (n : ℝ) ^ ((49 : ℝ) / 50) := by
            have h1 := Real.rpow_lt_rpow (by positivity) hn_gt_cut (by norm_num : (0 : ℝ) < 49 / 50)
            rw [← Real.rpow_mul (le_of_lt hX_pos),
              show (49 / 50 : ℝ) * (49 / 50 : ℝ) = 2401 / 2500 by norm_num] at h1
            exact h1
          have hD_le_X14 : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 4 := by
            have h1 : (4 * (D : ℝ)) ^ 4 ≤ (X : ℝ) := by
              have : (4 * D) ^ 4 ≤ (4 * D + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
              exact_mod_cast le_trans this hX_D4
            have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast (4 * (D : ℝ)) 4, ← Real.rpow_mul (by positivity),
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
            linarith
          have hk_le_X12 : (k : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
            have hlogX : Real.log (X : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
              have h1 := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log (X : ℝ))
              rw [mul_comm, ← Real.rpow_def_of_pos hX_pos] at h1; linarith
            have hL_le : L ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
              dsimp only [L]
              have h1 : Real.log (X : ℝ) / Real.log 2 ≤ Real.log (X : ℝ) / (69 / 100 : ℝ) :=
                div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hX1)) (by norm_num)
                  (le_of_lt log_two_gt_069)
              have h2 : Real.log (X : ℝ) / (69 / 100 : ℝ) ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) / (69 / 100 : ℝ) :=
                div_le_div_of_nonneg_right hlogX (by norm_num)
              have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by positivity
              linarith only [h1, h2, hnn]
            linarith only [hk_le, hL_le, show (0 : ℝ) ≤ L by linarith]
          have hDk_le_X34 : (D : ℝ) * (k : ℝ) + 1 ≤ (X : ℝ) ^ ((2401 : ℝ) / 2500) := by
            have hmul : (D : ℝ) * (k : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
              calc (D : ℝ) * (k : ℝ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 4) * (4 * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
                    mul_le_mul hD_le_X14 hk_le_X12 (by positivity) (by positivity)
                _ = (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
                _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; congr 1; norm_num
            have hX34_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
            have hXgap : (2 : ℝ) ≤ (X : ℝ) ^ ((526 : ℝ) / 2500) := by
              have h1 : ((2 ^ 100 : ℕ) : ℝ) ^ ((526 : ℝ) / 2500) ≤ (X : ℝ) ^ ((526 : ℝ) / 2500) :=
                Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX_2100) (by norm_num)
              have h2 : (2 : ℝ) ≤ ((2 ^ 100 : ℕ) : ℝ) ^ ((526 : ℝ) / 2500) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 100,
                  ← Real.rpow_mul (by norm_num)]
                calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                  _ ≤ (2 : ℝ) ^ (((100 : ℕ) : ℝ) * ((526 : ℝ) / 2500)) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; norm_num)
              exact le_trans h2 h1
            have hprod : (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((526 : ℝ) / 2500) =
                (X : ℝ) ^ ((2401 : ℝ) / 2500) := by
              rw [← Real.rpow_add hX_pos]; congr 1; norm_num
            have h2X34 : 2 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((2401 : ℝ) / 2500) := by
              rw [← hprod]; nlinarith only [hXgap, hX34_ge1]
            linarith only [hmul, hX34_ge1, h2X34]
          have hlt : ((D * k : ℕ) : ℝ) < (L0 : ℝ) + 1 := by
            push_cast; linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((49 : ℝ) / 50))]
          have hnat : D * k < L0 + 1 := by exact_mod_cast hlt
          omega
        set m := genCompOddCount d k (n : ℤ)
        have hcnt_le : ∀ (r : ℕ) (z : ℤ), genCompOddCount d r z ≤ r := by
          intro r; induction r with
          | zero => intro z; simp [genCompOddCount]
          | succ r ihr =>
            intro z; simp only [genCompOddCount]
            have := ihr (genCompStep d z)
            split_ifs <;> omega
        have hm_le_k : m ≤ k := hcnt_le k (n : ℤ)
        have hDm_le_L0 : D * m ≤ L0 := le_trans (Nat.mul_le_mul_left D hm_le_k) hDk_le_L0
        have hL0_pos : 0 < L0 := by nlinarith
        have htele := genComp_telescoping_bound hd k (n : ℤ) L0 hL0_le
        have hbern := three_mul_add_D_pow_le hL0_pos hDm_le_L0
        have hlin : 2 ^ k * (genCompIter d k (n : ℤ)).natAbs ≤ 2 * 3 ^ m * n := by
          have h1 : (2 ^ k * (genCompIter d k (n : ℤ)).natAbs) * L0 ^ m ≤ (2 * 3 ^ m * n) * L0 ^ m := by
            calc
              (2 ^ k * (genCompIter d k (n : ℤ)).natAbs) * L0 ^ m
                  = 2 ^ k * L0 ^ m * (genCompIter d k (n : ℤ)).natAbs := by ring
              _ ≤ (3 * L0 + D) ^ m * (n : ℤ).natAbs := htele
              _ ≤ (2 * (3 * L0) ^ m) * n := by
                  simpa using Nat.mul_le_mul_right n hbern
              _ = (2 * 3 ^ m * n) * L0 ^ m := by rw [mul_pow]; ring
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hL0_pos)
        have hlinR : (2 : ℝ) ^ k * ((genCompIter d k (n : ℤ)).natAbs : ℝ) ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) := by
          exact_mod_cast hlin
        have hcomp_ge : (n : ℝ) ^ ((49 : ℝ) / 50) ≤ ((genCompIter d k (n : ℤ)).natAbs : ℝ) :=
          le_trans hn.2 (Nat.cast_le.mpr (genCollatzMinAbs_le_genCompIter hd k (n : ℤ)))
        have h2k_le : (2 : ℝ) ^ k * (n : ℝ) ^ ((49 : ℝ) / 50) ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hcomp_ge (by positivity)) hlinR
        have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 50) * (n : ℝ) ^ ((49 : ℝ) / 50) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h2k_le2 : (2 : ℝ) ^ k ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) ^ ((1 : ℝ) / 50) := by
          have hpos : (0 : ℝ) < (n : ℝ) ^ ((49 : ℝ) / 50) := by positivity
          have h1 : (2 : ℝ) ^ k * (n : ℝ) ^ ((49 : ℝ) / 50) ≤
              (2 * (3 : ℝ) ^ m * (n : ℝ) ^ ((1 : ℝ) / 50)) * (n : ℝ) ^ ((49 : ℝ) / 50) := by
            calc (2 : ℝ) ^ k * (n : ℝ) ^ ((49 : ℝ) / 50) ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) := h2k_le
              _ = 2 * (3 : ℝ) ^ m * ((n : ℝ) ^ ((1 : ℝ) / 50) * (n : ℝ) ^ ((49 : ℝ) / 50)) := by rw [← hn_split]
              _ = (2 * (3 : ℝ) ^ m * (n : ℝ) ^ ((1 : ℝ) / 50)) * (n : ℝ) ^ ((49 : ℝ) / 50) := by ring
          exact le_of_mul_le_mul_right h1 hpos
        have hn150_le : (n : ℝ) ^ ((1 : ℝ) / 50) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) :=
          Real.rpow_le_rpow (le_of_lt hn_pos) (Nat.cast_le.mpr hn.1.2) (by norm_num)
        have h2k_le3 : (2 : ℝ) ^ k ≤ 4 * (3 : ℝ) ^ m * (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left (le_trans hn150_le hX150_le) (by positivity : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ m)
          linarith only [h2k_le2, h1]
        have hdiv_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ)) ≤ (3 : ℝ) ^ m / (2 : ℝ) ^ k := by
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by positivity
          rw [le_div_iff₀ h2k_pos,
            show -(2 / 75 : ℝ) * (k : ℝ) = -((2 / 75 : ℝ) * (k : ℝ)) by ring, Real.rpow_neg (by norm_num)]
          have hmul := mul_le_mul_of_nonneg_right h2k_le3
            (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)))⁻¹)
          have hrhs_simp : 4 * (3 : ℝ) ^ m * (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) *
              ((1 / 4 : ℝ) * ((2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)))⁻¹) = (3 : ℝ) ^ m := by
            field_simp [ne_of_gt h2e_pos]
          linarith only [hmul, hrhs_simp]
        have hsq := Real.sqrt_le_sqrt hdiv_ge
        have hlhs_sq : Real.sqrt ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ))) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) := by
          have hsq_eq : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ)) =
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) 2,
              ← Real.rpow_mul (by norm_num)]
            congr 1; norm_num; congr 1; push_cast; ring
          rw [hsq_eq, Real.sqrt_sq (by positivity)]
        rwa [hlhs_sq] at hsq
    -- Bijection `r ↦ (u * r) % 2^k` on `Fin (2^k)` gives the exact same `L^(1/2)` moment as `3n + 1`!
    have hbij_u : Function.Bijective (fun r : Fin (2 ^ k) =>
        (⟨(u * r.1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k))) := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro a b hab
      have hval : (u * a.1) % 2 ^ k = (u * b.1) % 2 ^ k := congrArg Fin.val hab
      have hdvd_uab : ((2 : ℤ) ^ k) ∣ ((u : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ))) := by
        have h1 : (((u * a.1 : ℕ) : ℤ)) ≡ (((u * b.1 : ℕ) : ℤ)) [ZMOD ((2 ^ k : ℕ) : ℤ)] := by
          rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, hval]
        rcases Int.ModEq.dvd h1.symm with ⟨q, hq⟩
        exact ⟨q, by push_cast at hq ⊢; linarith⟩
      have hdvd_ab : ((2 : ℤ) ^ k) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) := by
        rcases hdvd_uab with ⟨q1, hq1⟩
        rcases hdu with ⟨q2, hq2⟩
        refine ⟨d * q1 - ((a.1 : ℤ) - (b.1 : ℤ)) * q2, ?_⟩
        calc (a.1 : ℤ) - (b.1 : ℤ)
            = d * ((u : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ))) - ((a.1 : ℤ) - (b.1 : ℤ)) * (d * (u : ℤ) - 1) := by ring
          _ = d * ((2 : ℤ) ^ k * q1) - ((a.1 : ℤ) - (b.1 : ℤ)) * ((2 : ℤ) ^ k * q2) := by rw [hq1, hq2]
          _ = (2 : ℤ) ^ k * (d * q1 - ((a.1 : ℤ) - (b.1 : ℤ)) * q2) := by ring
      have hmeq : (a.1 : ℤ) % ((2 : ℤ) ^ k) = (b.1 : ℤ) % ((2 : ℤ) ^ k) := by
        rcases hdvd_ab with ⟨q, hq⟩
        have h1 : (a.1 : ℤ) = (b.1 : ℤ) + (2 : ℤ) ^ k * q := by linarith
        rw [h1, Int.add_mul_emod_self_left]
      have ha_lt : (a.1 : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast a.isLt
      have hb_lt : (b.1 : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast b.isLt
      rw [Int.emod_eq_of_lt (by positivity) ha_lt, Int.emod_eq_of_lt (by positivity) hb_lt] at hmeq
      exact Fin.ext (by omega)
    have hBbad_ratio : (Bbad.card : ℝ) / (2 : ℝ) ^ k ≤ 2 * (98 / 100 : ℝ) ^ k := by
      have hmom := compOddCount_Lhalf_moment k
      have hsum_eq : ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k ((u * r.1) % 2 ^ k) / (2 : ℝ) ^ k) =
          ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) :=
        Fintype.sum_bijective (fun r : Fin (2 ^ k) =>
          (⟨(u * r.1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k))) hbij_u _ _ (fun _ => rfl)
      have hmarkov : (Bbad.card : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) ≤
          ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) := by
        rw [← hsum_eq]
        calc
          (Bbad.card : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)))
              = ∑ _r ∈ Bbad, (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ Bbad, Real.sqrt ((3 : ℝ) ^ compOddCount k ((u * r.1) % 2 ^ k) / (2 : ℝ) ^ k) :=
                Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
          _ ≤ ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k ((u * r.1) % 2 ^ k) / (2 : ℝ) ^ k) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.sqrt_nonneg _)
      have hdiv2k : (Bbad.card : ℝ) / (2 : ℝ) ^ k * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) ≤
          rhoHalf ^ k := by
        have h1 := div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
        rw [hmom] at h1
        have hrew2 : (Bbad.card : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) / (2 : ℝ) ^ k =
            (Bbad.card : ℝ) / (2 : ℝ) ^ k * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) := by ring
        linarith
      have h2k_pow : ((2 : ℝ) ^ (1 / 75 : ℝ)) ^ k = (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hdiv2k (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)))
      have hlhs_simp : (Bbad.card : ℝ) / (2 : ℝ) ^ k * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) *
          (2 * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ))) = (Bbad.card : ℝ) / (2 : ℝ) ^ k := by
        have hcancel : (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        calc _ = (Bbad.card : ℝ) / (2 : ℝ) ^ k *
              ((2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ))) := by ring
          _ = (Bbad.card : ℝ) / (2 : ℝ) ^ k := by rw [hcancel, mul_one]
      have hrhs_le : rhoHalf ^ k * (2 * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ))) ≤ 2 * (98 / 100 : ℝ) ^ k := by
        rw [← h2k_pow]
        have hrew : rhoHalf ^ k * (2 * ((2 : ℝ) ^ (1 / 75 : ℝ)) ^ k) =
            2 * ((2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf) ^ k := by rw [mul_pow]; ring
        rw [hrew]
        have hnn : 0 ≤ (2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf := mul_nonneg (by positivity) (le_of_lt rhoHalf_pos)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (le_of_lt gen_two_rpow_inv75_mul_rhoHalf_lt) k)
          (by norm_num)
      linarith
    -- Count integers in `[1, X]` landing in `Bbad`.
    have hcount_Bbad :
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad)).card : ℝ) ≤
          (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k + 1) := by
      have hcard_per_r : ∀ r ∈ Bbad,
          (((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)).card : ℝ) ≤
            (X : ℝ) / (2 : ℝ) ^ k + 1 := by
        intro r _
        have hnat : ((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)).card ≤ X / 2 ^ k + 1 := by
          have hinj : Set.InjOn (fun n : ℕ => n / 2 ^ k)
              (((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)) : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : a % 2 ^ k = r.1 := (Finset.mem_filter.mp ha).2
            have hb' : b % 2 ^ k = r.1 := (Finset.mem_filter.mp hb).2
            have hda := Nat.div_add_mod a (2 ^ k)
            have hdb := Nat.div_add_mod b (2 ^ k)
            rw [hab, ha'] at hda; rw [hb'] at hdb
            linarith
          have hmaps : Set.MapsTo (fun n : ℕ => n / 2 ^ k)
              (((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)) : Set ℕ)
              ((Finset.range (X / 2 ^ k + 1)) : Set ℕ) := by
            intro n hn
            have hn_le : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn_le))
          have hle := Finset.card_le_card_of_injOn (fun n : ℕ => n / 2 ^ k) hmaps hinj
          simpa using hle
        have hR : (((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)).card : ℝ) ≤
            ((X / 2 ^ k : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        have hdiv : ((X / 2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ k := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X (2 ^ k)
        linarith
      have hbi : (Finset.Icc 1 X).filter
          (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad) =
          Bbad.biUnion (fun r => (Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hI, hmem⟩; exact ⟨⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, hmem, hI, rfl⟩
        · rintro ⟨r, hr, hI, hmod⟩
          exact ⟨hI, by convert hr using 1; exact Fin.ext hmod⟩
      have hcard_le : ((Finset.Icc 1 X).filter
          (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad)).card ≤
          ∑ r ∈ Bbad, ((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)).card := by
        rw [hbi]; exact Finset.card_biUnion_le
      calc (((Finset.Icc 1 X).filter
              (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad)).card : ℝ)
          ≤ ∑ r ∈ Bbad, (((Finset.Icc 1 X).filter (fun n : ℕ => n % 2 ^ k = r.1)).card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ _r ∈ Bbad, ((X : ℝ) / (2 : ℝ) ^ k + 1) := Finset.sum_le_sum hcard_per_r
        _ = (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h98_le : (98 / 100 : ℝ) ^ k ≤ 2 * (X : ℝ) ^ (-(1 / 50 : ℝ)) := by
      have hlog98 : Real.log (98 / 100 : ℝ) ≤ -(2 / 100 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 98 / 100); linarith
      have hlog_lhs : Real.log ((98 / 100 : ℝ) ^ k) ≤ -(2 / 100 : ℝ) * (k : ℝ) := by
        rw [Real.log_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog_rhs : Real.log (2 * (X : ℝ) ^ (-(1 / 50 : ℝ))) =
          Real.log 2 - (1 / 50 : ℝ) * (L * Real.log 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX_pos]
        dsimp only [L]; field_simp [ne_of_gt hlog2_pos]; ring
      have hcmp : -(2 / 100 : ℝ) * (k : ℝ) ≤ Real.log 2 - (1 / 50 : ℝ) * (L * Real.log 2) := by
        have h2hi := log_two_lt_070
        have h2lo := log_two_gt_069
        nlinarith only [hk_gt, hL_ge100, h2hi, h2lo]
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp (by linarith)
    have hcard_union :
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤
          (Xcut : ℝ) + (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k + 1) := by
      have h1 : ((Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card ≤
          (Finset.Icc 1 Xcut).card +
          ((Finset.Icc 1 X).filter (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad)).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      have h1R : (((Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤
          (Xcut : ℝ) + (((Finset.Icc 1 X).filter
            (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad)).card : ℝ) := by
        exact_mod_cast h1
      linarith
    have hXcut_le : (Xcut : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := Nat.floor_le (by positivity)
    have hBbad_le2k : (Bbad.card : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : Bbad.card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    have h2k_le_X49 : (2 : ℝ) ^ k ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := by
      have h1 : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      have h2 : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      linarith
    have hterm_main : (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k) ≤ 4 * (X : ℝ) ^ ((49 : ℝ) / 50) := by
      have hrew : (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k) = ((Bbad.card : ℝ) / (2 : ℝ) ^ k) * (X : ℝ) := by ring
      rw [hrew]
      have h1 : (Bbad.card : ℝ) / (2 : ℝ) ^ k ≤ 4 * (X : ℝ) ^ (-(1 / 50 : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hX_pos)
      have h3 : 4 * (X : ℝ) ^ (-(1 / 50 : ℝ)) * (X : ℝ) = 4 * (X : ℝ) ^ ((49 : ℝ) / 50) := by
        conv_lhs => rw [mul_assoc]; rhs; rhs; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hX_pos]; norm_num
      linarith
    have hBbad_expand : (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k + 1) =
        (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k) + (Bbad.card : ℝ) := by ring
    linarith
  -- Absorb small `1 ≤ X < Xmin`.
  refine ⟨max 7 (Xmin : ℝ), by positivity, fun X hX1 => ?_⟩
  by_cases hXbig : Xmin ≤ X
  · have h1 := hbig X hXbig
    have hle : (7 : ℝ) ≤ max 7 (Xmin : ℝ) := le_max_left _ _
    have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := by positivity
    nlinarith
  · have hcard : (((Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤ (X : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 X)
        (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))
      rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : _ ≤ X)
    have hX_le : (X : ℝ) ≤ (Xmin : ℝ) := by exact_mod_cast (by omega : X ≤ Xmin)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) :=
      Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
    have hle : (Xmin : ℝ) ≤ max 7 (Xmin : ℝ) := le_max_right _ _
    nlinarith

/-! ### 4A.3 `3n + d` Dyadic Weak-`L²` Pushforward & Superpolynomial `n^ε` Descent -/

private theorem gen_card_Ioc_mod_ge {a b q r : ℕ} (hq : 0 < q) (hr : r < q) (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) / (q : ℝ) - 1 ≤ (((Finset.Ioc a b).filter (fun N => N % q = r)).card : ℝ) := by
  set k : ℕ := (b - a) / q
  have hk_sub : ((b - a : ℕ) : ℝ) / (q : ℝ) - 1 ≤ (k : ℝ) := by
    have h1 : b - a < (k + 1) * q := by
      have hdm := Nat.div_add_mod (b - a) q
      have hlt := Nat.mod_lt (b - a) hq
      have hmul : (k + 1) * q = q * ((b - a) / q) + q := by dsimp only [k]; ring
      omega
    have h1R : ((b - a : ℕ) : ℝ) < ((k : ℝ) + 1) * (q : ℝ) := by exact_mod_cast h1
    have hdiv := (div_lt_iff₀ (Nat.cast_pos.mpr hq)).mpr h1R
    linarith
  have hcard_ge : k ≤ ((Finset.Ioc a b).filter (fun N => N % q = r)).card := by
    let f : ℕ → ℕ := fun j =>
      let m := a + 1 + j * q
      let shift := (r + q - m % q) % q
      m + shift
    have hinj : Set.InjOn f (Finset.range k : Set ℕ) := by
      intro j1 _ j2 _ heq
      have h1 : a + 1 + j1 * q ≤ f j1 ∧ f j1 < a + 1 + (j1 + 1) * q := by
        dsimp only [f]
        have hs : (r + q - (a + 1 + j1 * q) % q) % q < q := Nat.mod_lt _ hq
        have hstep : (j1 + 1) * q = j1 * q + q := by ring
        exact ⟨Nat.le_add_right _ _, by omega⟩
      have h2 : a + 1 + j2 * q ≤ f j2 ∧ f j2 < a + 1 + (j2 + 1) * q := by
        dsimp only [f]
        have hs : (r + q - (a + 1 + j2 * q) % q) % q < q := Nat.mod_lt _ hq
        have hstep : (j2 + 1) * q = j2 * q + q := by ring
        exact ⟨Nat.le_add_right _ _, by omega⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j1 + 1) * q ≤ j2 * q := Nat.mul_le_mul_right q (by omega)
        omega
      · have : (j2 + 1) * q ≤ j1 * q := Nat.mul_le_mul_right q (by omega)
        omega
    have hmaps : Set.MapsTo f (Finset.range k : Set ℕ)
        (((Finset.Ioc a b).filter (fun N => N % q = r)) : Set ℕ) := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      have hs_lt : (r + q - (a + 1 + j * q) % q) % q < q := Nat.mod_lt _ hq
      have hkq : k * q ≤ b - a := Nat.div_mul_le_self (b - a) q
      have hbound : (j + 1) * q ≤ b - a := le_trans (Nat.mul_le_mul_right q (by omega)) hkq
      have hstep : (j + 1) * q = j * q + q := by ring
      refine ⟨⟨by dsimp only [f]; omega, by dsimp only [f]; omega⟩, ?_⟩
      dsimp only [f]
      set m := a + 1 + j * q
      have hm_lt : m % q < q := Nat.mod_lt m hq
      have hadd : m % q + (r + q - m % q) = r + q := by omega
      calc (m + (r + q - m % q) % q) % q
          = (m % q + ((r + q - m % q) % q) % q) % q := Nat.add_mod _ _ _
        _ = (m % q + (r + q - m % q) % q) % q := by rw [Nat.mod_mod]
        _ = (m % q + (r + q - m % q)) % q := by rw [Nat.add_mod_mod]
        _ = (r + q) % q := by rw [hadd]
        _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using hle
  have hcardR : (k : ℝ) ≤ (((Finset.Ioc a b).filter (fun N => N % q = r)).card : ℝ) := by
    exact_mod_cast hcard_ge
  linarith

private theorem gen_card_Ioc_mod_le {a b q r : ℕ} (hq : 0 < q) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (fun N => N % q = r)).card : ℝ) ≤ ((b - a : ℕ) : ℝ) / (q : ℝ) + 1 := by
  have hnat : ((Finset.Ioc a b).filter (fun N => N % q = r)).card ≤ (b - a) / q + 1 := by
    let f : ℕ → ℕ := fun N => (N - a) / q
    have hinj : Set.InjOn f (((Finset.Ioc a b).filter (fun N => N % q = r)) : Set ℕ) := by
      intro x hx y hy heq
      dsimp only [f] at heq
      have hxI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
      have hxr : x % q = r := (Finset.mem_filter.mp hx).2
      have hyr : y % q = r := (Finset.mem_filter.mp hy).2
      have hmod_eq : (x - a) % q = (y - a) % q := by
        have h1 : (x - a + a) % q = (y - a + a) % q := by
          rw [Nat.sub_add_cancel (le_of_lt hxI.1), Nat.sub_add_cancel (le_of_lt hyI.1), hxr, hyr]
        exact Nat.ModEq.add_right_cancel' a h1
      have hdx := Nat.div_add_mod (x - a) q
      have hdy := Nat.div_add_mod (y - a) q
      rw [heq, hmod_eq] at hdx
      have hsub_eq : x - a = y - a := by linarith
      omega
    have hmaps : Set.MapsTo f (((Finset.Ioc a b).filter (fun N => N % q = r)) : Set ℕ)
        ((Finset.range ((b - a) / q + 1)) : Set ℕ) := by
      intro N hN
      have hNI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using hle
  have hR : (((Finset.Ioc a b).filter (fun N => N % q = r)).card : ℝ) ≤ (((b - a) / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  have hdiv : (((b - a) / q : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
    exact_mod_cast Nat.div_mul_le_self (b - a) q
  linarith

/-- Exact `2`-adic atypical-sum tail on `dyadicOdd X` for `genSyrVals d` (`(d, 6) = 1`). -/
theorem gen_syr_atypical_sum_count_le {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {n X : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (((dyadicOdd X).filter (fun N : ℕ =>
        C * Real.sqrt (n : ℝ) < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) ≤
      ((X : ℝ) / 4) *
        (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
      (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1 := by
  set lam : ℝ := C * Real.sqrt (n : ℝ)
  have hlam : 0 ≤ lam := by positivity
  set Smax : ℕ := ⌊2 * (n : ℝ) + lam⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  have hgood_fiber : ∀ S ∈ goodS,
      ((X : ℝ) / 4) * ndSumProb n S - (if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤
        (((dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) := by
    intro S _
    have hn0 : n ≠ 0 := by omega
    by_cases hSlt : S < n
    · unfold ndSumProb
      simp only [hn0, hSlt, ↓reduceIte, mul_zero, zero_sub]
      have h1 : (0 : ℝ) ≤ if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0 := by split_ifs <;> positivity
      have h2 : (0 : ℝ) ≤ (((dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · have hSn : n ≤ S := by omega
      have hS1 : 1 ≤ S := by omega
      let U : Finset (Fin n → Fin S) :=
        Finset.univ.filter (fun u => (∑ i : Fin n, ((u i).val + 1)) = S)
      let asOf : (Fin n → Fin S) → List ℕ := fun u => List.ofFn (fun i : Fin n => (u i).val + 1)
      have hsub_union :
          U.biUnion (fun u => (dyadicOdd X).filter (fun N : ℕ => genSyrVals d n (N : ℤ) = asOf u)) ⊆
            (dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S) := by
        intro N hN
        rcases Finset.mem_biUnion.mp hN with ⟨u, hu, hNu⟩
        simp only [Finset.mem_filter] at hNu ⊢
        refine ⟨hNu.1, ?_⟩
        rw [hNu.2]; dsimp only [asOf]; rw [List.sum_ofFn]; exact (Finset.mem_filter.mp hu).2
      have hdisj : Set.PairwiseDisjoint (U : Set (Fin n → Fin S))
          (fun u => (dyadicOdd X).filter (fun N : ℕ => genSyrVals d n (N : ℤ) = asOf u)) := by
        intro u₁ _ u₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro N h1 h2
        have hlist : asOf u₁ = asOf u₂ :=
          (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        apply hne; funext i
        have hget := congrArg (fun l => l[i.val]?) hlist
        simp only [asOf, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
        exact Fin.ext (by omega)
      have hcard_ge :
          ∑ u ∈ U, (((dyadicOdd X).filter (fun N : ℕ => genSyrVals d n (N : ℤ) = asOf u)).card : ℝ) ≤
            (((dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) := by
        have hnat : ∑ u ∈ U, ((dyadicOdd X).filter (fun N : ℕ => genSyrVals d n (N : ℤ) = asOf u)).card ≤
            ((dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)).card := by
          rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub_union
        exact_mod_cast hnat
      have hu_bound : ∀ u ∈ U,
          ((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ - 1 ≤
            (((dyadicOdd X).filter (fun N : ℕ => genSyrVals d n (N : ℤ) = asOf u)).card : ℝ) := by
        intro u hu
        have hsum_as : (asOf u).sum = S := by
          dsimp only [asOf]; rw [List.sum_ofFn]; exact (Finset.mem_filter.mp hu).2
        have hlen_as : (asOf u).length = n := List.length_ofFn
        have hpos_as : ∀ a ∈ asOf u, 1 ≤ a := by
          intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
        rcases genSyrVals_exists_unique_mod hd (asOf u) hpos_as with ⟨r, hr_lt, _, hr_iff⟩
        rw [hsum_as] at hr_lt hr_iff
        rw [hlen_as] at hr_iff
        have hflt_eq : (dyadicOdd X).filter (fun N : ℕ => genSyrVals d n (N : ℤ) = asOf u) =
            (Finset.Ioc (X / 2) X).filter (fun N : ℕ => N % 2 ^ (1 + S) = r) := by
          ext N; simp only [dyadicOdd, Finset.mem_filter]
          exact ⟨fun ⟨⟨hI, hodd⟩, hvals⟩ => ⟨hI, (hr_iff N).mp ⟨hodd, hvals⟩⟩,
            fun ⟨hI, hmod⟩ => let ⟨hodd, hvals⟩ := (hr_iff N).mpr hmod; ⟨⟨hI, hodd⟩, hvals⟩⟩
        rw [hflt_eq]
        have hge := gen_card_Ioc_mod_ge (a := X / 2) (b := X) (q := 2 ^ (1 + S)) (r := r)
          (Nat.two_pow_pos _) hr_lt (Nat.div_le_self X 2)
        have hXhalf : (X : ℝ) / 2 ≤ ((X - X / 2 : ℕ) : ℝ) := by
          have : (X : ℝ) ≤ 2 * ((X - X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ 2 * (X - X / 2))
          linarith
        have h2pow : ((2 ^ (1 + S) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ S := by
          push_cast [pow_add, pow_one]; ring
        have hquot : ((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ ≤ ((X - X / 2 : ℕ) : ℝ) / ((2 ^ (1 + S) : ℕ) : ℝ) := by
          rw [h2pow, le_div_iff₀ (by positivity)]
          have hrew : ((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ * (2 * (2 : ℝ) ^ S) = (X : ℝ) / 2 := by
            field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity]; ring
          linarith
        linarith
      have hU_card : (U.card : ℝ) * ((2 : ℝ) ^ S)⁻¹ = ndSumProb n S := by
        have h1 := sum_ndSumWeight_eq_ndSumProb n S
        rw [← h1]
        have hsumU : (U.card : ℝ) * ((2 : ℝ) ^ S)⁻¹ =
            ∑ Y : ZMod (3 ^ n), ∑ _u ∈ U.filter (fun u => syrPrefixMod n u = Y), ((2 : ℝ) ^ S)⁻¹ := by
          rw [Finset.sum_fiberwise_of_maps_to (s := U) (t := (Finset.univ : Finset (ZMod (3 ^ n))))
            (g := fun u : Fin n → Fin S => syrPrefixMod n u) (fun _ _ => Finset.mem_univ _),
            Finset.sum_const, nsmul_eq_mul]
        rw [hsumU]
        apply Finset.sum_congr rfl; intro Y _
        unfold ndSumWeight
        simp only [hn0, ↓reduceIte]
        have hf : U.filter (fun u => syrPrefixMod n u = Y) =
            Finset.univ.filter (fun u : Fin n → Fin S =>
              (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = Y) := by
          ext u; simp [U]
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      have hU_le : (U.card : ℝ) ≤ (2 : ℝ) ^ (S - 1) := by
        have hch : Nat.choose (S - 1) (n - 1) ≤ 2 ^ (S - 1) := by
          have := Nat.sum_range_choose (S - 1)
          have hle : Nat.choose (S - 1) (n - 1) ≤ ∑ i ∈ Finset.range (S - 1 + 1), Nat.choose (S - 1) i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          omega
        have hU_eq : U.card = Nat.choose (S - 1) (n - 1) := by
          have hR : (U.card : ℝ) * ((2 : ℝ) ^ S)⁻¹ = (Nat.choose (S - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ S)⁻¹ := by
            rw [hU_card]; unfold ndSumProb; simp only [hn0, hSlt, ↓reduceIte]; rw [div_eq_mul_inv]
          exact_mod_cast mul_right_cancel₀ (by positivity : ((2 : ℝ) ^ S)⁻¹ ≠ 0) hR
        rw [hU_eq]; exact_mod_cast hch
      have hsum_u := Finset.sum_le_sum hu_bound
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_u
      simp only [hS1, ↓reduceIte]
      have h1 : (U.card : ℝ) * (((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ - 1) =
          ((X : ℝ) / 4) * ndSumProb n S - (U.card : ℝ) := by
        rw [← hU_card]; ring
      linarith
  have hsum_good :
      ((X : ℝ) / 4) * (∑ S ∈ goodS, ndSumProb n S) - (2 : ℝ) ^ Smax ≤
        (((dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (goodS : Set ℕ)
        (fun S => (dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)) := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro N h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsub : goodS.biUnion (fun S => (dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)) ⊆
        (dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam) := by
      intro N hN
      rcases Finset.mem_biUnion.mp hN with ⟨S, hS, hNS⟩
      have hS_cond : |(S : ℝ) - 2 * (n : ℝ)| ≤ lam := (Finset.mem_filter.mp hS).2
      simp only [Finset.mem_filter] at hNS ⊢
      exact ⟨hNS.1, by rw [hNS.2]; exact hS_cond⟩
    have hcard_sum : ∑ S ∈ goodS, (((dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card : ℝ) := by
      have hnat : ∑ S ∈ goodS, ((dyadicOdd X).filter (fun N : ℕ => (genSyrVals d n (N : ℤ)).sum = S)).card ≤
          ((dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hsum1 := Finset.sum_le_sum hgood_fiber
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum1
    have hpow_sum : ∑ S ∈ goodS, (if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤ (2 : ℝ) ^ Smax := by
      have hle_range : ∑ S ∈ goodS, (if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤
          ∑ S ∈ Finset.range (Smax + 1), (if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by split_ifs <;> positivity)
      have hgeom : ∀ M : ℕ, ∑ S ∈ Finset.range (M + 1), (if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤ (2 : ℝ) ^ M := by
        intro M; induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ]
          simp only [show 1 ≤ M + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
          linarith
      exact le_trans hle_range (hgeom Smax)
    linarith
  have hcomp :
      (((dyadicOdd X).filter (fun N : ℕ => lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) +
      (((dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card : ℝ) =
      ((dyadicOdd X).card : ℝ) := by
    have hnat : ((dyadicOdd X).filter (fun N : ℕ => lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card +
        ((dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card =
        (dyadicOdd X).card := by
      have h := Finset.card_filter_add_card_filter_not (s := dyadicOdd X)
        (p := fun N : ℕ => lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)
      have hneg : (dyadicOdd X).filter (fun N : ℕ => ¬ (lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)) =
          (dyadicOdd X).filter (fun N : ℕ => |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam) := by
        ext N; simp only [Finset.mem_filter, not_lt]
      rwa [hneg] at h
    exact_mod_cast hnat
  have hchern := ndSumProb_two_sided_chernoff hn hlam
  have hsum_good_ge :
      1 - 2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) ≤
        ∑ S ∈ goodS, ndSumProb n S := by
    have h1 : lam ^ 2 / (12 * (n : ℝ)) = C ^ 2 / 12 := by
      dsimp only [lam]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [show (n : ℝ) ≠ 0 by positivity]
    have h2 : lam / 6 = C * Real.sqrt (n : ℝ) / 6 := rfl
    rw [h1, h2] at hchern
    linarith
  have hcard_dyad := card_dyadicOdd_le X
  have hX4_nn : (0 : ℝ) ≤ (X : ℝ) / 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_good_ge hX4_nn
  linarith

/-- Helper: CRT unique residue mod `2 * 3^n` from `Odd M` and `(M : ZMod (3^n)) = Y`. -/
private theorem gen_mod_two_mul_three_pow_crt {n M : ℕ} {Y : ZMod (3 ^ n)}
    (hodd : Odd M) (hmod : (M : ZMod (3 ^ n)) = Y) :
    M % (2 * 3 ^ n) = if Y.val % 2 = 1 then Y.val else Y.val + 3 ^ n := by
  have h3odd_all : ∀ r : ℕ, 3 ^ r % 2 = 1 := fun r => by
    induction r with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3odd : 3 ^ n % 2 = 1 := h3odd_all n
  have hM3 : M % 3 ^ n = Y.val := by
    have hne : NeZero (3 ^ n) := ⟨by positivity⟩
    have h1 := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast] at h1
  have hM2 : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hdiv := Nat.div_add_mod M (3 ^ n)
  set q := M / 3 ^ n
  have hq2 : (q % 2 = 0 → M % (2 * 3 ^ n) = Y.val) ∧ (q % 2 = 1 → M % (2 * 3 ^ n) = Y.val + 3 ^ n) := by
    constructor
    · intro hq0
      set t := q / 2
      have ht : q = 2 * t := by omega
      have h1 : M = (2 * 3 ^ n) * t + Y.val := by
        calc M = 3 ^ n * q + M % 3 ^ n := hdiv.symm
          _ = (2 * 3 ^ n) * t + Y.val := by rw [hM3, ht]; ring
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt Y) (by omega))]
    · intro hq1
      set t := q / 2
      have ht : q = 2 * t + 1 := by omega
      have h1 : M = (2 * 3 ^ n) * t + (Y.val + 3 ^ n) := by
        calc M = 3 ^ n * q + M % 3 ^ n := hdiv.symm
          _ = (2 * 3 ^ n) * t + (Y.val + 3 ^ n) := by rw [hM3, ht]; ring
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := ZMod.val_lt Y; omega)]
  have hparity : (q * 3 ^ n + Y.val) % 2 = 1 := by
    have : 3 ^ n * q + Y.val = M := by rw [← hM3]; exact hdiv
    rw [mul_comm] at this; rw [this]; exact hM2
  by_cases hY : Y.val % 2 = 1
  · simp only [hY, ↓reduceIte]
    have hq0 : q % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, h3odd, hY] at hparity; omega
    exact hq2.1 hq0
  · simp only [hY, ↓reduceIte]
    have hq1 : q % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, h3odd] at hparity; omega
    exact hq2.2 hq1

private theorem gen_list_getElem_le_sum {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i]'hi ≤ l.sum :=
  List.le_sum_of_mem (List.getElem_mem hi)

/-- Target `M`-window for fixed-`S` dyadic pushforward of `3n + d`. -/
private noncomputable def genPushMset (d : ℤ) (n S X : ℕ) : Finset ℕ :=
  let YS : ℝ := targetScale n S X
  (Finset.range (⌊YS + (d.natAbs : ℝ) * ((3 ^ n : ℕ) : ℝ)⌋₊ + 1)).filter
    (fun M : ℕ => YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ YS + (d.natAbs : ℝ) * ((3 ^ n : ℕ) : ℝ) ∧ Odd M)

/-- Step 1 of fixed-`S` pushforward: injective map from `dyadicOdd X ∩ {N > stripCut, sum = S}`
into `(genPushMset d n S X).filter E_out` weighted by `syrSumWeight n S (invDModThreePow d n * M)`. -/
private theorem gen_pushforward_fixed_S_to_weight {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {E_in E_out : ℕ → Prop} {n X S Smax : ℕ}
    (hn1 : 1 ≤ n) (hSn : n ≤ S) (hS_le_Smax : S ≤ Smax) (hX_pos_nat : 0 < X)
    (hstep : ∀ N ∈ dyadicOdd X, E_in N → (genSyrVals d n (N : ℤ)).sum = S →
      E_out (genSyrIter d n (N : ℤ)).natAbs) :
    let stripCut := X / 2 + d.natAbs * 2 ^ Smax
    let YS : ℝ := targetScale n S X
    (((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
      ((X : ℝ) / 4) ≤
    (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
      ∑ M ∈ (genPushMset d n S X).filter E_out,
        syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) := by
  intro stripCut YS
  set D : ℕ := d.natAbs
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos_nat
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
  let Mset := genPushMset d n S X
  let fiberU : ℕ → Finset (Fin n → Fin S) := fun M =>
    Finset.univ.filter (fun u : Fin n → Fin S =>
      (∑ i : Fin n, ((u i).val + 1)) = S ∧
      syrPrefixMod n u = invDModThreePow d n * (M : ZMod (3 ^ n)))
  let mapN : ℕ → Σ _M : ℕ, (Fin n → Fin S) := fun N =>
    ⟨(genSyrIter d n (N : ℤ)).natAbs, fun i : Fin n =>
      if h : (genSyrVals d n (N : ℤ))[i.rev.val]?.getD 1 - 1 < S then
        ⟨(genSyrVals d n (N : ℤ))[i.rev.val]?.getD 1 - 1, h⟩
      else ⟨0, by omega⟩⟩
  have hcard_sigma :
      ((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card ≤
        ((Mset.filter E_out).sigma fiberU).card := by
    refine Finset.card_le_card_of_injOn mapN ?_ ?_
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_filter] at hN ⊢
      rcases hN with ⟨hN_dyad, hEN, hN_strip, hsumN⟩
      have hN_Ioc := (Finset.mem_filter.mp hN_dyad).1
      have hN_odd : Odd N := (Finset.mem_filter.mp hN_dyad).2
      have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
      have hN_oddZ : Odd (N : ℤ) := by rcases hN_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
      set Mz : ℤ := genSyrIter d n (N : ℤ)
      set M : ℕ := Mz.natAbs
      set as := genSyrVals d n (N : ℤ)
      have hEM : E_out M := hstep N hN_dyad hEN hsumN
      have hMz_odd : Odd Mz := genSyrIter_odd_of_pos hd hn1 (N : ℤ)
      have haff := genSyrIter_affine_eq d n (N : ℤ)
      rw [hsumN] at haff
      have hc_lt : syrAffineConst as < 3 ^ n * 2 ^ S := by
        have h := syrAffineConst_lt as; rwa [genSyrVals_length, hsumN] at h
      have h2S_le_2Smax : 2 ^ S ≤ 2 ^ Smax := Nat.pow_le_pow_right (by decide) hS_le_Smax
      have hN_gt_lo : (X : ℝ) / 2 + (D : ℝ) * ((2 ^ S : ℕ) : ℝ) < (N : ℝ) := by
        have hst : X / 2 + D * 2 ^ Smax < N := hN_strip
        have hDle : D * 2 ^ S ≤ D * 2 ^ Smax := Nat.mul_le_mul_left D h2S_le_2Smax
        have hnat : X + 2 * (D * 2 ^ S) < 2 * N := by omega
        have hR : (X : ℝ) + 2 * ((D : ℝ) * ((2 ^ S : ℕ) : ℝ)) < 2 * (N : ℝ) := by exact_mod_cast hnat
        linarith
      have haffR : ((2 ^ S : ℕ) : ℝ) * (Mz : ℝ) =
          ((3 ^ n : ℕ) : ℝ) * (N : ℝ) + (d : ℝ) * (syrAffineConst as : ℝ) := by exact_mod_cast haff
      have hd_abs_bound : |((d : ℝ) * (syrAffineConst as : ℝ))| ≤
          (D : ℝ) * (((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ)) := by
        have hdabs : |(d : ℝ)| = (D : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [abs_mul, hdabs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt hc_lt) (Nat.cast_nonneg D)
      have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
      have h3pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := by positivity
      have hMz_lo : YS / 2 < (Mz : ℝ) := by
        have hneg := (abs_le.mp hd_abs_bound).1
        unfold YS targetScale
        have hmul : ((2 ^ S : ℕ) : ℝ) * ((((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ)) / 2) =
            ((3 ^ n : ℕ) : ℝ) * ((X : ℝ) / 2) := by field_simp [ne_of_gt h2pos]
        nlinarith only [haffR, hneg, hN_gt_lo, hmul, h2pos, h3pos]
      have hMz_pos : 0 < Mz := by
        have : (0 : ℝ) < (Mz : ℝ) := lt_trans (by positivity) hMz_lo
        exact_mod_cast this
      have hM_eq_Mz : (M : ℤ) = Mz := Int.natAbs_of_nonneg (le_of_lt hMz_pos)
      have hM_eq_MzR : (M : ℝ) = (Mz : ℝ) := by exact_mod_cast hM_eq_Mz
      have hModd : Odd M := by rw [Nat.odd_iff]; rcases hMz_odd with ⟨r, hr⟩; omega
      have hM_lo : YS / 2 < (M : ℝ) := by rwa [hM_eq_MzR]
      have hM_hi : (M : ℝ) ≤ YS + (D : ℝ) * ((3 ^ n : ℕ) : ℝ) := by
        rw [hM_eq_MzR]
        have hpos_d := (abs_le.mp hd_abs_bound).2
        have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
        unfold YS targetScale
        have hmul : ((2 ^ S : ℕ) : ℝ) *
            (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) + (D : ℝ) * ((3 ^ n : ℕ) : ℝ)) =
            ((3 ^ n : ℕ) : ℝ) * (X : ℝ) + (D : ℝ) * (((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ)) := by
          field_simp [ne_of_gt h2pos]
        nlinarith only [haffR, hpos_d, hNR, hmul, h2pos, h3pos]
      have hM_mem : M ∈ Mset.filter E_out := by
        simp only [Mset, genPushMset, Finset.mem_filter, Finset.mem_range]
        have hM_fl : M ≤ ⌊targetScale n S X + (d.natAbs : ℝ) * ((3 ^ n : ℕ) : ℝ)⌋₊ := Nat.le_floor hM_hi
        exact ⟨⟨by omega, hM_lo, hM_hi, hModd⟩, hEM⟩
      set u := (mapN N).2
      have hlen_as : as.length = n := genSyrVals_length d n (N : ℤ)
      have hpos_as : ∀ a ∈ as, 1 ≤ a := genSyrVals_pos hd hN_oddZ
      have hu_val : ∀ i : Fin n, (u i).val + 1 = as[i.rev.val]'(by rw [hlen_as]; exact i.rev.isLt) := by
        intro i
        have hi : i.rev.val < as.length := by rw [hlen_as]; exact i.rev.isLt
        have hgetD : (as[i.rev.val]?).getD 1 = as[i.rev.val]'hi := by rw [List.getElem?_eq_getElem hi]; rfl
        have ha_ge1 : 1 ≤ as[i.rev.val]'hi := hpos_as _ (List.getElem_mem hi)
        have ha_leS : as[i.rev.val]'hi ≤ S := by rw [← hsumN]; exact gen_list_getElem_le_sum hi
        have hltS : (as[i.rev.val]?).getD 1 - 1 < S := by rw [hgetD]; omega
        dsimp only [u, mapN]
        change (if h : (as[i.rev.val]?).getD 1 - 1 < S then
          (⟨(as[i.rev.val]?).getD 1 - 1, h⟩ : Fin S) else ⟨0, by omega⟩).val + 1 = as[i.rev.val]'hi
        simp only [hltS, ↓reduceDIte]; rw [hgetD]; omega
      have hlist_rev : List.ofFn (fun i : Fin n => (u i.rev).val + 1) = as := by
        refine List.ext_getElem (by rw [List.length_ofFn, hlen_as]) fun i hi1 hi2 => ?_
        rw [List.getElem_ofFn]
        have h := hu_val (⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩ : Fin n).rev
        simpa using h
      have hu_sum : (∑ i : Fin n, ((u i).val + 1)) = S := by
        have hrev_sum : (∑ i : Fin n, ((u i).val + 1)) = ∑ i : Fin n, ((u i.rev).val + 1) :=
          (Equiv.sum_comp Fin.revPerm (fun i : Fin n => (u i).val + 1)).symm
        rw [hrev_sum, ← List.sum_ofFn, hlist_rev, hsumN]
      have hu_mod : syrPrefixMod n u = invDModThreePow d n * (M : ZMod (3 ^ n)) := by
        rw [syrPrefixMod_eq_syrWalkMod_rev, hlist_rev, genSyrIter_mod_three_pow hd n (N : ℤ)]
        have hMZ : ((M : ℕ) : ZMod (3 ^ n)) = (Mz : ZMod (3 ^ n)) := by rw [← hM_eq_Mz]; norm_cast
        rw [hMZ]
      rw [Finset.mem_sigma]
      exact ⟨hM_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum, hu_mod⟩⟩
    · intro N₁ hN₁ N₂ hN₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
      have hM_abs_eq : (genSyrIter d n (N₁ : ℤ)).natAbs = (genSyrIter d n (N₂ : ℤ)).natAbs :=
        congrArg Sigma.fst heq
      have hu_eq : (mapN N₁).2 = (mapN N₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hvals_eq : genSyrVals d n (N₁ : ℤ) = genSyrVals d n (N₂ : ℤ) := by
        have hlen₁ := genSyrVals_length d n (N₁ : ℤ)
        have hlen₂ := genSyrVals_length d n (N₂ : ℤ)
        have hodd₁ : Odd (N₁ : ℤ) := by
          rcases (Finset.mem_filter.mp hN₁.1).2 with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
        have hodd₂ : Odd (N₂ : ℤ) := by
          rcases (Finset.mem_filter.mp hN₂.1).2 with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
        have hpos₁ := genSyrVals_pos hd (k := n) hodd₁
        have hpos₂ := genSyrVals_pos hd (k := n) hodd₂
        refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
        let j : Fin n := (⟨i, by omega⟩ : Fin n).rev
        have hj := congrArg Fin.val (congrFun hu_eq j)
        have hrev : j.rev.val = i := by simp [j]
        have hget₁ : ((genSyrVals d n (N₁ : ℤ))[j.rev.val]?).getD 1 = (genSyrVals d n (N₁ : ℤ))[i]'hi₁ := by
          rw [hrev, List.getElem?_eq_getElem hi₁]; rfl
        have hget₂ : ((genSyrVals d n (N₂ : ℤ))[j.rev.val]?).getD 1 = (genSyrVals d n (N₂ : ℤ))[i]'hi₂ := by
          rw [hrev, List.getElem?_eq_getElem hi₂]; rfl
        have ha₁ : 1 ≤ (genSyrVals d n (N₁ : ℤ))[i]'hi₁ := hpos₁ _ (List.getElem_mem hi₁)
        have ha₂ : 1 ≤ (genSyrVals d n (N₂ : ℤ))[i]'hi₂ := hpos₂ _ (List.getElem_mem hi₂)
        have hle₁ : (genSyrVals d n (N₁ : ℤ))[i]'hi₁ ≤ S := by
          rw [← hN₁.2.2.2]; exact gen_list_getElem_le_sum hi₁
        have hle₂ : (genSyrVals d n (N₂ : ℤ))[i]'hi₂ ≤ S := by
          rw [← hN₂.2.2.2]; exact gen_list_getElem_le_sum hi₂
        have hlt₁ : ((genSyrVals d n (N₁ : ℤ))[j.rev.val]?).getD 1 - 1 < S := by rw [hget₁]; omega
        have hlt₂ : ((genSyrVals d n (N₂ : ℤ))[j.rev.val]?).getD 1 - 1 < S := by rw [hget₂]; omega
        dsimp only [mapN] at hj
        simp only [hlt₁, hlt₂, ↓reduceDIte] at hj
        rw [hget₁, hget₂] at hj; omega
      have hpos_of_strip : ∀ N : ℕ, stripCut < N → (genSyrVals d n (N : ℤ)).sum = S →
          0 < genSyrIter d n (N : ℤ) := by
        intro N hst hsumN
        have haff := genSyrIter_affine_eq d n (N : ℤ)
        rw [hsumN] at haff
        have hc_lt := syrAffineConst_lt (genSyrVals d n (N : ℤ))
        rw [genSyrVals_length, hsumN] at hc_lt
        have h2S_le : 2 ^ S ≤ 2 ^ Smax := Nat.pow_le_pow_right (by decide) hS_le_Smax
        have hst' : X / 2 + D * 2 ^ Smax < N := hst
        have hD2S : D * 2 ^ S < N := by
          have : D * 2 ^ S ≤ D * 2 ^ Smax := Nat.mul_le_mul_left D h2S_le
          omega
        have h1 : (D : ℤ) * ((3 ^ n * 2 ^ S : ℕ) : ℤ) < (3 : ℤ) ^ n * (N : ℤ) := by
          have hnat : D * (3 ^ n * 2 ^ S) < 3 ^ n * N := by
            calc D * (3 ^ n * 2 ^ S) = 3 ^ n * (D * 2 ^ S) := by ring
              _ < 3 ^ n * N := Nat.mul_lt_mul_of_pos_left hD2S (by positivity)
          exact_mod_cast hnat
        have hd_ge : -(D : ℤ) ≤ d := by omega
        have hsc_lt : ((syrAffineConst (genSyrVals d n (N : ℤ)) : ℕ) : ℤ) <
            ((3 ^ n * 2 ^ S : ℕ) : ℤ) := by exact_mod_cast hc_lt
        have hsc_nn : (0 : ℤ) ≤ (syrAffineConst (genSyrVals d n (N : ℤ)) : ℤ) := Nat.cast_nonneg _
        have hprod_pos : (0 : ℤ) < (2 : ℤ) ^ S * genSyrIter d n (N : ℤ) := by
          nlinarith only [haff, h1, hd_ge, hsc_lt, hsc_nn]
        have h2posZ : (0 : ℤ) < (2 : ℤ) ^ S := by positivity
        nlinarith only [hprod_pos, h2posZ]
      have hM1_pos := hpos_of_strip N₁ hN₁.2.2.1 hN₁.2.2.2
      have hM2_pos := hpos_of_strip N₂ hN₂.2.2.1 hN₂.2.2.2
      have hM_eq : genSyrIter d n (N₁ : ℤ) = genSyrIter d n (N₂ : ℤ) := by omega
      have haff₁ := genSyrIter_affine_eq d n (N₁ : ℤ)
      have haff₂ := genSyrIter_affine_eq d n (N₂ : ℤ)
      rw [hvals_eq, hM_eq] at haff₁
      have h3N : (3 : ℤ) ^ n * (N₁ : ℤ) = (3 : ℤ) ^ n * (N₂ : ℤ) := by linarith
      exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℤ) ^ n ≠ 0) h3N
  rw [Finset.card_sigma] at hcard_sigma
  have hcast : (((dyadicOdd X).filter
      (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) ≤
      ∑ M ∈ Mset.filter E_out, ((fiberU M).card : ℝ) := by exact_mod_cast hcard_sigma
  have hfib_eq : ∀ M : ℕ,
      ((fiberU M).card : ℝ) =
        (2 : ℝ) ^ S * syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) := by
    intro M
    unfold syrSumWeight
    simp only [show n ≠ 0 by omega, ↓reduceIte]
    change ((fiberU M).card : ℝ) = (2 : ℝ) ^ S * ∑ _u ∈ fiberU M, (1 / 2 : ℝ) ^ S
    rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow]
    field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity]
  simp_rw [hfib_eq, ← Finset.mul_sum] at hcast
  have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hX4_pos)
  have hratio : (2 : ℝ) ^ S / ((X : ℝ) / 4) = 4 * ((3 ^ n : ℕ) : ℝ) / YS := by
    unfold YS targetScale
    have h2S : ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S := by push_cast; rfl
    rw [h2S]
    field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity, show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity,
      ne_of_gt hX_pos]
  rwa [mul_div_right_comm, hratio] at hdiv

/-- Step 2 of fixed-`S` pushforward: CRT fiber bound on `genPushMset d n S X` weighted by any
nonnegative function `f : ZMod (3^n) → ℝ`. -/
private theorem gen_pushMset_weighted_sum_le {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {E_out : ℕ → Prop} {n S X : ℕ} (hX_pos_nat : 0 < X)
    (hD3_le_YS : 8 * ((d.natAbs + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ targetScale n S X)
    (f : ZMod (3 ^ n) → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    let YS : ℝ := targetScale n S X
    (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
      ∑ M ∈ (genPushMset d n S X).filter E_out, f (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
    2 * ∑ Y : ZMod (3 ^ n), f Y := by
  intro YS
  set D : ℕ := d.natAbs
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos_nat
  have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
  let Mset := genPushMset d n S X
  have hfiber_card : ∀ Y : ZMod (3 ^ n),
      ((Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y)).card : ℝ) ≤
        YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2 := by
    intro Y
    set Y' : ZMod (3 ^ n) := (d : ZMod (3 ^ n)) * Y
    have heqv : ∀ M : ℕ, invDModThreePow d n * (M : ZMod (3 ^ n)) = Y ↔ (M : ZMod (3 ^ n)) = Y' := by
      intro M; constructor
      · intro h
        calc (M : ZMod (3 ^ n)) = ((d : ZMod (3 ^ n)) * invDModThreePow d n) * (M : ZMod (3 ^ n)) := by
              rw [mul_invDModThreePow hd n, one_mul]
          _ = (d : ZMod (3 ^ n)) * (invDModThreePow d n * (M : ZMod (3 ^ n))) := by ring
          _ = Y' := by rw [h]
      · intro h; rw [h]; dsimp only [Y']; rw [← mul_assoc, invDModThreePow_mul hd n, one_mul]
    let a : ℕ := ⌊YS / 2⌋₊
    let b : ℕ := ⌊YS + (D : ℝ) * ((3 ^ n : ℕ) : ℝ)⌋₊
    have hab : a ≤ b := Nat.floor_mono (by linarith [show (0 : ℝ) ≤ (D : ℝ) * ((3 ^ n : ℕ) : ℝ) by positivity])
    let r : ℕ := if Y'.val % 2 = 1 then Y'.val else Y'.val + 3 ^ n
    have hsub : Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y) ⊆
        (Finset.Ioc a b).filter (fun M : ℕ => M % (2 * 3 ^ n) = r) := by
      intro M hM
      simp only [Mset, genPushMset, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hM ⊢
      exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hM.1.2.1, Nat.le_floor hM.1.2.2.1⟩,
        gen_mod_two_mul_three_pow_crt hM.1.2.2.2 ((heqv M).mp hM.2)⟩
    have hle1 : ((Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y)).card : ℝ) ≤
        (((Finset.Ioc a b).filter (fun M : ℕ => M % (2 * 3 ^ n) = r)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hle2 := gen_card_Ioc_mod_le (a := a) (b := b) (q := 2 * 3 ^ n) (r := r) (by positivity) hab
    have hba : ((b - a : ℕ) : ℝ) ≤ YS / 2 + ((D + 1 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab]
      have hb_le : (b : ℝ) ≤ YS + (D : ℝ) * ((3 ^ n : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have ha_gt : YS / 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one (YS / 2)
      have h3ge1 : (1 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n 3 (by decide)
      have hrew : ((D + 1 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) =
          (D : ℝ) * ((3 ^ n : ℕ) : ℝ) + ((3 ^ n : ℕ) : ℝ) := by push_cast; ring
      linarith only [hb_le, ha_gt, h3ge1, hrew]
    have hfrac : ((b - a : ℕ) : ℝ) / ((2 * 3 ^ n : ℕ) : ℝ) + 1 ≤
        YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2 := by
      have h1 : ((b - a : ℕ) : ℝ) / ((2 * 3 ^ n : ℕ) : ℝ) ≤
          (YS / 2 + ((D + 1 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ)) / (2 * ((3 ^ n : ℕ) : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_right hba (by positivity)
      have h2 : (YS / 2 + ((D + 1 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ)) / (2 * ((3 ^ n : ℕ) : ℝ)) + 1 =
          YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2 := by
        push_cast; field_simp [show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity]; ring
      linarith only [h1, h2]
    linarith only [hle1, hle2, hfrac]
  have hmult_le :
      (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2) ≤ 2 := by
    have hrew : (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2) =
        1 + 2 * ((D + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) / YS := by
      field_simp [show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity, ne_of_gt hYS_pos]; ring
    rw [hrew]
    have hdiv1 : 2 * ((D + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) / YS ≤ 1 := by
      rw [div_le_one hYS_pos]; linarith only [hD3_le_YS, show (0 : ℝ) ≤ ((D + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) by positivity]
    linarith only [hdiv1]
  have hdrop : ∑ M ∈ Mset.filter E_out, f (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
      ∑ Y : ZMod (3 ^ n),
        ((Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y)).card : ℝ) * f Y := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun M : ℕ => f (invDModThreePow d n * (M : ZMod (3 ^ n))))
      (Finset.filter_subset E_out Mset) (fun M _ _ => hf _)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Mset) (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n))) (fun _ _ => Finset.mem_univ _)] at h1
    refine le_trans h1 (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro Y _
    have hc : ∑ M ∈ Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y),
          f (invDModThreePow d n * (M : ZMod (3 ^ n))) =
        ∑ _M ∈ Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y), f Y :=
      Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ Y : ZMod (3 ^ n),
      ((Mset.filter (fun M : ℕ => invDModThreePow d n * (M : ZMod (3 ^ n)) = Y)).card : ℝ) * f Y ≤
      (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2) * ∑ Y : ZMod (3 ^ n), f Y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hfiber_card Y) (hf Y)
  calc
    (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
        ∑ M ∈ Mset.filter E_out, f (invDModThreePow d n * (M : ZMod (3 ^ n)))
        ≤ (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            ((YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2) * ∑ Y : ZMod (3 ^ n), f Y) :=
          mul_le_mul_of_nonneg_left (le_trans hdrop h2) (by positivity)
    _ = ((4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + ((D + 3 : ℕ) : ℝ) / 2)) *
          ∑ Y : ZMod (3 ^ n), f Y := by ring
    _ ≤ 2 * ∑ Y : ZMod (3 ^ n), f Y :=
          mul_le_mul_of_nonneg_right hmult_le (Finset.sum_nonneg fun Y _ => hf Y)

/-- Fixed-`S` weak-`L²` fiber bound for `gen_syr_pushforward_dyadic_weakL2_bound`. -/
private theorem gen_pushforward_fixed_S_bound {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {E_in E_out : ℕ → Prop} {m n X S Smax : ℕ} {C Λ : ℝ}
    {W_good W_bad : ℕ → ZMod (3 ^ m) → ℝ}
    (hm1 : 1 ≤ m) (h2mn : 2 * m ≤ n) (hX16 : 16 ≤ X) (hΛ_nn : 0 ≤ Λ)
    (hS_le_Smax : S ≤ Smax)
    (hS_cond : |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
    (h8D_2S : 8 * (d.natAbs + 3) * 2 ^ Smax ≤ X)
    (hWg_nn : ∀ S2 Z, 0 ≤ W_good S2 Z) (hWb_nn : ∀ S2 Z, 0 ≤ W_bad S2 Z)
    (hW_split : ∀ S2 Z, syrSumWeight m S2 Z = W_good S2 Z + W_bad S2 Z)
    (hWg_le : ∀ Z : ZMod (3 ^ m), ∑ S2 ∈ Finset.range (Smax + 1), W_good S2 Z ≤
      4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ))
    (hstep : ∀ N ∈ dyadicOdd X, E_in N →
      |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      E_out (genSyrIter d n (N : ℤ)).natAbs) :
    let stripCut := X / 2 + d.natAbs * 2 ^ Smax
    (((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
      ((X : ℝ) / 4) ≤
    2 * osc3 m n (by omega) (syrSumWeight n S) +
    2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
          ∑ Z : ZMod (3 ^ m), W_bad S2 Z) +
    (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
  intro stripCut
  set D : ℕ := d.natAbs
  have hmn : m ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnm_pos : 1 ≤ n - m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set YS : ℝ := targetScale n S X
  have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
  by_cases hSlt : S < n
  · have hempty : (dyadicOdd X).filter
        (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro N hN ⟨_, _, hsum⟩
      have hoddZ : Odd (N : ℤ) := by
        rcases (Finset.mem_filter.mp hN).2 with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
      have hpos := genSyrVals_pos hd (k := n) hoddZ
      have hge : (genSyrVals d n (N : ℤ)).length ≤ (genSyrVals d n (N : ℤ)).sum := by
        have : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := fun l => by
          induction l with
          | nil => intro _; simp
          | cons a rest ih =>
            intro hp; simp only [List.length_cons, List.sum_cons]
            have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
        exact this _ hpos
      rw [genSyrVals_length] at hge; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    have h1 : 0 ≤ 2 * osc3 m n hmn (syrSumWeight n S) := mul_nonneg (by norm_num) (osc3_nonneg hmn _)
    have h2 : 0 ≤ 2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
        ∑ Z : ZMod (3 ^ m), W_bad S2 Z) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun S2 _ =>
        mul_nonneg (syrSumProb_nonneg _ _) (Finset.sum_nonneg fun Z _ => hWb_nn S2 Z))
    have h3 : 0 ≤ (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
          (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by positivity
    linarith only [h1, h2, h3]
  · have hSn : n ≤ S := by omega
    have h8D_2S' : 8 * (D + 3) * 2 ^ S ≤ X :=
      le_trans (Nat.mul_le_mul_left (8 * (D + 3)) (Nat.pow_le_pow_right (by decide) hS_le_Smax)) h8D_2S
    have hD3_le_YS : 8 * ((D + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ YS := by
      unfold YS targetScale
      have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
      have hR : 8 * ((D + 3 : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h8D_2S'
      nlinarith only [hR, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
    let Mset := genPushMset d n S X
    have hcard_W := gen_pushforward_fixed_S_to_weight hd (E_in := E_in) (E_out := E_out)
      hn1 hSn hS_le_Smax (by omega) (fun N hN hE hsum => hstep N hN hE (by rwa [hsum]))
    have hMset_sum_le := fun f hf =>
      gen_pushMset_weighted_sum_le hd (E_out := E_out) (n := n) (S := S) (X := X) (by omega) hD3_le_YS f hf
    let avgGood : ZMod (3 ^ n) → ℝ := fun Y =>
      (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
        ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
          W_good S2 (projThreePow m n hmn Y)
    let avgBad : ZMod (3 ^ n) → ℝ := fun Y =>
      (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
        ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
          W_bad S2 (projThreePow m n hmn Y)
    have havg_eq : ∀ Y : ZMod (3 ^ n), avg3 m n hmn (syrSumWeight n S) Y = avgGood Y + avgBad Y := by
      intro Y
      have h1 : avg3 m n hmn (syrSumWeight n S) Y =
          (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
            projPush3 m n hmn (syrSumWeight n S) (projThreePow m n hmn Y) := rfl
      rw [h1, projThreePow_syrSumWeight hm1 hmn S]
      dsimp only [avgGood, avgBad]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro S2 _
      rw [hW_split S2 (projThreePow m n hmn Y)]; ring
    have htri :
        ∑ M ∈ Mset.filter E_out, syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
          (∑ M ∈ Mset.filter E_out, avgGood (invDModThreePow d n * (M : ZMod (3 ^ n)))) +
          (∑ M ∈ Mset.filter E_out, avgBad (invDModThreePow d n * (M : ZMod (3 ^ n)))) +
          (∑ M ∈ Mset.filter E_out,
            |syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
              avg3 m n hmn (syrSumWeight n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro M _
      have heq := havg_eq (invDModThreePow d n * (M : ZMod (3 ^ n)))
      have habs := le_abs_self
        (syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
          avg3 m n hmn (syrSumWeight n S) (invDModThreePow d n * (M : ZMod (3 ^ n))))
      linarith only [heq, habs]
    have hfine := hMset_sum_le
      (fun Y => |syrSumWeight n S Y - avg3 m n hmn (syrSumWeight n S) Y|) (fun _ => abs_nonneg _)
    have hbad :
        (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
          ∑ M ∈ Mset.filter E_out, avgBad (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
        2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
              ∑ Z : ZMod (3 ^ m), W_bad S2 Z) := by
      have h1 := hMset_sum_le avgBad (fun Y => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun S2 _ => mul_nonneg (syrSumProb_nonneg _ _) (hWb_nn S2 _)))
      have hsum_avgBad : ∑ Y : ZMod (3 ^ n), avgBad Y =
          ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
            ∑ Z : ZMod (3 ^ m), W_bad S2 Z := by
        dsimp only [avgBad]
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S2 _
        rw [← Finset.mul_sum]
        have hfib : ∑ Y : ZMod (3 ^ n), W_bad S2 (projThreePow m n hmn Y) =
            ((3 ^ (n - m) : ℕ) : ℝ) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
            (g := projThreePow m n hmn) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro Z _
          have hconst : ∑ Y ∈ Finset.univ.filter (fun Y => projThreePow m n hmn Y = Z),
                W_bad S2 (projThreePow m n hmn Y) =
              ((Finset.univ.filter (fun Y => projThreePow m n hmn Y = Z)).card : ℝ) * W_bad S2 Z := by
            rw [Finset.sum_congr rfl (fun Y hY => by rw [(Finset.mem_filter.mp hY).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hconst, card_projThreePow_fiber hmn Z]
        rw [hfib]; field_simp [show ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 by positivity]
      rwa [hsum_avgBad] at h1
    have hgood :
        (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
          ∑ M ∈ Mset.filter E_out, avgGood (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
        (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
          ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
      have hpeak : ∀ S2, syrSumProb (n - m) (S - S2) ≤ Real.sqrt 2 / Real.sqrt (n : ℝ) := by
        intro S2
        have h1 := syrSumProb_le_inv_sqrt (n := n - m) hnm_pos (S - S2)
        have h2 : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - m))
        have hrt : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((n - m : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h2
        have hdiv : 1 / Real.sqrt ((n - m : ℕ) : ℝ) ≤ Real.sqrt 2 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnm_pos)) (Real.sqrt_pos.mpr hn_pos)]; linarith only [hrt]
        exact le_trans h1 hdiv
      have hpt : ∀ Y : ZMod (3 ^ n), avgGood Y ≤
          (4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) / ((3 ^ n : ℕ) : ℝ) := by
        intro Y
        dsimp only [avgGood]
        have hsum_le : ∑ S2 ∈ Finset.range (S + 1),
            syrSumProb (n - m) (S - S2) * W_good S2 (projThreePow m n hmn Y) ≤
            (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ)) := by
          calc ∑ S2 ∈ Finset.range (S + 1),
                syrSumProb (n - m) (S - S2) * W_good S2 (projThreePow m n hmn Y)
              ≤ ∑ S2 ∈ Finset.range (S + 1),
                  (Real.sqrt 2 / Real.sqrt (n : ℝ)) * W_good S2 (projThreePow m n hmn Y) :=
                Finset.sum_le_sum fun S2 _ => mul_le_mul_of_nonneg_right (hpeak S2) (hWg_nn S2 _)
            _ = (Real.sqrt 2 / Real.sqrt (n : ℝ)) *
                  ∑ S2 ∈ Finset.range (S + 1), W_good S2 (projThreePow m n hmn Y) := by rw [← Finset.mul_sum]
            _ ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) *
                  ∑ S2 ∈ Finset.range (Smax + 1), W_good S2 (projThreePow m n hmn Y) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                    (fun _ _ _ => hWg_nn _ _)) (by positivity)
            _ ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (hWg_le _) (by positivity)
        have h3split : ((3 ^ n : ℕ) : ℝ) = ((3 ^ (n - m) : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
          have : 3 ^ n = 3 ^ (n - m) * 3 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (((3 ^ (n - m) : ℕ) : ℝ))⁻¹)
        have hrew : (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
            ((Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ))) =
            (4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) / ((3 ^ n : ℕ) : ℝ) := by
          rw [h3split]; field_simp [show ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 by positivity,
            show ((3 ^ m : ℕ) : ℝ) ≠ 0 by positivity, ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
        linarith only [hmul, hrew]
      have hMsub : Mset.filter E_out ⊆
          (Finset.range (⌊2 * YS⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS) := by
        intro M hM
        simp only [Mset, genPushMset, Finset.mem_filter, Finset.mem_range] at hM ⊢
        have hD3_le_YS' : (D : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ YS := by
          have : (D : ℝ) ≤ ((D + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : D ≤ D + 3)
          nlinarith only [this, hD3_le_YS, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
        have hM_le2 : (M : ℝ) ≤ 2 * YS := by linarith only [hM.1.2.2.1, hD3_le_YS']
        exact ⟨by have := Nat.le_floor hM_le2; omega, hM.2, hM.1.2.1, hM_le2⟩
      have hcard_le : ((Mset.filter E_out).card : ℝ) ≤
          (((Finset.range (⌊2 * YS⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hMsub
      have hsum_good : ∑ M ∈ Mset.filter E_out, avgGood (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
          ((Mset.filter E_out).card : ℝ) *
            ((4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) / ((3 ^ n : ℕ) : ℝ)) := by
        calc _ ≤ ∑ _M ∈ Mset.filter E_out,
              ((4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) / ((3 ^ n : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun M _ => hpt _
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_good (by positivity : (0 : ℝ) ≤ 4 * ((3 ^ n : ℕ) : ℝ) / YS)
      have hrew : (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
          (((Mset.filter E_out).card : ℝ) *
            ((4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) / ((3 ^ n : ℕ) : ℝ))) =
          (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
            (((Mset.filter E_out).card : ℝ) / YS) := by
        field_simp [show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity, ne_of_gt hYS_pos,
          ne_of_gt (Real.sqrt_pos.mpr hn_pos)]; ring
      rw [hrew] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard_le (le_of_lt hYS_pos))
        (by positivity))
    have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 4 * ((3 ^ n : ℕ) : ℝ) / YS)
    rw [mul_add, mul_add] at hmul_tri
    have hcard_W' : (((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
        ((X : ℝ) / 4) ≤
      (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
        ∑ M ∈ Mset.filter E_out, syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) := hcard_W
    have hfine' : (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
        ∑ M ∈ Mset.filter E_out,
          |syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
            avg3 m n hmn (syrSumWeight n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))| ≤
      2 * osc3 m n hmn (syrSumWeight n S) := hfine
    change (((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
      ((X : ℝ) / 4) ≤ _
    linarith only [hcard_W', hmul_tri, hfine', hbad, hgood]

/-- **Master Two-Predicate Weak-`L²` Dyadic Pushforward Bound for `3n + d` (`(d, 6) = 1`)**:
direct `3n + d` generalization of `TaoWeakL2Pushforward.syr_pushforward_dyadic_weakL2_bound`
reusing `sum_osc3_syrSumWeight_superpoly` and `syrSumWeight_weakL2_decomp` verbatim via
`invDModThreePow d n` unit scaling and the boundary strip `N > X / 2 + D * 2^Smax`. -/
theorem gen_syr_pushforward_dyadic_weakL2_bound {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {E_in E_out : ℕ → Prop} {m n X : ℕ} {C Λ η_osc : ℝ}
    (hm1 : 1 ≤ m) (h2mn : 2 * m ≤ n) (hC : 0 ≤ C) (hX16 : 16 ≤ X) (hΛ : 1 ≤ Λ)
    (hX_pow : 8 * (d.natAbs + 3) * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    (hstep : ∀ N ∈ dyadicOdd X, E_in N →
      |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      E_out (genSyrIter d n (N : ℤ)).natAbs)
    (hosc_sum : ∑ S ∈ Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1),
      osc3 m n (by omega) (syrSumWeight n S) ≤ η_osc) :
    (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * ((d.natAbs + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) +
      2 * η_osc +
      4 * (m : ℝ) / Λ +
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
            (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
  set D : ℕ := d.natAbs
  have hmn : m ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  set lam : ℝ := C * Real.sqrt (n : ℝ)
  set Smax : ℕ := ⌊2 * (n : ℝ) + lam⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  obtain ⟨W_good, W_bad, hWg_nn, hWb_nn, hW_split, hWg_le, hWb_le⟩ :=
    syrSumWeight_weakL2_decomp hm1 (Smax + 1) hΛ
  set stripCut : ℕ := X / 2 + D * 2 ^ Smax
  have hstrip_card : (((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ Smax := by
    have hsub : (dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut) ⊆ Finset.Ioc (X / 2) stripCut := by
      intro N hN
      simp only [dyadicOdd, Finset.mem_filter, Finset.mem_Ioc] at hN ⊢
      exact ⟨hN.1.1.1, hN.2⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at hle
    have hsub_eq : stripCut - X / 2 = D * 2 ^ Smax := by omega
    rw [hsub_eq] at hle
    exact_mod_cast hle
  have hsplit_card :
      (((dyadicOdd X).filter E_in).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N : ℕ =>
            lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) +
        (((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card : ℝ) +
        ∑ S ∈ goodS,
          (((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) := by
    have hnat :
        ((dyadicOdd X).filter E_in).card ≤
          ((dyadicOdd X).filter (fun N : ℕ =>
              lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card +
          ((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card +
          ∑ S ∈ goodS,
            ((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card := by
      have hdisj : Set.PairwiseDisjoint (goodS : Set ℕ)
          (fun S => (dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)) := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      rw [← Finset.card_biUnion hdisj]
      refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      intro N hN
      simp only [Finset.mem_filter] at hN
      rw [Finset.mem_union, Finset.mem_union]
      by_cases htyp : |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam
      · by_cases hst : N ≤ stripCut
        · left; right; exact Finset.mem_filter.mpr ⟨hN.1, hst⟩
        · right
          rw [Finset.mem_biUnion]
          have hle_Smax : (genSyrVals d n (N : ℤ)).sum ≤ Smax := Nat.le_floor (by linarith [(abs_le.mp htyp).2])
          exact ⟨(genSyrVals d n (N : ℤ)).sum,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htyp⟩,
            Finset.mem_filter.mpr ⟨hN.1, hN.2, by omega, rfl⟩⟩
      · left; left; exact Finset.mem_filter.mpr ⟨hN.1, lt_of_not_ge htyp⟩
    exact_mod_cast hnat
  have hS_bound : ∀ S ∈ goodS,
      (((dyadicOdd X).filter (fun N : ℕ => E_in N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
        ((X : ℝ) / 4) ≤
      2 * osc3 m n hmn (syrSumWeight n S) +
      2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
            ∑ Z : ZMod (3 ^ m), W_bad S2 Z) +
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := fun S hS =>
    gen_pushforward_fixed_S_bound hd hm1 h2mn hX16 (by linarith only [hΛ])
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1; omega)
      (Finset.mem_filter.mp hS).2 hX_pow hWg_nn hWb_nn hW_split hWg_le hstep
  have hsum_good := Finset.sum_le_sum hS_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_div] at hsum_good
  have hosc_total : ∑ S ∈ goodS, osc3 m n hmn (syrSumWeight n S) ≤ η_osc :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => osc3_nonneg hmn _)) hosc_sum
  have hbad_total :
      ∑ S ∈ goodS, ∑ S2 ∈ Finset.range (S + 1),
        syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z ≤ 2 * (m : ℝ) / Λ := by
    have hle_full :
        ∑ S ∈ goodS, ∑ S2 ∈ Finset.range (S + 1),
          syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z ≤
        ∑ S ∈ Finset.range (Smax + 1), ∑ S2 ∈ Finset.range (S + 1),
          syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
        Finset.sum_nonneg fun S2 _ => mul_nonneg (syrSumProb_nonneg _ _) (Finset.sum_nonneg fun Z _ => hWb_nn S2 Z)
    have hswap :
        ∑ S ∈ Finset.range (Smax + 1), ∑ S2 ∈ Finset.range (S + 1),
          syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z ≤
        ∑ S2 ∈ Finset.range (Smax + 1), ∑ Z : ZMod (3 ^ m), W_bad S2 Z := by
      have hpad : ∀ S ∈ Finset.range (Smax + 1),
          ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z =
          ∑ S2 ∈ Finset.range (Smax + 1),
            if S2 ≤ S then syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z else 0 := by
        intro S hS
        have hSL : S < Smax + 1 := Finset.mem_range.mp hS
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext S2; simp only [Finset.mem_filter, Finset.mem_range]; omega)
          (fun _ _ => rfl)
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      apply Finset.sum_le_sum; intro S2 hS2
      have hS2L : S2 < Smax + 1 := Finset.mem_range.mp hS2
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have hprob : ∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - m) (S - S2) ≤ 1 := by
        have hbij : ∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - m) (S - S2) =
            ∑ t ∈ Finset.range (Smax + 1 - S2), syrSumProb (n - m) t := by
          refine Finset.sum_bij (fun S _ => S - S2)
            (fun S hS => by simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢; omega)
            (fun S₁ hS₁ S₂' hS₂' heq => by simp only [Finset.mem_filter, Finset.mem_range] at hS₁ hS₂'; omega)
            (fun t ht => ⟨t + S2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
              by omega⟩, by omega⟩) (fun _ _ => rfl)
        rw [hbij]; exact sum_syrSumProb_le_one (n - m) (Smax + 1 - S2)
      have hnn : 0 ≤ ∑ Z : ZMod (3 ^ m), W_bad S2 Z := Finset.sum_nonneg fun Z _ => hWb_nn S2 Z
      calc _ ≤ 1 * ∑ Z : ZMod (3 ^ m), W_bad S2 Z := mul_le_mul_of_nonneg_right hprob hnn
        _ = _ := one_mul _
    exact le_trans (le_trans hle_full hswap) hWb_le
  have hatyp := gen_syr_atypical_sum_count_le hd hn1 hC (X := X)
  have hdiv_split := div_le_div_of_nonneg_right hsplit_card (le_of_lt hX4_pos)
  rw [add_div, add_div] at hdiv_split
  have hdiv_atyp :
      (((dyadicOdd X).filter (fun N : ℕ =>
          lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) +
      (((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card : ℝ) / ((X : ℝ) / 4) ≤
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hatyp (le_of_lt hX4_pos)
    have h2 := div_le_div_of_nonneg_right hstrip_card (le_of_lt hX4_pos)
    have hrew :
        (((X : ℝ) / 4) * (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
          (2 : ℝ) ^ Smax + 1) / ((X : ℝ) / 4) + ((D : ℝ) * (2 : ℝ) ^ Smax) / ((X : ℝ) / 4) =
        2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
          (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) := by
      push_cast; field_simp [ne_of_gt hX_pos]; ring
    linarith only [h1, h2, hrew]
  dsimp only [lam] at hdiv_split hdiv_atyp ⊢
  have h4m : 2 * (2 * (m : ℝ) / Λ) = 4 * (m : ℝ) / Λ := by ring
  linarith only [hdiv_split, hdiv_atyp, hsum_good, hosc_total, hbad_total, h4m]

/-! ### 4A.4 Superpolynomial `n^ε` Descent for Every `d` with `Nat.Coprime d.natAbs 6` -/

private theorem gen_log_le_rpow_div {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ δ / δ := by
  have hx_pos : 0 < x := by linarith
  have h1 : δ * Real.log x ≤ Real.exp (δ * Real.log x) := by linarith [Real.add_one_le_exp (δ * Real.log x)]
  rw [mul_comm, ← Real.rpow_def_of_pos hx_pos] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

private theorem gen_log_pow_le_const_mul_rpow (A : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ A ≤ K * x ^ β := by
  cases A with
  | zero =>
    exact ⟨1, by norm_num, fun x hx => by simpa using Real.one_le_rpow hx (le_of_lt hβ)⟩
  | succ A' =>
    set A := A' + 1
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos A')
    set δ : ℝ := β / (A : ℝ)
    have hδ_pos : 0 < δ := div_pos hβ hA_pos
    refine ⟨(1 / δ) ^ A, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hpow := pow_le_pow_left₀ (Real.log_nonneg hx) (gen_log_le_rpow_div hδ_pos hx) A
    have hrhs : (x ^ δ / δ) ^ A = (1 / δ) ^ A * x ^ β := by
      rw [div_pow, ← Real.rpow_natCast (x ^ δ) A, ← Real.rpow_mul (le_of_lt hx_pos),
        div_mul_cancel₀ β (ne_of_gt hA_pos), one_div_pow, div_eq_mul_inv, mul_comm, one_div]
    rwa [hrhs] at hpow

private theorem gen_dyadic_to_prefix_superpoly {E : ℕ → Prop} [DecidablePred E] {A X₀ : ℕ} {K : ℝ}
    (hX₀ : 2 ≤ X₀) (hK : 0 < K)
    (hdyad : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter E).card : ℝ) ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter E).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := gen_log_pow_le_const_mul_rpow A (β := 1 / 2) (by norm_num)
  have hlarge : ∀ X : ℕ, X₀ ^ 2 ≤ X →
      (((Finset.Icc 1 X).filter E).card : ℝ) ≤
        (2 ^ (A + 1) * K + Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro X hX
    have hX2 : 2 ≤ X := le_trans (by nlinarith) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hind : ∀ Y : ℕ, Y ≤ X →
        (((Finset.Icc 1 Y).filter E).card : ℝ) ≤
          2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) + Real.sqrt (X : ℝ) := by
      intro Y
      induction Y using Nat.strongRecOn with
      | ind Y ih =>
        intro hYX
        by_cases hsm : (Y : ℝ) ≤ Real.sqrt (X : ℝ)
        · have hcard : (((Finset.Icc 1 Y).filter E).card : ℝ) ≤ (Y : ℝ) := by
            have := Finset.card_filter_le (Finset.Icc 1 Y) E
            rw [Nat.card_Icc] at this; exact_mod_cast (by omega : _ ≤ Y)
          have hnn : 0 ≤ 2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by positivity
          linarith
        · push Not at hsm
          have hY_ge_X0 : X₀ ≤ Y := by
            have hrt : (X₀ : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [← Real.sqrt_sq (Nat.cast_nonneg X₀)]
              exact Real.sqrt_le_sqrt (by exact_mod_cast hX)
            exact_mod_cast le_of_lt (lt_of_le_of_lt hrt hsm)
          have hih := ih (Y / 2) (by omega) (by omega)
          have hpart : Finset.Icc 1 Y = Finset.Icc 1 (Y / 2) ∪ Finset.Ioc (Y / 2) Y := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hdisj : Disjoint (Finset.Icc 1 (Y / 2)) (Finset.Ioc (Y / 2) Y) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
          have hcard_add :
              (((Finset.Icc 1 Y).filter E).card : ℝ) =
                (((Finset.Icc 1 (Y / 2)).filter E).card : ℝ) +
                (((Finset.Ioc (Y / 2) Y).filter E).card : ℝ) := by
            rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj), Nat.cast_add]
          have hlogY : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) (le_of_lt hsm)
            rw [Real.log_sqrt (le_of_lt hX_pos)] at h1; linarith
          have hdy' : (((Finset.Ioc (Y / 2) Y).filter E).card : ℝ) ≤
              ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by
            have hpow := pow_le_pow_left₀ (by positivity) hlogY A
            have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ K * (Y : ℝ)) (by positivity) hpow
            have hrew : K * (Y : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A =
                ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by
              rw [mul_pow, one_div_pow]; field_simp [ne_of_gt (pow_pos hlogX_pos A)]
            linarith [hdyad Y hY_ge_X0]
          have hY2_le : ((Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / 2 := by
            have : ((Y / 2 : ℕ) : ℝ) * 2 ≤ (Y : ℝ) := by exact_mod_cast Nat.div_mul_le_self Y 2
            linarith
          have hcoef_nn : 0 ≤ (2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A := by positivity
          nlinarith
    have hrt_bound : Real.sqrt (X : ℝ) ≤ Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h1 := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
      rw [← Real.sqrt_eq_rpow] at h1
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A
          ≤ Real.sqrt (X : ℝ) * (Ksqrt * Real.sqrt (X : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Ksqrt * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = Ksqrt * (X : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hX_pos)]
    have hrew : 2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (X : ℝ) +
        Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (2 ^ (A + 1) * K + Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by rw [pow_succ]; ring
    linarith [hind X le_rfl]
  set Cbig : ℝ := 2 ^ (A + 1) * K + Ksqrt
  set Csmall : ℝ := (Real.log ((X₀ ^ 2 : ℕ) : ℝ)) ^ A + 1
  refine ⟨max Cbig Csmall + 1, by positivity, fun X hX2 => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hXbig : X₀ ^ 2 ≤ X
  · have h1 := hlarge X hXbig
    have hle : Cbig ≤ max Cbig Csmall + 1 := by linarith [le_max_left Cbig Csmall]
    have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
    nlinarith [show Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A = Cbig * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) by ring,
      show (max Cbig Csmall + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (max Cbig Csmall + 1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) by ring]
  · have hcard : (((Finset.Icc 1 X).filter E).card : ℝ) ≤ (X : ℝ) := by
      have := Finset.card_filter_le (Finset.Icc 1 X) E
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : _ ≤ X)
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ Csmall := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : X ≤ X₀ ^ 2) : (X : ℝ) ≤ ((X₀ ^ 2 : ℕ) : ℝ))
      have h2 := pow_le_pow_left₀ (le_of_lt hlogX_pos) h1 A
      dsimp only [Csmall]; linarith
    have h1_le : (1 : ℝ) ≤ (max Cbig Csmall + 1) / (Real.log (X : ℝ)) ^ A := by
      rw [one_le_div (pow_pos hlogX_pos A)]; linarith [le_max_right Cbig Csmall]
    have hmul := mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg X)
    linarith [show (max Cbig Csmall + 1) / (Real.log (X : ℝ)) ^ A * (X : ℝ) =
      (max Cbig Csmall + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A by ring]

private theorem gen_superpoly_odd_scale_and_step {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {θ C : ℝ} {X n : ℕ}
    (hθ0 : 0 < θ)
    (hX_2_100 : 2 ^ 100 ≤ X)
    (hL_1000 : 1000 ≤ Real.log (X : ℝ) / Real.log 2)
    (hn_le : (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 5)
    (hn_ge : (Real.log (X : ℝ) / Real.log 2) / 5 - 1 < (n : ℝ))
    (hn_ge100 : 100 ≤ n)
    (hCsqrt_le_L200 : C * Real.sqrt (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 200)
    (h8Dpow : 8 * (d.natAbs + 3) * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X) :
    (∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        2 * targetScale n S X ≤ (X : ℝ) ^ ((93 : ℝ) / 100) ∧
        (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X) ∧
    (∀ N ∈ dyadicOdd X,
        (Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (genCollatzMinAbs d (N : ℤ) : ℝ)) →
        |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        Odd (genSyrIter d n (N : ℤ)).natAbs ∧
        ((genSyrIter d n (N : ℤ)).natAbs : ℝ) ^ θ ≤
          (genCollatzMinAbs d ((genSyrIter d n (N : ℤ)).natAbs : ℤ) : ℝ)) := by
  set D : ℕ := d.natAbs
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos 100) hX_2_100)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hYS_bounds : ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      2 * targetScale n S X ≤ (X : ℝ) ^ ((93 : ℝ) / 100) ∧
      (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X := by
    intro S hS
    have hS_lo : 2 * (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (S : ℝ) := by linarith [(abs_le.mp hS).1]
    have hS_hi : (S : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) := by linarith [(abs_le.mp hS).2]
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    have hlogYS : Real.log (targetScale n S X) =
        (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) * Real.log 2 := by
      unfold targetScale
      rw [Real.log_mul (by positivity) (ne_of_gt hX_pos),
        Real.log_div (by positivity) (by positivity),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
      dsimp only [L]; field_simp [ne_of_gt hlog2_pos]; ring
    constructor
    · have hlog_le : Real.log (2 * targetScale n S X) ≤ Real.log ((X : ℝ) ^ ((93 : ℝ) / 100)) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hYS_pos), hlogYS, Real.log_rpow hX_pos]
        have hlogX_eq : Real.log (X : ℝ) = L * Real.log 2 := by
          dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
        rw [hlogX_eq]
        have h1 : (n : ℝ) * (Real.log 3 / Real.log 2) ≤ (8 / 5 : ℝ) * (n : ℝ) := by
          nlinarith only [log_three_div_log_two_lt, hn_pos]
        have hcoef : 1 + (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) ≤ (93 / 100 : ℝ) * L := by
          linarith only [h1, hS_lo, hn_ge, hCsqrt_le_L200, hL_1000]
        nlinarith only [hcoef, hlog2_pos]
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    · have hlog_ge : Real.log ((X : ℝ) ^ ((1 : ℝ) / 2)) ≤ Real.log (targetScale n S X) := by
        rw [hlogYS, Real.log_rpow hX_pos]
        have hlogX_eq : Real.log (X : ℝ) = L * Real.log 2 := by
          dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
        rw [hlogX_eq]
        have h1 : (3 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2) := by
          nlinarith only [log_three_div_log_two_gt, hn_pos]
        have hcoef : (1 / 2 : ℝ) * L ≤ L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ) := by
          linarith only [h1, hS_hi, hn_le, hCsqrt_le_L200, hL_1000]
        nlinarith only [hcoef, hlog2_pos]
      exact (Real.log_le_log_iff (by positivity) hYS_pos).mp hlog_ge
  refine ⟨hYS_bounds, fun N hN_dyad hEN hS_cond => ?_⟩
  set S := (genSyrVals d n (N : ℤ)).sum
  set Mz := genSyrIter d n (N : ℤ)
  set M := Mz.natAbs
  have hS_le_Smax : S ≤ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ :=
    Nat.le_floor (by linarith [(abs_le.mp hS_cond).2])
  have h8D_2S : 8 * (D + 3) * 2 ^ S ≤ X :=
    le_trans (Nat.mul_le_mul_left (8 * (D + 3)) (Nat.pow_le_pow_right (by decide) hS_le_Smax)) h8Dpow
  have hD3_le_YS : 8 * ((D + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ targetScale n S X := by
    unfold targetScale
    have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    have hR : 8 * ((D + 3 : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h8D_2S
    nlinarith only [hR, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
  have hN_Ioc := (Finset.mem_filter.mp hN_dyad).1
  have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp hN_Ioc).1
  have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
  have haff := genSyrIter_affine_eq d n (N : ℤ)
  have hc_lt : syrAffineConst (genSyrVals d n (N : ℤ)) < 3 ^ n * 2 ^ S := by
    have h := syrAffineConst_lt (genSyrVals d n (N : ℤ)); rwa [genSyrVals_length] at h
  -- Since `8 * (D + 3) * 2^S ≤ X` and `X / 2 < N`, `3^n * N > D * 3^n * 2^S`, so `Mz > 0`!
  have hMz_pos : 0 < Mz := by
    have hD2S_lt_N : D * 2 ^ S < N := by
      have hmul_ex : 8 * (D + 3) * 2 ^ S = 8 * (D * 2 ^ S) + 24 * 2 ^ S := by ring
      omega
    have h1 : (D : ℤ) * ((3 ^ n * 2 ^ S : ℕ) : ℤ) < (3 : ℤ) ^ n * (N : ℤ) := by
      have hnat : D * (3 ^ n * 2 ^ S) < 3 ^ n * N := by
        calc D * (3 ^ n * 2 ^ S) = 3 ^ n * (D * 2 ^ S) := by ring
          _ < 3 ^ n * N := Nat.mul_lt_mul_of_pos_left hD2S_lt_N (by positivity)
      exact_mod_cast hnat
    have hd_ge : -(D : ℤ) ≤ d := by omega
    have hsc_lt : ((syrAffineConst (genSyrVals d n (N : ℤ)) : ℕ) : ℤ) < ((3 ^ n * 2 ^ S : ℕ) : ℤ) := by
      exact_mod_cast hc_lt
    have hsc_nn : (0 : ℤ) ≤ (syrAffineConst (genSyrVals d n (N : ℤ)) : ℤ) := Nat.cast_nonneg _
    have hprod_pos : (0 : ℤ) < (2 : ℤ) ^ S * Mz := by nlinarith
    have h2posZ : (0 : ℤ) < (2 : ℤ) ^ S := by positivity
    nlinarith
  have hM_eq_Mz : (M : ℤ) = Mz := Int.natAbs_of_nonneg (le_of_lt hMz_pos)
  have hModd : Odd M := by
    have hMz_odd := genSyrIter_odd_of_pos hd (by omega : 1 ≤ n) (N : ℤ)
    rw [Nat.odd_iff]; rcases hMz_odd with ⟨r, hr⟩; omega
  refine ⟨hModd, ?_⟩
  have hM_le_2YS : (M : ℝ) ≤ 2 * targetScale n S X := by
    have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) =
        ((3 ^ n : ℕ) : ℝ) * (N : ℝ) + (d : ℝ) * (syrAffineConst (genSyrVals d n (N : ℤ)) : ℝ) := by
      have haff' : (2 : ℤ) ^ S * (M : ℤ) = (3 : ℤ) ^ n * (N : ℤ) + d * (syrAffineConst (genSyrVals d n (N : ℤ)) : ℤ) := by
        rw [hM_eq_Mz]; exact haff
      exact_mod_cast haff'
    have hd_le : (d : ℝ) * (syrAffineConst (genSyrVals d n (N : ℤ)) : ℝ) ≤
        (D : ℝ) * (((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ)) := by
      have h1 : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : d ≤ (D : ℤ))
      have h2 : (syrAffineConst (genSyrVals d n (N : ℤ)) : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hc_lt
      calc (d : ℝ) * (syrAffineConst (genSyrVals d n (N : ℤ)) : ℝ)
          ≤ (D : ℝ) * (syrAffineConst (genSyrVals d n (N : ℤ)) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ (D : ℝ) * (((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)
    have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
    have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
    have hM_YS : (M : ℝ) ≤ targetScale n S X + (D : ℝ) * ((3 ^ n : ℕ) : ℝ) := by
      unfold targetScale
      have hmul : ((2 ^ S : ℕ) : ℝ) *
          (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) + (D : ℝ) * ((3 ^ n : ℕ) : ℝ)) =
          ((3 ^ n : ℕ) : ℝ) * (X : ℝ) + (D : ℝ) * (((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ)) := by
        field_simp [ne_of_gt h2pos]
      nlinarith only [haffR, hd_le, hNR, hmul, h2pos, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
    have hD3_le : (D : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ targetScale n S X := by
      have : (D : ℝ) ≤ ((D + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : D ≤ D + 3)
      nlinarith [hD3_le_YS, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
    linarith
  have hM_le_X93 : (M : ℝ) ≤ (X : ℝ) ^ ((93 : ℝ) / 100) := le_trans hM_le_2YS (hYS_bounds S hS_cond).1
  have hM_rpow : (M : ℝ) ^ θ ≤ (X : ℝ) ^ ((93 / 100 : ℝ) * θ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_X93 (le_of_lt hθ0)
    rwa [← Real.rpow_mul (le_of_lt hX_pos)] at h1
  have hN_gt_half : (X : ℝ) / 2 ≤ (N : ℝ) := by
    have hR : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : X ≤ 2 * N)
    linarith
  have hX_margin : (X : ℝ) ^ ((93 / 100 : ℝ) * θ) ≤ ((X : ℝ) / 2) ^ ((94 / 100 : ℝ) * θ) := by
    rw [Real.div_rpow (le_of_lt hX_pos) (by norm_num), le_div_iff₀ (by positivity)]
    have h2_le : (2 : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (X : ℝ) ^ ((1 / 100 : ℝ) * θ) := by
      have h2_100 : (2 : ℝ) ^ (100 : ℝ) ≤ (X : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hX_2_100
      have h1 := Real.rpow_le_rpow (by positivity) h2_100 (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * θ)
      rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * ((1 / 100 : ℝ) * θ) = θ by ring] at h1
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h1
    have hadd : (X : ℝ) ^ ((93 / 100 : ℝ) * θ) * (X : ℝ) ^ ((1 / 100 : ℝ) * θ) =
        (X : ℝ) ^ ((94 / 100 : ℝ) * θ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [← hadd]; exact mul_le_mul_of_nonneg_left h2_le (by positivity)
  have hN_rpow : ((X : ℝ) / 2) ^ ((94 / 100 : ℝ) * θ) ≤ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) :=
    Real.rpow_le_rpow (by positivity) hN_gt_half (by positivity)
  have hN_oddZ : Odd (N : ℤ) := by rcases hEN.1 with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
  have hmin_le : (genCollatzMinAbs d (N : ℤ) : ℝ) ≤ (genCollatzMinAbs d (M : ℤ) : ℝ) := by
    rw [hM_eq_Mz]
    exact Nat.cast_le.mpr (genCollatzMinAbs_le_genCollatzMinAbs_syrIter hd n hN_oddZ)
  linarith only [hM_rpow, hX_margin, hN_rpow, hEN.2, hmin_le]

private theorem gen_superpoly_odd_bulk_bound
    (E_out : ℕ → Prop) [DecidablePred E_out] {A X n m : ℕ} {C K_ih : ℝ}
    (hKih_pos : 0 < K_ih) (hC_nn : 0 ≤ C)
    (hIH_bound : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter E_out).card : ℝ) ≤ K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6))
    (hX_2_100 : 2 ^ 100 ≤ X)
    (hn_ge100 : 100 ≤ n) (hm1 : 1 ≤ m)
    (hm_le_logX : (m : ℝ) ≤ Real.log (X : ℝ))
    (hC_le_m : C ≤ (m : ℝ))
    (hYS_lo : ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X) :
    (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * (m : ℝ) ^ (A + 2) / Real.sqrt (n : ℝ)) *
      ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
          (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
    (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) / (Real.log (X : ℝ)) ^ A := by
  have hX4 : 4 ≤ X := le_trans (show 4 ≤ 2 ^ 100 from le_trans (by norm_num : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 100))) hX_2_100
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrt_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sqrt_le_sqrt (by exact_mod_cast hX4 : (4 : ℝ) ≤ (X : ℝ))
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  set Λ : ℝ := (m : ℝ) ^ (A + 2)
  set gS := (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
    (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
  have htermS : ∀ S ∈ gS,
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
    intro S hS
    have hYS_ge_rt := hYS_lo S (Finset.mem_filter.mp hS).2
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    set Y := ⌊2 * targetScale n S X⌋₊
    have hY_ge_rt : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) := by
      have h1 : 2 * targetScale n S X - 1 < (Y : ℝ) := by linarith [Nat.lt_floor_add_one (2 * targetScale n S X)]
      linarith only [h1, hYS_ge_rt, hrt_ge2]
    have hY2 : 2 ≤ Y := by exact_mod_cast (le_trans hrt_ge2 hY_ge_rt)
    have hsub : (Finset.range (Y + 1)).filter
          (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X) ⊆
        (Finset.Icc 1 Y).filter E_out := by
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hM ⊢
      have hM1 : 1 ≤ M := by exact_mod_cast le_of_lt (by linarith only [hM.2.2.1, hYS_ge_rt, hrt_ge2] : (1 : ℝ) < (M : ℝ))
      exact ⟨⟨hM1, by omega⟩, hM.2.1⟩
    have hcard_Y := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hIH_bound Y hY2)
    have hY_le : (Y : ℝ) ≤ 2 * targetScale n S X := Nat.floor_le (by positivity)
    have hlogY : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hY_ge_rt; rwa [Real.log_rpow hX_pos] at h1
    have hpow_log := pow_le_pow_left₀ (by positivity) hlogY (2 * A + 6)
    have h1 : K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6) ≤
        K_ih * (2 * targetScale n S X) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 6) :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le (le_of_lt hKih_pos)) (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log)
    have h2 := div_le_div_of_nonneg_right (le_trans hcard_Y h1) (le_of_lt hYS_pos)
    have hrew : K_ih * (2 * targetScale n S X) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 6) /
        targetScale n S X = 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
      rw [mul_pow, one_div_pow]; field_simp [ne_of_gt hYS_pos, ne_of_gt (pow_pos hlogX_pos (2 * A + 6))]
    linarith only [h2, hrew]
  have hgS_card : (gS.card : ℝ) ≤ 3 * (m : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (gS.card : ℝ) ≤ 2 * (C * Real.sqrt (n : ℝ)) + 1 := by
      by_cases hne : gS.Nonempty
      · set kmin := gS.min' hne; set kmax := gS.max' hne
        have hmin_le : kmin ≤ kmax := Finset.min'_le gS kmax (Finset.max'_mem gS hne)
        have hsub : gS ⊆ Finset.Icc kmin kmax := fun S hS =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le gS S hS, Finset.le_max' gS S hS⟩
        have hc : gS.card ≤ kmax - kmin + 1 := by have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
        have hlo := (abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem gS hne)).2).1
        have hhi := (abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem gS hne)).2).2
        have hcR : (gS.card : ℝ) ≤ ((kmax - kmin + 1 : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le] at hcR; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith only [h1, hC_le_m, hrt_ge1, hm1R]
  have hsum_le :
      ∑ S ∈ gS,
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      (3 * (m : ℝ) * Real.sqrt (n : ℝ)) *
        (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
    calc ∑ S ∈ gS,
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)
        ≤ ∑ _S ∈ gS, (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6)) :=
          Finset.sum_le_sum htermS
      _ = (gS.card : ℝ) * (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (m : ℝ) * Real.sqrt (n : ℝ)) *
            (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6)) :=
          mul_le_mul_of_nonneg_right hgS_card (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ))
  have hpow_m : (m : ℝ) ^ 2 * Λ * (m : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 6) := by
    rw [show (m : ℝ) ^ 2 * Λ * (m : ℝ) = (m : ℝ) ^ (A + 5) by dsimp only [Λ]; rw [← pow_add, ← pow_succ]; congr 1; omega]
    have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (by positivity) (by exact_mod_cast hX_2_100 : ((2 ^ 100 : ℕ) : ℝ) ≤ (X : ℝ))
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h; push_cast at h; nlinarith only [h, log_two_gt_069]
    calc (m : ℝ) ^ (A + 5) ≤ (Real.log (X : ℝ)) ^ (A + 5) := pow_le_pow_left₀ (le_of_lt hm_pos) hm_le_logX (A + 5)
      _ ≤ (Real.log (X : ℝ)) ^ (A + 6) := by
          have hps : (Real.log (X : ℝ)) ^ (A + 6) = (Real.log (X : ℝ)) ^ (A + 5) * Real.log (X : ℝ) := by
            rw [show A + 6 = (A + 5) + 1 by omega, pow_succ]
          rw [hps]
          nlinarith only [hlog_ge1, pow_nonneg (le_of_lt hlogX_pos) (A + 5)]
  have hcancel :
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ((3 * (m : ℝ) * Real.sqrt (n : ℝ)) *
          (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6))) =
      (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) *
        (((m : ℝ) ^ 2 * Λ * (m : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos), ne_of_gt (pow_pos hlogX_pos (2 * A + 6))]
    ring
  have hdiv : ((m : ℝ) ^ 2 * Λ * (m : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A + 6) ≤ 1 / (Real.log (X : ℝ)) ^ A := by
    have hpow_split : (Real.log (X : ℝ)) ^ (2 * A + 6) = (Real.log (X : ℝ)) ^ (A + 6) * (Real.log (X : ℝ)) ^ A := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, div_le_div_iff₀ (by positivity) (pow_pos hlogX_pos A), one_mul]
    exact mul_le_mul_of_nonneg_right hpow_m (by positivity)
  have hfinal := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6))
  rw [mul_one_div] at hfinal
  linarith only [hmul, hcancel, hfinal]

private theorem gen_superpoly_odd_dyadic_step {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {θ Ctot K_ih Ksqrt : ℝ} {A X : ℕ}
    (hθ0 : 0 < θ) (hCtot_pos : 0 < Ctot) (hKih_pos : 0 < K_ih) (hKsqrt_pos : 0 < Ksqrt)
    (hosc_tot : ∀ m n L : ℕ, 1 ≤ m → (h : m ≤ n) →
      ∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ Ctot * (m : ℝ) ^ (-(((A + 1 : ℕ) : ℝ))))
    (hIH_bound : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter
          (fun M : ℕ => Odd M ∧ (M : ℝ) ^ θ ≤ (genCollatzMinAbs d (M : ℤ) : ℝ))).card : ℝ) ≤
        K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6))
    (hsqrt_log : ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ (A + 1) ≤ Ksqrt * x ^ ((1 : ℝ) / 2))
    (hX_2100 : 2 ^ 100 ≤ X)
    (hX_Dsq : (8 * (d.natAbs + 3)) ^ 2 + 1 ≤ X)
    (hL_ge : max 1000 (max ((10 : ℝ) ^ 12 * ((A + 1 : ℕ) : ℝ) ^ 2) ((24 * ((A + 1 : ℕ) : ℝ) + 1) * 1000)) ≤
      Real.log (X : ℝ) / Real.log 2) :
    (((Finset.Ioc (X / 2) X).filter
        (fun N : ℕ => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (genCollatzMinAbs d (N : ℤ) : ℝ))).card : ℝ) ≤
      ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) +
        4 * ((d.natAbs + 2 : ℕ) : ℝ) * Ksqrt) * (25 : ℝ) ^ (A + 1)) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set D : ℕ := d.natAbs
  let E_in : ℕ → Prop := fun N => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (genCollatzMinAbs d (N : ℤ) : ℝ)
  let E_out : ℕ → Prop := fun M => Odd M ∧ (M : ℝ) ^ θ ≤ (genCollatzMinAbs d (M : ℤ) : ℝ)
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set A1 : ℝ := ((A + 1 : ℕ) : ℝ)
  have hA1_pos : 0 < A1 := by positivity
  have hX16 : 16 ≤ X := le_trans (show 16 ≤ 2 ^ 100 from le_trans (by norm_num : 16 ≤ 2 ^ 4)
    (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 100))) hX_2100
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hX_2100 : ((2 ^ 100 : ℕ) : ℝ) ≤ (X : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; push_cast at h1; linarith [log_two_gt_069]
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hL_1000 : 1000 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_A1 : (10 : ℝ) ^ 12 * A1 ^ 2 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
  have hL_pos : 0 < L := by linarith only [hL_1000]
  set n : ℕ := ⌊L / 5⌋₊
  set m : ℕ := n / 4
  have hn_le : (n : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have hn_ge : L / 5 - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (L / 5)]
  have hn_ge100 : 100 ≤ n := by exact_mod_cast (by linarith only [hn_ge, hL_1000] : (100 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have h2mn : 2 * m ≤ n := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge_L25 : L / 25 ≤ (m : ℝ) := by
    have h4m : n - 3 ≤ 4 * m := by dsimp only [m]; omega
    have h4mR : (n : ℝ) - 3 ≤ 4 * (m : ℝ) := by
      have hcast : ((n - 3 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast h4m
      rw [Nat.cast_sub (by omega : 3 ≤ n)] at hcast; push_cast at hcast; linarith only [hcast]
    linarith only [h4mR, hn_ge, hL_1000]
  have hm_ge_logX25 : Real.log (X : ℝ) / 25 ≤ (m : ℝ) := by
    have hL_ge_log : Real.log (X : ℝ) ≤ L := by
      dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith only [log_two_lt_070, hlogX_pos]
    linarith only [hL_ge_log, hm_ge_L25]
  have hm_le_logX : (m : ℝ) ≤ Real.log (X : ℝ) := by
    have hm_le_n4 : (m : ℝ) ≤ (n : ℝ) / 4 := by
      have hR : 4 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 4 * m ≤ n)
      linarith only [hR]
    have hL_le : L ≤ 2 * Real.log (X : ℝ) := by
      dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [log_two_gt_069, hlogX_pos]
    linarith only [hm_le_n4, hn_le, hL_le]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := gen_log_le_rpow_div (δ := 1 / 2) (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
    rw [← Real.sqrt_eq_rpow] at h; linarith only [h]
  set C : ℝ := Real.sqrt (12 * A1 * Real.log (n : ℝ))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hC_sq : C ^ 2 = 12 * A1 * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hCsqrt_le_L200 : C * Real.sqrt (n : ℝ) ≤ L / 200 := by
    have hsq_le : (C * Real.sqrt (n : ℝ)) ^ 2 ≤ (L / 200) ^ 2 := by
      rw [mul_pow, hC_sq, Real.sq_sqrt (le_of_lt hn_pos)]
      have hn_le_L : (n : ℝ) ≤ L := by linarith only [hn_le, hL_pos]
      have hrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt L := Real.sqrt_le_sqrt hn_le_L
      have h1 : 12 * A1 * Real.log (n : ℝ) * (n : ℝ) ≤ 24 * A1 * Real.sqrt L * L := by
        have ha : 12 * A1 * Real.log (n : ℝ) ≤ 24 * A1 * Real.sqrt L := by nlinarith only [hA1_pos, hlogn_le, hrt_le]
        nlinarith only [ha, hn_le_L, hn_pos, show 0 ≤ 24 * A1 * Real.sqrt L by positivity]
      have hrtL_ge : 1000000 * A1 ≤ Real.sqrt L := by
        have hsq : (1000000 * A1) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hL_pos)]
          have h12 : (10 : ℝ) ^ 12 = (1000000 : ℝ) ^ 2 := by norm_num
          nlinarith only [hL_A1, h12]
        nlinarith only [hsq, hA1_pos, Real.sqrt_nonneg L]
      have h2 : 24 * A1 * Real.sqrt L ≤ L / 40000 := by
        nlinarith only [hrtL_ge, Real.mul_self_sqrt (le_of_lt hL_pos), Real.sqrt_nonneg L]
      nlinarith only [h1, h2, hL_pos]
    nlinarith only [hsq_le, hC_nn, Real.sqrt_nonneg (n : ℝ), hL_pos]
  have hC_le_m : C ≤ (m : ℝ) := by
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hC_le : C ≤ L / 200 := by nlinarith only [hCsqrt_le_L200, hrt_ge1, hC_nn]
    linarith only [hC_le, hm_ge_L25, hL_pos]
  have hC_le_2sqrt : C ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : C ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [hC_sq, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      have h1 : 12 * A1 * Real.log (n : ℝ) ≤ 24 * A1 * Real.sqrt (n : ℝ) := by nlinarith only [hA1_pos, hlogn_le]
      have hrt_big : 24 * A1 ≤ 4 * Real.sqrt (n : ℝ) := by
        have hsq' : (6 * A1) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hn_pos)]
          have hA1_ge1 : (1 : ℝ) ≤ A1 := by dsimp only [A1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
          have h12 : (10 : ℝ) ^ 12 = 1000000000000 := by norm_num
          have hA1_sq : (6 * A1) ^ 2 ≤ L / 6 := by nlinarith only [hL_A1, hA1_ge1, h12]
          linarith only [hA1_sq, hn_ge, hL_1000]
        nlinarith only [hsq', hA1_pos, Real.sqrt_nonneg (n : ℝ)]
      nlinarith only [h1, hrt_big, Real.sqrt_nonneg (n : ℝ), Real.mul_self_sqrt (le_of_lt hn_pos)]
    nlinarith only [hsq, hC_nn, Real.sqrt_nonneg (n : ℝ)]
  set Smax : ℕ := ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊
  have hSmax_le : (Smax : ℝ) ≤ (41 / 100 : ℝ) * L := by
    have h1 : (Smax : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
    linarith only [h1, hn_le, hCsqrt_le_L200, hL_pos]
  have h2Smax_le_sqrtX : ((2 ^ Smax : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hlhs : ((2 ^ Smax : ℕ) : ℝ) = Real.exp ((Smax : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hrhs : Real.sqrt (X : ℝ) = Real.exp ((L / 2) * Real.log 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1; dsimp only [L]; field_simp [ne_of_gt hlog2_pos]
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hSmax_le, hL_pos]) (le_of_lt hlog2_pos))
  have h8D_le_sqrtX : ((8 * (D + 3) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((8 * (D + 3) : ℕ) : ℝ))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (8 * (D + 3)) ^ 2 ≤ X))
  have h8Dpow : 8 * (D + 3) * 2 ^ Smax ≤ X := by
    have hR : ((8 * (D + 3) * 2 ^ Smax : ℕ) : ℝ) ≤ (X : ℝ) := by
      rw [Nat.cast_mul]
      calc ((8 * (D + 3) : ℕ) : ℝ) * ((2 ^ Smax : ℕ) : ℝ)
          ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := mul_le_mul h8D_le_sqrtX h2Smax_le_sqrtX (by positivity) (by positivity)
        _ = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
    exact_mod_cast hR
  rcases gen_superpoly_odd_scale_and_step hd hθ0 hX_2100 hL_1000 hn_le hn_ge hn_ge100 hCsqrt_le_L200 h8Dpow with
    ⟨hYS_bounds, hstep_impl⟩
  set Λ : ℝ := (m : ℝ) ^ (A + 2)
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by exact_mod_cast hm1)
  have hpush := gen_syr_pushforward_dyadic_weakL2_bound hd (E_in := E_in) (E_out := E_out)
    hm1 h2mn hC_nn hX16 hΛ1 h8Dpow hstep_impl (hosc_tot m n (Smax + 1) hm1 (by omega))
  have hm_rpow : (m : ℝ) ^ (-A1) ≤ (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
    have h1 : (m : ℝ) ^ (-A1) = 1 / (m : ℝ) ^ (A + 1) := by
      dsimp only [A1]; rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast, one_div]
    rw [h1, div_le_div_iff₀ (by positivity) (pow_pos hlogX_pos A)]
    have h2 : (Real.log (X : ℝ) / 25) ^ (A + 1) ≤ (m : ℝ) ^ (A + 1) :=
      pow_le_pow_left₀ (by positivity) hm_ge_logX25 (A + 1)
    rw [div_pow, div_le_iff₀ (by positivity)] at h2
    have h3 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [pow_succ]; nlinarith only [hlogX_ge1, pow_nonneg (le_of_lt hlogX_pos) A]
    linarith only [h2, h3]
  have hterm1 : 2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) ≤
      4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
    have he1 : Real.exp (-(C ^ 2 / 12)) = (n : ℝ) ^ (-A1) := by
      rw [hC_sq, show -(12 * A1 * Real.log (n : ℝ) / 12) = Real.log (n : ℝ) * (-A1) by ring,
        ← Real.rpow_def_of_pos hn_pos]
    have he2 : Real.exp (-(C * Real.sqrt (n : ℝ) / 6)) ≤ Real.exp (-(C ^ 2 / 12)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hC_le_2sqrt, hC_nn])
    have hn_le_m : (n : ℝ) ^ (-A1) ≤ (m : ℝ) ^ (-A1) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast (by omega : m ≤ n)) (by linarith only [hA1_pos])
    have h4rew : 4 * ((25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A) =
        4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by ring
    linarith only [he1, he2, hn_le_m, hm_rpow, h4rew]
  have hterm2 : (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) ≤
      4 * ((D + 2 : ℕ) : ℝ) * Ksqrt / (Real.log (X : ℝ)) ^ A := by
    have hrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
    have hnum : 4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4 ≤ 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) := by
      have h2pow : (2 : ℝ) ^ Smax = ((2 ^ Smax : ℕ) : ℝ) := by push_cast; rfl
      rw [h2pow]
      have hD12 : ((D + 2 : ℕ) : ℝ) = ((D + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hDnn : (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by positivity
      nlinarith only [h2Smax_le_sqrtX, hrt1, hD12, hDnn]
    have hdiv_rt : 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) / (X : ℝ) =
        4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) := by
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
      calc 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) / (X : ℝ)
          = 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by rw [hsq]
        _ = 4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) := by
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hX_pos)]
    have hinv_rt : 1 / Real.sqrt (X : ℝ) ≤ Ksqrt / (Real.log (X : ℝ)) ^ A := by
      have h1 := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
      rw [← Real.sqrt_eq_rpow] at h1
      have h2 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
        rw [pow_succ]; nlinarith only [hlogX_ge1, pow_nonneg (le_of_lt hlogX_pos) A]
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hX_pos) (pow_pos hlogX_pos A), one_mul]
      linarith only [h1, h2]
    have hstep1 : (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) ≤
        4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) := by
      rw [← hdiv_rt]; exact div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
    have hstep2 := mul_le_mul_of_nonneg_left hinv_rt (by positivity : (0 : ℝ) ≤ 4 * ((D + 2 : ℕ) : ℝ))
    rw [mul_one_div, mul_div_assoc'] at hstep2
    linarith only [hstep1, hstep2]
  have hterm3 : 2 * (Ctot * (m : ℝ) ^ (-A1)) ≤ 2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
    have h1 := mul_le_mul_of_nonneg_left hm_rpow (by positivity : (0 : ℝ) ≤ 2 * Ctot)
    have h2 : 2 * Ctot * ((25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A) =
        2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by ring
    linarith only [h1, h2]
  have hterm4 : 4 * (m : ℝ) / Λ ≤ 4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
    have hrew : 4 * (m : ℝ) / Λ = 4 * (m : ℝ) ^ (-A1) := by
      dsimp only [Λ, A1]
      rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast, show A + 2 = (A + 1) + 1 by omega, pow_succ]
      field_simp [ne_of_gt hm_pos]
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hm_rpow (by norm_num : (0 : ℝ) ≤ 4)
    have h2 : 4 * ((25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A) =
        4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by ring
    linarith only [h1, h2]
  have hterm5 := gen_superpoly_odd_bulk_bound E_out hKih_pos hC_nn hIH_bound hX_2100 hn_ge100 hm1
    hm_le_logX hC_le_m (fun S hS => (hYS_bounds S hS).2)
  have h25_ge1 : (1 : ℝ) ≤ (25 : ℝ) ^ (A + 1) := one_le_pow₀ (by norm_num)
  have hcard_eq :
      (((Finset.Ioc (X / 2) X).filter
          (fun N : ℕ => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (genCollatzMinAbs d (N : ℤ) : ℝ))).card : ℝ) =
      (((@Finset.filter ℕ E_in (fun a => Classical.propDecidable (E_in a)) (dyadicOdd X)).card : ℕ) : ℝ) := by
    congr 1; congr 1; ext N
    simp only [dyadicOdd, E_in, Finset.mem_filter]
    exact ⟨fun ⟨hI, hE⟩ => ⟨⟨hI, hE.1⟩, hE⟩, fun ⟨⟨hI, _⟩, hE⟩ => ⟨hI, hE⟩⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (X : ℝ) / 4)] at hpush
  rw [hcard_eq]
  have h5' : (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) / (Real.log (X : ℝ)) ^ A ≤
      (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A :=
    div_le_div_of_nonneg_right
      (by nlinarith only [h25_ge1, show (0 : ℝ) ≤ 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) by positivity])
      (by positivity)
  have h2' : 4 * ((D + 2 : ℕ) : ℝ) * Ksqrt / (Real.log (X : ℝ)) ^ A ≤
      4 * ((D + 2 : ℕ) : ℝ) * Ksqrt * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A :=
    div_le_div_of_nonneg_right
      (by nlinarith only [h25_ge1, show (0 : ℝ) ≤ 4 * ((D + 2 : ℕ) : ℝ) * Ksqrt by positivity])
      (by positivity)
  set Ktot : ℝ := (4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) +
    4 * ((D + 2 : ℕ) : ℝ) * Ksqrt) * (25 : ℝ) ^ (A + 1)
  have hsum_rhs :
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) +
      2 * (Ctot * (m : ℝ) ^ (-A1)) +
      4 * (m : ℝ) / Λ +
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) /
            targetScale n S X) ≤ Ktot / (Real.log (X : ℝ)) ^ A := by
    have hrew :
        4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
        4 * ((D + 2 : ℕ) : ℝ) * Ksqrt * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
        2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
        4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
        (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A =
        Ktot / (Real.log (X : ℝ)) ^ A := by dsimp only [Ktot]; ring
    linarith only [hterm1, hterm2, h2', hterm3, hterm4, hterm5, h5', hrew]
  have hmul4 := mul_le_mul_of_nonneg_right hsum_rhs (by positivity : (0 : ℝ) ≤ (X : ℝ) / 4)
  have hKtot_nn : 0 ≤ Ktot * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
  have hrew4 : Ktot / (Real.log (X : ℝ)) ^ A * ((X : ℝ) / 4) =
      (Ktot * (X : ℝ) / (Real.log (X : ℝ)) ^ A) / 4 := by ring
  have hpush' :
      (((@Finset.filter ℕ E_in (fun a => Classical.propDecidable (E_in a)) (dyadicOdd X)).card : ℕ) : ℝ) ≤
      (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
        (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) +
        2 * (Ctot * (m : ℝ) ^ (-A1)) +
        4 * (m : ℝ) / Λ +
        (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
          ∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) /
              targetScale n S X)) * ((X : ℝ) / 4) := by
    refine le_trans hpush (le_of_eq ?_)
    congr 1
    congr 1
    congr 1
    apply Finset.sum_congr (by ext S; simp [Smax])
    intro S _
    congr 1; congr 1; congr 1
    ext M; simp
  exact le_trans (le_trans hpush' hmul4) (by linarith only [hrew4, hKtot_nn])

private theorem gen_superpoly_odd_induction_step {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {θ : ℝ} (hθ0 : 0 < θ)
    (hIH : ∀ A' : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter
          (fun M : ℕ => Odd M ∧ (M : ℝ) ^ θ ≤ (genCollatzMinAbs d (M : ℤ) : ℝ))).card : ℝ) ≤
        K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A') :
    ∀ A : ℕ, ∃ K' : ℝ, 0 < K' ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N : ℕ => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (genCollatzMinAbs d (N : ℤ) : ℝ))).card : ℝ) ≤
        K' * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  intro A
  obtain ⟨Ctot, hCtot_pos, hosc_tot⟩ := sum_osc3_syrSumWeight_superpoly (A + 1)
  obtain ⟨K_ih, hKih_pos, hIH_bound⟩ := hIH (2 * A + 6)
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := gen_log_pow_le_const_mul_rpow (A + 1) (β := 1 / 2) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set A1 : ℝ := ((A + 1 : ℕ) : ℝ)
  set Lmin : ℝ := max 1000 (max ((10 : ℝ) ^ 12 * A1 ^ 2) ((24 * A1 + 1) * 1000))
  set X₀ : ℕ := max (max (2 ^ 100) ((8 * (d.natAbs + 3)) ^ 2 + 1)) (⌈Real.exp (Lmin * Real.log 2)⌉₊ + 1)
  set Kdyad : ℝ := (4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) +
    4 * ((d.natAbs + 2 : ℕ) : ℝ) * Ksqrt) * (25 : ℝ) ^ (A + 1)
  have hKdyad_pos : 0 < Kdyad := by dsimp only [Kdyad]; positivity
  have hdyad : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter
          (fun N : ℕ => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (genCollatzMinAbs d (N : ℤ) : ℝ))).card : ℝ) ≤
        Kdyad * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro X hX
    have hX_2100 : 2 ^ 100 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX_Dsq : (8 * (d.natAbs + 3)) ^ 2 + 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hL_ge : Lmin ≤ Real.log (X : ℝ) / Real.log 2 := by
      have h1 : ⌈Real.exp (Lmin * Real.log 2)⌉₊ ≤ X := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
      have h2 := Real.log_le_log (Real.exp_pos _) (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1))
      rw [Real.log_exp] at h2; exact (le_div_iff₀ hlog2_pos).mpr h2
    exact gen_superpoly_odd_dyadic_step hd hθ0 hCtot_pos hKih_pos hKsqrt_pos
      hosc_tot hIH_bound hsqrt_log hX_2100 hX_Dsq hL_ge
  have hX0_ge2 : 2 ≤ X₀ :=
    le_trans (Nat.le_self_pow (by omega : 100 ≠ 0) 2) (le_trans (le_max_left _ _) (le_max_left _ _))
  exact gen_dyadic_to_prefix_superpoly hX0_ge2 hKdyad_pos hdyad

/-- Lift superpolynomial savings from odd integers to all positive integers via `stripTwos`
(valid for EVERY `d : ℤ` since `genCollatzStep d (2 * m) = m`). -/
private theorem gen_odd_to_all_superpoly {d : ℤ} {ε : ℝ} (hε : 0 < ε) (A : ℕ)
    (hodd : ∀ A' : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter
          (fun M : ℕ => Odd M ∧ (M : ℝ) ^ ε ≤ (genCollatzMinAbs d (M : ℤ) : ℝ))).card : ℝ) ≤
        K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A') :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ε ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨K, hK_pos, hK⟩ := hodd A
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := gen_log_pow_le_const_mul_rpow A (β := 1 / 2) (by norm_num)
  have hstrip_iter : ∀ n : ℕ, genCollatzIter d (twoVal n) (n : ℤ) = (stripTwos n : ℤ) := by
    intro n
    have hdiv : ∀ (a m : ℕ), genCollatzIter d a ((2 ^ a * m : ℕ) : ℤ) = (m : ℤ) := by
      intro a
      induction a with
      | zero => intro m; simp
      | succ a ih =>
        intro m
        rw [genCollatzIter_succ]
        have hev : (((2 ^ (a + 1) * m : ℕ) : ℤ)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        have hstep : genCollatzStep d (((2 ^ (a + 1) * m : ℕ) : ℤ)) = ((2 ^ a * m : ℕ) : ℤ) := by
          unfold genCollatzStep; simp only [hev, ↓reduceIte]
          rw [pow_succ', mul_assoc]; push_cast; exact Int.mul_ediv_cancel_left _ (by norm_num)
        rw [hstep, ih m]
    have h1 := hdiv (twoVal n) (stripTwos n)
    rwa [twoVal_mul_stripTwos n] at h1
  refine ⟨2 * K * (2 : ℝ) ^ A + 2 * Ksqrt + 2, by positivity, fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set B : ℕ := Nat.log 2 X + 1
  -- Partition `n ∈ Icc 1 X` by `a = twoVal n`: `2^a ≤ √X` (so `X / 2^a ≥ √X`) vs `2^a > √X`.
  let E_all : ℕ → Prop := fun n => (n : ℝ) ^ ε ≤ (genCollatzMinAbs d (n : ℤ) : ℝ)
  let E_odd : ℕ → Prop := fun M => Odd M ∧ (M : ℝ) ^ ε ≤ (genCollatzMinAbs d (M : ℤ) : ℝ)
  have hpart : (Finset.Icc 1 X).filter E_all ⊆
      (Finset.range B).biUnion (fun a =>
        ((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).image (fun m => 2 ^ a * m)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1.1
    set a := twoVal n
    set m := stripTwos n
    have hmul : 2 ^ a * m = n := twoVal_mul_stripTwos n
    have hm_odd : Odd m := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
    have hm1 : 1 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
    have ha_lt : a < B := by
      have h2a_le : 2 ^ a ≤ X := le_trans (by rw [← hmul]; exact Nat.le_mul_of_pos_right _ hm1) hn.1.2
      have hlog_le : a ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2a_le
      omega
    have hm_le : m ≤ X / 2 ^ a := (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr (by rw [mul_comm, hmul]; exact hn.1.2)
    have hm_E : E_odd m := by
      refine ⟨hm_odd, ?_⟩
      have hmin := genCollatzMinAbs_le_genCollatzMinAbs_iter d a (n : ℤ)
      rw [hstrip_iter n] at hmin
      have hm_le_n : (m : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast (by rw [← hmul]; exact Nat.le_mul_of_pos_left m (Nat.two_pow_pos a))) (le_of_lt hε)
      have hminR : (genCollatzMinAbs d (n : ℤ) : ℝ) ≤ (genCollatzMinAbs d (m : ℤ) : ℝ) := Nat.cast_le.mpr hmin
      linarith [hn.2]
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha_lt,
      Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_E⟩, hmul⟩⟩
  have hcard_sum : (((Finset.Icc 1 X).filter E_all).card : ℝ) ≤
      ∑ a ∈ Finset.range B, (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter E_all).card ≤
        ∑ a ∈ Finset.range B, ((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card := by
      refine le_trans (Finset.card_le_card hpart) (le_trans Finset.card_biUnion_le ?_)
      exact Finset.sum_le_sum fun a _ => Finset.card_image_le
    exact_mod_cast hnat
  have hterm_a : ∀ a ∈ Finset.range B,
      (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤
        (K * (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) * ((X : ℝ) * (1 / 2 : ℝ) ^ a) +
        (if ((X / 2 ^ a : ℕ) : ℝ) < Real.sqrt (X : ℝ) then ((X / 2 ^ a : ℕ) : ℝ) else 0) := by
    intro a _
    by_cases hbig : Real.sqrt (X : ℝ) ≤ ((X / 2 ^ a : ℕ) : ℝ)
    · have hnotlt : ¬ (((X / 2 ^ a : ℕ) : ℝ) < Real.sqrt (X : ℝ)) := not_lt.mpr hbig
      simp only [hnotlt, ↓reduceIte, add_zero]
      by_cases hY2 : 2 ≤ X / 2 ^ a
      · have h1 := hK (X / 2 ^ a) hY2
        have hlogY : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ a : ℕ) : ℝ) := by
          have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hbig
          rw [Real.log_sqrt (le_of_lt hX_pos)] at h; linarith
        have hpow := pow_le_pow_left₀ (by positivity) hlogY A
        have hY_le : ((X / 2 ^ a : ℕ) : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ a := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X (2 ^ a)
        have h2 : K * ((X / 2 ^ a : ℕ) : ℝ) / (Real.log ((X / 2 ^ a : ℕ) : ℝ)) ^ A ≤
            K * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A :=
          le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le (le_of_lt hK_pos)) (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
        have hrew : K * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A =
            (K * (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) * ((X : ℝ) * (1 / 2 : ℝ) ^ a) := by
          rw [mul_pow]
          have h12 : (1 / 2 : ℝ) ^ A * (2 : ℝ) ^ A = 1 := by rw [← mul_pow]; norm_num
          field_simp [ne_of_gt (pow_pos hlogX_pos A), show (1 / 2 : ℝ) ^ A ≠ 0 by positivity]
          exact h12.symm
        linarith
      · exfalso
        have hrt_gt1 : 1 < Real.sqrt (X : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < X))
        have hle1 : ((X / 2 ^ a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : X / 2 ^ a ≤ 1)
        linarith
    · push Not at hbig
      simp only [hbig, ↓reduceIte]
      have hcard : (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤ ((X / 2 ^ a : ℕ) : ℝ) := by
        have h1 := Finset.card_filter_le (Finset.Icc 1 (X / 2 ^ a)) E_odd
        rw [Nat.card_Icc] at h1
        have h2 : ((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card ≤ X / 2 ^ a := by simpa using h1
        exact_mod_cast h2
      have hnn : 0 ≤ (K * (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) * ((X : ℝ) * (1 / 2 : ℝ) ^ a) := by positivity
      linarith
  have hsum_all := le_trans hcard_sum (Finset.sum_le_sum hterm_a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hgeom_le2 : ∑ a ∈ Finset.range B, (1 / 2 : ℝ) ^ a ≤ 2 := by
    have hg := geom_sum_mul (1 / 2 : ℝ) B
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ B := by positivity
    linarith
  have htail_le : ∑ a ∈ Finset.range B,
      (if ((X / 2 ^ a : ℕ) : ℝ) < Real.sqrt (X : ℝ) then ((X / 2 ^ a : ℕ) : ℝ) else 0) ≤
      2 * Real.sqrt (X : ℝ) := by
    by_cases hex : ∃ a ∈ Finset.range B, ((X / 2 ^ a : ℕ) : ℝ) < Real.sqrt (X : ℝ)
    · set s := (Finset.range B).filter (fun a => ((X / 2 ^ a : ℕ) : ℝ) < Real.sqrt (X : ℝ))
      have hs_ne : s.Nonempty := by rcases hex with ⟨a, ha, hlt⟩; exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩⟩
      set a₀ := s.min' hs_ne
      have ha₀_mem : a₀ ∈ s := Finset.min'_mem s hs_ne
      have ha₀_lt : ((X / 2 ^ a₀ : ℕ) : ℝ) < Real.sqrt (X : ℝ) := (Finset.mem_filter.mp ha₀_mem).2
      rw [← Finset.sum_filter]
      change ∑ a ∈ s, ((X / 2 ^ a : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ)
      have hper : ∀ a ∈ s, ((X / 2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) * (1 / 2 : ℝ) ^ (a - a₀) := by
        intro a ha
        have ha₀_le : a₀ ≤ a := Finset.min'_le s a ha
        have hdiv : X / 2 ^ a = (X / 2 ^ a₀) / 2 ^ (a - a₀) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' ha₀_le]
        rw [hdiv]
        have h1 : (((X / 2 ^ a₀) / 2 ^ (a - a₀) : ℕ) : ℝ) ≤ ((X / 2 ^ a₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a - a₀) := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (X / 2 ^ a₀) (2 ^ (a - a₀))
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_of_lt ha₀_lt) (by positivity))
      calc ∑ a ∈ s, ((X / 2 ^ a : ℕ) : ℝ)
          ≤ ∑ a ∈ s, Real.sqrt (X : ℝ) * (1 / 2 : ℝ) ^ (a - a₀) := Finset.sum_le_sum hper
        _ = Real.sqrt (X : ℝ) * ∑ a ∈ s, (1 / 2 : ℝ) ^ (a - a₀) := by rw [← Finset.mul_sum]
        _ ≤ Real.sqrt (X : ℝ) * ∑ k ∈ Finset.range B, (1 / 2 : ℝ) ^ k := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            have hinj : Set.InjOn (fun a => a - a₀) (s : Set ℕ) := by
              intro a1 ha1 a2 ha2 heq
              dsimp only at heq
              have h1 : a₀ ≤ a1 := Finset.min'_le s a1 ha1
              have h2 : a₀ ≤ a2 := Finset.min'_le s a2 ha2
              omega
            have hmaps : Set.MapsTo (fun a => a - a₀) (s : Set ℕ) (Finset.range B : Set ℕ) := by
              intro a ha
              have h1 : a < B := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
              exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le a a₀) h1)
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := s.image (fun a => a - a₀))
              (t := Finset.range B) (f := fun k => (1 / 2 : ℝ) ^ k)
              (Finset.image_subset_iff.mpr fun a ha => hmaps ha) (fun _ _ _ => by positivity)
            rwa [Finset.sum_image (fun a1 ha1 a2 ha2 h => hinj ha1 ha2 h)] at hsub
        _ ≤ Real.sqrt (X : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom_le2 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (X : ℝ) := by ring
    · push Not at hex
      have hz : ∑ a ∈ Finset.range B,
          (if ((X / 2 ^ a : ℕ) : ℝ) < Real.sqrt (X : ℝ) then ((X / 2 ^ a : ℕ) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [not_lt.mpr (hex a ha)]
      rw [hz]; positivity
  have hrt_bound : 2 * Real.sqrt (X : ℝ) ≤ 2 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have h1 := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
    rw [← Real.sqrt_eq_rpow] at h1
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    calc 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A
        ≤ 2 * Real.sqrt (X : ℝ) * (Ksqrt * Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Ksqrt * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = 2 * Ksqrt * (X : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hX_pos)]
  have hmain1 : (K * (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) * ((X : ℝ) * ∑ a ∈ Finset.range B, (1 / 2 : ℝ) ^ a) ≤
      2 * K * (2 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom_le2 (le_of_lt hX_pos))
      (by positivity : (0 : ℝ) ≤ K * (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A)
    have hrew : (K * (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) * ((X : ℝ) * 2) =
        2 * K * (2 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    linarith
  have hrew_tot :
      2 * K * (2 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 2 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤
      (2 * K * (2 : ℝ) ^ A + 2 * Ksqrt + 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hnn : 0 ≤ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
    linarith [show (2 * K * (2 : ℝ) ^ A + 2 * Ksqrt + 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      2 * K * (2 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 2 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
      2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A by ring]
  linarith

/-- **Unconditional Superpolynomial `n^ε` Descent for EVERY `3n + d` with `Nat.Coprime d.natAbs 6`**
(covering `3n - 1` / negative `3n + 1`, `3n + 5`, `3n + 7`, `3n - 5`, etc.):
for every `ε > 0` and every `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
`#{n ∈ [1, X] | (n : ℝ)^ε ≤ (genCollatzMinAbs d n : ℝ)} ≤ C * X / (Real.log X)^A`. -/
theorem gen_collatz_natural_density_superpoly_rpow {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ε ≤ (genCollatzMinAbs d (n : ℤ) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hd_odd : Odd d := odd_of_coprime_six hd
  have hd0 : d ≠ 0 := by rcases hd_odd with ⟨r, rfl⟩; omega
  -- Base case `r = 0`: `θ = 49 / 50` from `gen_korec_power_saving_49_50`.
  have hbase : ∀ A' : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter
          (fun M : ℕ => Odd M ∧ (M : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (M : ℤ) : ℝ))).card : ℝ) ≤
        K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' := by
    intro A'
    obtain ⟨C₀, hC₀_pos, hkor⟩ := gen_korec_power_saving_49_50 hd_odd hd0
    obtain ⟨Klog, hKlog_pos, hlog⟩ := gen_log_pow_le_const_mul_rpow A' (β := 1 / 50) (by norm_num)
    refine ⟨C₀ * Klog, by positivity, fun Y hY2 => ?_⟩
    have hY1 : 1 ≤ Y := by omega
    have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
    have hsub : (Finset.Icc 1 Y).filter
          (fun M : ℕ => Odd M ∧ (M : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (M : ℤ) : ℝ)) ⊆
        (Finset.Icc 1 Y).filter (fun M : ℕ => (M : ℝ) ^ ((49 : ℝ) / 50) ≤ (genCollatzMinAbs d (M : ℤ) : ℝ)) :=
      fun M hM => by simp only [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, hM.2.2⟩
    have hcard := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hkor Y hY1)
    have hlogY := hlog (Y : ℝ) (by exact_mod_cast hY1)
    have hlog_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    have h1 : C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) ≤ C₀ * Klog * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' := by
      rw [le_div_iff₀ (pow_pos hlog_pos A')]
      calc C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) * (Real.log (Y : ℝ)) ^ A'
          ≤ C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) * (Klog * (Y : ℝ) ^ ((1 : ℝ) / 50)) :=
            mul_le_mul_of_nonneg_left hlogY (by positivity)
        _ = C₀ * Klog * ((Y : ℝ) ^ ((49 : ℝ) / 50) * (Y : ℝ) ^ ((1 : ℝ) / 50)) := by ring
        _ = C₀ * Klog * (Y : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
    exact le_trans hcard h1
  -- Induction on `r`: `θ_r = (94 / 100)^r * (49 / 50)`.
  have hind : ∀ r : ℕ, ∀ A' : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter
          (fun M : ℕ => Odd M ∧ (M : ℝ) ^ ((94 / 100 : ℝ) ^ r * (49 / 50 : ℝ)) ≤
            (genCollatzMinAbs d (M : ℤ) : ℝ))).card : ℝ) ≤
        K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' := by
    intro r
    induction r with
    | zero => simpa using hbase
    | succ r ih =>
      have hstep := gen_superpoly_odd_induction_step hd (θ := (94 / 100 : ℝ) ^ r * (49 / 50 : ℝ)) (by positivity) ih
      intro A'
      rcases hstep A' with ⟨K', hK', hbound⟩
      refine ⟨K', hK', fun Y hY => ?_⟩
      have hexp : (94 / 100 : ℝ) ^ (r + 1) * (49 / 50 : ℝ) =
          (94 / 100 : ℝ) * ((94 / 100 : ℝ) ^ r * (49 / 50 : ℝ)) := by rw [pow_succ]; ring
      rw [hexp]; exact hbound Y hY
  -- Choose `r` such that `(94 / 100)^r * (49 / 50) ≤ ε`.
  have hex_r : ∃ r : ℕ, (94 / 100 : ℝ) ^ r * (49 / 50 : ℝ) ≤ ε := by
    have htend : Filter.Tendsto (fun r : ℕ => (94 / 100 : ℝ) ^ r) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Filter.Tendsto (fun r : ℕ => (94 / 100 : ℝ) ^ r * (49 / 50 : ℝ)) Filter.atTop (nhds 0) := by
      simpa using htend.mul_const (49 / 50 : ℝ)
    rcases (hmul.eventually (Iio_mem_nhds hε)).exists with ⟨r, hr⟩
    exact ⟨r, le_of_lt hr⟩
  rcases hex_r with ⟨r, hr⟩
  apply gen_odd_to_all_superpoly hε A
  intro A'
  rcases hind r A' with ⟨K, hK, hbound⟩
  refine ⟨K, hK, fun Y hY => ?_⟩
  have hsub : (Finset.Icc 1 Y).filter
        (fun M : ℕ => Odd M ∧ (M : ℝ) ^ ε ≤ (genCollatzMinAbs d (M : ℤ) : ℝ)) ⊆
      (Finset.Icc 1 Y).filter
        (fun M : ℕ => Odd M ∧ (M : ℝ) ^ ((94 / 100 : ℝ) ^ r * (49 / 50 : ℝ)) ≤
          (genCollatzMinAbs d (M : ℤ) : ℝ)) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_Icc] at hM ⊢
    refine ⟨hM.1, hM.2.1, le_trans ?_ hM.2.2⟩
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM.1.1) hr
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbound Y hY)

/-- **Dedicated Specialization (`3n - 1` on `ℕ_{>0}`)**: superpolynomial `n^ε` natural-density descent! -/
theorem three_n_minus_one_superpoly_rpow {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ε ≤ (genCollatzMinAbs (-1) (n : ℤ) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
  gen_collatz_natural_density_superpoly_rpow (d := -1) (by decide) hε A

/-- **Dedicated Specialization (`3n + 1` on Negative Integers `ℤ_{<0}`)**:
superpolynomial `n^ε` natural-density descent for `-n` under standard `collatzIterInt`! -/
theorem collatz_negative_integers_superpoly_rpow {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ε ≤ (genCollatzMinAbs 1 (-(n : ℤ)) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  rcases three_n_minus_one_superpoly_rpow hε A with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun X hX => ?_⟩
  have heq : (Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ℝ) ^ ε ≤ (genCollatzMinAbs 1 (-(n : ℤ)) : ℝ)) =
      (Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ℝ) ^ ε ≤ (genCollatzMinAbs (-1) (n : ℤ) : ℝ)) := by
    ext n; simp only [Finset.mem_filter, genCollatzMinAbs_neg]
  rw [heq]
  exact hbound X hX

end Part4AConjugacyAndSuperpoly


/-!
## Part 4B: Full `ℤ` & Coprime-to-`6` `3n + d` Extension of Tao (2019/2022) Theorem 1.1 & Remark 1.16

Extending Tao's first-passage transport (`Proposition 1.10`), quantitative logarithmic density
(`Theorem 1.7`), and conditional `3`-adic mixing log-to-natural upgrade (`Remark 1.16`) to
every generalized Collatz map `3n + d` with `Nat.Coprime d.natAbs 6`, and hence to `3n - 1`
on `ℕ_{>0}`, `3n + 1` on `ℤ_{<0}`, and simultaneously `±n` on all of `ℤ`.
-/

section Part4BTaoNatDensityFor3nPlusD

open scoped Classical

/-! ### 4B.1 Generalized First Passage, List Identities, and Parameter Thresholds -/

/-- Whether the generalized Syracuse orbit of `N : ℕ` under `3n + d` drops to `|·| ≤ x`. -/
def genReachesLe (d : ℤ) (x : ℝ) (N : ℕ) : Prop :=
  ∃ k : ℕ, ((genSyrIter d k (N : ℤ)).natAbs : ℝ) ≤ x

/-- First passage time `min {k | |(genSyrIter d k N)| ≤ x}` (or `0` if never reached). -/
noncomputable def genFirstPassageTime (d : ℤ) (x : ℝ) (N : ℕ) : ℕ :=
  if h : genReachesLe d x N then Nat.find h else 0

/-- First passage magnitude `|(genSyrIter d T N)|` at `T = genFirstPassageTime d x N` (or `N`). -/
noncomputable def genFirstPassageLoc (d : ℤ) (x : ℝ) (N : ℕ) : ℕ :=
  if h : genReachesLe d x N then (genSyrIter d (Nat.find h) (N : ℤ)).natAbs else N

/-- Scale threshold for Section 4 transport of `3n + d`: guarantees `x ≥ taoS4Threshold` and
`16 * (d.natAbs + 1) ≤ x ^ (1 / 4)`. -/
noncomputable def genS4Threshold (d : ℤ) : ℝ :=
  max taoS4Threshold (((16 * (d.natAbs + 1) : ℕ) : ℝ) ^ (4 : ℕ))

private theorem genSyrVals_take (d : ℤ) {k n : ℕ} (h : k ≤ n) (N : ℤ) :
    (genSyrVals d n N).take k = genSyrVals d k N := by
  induction k generalizing n N with
  | zero => simp [genSyrVals]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [genSyrVals, List.take_succ_cons]
      exact congrArg _ (ih (by omega) (genSyrStep d N))

private theorem genSyrVals_drop (d : ℤ) {k n : ℕ} (h : k ≤ n) (N : ℤ) :
    (genSyrVals d n N).drop k = genSyrVals d (n - k) (genSyrIter d k N) := by
  induction k generalizing n N with
  | zero => simp [genSyrIter]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [genSyrVals, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub, genSyrIter_succ]
      exact ih (by omega) (genSyrStep d N)

private theorem genSyrVals_add (d : ℤ) (a b : ℕ) (N : ℤ) :
    genSyrVals d (a + b) N = genSyrVals d a N ++ genSyrVals d b (genSyrIter d a N) := by
  induction a generalizing N with
  | zero => simp [genSyrVals, genSyrIter]
  | succ a ih =>
    rw [Nat.succ_add, genSyrVals, genSyrVals, List.cons_append, genSyrIter_succ]
    exact congrArg _ (ih (genSyrStep d N))

private theorem genFirstPassageLoc_eq {d : ℤ} {x : ℝ} {N : ℕ} (h : genReachesLe d x N) :
    genFirstPassageLoc d x N = (genSyrIter d (genFirstPassageTime d x N) (N : ℤ)).natAbs := by
  unfold genFirstPassageLoc genFirstPassageTime
  simp only [h, ↓reduceDIte]

private theorem genFirstPassageLoc_le {d : ℤ} {x : ℝ} {N : ℕ} (h : genReachesLe d x N) :
    (genFirstPassageLoc d x N : ℝ) ≤ x := by
  unfold genFirstPassageLoc
  simp only [h, ↓reduceDIte]
  exact Nat.find_spec h

private theorem genFirstPassageTime_anti {d : ℤ} {x y : ℝ} {N : ℕ}
    (hxy : x ≤ y) (hx : genReachesLe d x N) :
    genFirstPassageTime d y N ≤ genFirstPassageTime d x N := by
  have hy : genReachesLe d y N := by rcases hx with ⟨k, hk⟩; exact ⟨k, le_trans hk hxy⟩
  unfold genFirstPassageTime
  simp only [hy, hx, ↓reduceDIte]
  exact Nat.find_min' hy (le_trans (Nat.find_spec hx) hxy)

/-- Before first passage below `x > 2 * |d|`, every iterate of a positive odd integer `N > 2 * |d|`
remains strictly positive and odd. -/
private theorem genSyrIter_pos_and_odd_up_to {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x : ℝ} {N k : ℕ} (hx : 2 * (d.natAbs : ℝ) < x) (hN_odd : Odd N) (hN_gt : 2 * (d.natAbs : ℝ) < (N : ℝ))
    (hstay : ∀ j < k, x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ)) :
    ∀ j ≤ k, 0 < genSyrIter d j (N : ℤ) ∧ Odd (genSyrIter d j (N : ℤ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [genSyrIter_zero]
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN_gt
      exact_mod_cast this
    refine ⟨by exact_mod_cast hN_pos, ?_⟩
    rcases hN_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
  | succ j ih =>
    intro hjk
    have ⟨hpos_j, _⟩ := ih (by omega)
    have hgt_x : x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := hstay j (by omega)
    have hgt_D : (d.natAbs : ℤ) < genSyrIter d j (N : ℤ) := by
      have h1 : (d.natAbs : ℝ) < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := by
        linarith only [hx, hgt_x, show (0 : ℝ) ≤ (d.natAbs : ℝ) by positivity]
      have hnat : d.natAbs < (genSyrIter d j (N : ℤ)).natAbs := by exact_mod_cast h1
      omega
    rw [genSyrIter_succ']
    exact ⟨genSyrStep_pos_of_gt_natAbs hgt_D, genSyrStep_odd hd _⟩

private theorem genFirstPassageLoc_int_eq {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x : ℝ} {N : ℕ} (hx : 2 * (d.natAbs : ℝ) < x) (hN_odd : Odd N) (hN_gt : 2 * (d.natAbs : ℝ) < (N : ℝ))
    (hr : genReachesLe d x N) :
    ((genFirstPassageLoc d x N : ℕ) : ℤ) = genSyrIter d (genFirstPassageTime d x N) (N : ℤ) ∧
    Odd (genFirstPassageLoc d x N) := by
  have hstay : ∀ j < genFirstPassageTime d x N, x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := by
    intro j hj
    unfold genFirstPassageTime at hj
    simp only [hr, ↓reduceDIte] at hj
    exact lt_of_not_ge (Nat.find_min hr hj)
  have ⟨hpos, hodd⟩ := genSyrIter_pos_and_odd_up_to hd hx hN_odd hN_gt hstay _ le_rfl
  rw [genFirstPassageLoc_eq hr]
  refine ⟨Int.natAbs_of_nonneg (le_of_lt hpos), ?_⟩
  rw [Nat.odd_iff]; rcases hodd with ⟨r, hr'⟩; omega

private theorem genReachesLe_and_eventually_le_mono {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {N₀ N : ℕ} (hxD : 2 * (d.natAbs : ℝ) < x) (hxy : x ≤ y)
    (hN_odd : Odd N) (hN_gt : 2 * (d.natAbs : ℝ) < (N : ℝ))
    (hx : genReachesLe d x N)
    (hE : ∃ k : ℕ, (genSyrIter d k (genFirstPassageLoc d x N : ℤ)).natAbs ≤ N₀) :
    genReachesLe d y N ∧ ∃ k : ℕ, (genSyrIter d k (genFirstPassageLoc d y N : ℤ)).natAbs ≤ N₀ := by
  have hy : genReachesLe d y N := by rcases hx with ⟨k, hk⟩; exact ⟨k, le_trans hk hxy⟩
  refine ⟨hy, ?_⟩
  rcases hE with ⟨k, hk⟩
  have htle : genFirstPassageTime d y N ≤ genFirstPassageTime d x N := genFirstPassageTime_anti hxy hx
  have hyD : 2 * (d.natAbs : ℝ) < y := lt_of_lt_of_le hxD hxy
  have hloc_y := (genFirstPassageLoc_int_eq hd hyD hN_odd hN_gt hy).1
  have hloc_x := (genFirstPassageLoc_int_eq hd hxD hN_odd hN_gt hx).1
  refine ⟨k + (genFirstPassageTime d x N - genFirstPassageTime d y N), ?_⟩
  rw [hloc_y, genSyrIter_add d k, ← genSyrIter_add d (genFirstPassageTime d x N - genFirstPassageTime d y N),
    Nat.sub_add_cancel htle, ← hloc_x]
  exact hk

/-- Parameter summary for `x ≥ genS4Threshold d`. -/
private theorem gen_s4_bounds {d : ℤ} {x : ℝ} (hx : genS4Threshold d ≤ x) :
    taoS4Threshold ≤ x ∧
    16 * ((d.natAbs + 1 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 4) ∧
    2 * (d.natAbs : ℝ) + 1 < x ∧
    (∀ j ≤ taoN0 x, ((3 ^ j : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 4)) ∧
    (∀ j ≤ taoN0 x, (d.natAbs : ℝ) * ((3 ^ j : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 2) / 16) ∧
    (∀ j ≤ taoN0 x, (d.natAbs : ℝ) * ((3 ^ j : ℕ) : ℝ) ≤ x / 16) := by
  have hx_S4 : taoS4Threshold ≤ x := le_trans (le_max_left _ _) hx
  have hx_D4 : ((16 * (d.natAbs + 1) : ℕ) : ℝ) ^ (4 : ℕ) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := s4_x_pos hx_S4
  have hx_gt1 : 1 < x := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hD_rpow : 16 * ((d.natAbs + 1 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hx_D4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    have h2 : (((16 * (d.natAbs + 1) : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) =
        16 * ((d.natAbs + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2]
  have hx14_lt_x : x ^ ((1 : ℝ) / 4) < x := by
    calc x ^ ((1 : ℝ) / 4) < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 (by norm_num)
      _ = x := Real.rpow_one x
  have h2D1_lt : 2 * (d.natAbs : ℝ) + 1 < x := by
    have hcast : ((d.natAbs + 1 : ℕ) : ℝ) = (d.natAbs : ℝ) + 1 := by push_cast; ring
    have hDnn : (0 : ℝ) ≤ (d.natAbs : ℝ) := Nat.cast_nonneg _
    linarith only [hD_rpow, hx14_lt_x, hcast, hDnn]
  have h3_n0 : ∀ j ≤ taoN0 x, ((3 ^ j : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    intro j hj
    have hlog2_gt := log_two_gt_069
    have hlog3_lt := log_three_lt_six_fifths
    have hj_le : (j : ℝ) ≤ Real.log x / (10 * Real.log 2) :=
      le_trans (Nat.cast_le.mpr hj) (Nat.floor_le (by positivity))
    have hj_le2 : (j : ℝ) ≤ Real.log x / (69 / 10 : ℝ) :=
      le_trans hj_le (div_le_div_of_nonneg_left (le_of_lt hL_pos) (by norm_num) (by linarith only [hlog2_gt]))
    have hlog_le : Real.log ((3 ^ j : ℕ) : ℝ) ≤ Real.log (x ^ ((1 : ℝ) / 4)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hx_pos]
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h1 : (j : ℝ) * Real.log 3 ≤ (Real.log x / (69 / 10 : ℝ)) * (6 / 5 : ℝ) :=
        mul_le_mul hj_le2 (le_of_lt hlog3_lt) (le_of_lt hlog3_pos) (by positivity)
      linarith only [h1, hL_pos]
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx_pos _)).mp hlog_le
  have hD3_half : ∀ j ≤ taoN0 x, (d.natAbs : ℝ) * ((3 ^ j : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 2) / 16 := by
    intro j hj
    have hD_le : (d.natAbs : ℝ) ≤ x ^ ((1 : ℝ) / 4) / 16 := by
      have hcast : ((d.natAbs + 1 : ℕ) : ℝ) = (d.natAbs : ℝ) + 1 := by push_cast; ring
      linarith only [hD_rpow, hcast]
    have hprod := mul_le_mul hD_le (h3_n0 j hj) (by positivity) (by positivity)
    have hsq : x ^ ((1 : ℝ) / 4) / 16 * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2) / 16 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hx_pos]; norm_num
    linarith only [hprod, hsq]
  have hx12_le : x ^ ((1 : ℝ) / 2) ≤ x := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by norm_num)
      _ = x := Real.rpow_one x
  have hD3_x : ∀ j ≤ taoN0 x, (d.natAbs : ℝ) * ((3 ^ j : ℕ) : ℝ) ≤ x / 16 := fun j hj =>
    le_trans (hD3_half j hj) (div_le_div_of_nonneg_right hx12_le (by norm_num))
  exact ⟨hx_S4, hD_rpow, h2D1_lt, h3_n0, hD3_half, hD3_x⟩

/-! ### 4B.2 Exact `2`-Adic Transfer of `goodTube`, Failure Tail, and Boundary-Strip Tail -/

private theorem logOddProb_mono_on_4b {a b : ℝ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ logOddSet a b, P N → Q N) :
    logOddProb a b P ≤ logOddProb a b Q := by
  unfold logOddProb
  apply div_le_div_of_nonneg_right _ (logOddSum_nonneg a b)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro N hN; simp only [Finset.mem_filter] at hN ⊢; exact ⟨hN.1, h N hN.1 hN.2⟩
  · intro _ _ _; positivity

private theorem logOddProb_finset_disjoint_sum_4b {ι : Type*} (a b : ℝ) (s : Finset ι)
    (P : ι → ℕ → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ N ∈ logOddSet a b, ¬ (P i N ∧ P j N)) :
    logOddProb a b (fun N => ∃ i ∈ s, P i N) = ∑ i ∈ s, logOddProb a b (P i) := by
  unfold logOddProb
  rw [← Finset.sum_div]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hdisj_sub : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → ∀ N ∈ logOddSet a b, ¬ (P j₁ N ∧ P j₂ N) :=
      fun j₁ hj₁ j₂ hj₂ hne N hN =>
        hdisj j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne N hN
    rw [← ih hdisj_sub]
    let Si := (logOddSet a b).filter (P i)
    let Ss := (logOddSet a b).filter (fun N => ∃ j ∈ s, P j N)
    let Sboth := (logOddSet a b).filter (fun N => ∃ j ∈ insert i s, P j N)
    have hunion_eq : Sboth = Si ∪ Ss := by
      ext N; simp only [Sboth, Si, Ss, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hN, j, rfl | hjs, hjP⟩
        · exact Or.inl ⟨hN, hjP⟩
        · exact Or.inr ⟨hN, j, hjs, hjP⟩
      · rintro (⟨hN, hiP⟩ | ⟨hN, j, hjs, hjP⟩)
        · exact ⟨hN, i, Or.inl rfl, hiP⟩
        · exact ⟨hN, j, Or.inr hjs, hjP⟩
    have hdisj_f : Disjoint Si Ss := by
      rw [Finset.disjoint_left]
      intro N hNi hNs
      simp only [Si, Ss, Finset.mem_filter] at hNi hNs
      rcases hNs.2 with ⟨j, hjs, hjP⟩
      exact hdisj i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hjs)
        (fun heq => hi (heq ▸ hjs)) N hNi.1 ⟨hNi.2, hjP⟩
    have hsum_u := Finset.sum_union (f := fun N : ℕ => (1 : ℝ) / (N : ℝ)) hdisj_f
    rw [← hunion_eq] at hsum_u
    exact (Finset.sum_congr (by ext x; simp [Sboth]) fun _ _ => rfl).trans
      (hsum_u.trans (congrArg₂ (· + ·)
        (Finset.sum_congr (by ext x; simp [Si]) fun _ _ => rfl)
        (Finset.sum_congr (by ext x; simp [Ss]) fun _ _ => rfl)))

/-- **`2`-Adic Transfer of `goodTube` Tail to Every `3n + d` (`(d, 6) = 1`)**:
the multiplication-by-`u` bijection on odd residues modulo `2^(3 * n₀)` transfers
`TaoProp108.logOddProb_not_goodTube` directly to `genSyrVals d` with `O((log x)^(-1/5))` error. -/
private theorem gen_logOddProb_not_goodTube {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
          logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))) ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  rcases logOddProb_not_goodTube with ⟨X₁, _, C₁, hC₁, hgt1⟩
  set X₀ : ℝ := max X₁ taoS4Threshold
  have hX₀_16 : 16 ≤ X₀ := le_trans (by
    have h1 := taoS4Threshold_ge_two_pow
    have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans h2 h1) (le_max_right _ _)
  refine ⟨X₀, hX₀_16, C₁ + 12, by linarith only [hC₁], fun x hx y hy_lo hy_hi => ?_⟩
  have hx_X₁ : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx_S4 : taoS4Threshold ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos := s4_x_pos hx_S4
  have hx_gt1 := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  set n₀ : ℕ := taoN0 x
  set M : ℕ := 3 * n₀
  have ⟨hn0_lo, _⟩ := taoN0_bounds hx_S4
  change Real.log x / 8 ≤ (n₀ : ℝ) at hn0_lo
  have hn0_ge1 : 1 ≤ n₀ := by
    have h1 : (1 : ℝ) ≤ (n₀ : ℝ) := by norm_num at hL; linarith only [hn0_lo, hL]
    exact_mod_cast h1
  have hM_ge1 : 1 ≤ M := by omega
  have ⟨hy_pos, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx_S4 hy_lo hy_hi
  have hx_lt_y : x < y := by
    have h1 : x < x ^ taoAlpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ < x ^ taoAlpha := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 taoAlpha_gt_one
    linarith only [h1, hy_lo]
  have hy_ge_2pow : (2 : ℝ) ^ (1001 : ℕ) ≤ y := le_trans taoS4Threshold_ge_two_pow (le_trans hx_S4 (le_of_lt hx_lt_y))
  have hy4 : 4 ≤ y := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans h4 hy_ge_2pow
  have h2y_le : 2 * y ≤ y ^ taoAlpha := by
    have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy_ge_2pow (by norm_num)
    have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
      have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
      rw [hsum, Real.rpow_add hy_pos, Real.rpow_one]
    rw [hsplit]; nlinarith only [hpow, hy_pos]
  have h2M_le_x03 : ((2 ^ M : ℕ) : ℝ) ≤ x ^ ((3 : ℝ) / 10) := by
    have hlog_le : Real.log ((2 ^ M : ℕ) : ℝ) ≤ Real.log (x ^ ((3 : ℝ) / 10)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hx_pos]
      have hM_le : (M : ℝ) ≤ 3 * (Real.log x / (10 * Real.log 2)) := by
        have hfl : (n₀ : ℝ) ≤ Real.log x / (10 * Real.log 2) := Nat.floor_le (by positivity)
        have hMR : (M : ℝ) = 3 * (n₀ : ℝ) := by dsimp only [M]; push_cast; ring
        linarith only [hfl, hMR]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hM_le (le_of_lt hlog2_pos)
      have hrew : 3 * (Real.log x / (10 * Real.log 2)) * Real.log 2 = (3 : ℝ) / 10 * Real.log x := by
        field_simp [ne_of_gt hlog2_pos]
      linarith only [hmul, hrew]
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx_pos _)).mp hlog_le
  have hx03_le : 12000 * x ^ ((3 : ℝ) / 10) ≤ x := by
    have hlog : Real.log (12000 * x ^ ((3 : ℝ) / 10)) ≤ Real.log x := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hx_pos _)), Real.log_rpow hx_pos]
      have h12k : Real.log (12000 : ℝ) ≤ 12000 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12000); linarith only [this]
      norm_num at hL; linarith only [h12k, hL]
    exact (Real.log_le_log_iff (by positivity) hx_pos).mp hlog
  have h2M_le_y4 : ((2 ^ M : ℕ) : ℝ) ≤ y / 4 := by linarith only [h2M_le_x03, hx03_le, hx_lt_y]
  -- Every `goodTube x n₀ as` has `as.sum < M = 3 * n₀`.
  have hgt_sum_lt : ∀ as : List ℕ, goodTube x n₀ as → as.sum < M := by
    intro as hgt
    have hdev := hgt.2.2 n₀ le_rfl
    have htake : as.take n₀ = as := List.take_of_length_le (le_of_eq hgt.1)
    rw [htake] at hdev
    have hlt := (abs_lt.mp hdev).2
    have hhier := s4_log_hierarchy hx_S4
    have hL35_lt_n0 : (Real.log x) ^ ((3 : ℝ) / 5) < (n₀ : ℝ) := by
      have h1 : (Real.log x) ^ ((3 : ℝ) / 5) ≤ (Real.log x) ^ ((4 : ℝ) / 5) := by
        linarith only [hhier.1, hhier.2.1, Real.rpow_nonneg (le_of_lt hL_pos) ((7 : ℝ) / 10)]
      have h2 := hhier.2.2.1
      norm_num at h2
      linarith only [h1, h2, hn0_lo, hL_pos]
    have hR : (as.sum : ℝ) < (M : ℝ) := by
      have hMR : (M : ℝ) = 3 * (n₀ : ℝ) := by dsimp only [M]; push_cast; ring
      linarith only [hlt, hL35_lt_n0, hMR]
    exact_mod_cast hR
  -- Extract odd inverse `u < 2^M` of `d` mod `2^M` and define residue sets `Rd, R1`.
  rcases exists_odd_inv_mod_two_pow (odd_of_coprime_six hd) M hM_ge1 with ⟨u, _, hu_odd, hdu⟩
  let oddRes : Finset ℕ := (Finset.range (2 ^ M)).filter Odd
  let Rd : Finset ℕ := oddRes.filter (fun r => ¬ goodTube x n₀ (genSyrVals d n₀ (r : ℤ)))
  let R1 : Finset ℕ := oddRes.filter (fun r => ¬ goodTube x n₀ (syracuseVals n₀ r))
  -- Exact equivalence of `goodTube x n₀ (genSyrVals d n₀ N)` with `(N % 2^M) ∉ Rd` on odd `N`.
  have hmod_inv_d : ∀ N : ℕ, Odd N →
      (goodTube x n₀ (genSyrVals d n₀ (N : ℤ)) ↔ goodTube x n₀ (genSyrVals d n₀ ((N % 2 ^ M : ℕ) : ℤ))) := by
    intro N hN_odd
    set r := N % 2 ^ M
    have hr_odd : Odd r := by
      have h2dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff] at hN_odd ⊢
      have := Nat.mod_mod_of_dvd N h2dvd
      omega
    have hN_oddZ : Odd (N : ℤ) := by rcases hN_odd with ⟨a, rfl⟩; exact ⟨(a : ℤ), by push_cast; ring⟩
    have hr_oddZ : Odd (r : ℤ) := by rcases hr_odd with ⟨a, ha⟩; exact ⟨(a : ℤ), by exact_mod_cast ha⟩
    set m := (u * r) % 2 ^ M
    have hm_odd : Odd m := by
      have h2dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff] at hu_odd hr_odd ⊢
      rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hu_odd, hr_odd]
    have hmod_r : ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (u : ℤ) * (r : ℤ)) := by
      refine ⟨-((u * r / 2 ^ M : ℕ) : ℤ), ?_⟩
      have hZ : (2 : ℤ) ^ M * ((u * r / 2 ^ M : ℕ) : ℤ) + (m : ℤ) = (u : ℤ) * (r : ℤ) := by
        exact_mod_cast Nat.div_add_mod (u * r) (2 ^ M)
      linarith
    have hmod_N : ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (u : ℤ) * (N : ℤ)) := by
      rcases hmod_r with ⟨q, hq⟩
      refine ⟨q - (u : ℤ) * ((N / 2 ^ M : ℕ) : ℤ), ?_⟩
      have hZ : (2 : ℤ) ^ M * ((N / 2 ^ M : ℕ) : ℤ) + (r : ℤ) = (N : ℤ) := by
        exact_mod_cast Nat.div_add_mod N (2 ^ M)
      nlinarith only [hq, hZ]
    constructor
    · intro hgt
      have h1 := genSyrVals_eq_syracuseVals_of_mod hd n₀ M u (N : ℤ) m hu_odd hN_oddZ hm_odd hdu hmod_N
        (Or.inl (hgt_sum_lt _ hgt))
      have h2 := genSyrVals_eq_syracuseVals_of_mod hd n₀ M u (r : ℤ) m hu_odd hr_oddZ hm_odd hdu hmod_r
        (Or.inr (by rw [← h1]; exact hgt_sum_lt _ hgt))
      rwa [h2, ← h1]
    · intro hgt
      have h1 := genSyrVals_eq_syracuseVals_of_mod hd n₀ M u (r : ℤ) m hu_odd hr_oddZ hm_odd hdu hmod_r
        (Or.inl (hgt_sum_lt _ hgt))
      have h2 := genSyrVals_eq_syracuseVals_of_mod hd n₀ M u (N : ℤ) m hu_odd hN_oddZ hm_odd hdu hmod_N
        (Or.inr (by rw [← h1]; exact hgt_sum_lt _ hgt))
      rwa [h2, ← h1]
  have hmod_inv_1 : ∀ N : ℕ, Odd N →
      (goodTube x n₀ (syracuseVals n₀ N) ↔ goodTube x n₀ (syracuseVals n₀ (N % 2 ^ M))) := by
    intro N hN_odd
    set r := N % 2 ^ M
    have hr_odd : Odd r := by
      have h2dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff] at hN_odd ⊢
      have := Nat.mod_mod_of_dvd N h2dvd; omega
    have h1 : ∀ a b : ℕ, Odd a → Odd b → a % 2 ^ M = b % 2 ^ M →
        goodTube x n₀ (syracuseVals n₀ a) → goodTube x n₀ (syracuseVals n₀ b) := by
      intro a b ha hb hmod hgt
      rcases exists_unique_mod_of_syracuseVals (syracuseVals n₀ a) hgt.2.1 with ⟨r₀, _, _, hr₀_iff⟩
      rw [syracuseVals_length] at hr₀_iff
      have hlt : 1 + (syracuseVals n₀ a).sum ≤ M := by have := hgt_sum_lt _ hgt; omega
      have h2dvd : 2 ^ (1 + (syracuseVals n₀ a).sum) ∣ 2 ^ M := pow_dvd_pow 2 hlt
      have hmod_small : b % 2 ^ (1 + (syracuseVals n₀ a).sum) = a % 2 ^ (1 + (syracuseVals n₀ a).sum) := by
        rw [← Nat.mod_mod_of_dvd b h2dvd, ← Nat.mod_mod_of_dvd a h2dvd, hmod]
      have ha_r0 := (hr₀_iff a).mp ⟨ha, rfl⟩
      have hb_eq := ((hr₀_iff b).mpr (hmod_small.trans ha_r0)).2
      rwa [hb_eq]
    exact ⟨h1 N r hN_odd hr_odd (Nat.mod_mod _ _).symm, h1 r N hr_odd hN_odd (Nat.mod_mod _ _)⟩
  -- Bijection `r ↦ (u * r) % 2^M` from `Rd` to `R1` gives `Rd.card = R1.card`.
  have hcard_eq : Rd.card = R1.card := by
    refine Finset.card_bij (fun r _ => (u * r) % 2 ^ M) ?_ ?_ ?_
    · intro r hr
      simp only [Rd, R1, oddRes, Finset.mem_filter, Finset.mem_range] at hr ⊢
      set m := (u * r) % 2 ^ M
      have hm_lt : m < 2 ^ M := Nat.mod_lt _ (Nat.two_pow_pos M)
      have hm_odd : Odd m := by
        have h2dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
        rw [Nat.odd_iff] at hu_odd ⊢
        have hr_odd := Nat.odd_iff.mp hr.1.2
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hu_odd, hr_odd]
      have hmod_r : ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (u : ℤ) * (r : ℤ)) := by
        refine ⟨-((u * r / 2 ^ M : ℕ) : ℤ), ?_⟩
        have hZ : (2 : ℤ) ^ M * ((u * r / 2 ^ M : ℕ) : ℤ) + (m : ℤ) = (u : ℤ) * (r : ℤ) := by
          exact_mod_cast Nat.div_add_mod (u * r) (2 ^ M)
        linarith
      have hr_oddZ : Odd (r : ℤ) := by rcases hr.1.2 with ⟨a, rfl⟩; exact ⟨(a : ℤ), by push_cast; ring⟩
      refine ⟨⟨hm_lt, hm_odd⟩, fun hgt => hr.2 ?_⟩
      have heq := genSyrVals_eq_syracuseVals_of_mod hd n₀ M u (r : ℤ) m hu_odd hr_oddZ hm_odd hdu hmod_r
        (Or.inr (hgt_sum_lt _ hgt))
      rwa [heq]
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Rd, oddRes, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have h1 : ((2 : ℤ) ^ M) ∣ ((u : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ))) := by
        have hdiv1 := Nat.div_add_mod (u * r₁) (2 ^ M)
        have hdiv2 := Nat.div_add_mod (u * r₂) (2 ^ M)
        refine ⟨((u * r₁ / 2 ^ M : ℕ) : ℤ) - ((u * r₂ / 2 ^ M : ℕ) : ℤ), ?_⟩
        have hZ1 : (2 : ℤ) ^ M * ((u * r₁ / 2 ^ M : ℕ) : ℤ) + ((u * r₁ % 2 ^ M : ℕ) : ℤ) =
            (u : ℤ) * (r₁ : ℤ) := by exact_mod_cast hdiv1
        have hZ2 : (2 : ℤ) ^ M * ((u * r₂ / 2 ^ M : ℕ) : ℤ) + ((u * r₂ % 2 ^ M : ℕ) : ℤ) =
            (u : ℤ) * (r₂ : ℤ) := by exact_mod_cast hdiv2
        have heqZ : ((u * r₁ % 2 ^ M : ℕ) : ℤ) = ((u * r₂ % 2 ^ M : ℕ) : ℤ) := by exact_mod_cast heq
        nlinarith only [hZ1, hZ2, heqZ]
      have h2 : ((2 : ℤ) ^ M) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := by
        rcases h1 with ⟨q1, hq1⟩; rcases hdu with ⟨q2, hq2⟩
        refine ⟨d * q1 - ((r₁ : ℤ) - (r₂ : ℤ)) * q2, ?_⟩
        calc (r₁ : ℤ) - (r₂ : ℤ)
            = d * ((u : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ))) - ((r₁ : ℤ) - (r₂ : ℤ)) * (d * (u : ℤ) - 1) := by ring
          _ = (2 : ℤ) ^ M * (d * q1 - ((r₁ : ℤ) - (r₂ : ℤ)) * q2) := by rw [hq1, hq2]; ring
      rcases h2 with ⟨q, hq⟩
      have hbound : -((2 : ℤ) ^ M) < (r₁ : ℤ) - (r₂ : ℤ) ∧ (r₁ : ℤ) - (r₂ : ℤ) < (2 : ℤ) ^ M := by
        have h1lt : (r₁ : ℤ) < (2 : ℤ) ^ M := by exact_mod_cast hr₁.1.1
        have h2lt : (r₂ : ℤ) < (2 : ℤ) ^ M := by exact_mod_cast hr₂.1.1
        omega
      have hq0 : q = 0 := by nlinarith only [hq, hbound, show (0 : ℤ) < (2 : ℤ) ^ M by positivity]
      rw [hq0, mul_zero] at hq; omega
    · intro m hm
      simp only [R1, oddRes, Finset.mem_filter, Finset.mem_range] at hm
      set rZ : ℤ := (d * (m : ℤ)) % ((2 : ℤ) ^ M)
      have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg _ (by positivity)
      have hrZ_lt : rZ < (2 : ℤ) ^ M := Int.emod_lt_of_pos _ (by positivity)
      set r : ℕ := rZ.toNat
      have hr_eq : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
      have hr_lt : r < 2 ^ M := by exact_mod_cast (by omega : (r : ℤ) < (2 : ℤ) ^ M)
      have hr_odd : Odd r := by
        have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ M := dvd_pow_self 2 (by omega)
        have hmod2 : rZ % 2 = (d * (m : ℤ)) % 2 := Int.emod_emod_of_dvd _ h2dvd
        rcases odd_of_coprime_six hd with ⟨q, hq⟩
        have hm2 := Nat.odd_iff.mp hm.1.2
        rw [Nat.odd_iff]
        have h1 : (d * (m : ℤ)) % 2 = 1 := by
          rw [hq, show (2 * q + 1) * (m : ℤ) = 2 * (q * (m : ℤ)) + (m : ℤ) by ring]; omega
        omega
      have hmod_rm : ((2 : ℤ) ^ M) ∣ ((m : ℤ) - (u : ℤ) * (r : ℤ)) := by
        have hrd : ((2 : ℤ) ^ M) ∣ ((r : ℤ) - d * (m : ℤ)) := by
          rw [hr_eq]
          exact ⟨-(d * (m : ℤ) / (2 : ℤ) ^ M), by linarith [Int.mul_ediv_add_emod (d * (m : ℤ)) ((2 : ℤ) ^ M)]⟩
        rcases hrd with ⟨a1, ha1⟩; rcases hdu with ⟨a2, ha2⟩
        refine ⟨-((u : ℤ) * a1 + (m : ℤ) * a2), ?_⟩
        calc (m : ℤ) - (u : ℤ) * (r : ℤ)
            = -((u : ℤ) * ((r : ℤ) - d * (m : ℤ)) + (m : ℤ) * (d * (u : ℤ) - 1)) := by ring
          _ = (2 : ℤ) ^ M * -((u : ℤ) * a1 + (m : ℤ) * a2) := by rw [ha1, ha2]; ring
      have hur_eq : (u * r) % 2 ^ M = m := by
        rcases hmod_rm with ⟨q, hq⟩
        have hmeq : ((u * r : ℕ) : ℤ) % ((2 : ℤ) ^ M) = (m : ℤ) % ((2 : ℤ) ^ M) := by
          have h1 : ((u * r : ℕ) : ℤ) = (m : ℤ) + (2 : ℤ) ^ M * (-q) := by push_cast; linarith
          rw [h1, Int.add_mul_emod_self_left]
        have h2 : (m : ℤ) % ((2 : ℤ) ^ M) = (m : ℤ) :=
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hm.1.1)
        have h3 : (((u * r) % 2 ^ M : ℕ) : ℤ) = ((u * r : ℕ) : ℤ) % ((2 : ℤ) ^ M) := by
          rw [Int.natCast_emod]; norm_cast
        omega
      have hr_mem : r ∈ Rd := by
        simp only [Rd, oddRes, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hr_lt, hr_odd⟩, fun hgt => hm.2 ?_⟩
        have hr_oddZ : Odd (r : ℤ) := by rcases hr_odd with ⟨a, ha⟩; exact ⟨(a : ℤ), by exact_mod_cast ha⟩
        have heq := genSyrVals_eq_syracuseVals_of_mod hd n₀ M u (r : ℤ) m hu_odd hr_oddZ hm.1.2 hdu hmod_rm
          (Or.inl (hgt_sum_lt _ hgt))
        rwa [← heq]
      exact ⟨r, hr_mem, hur_eq⟩
  -- Rewrite both probabilities as disjoint sums over `Rd` and `R1`, then apply `logOddProb_mod_two_pow_tv`.
  have hsum_d :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (genSyrVals d n₀ (N : ℤ))) =
      ∑ r ∈ Rd, logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) := by
    have heq_p :
        logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (genSyrVals d n₀ (N : ℤ))) =
        logOddProb y (y ^ taoAlpha) (fun N => ∃ r ∈ Rd, N % 2 ^ M = r) := by
      apply le_antisymm <;> apply logOddProb_mono_on_4b <;> intro N hN hP
      · have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
        refine ⟨N % 2 ^ M, ?_, rfl⟩
        simp only [Rd, oddRes, Finset.mem_filter, Finset.mem_range]
        have hr_odd : Odd (N % 2 ^ M) := by
          have h2dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
          rw [Nat.odd_iff] at hN_odd ⊢; rw [Nat.mod_mod_of_dvd N h2dvd]; exact hN_odd
        exact ⟨⟨Nat.mod_lt _ (Nat.two_pow_pos M), hr_odd⟩, fun hgt => hP ((hmod_inv_d N hN_odd).mpr hgt)⟩
      · rcases hP with ⟨r, hr, hmod⟩
        have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
        intro hgt
        have hgt' := (hmod_inv_d N hN_odd).mp hgt
        rw [hmod] at hgt'
        exact (Finset.mem_filter.mp hr).2 hgt'
    rw [heq_p]
    exact logOddProb_finset_disjoint_sum_4b y (y ^ taoAlpha) Rd (fun r N => N % 2 ^ M = r)
      (fun r₁ _ r₂ _ hne _ _ ⟨h1, h2⟩ => hne (h1.symm.trans h2))
  have hsum_1 :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) =
      ∑ r ∈ R1, logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) := by
    have heq_p :
        logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) =
        logOddProb y (y ^ taoAlpha) (fun N => ∃ r ∈ R1, N % 2 ^ M = r) := by
      apply le_antisymm <;> apply logOddProb_mono_on_4b <;> intro N hN hP
      · have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
        refine ⟨N % 2 ^ M, ?_, rfl⟩
        simp only [R1, oddRes, Finset.mem_filter, Finset.mem_range]
        have hr_odd : Odd (N % 2 ^ M) := by
          have h2dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
          rw [Nat.odd_iff] at hN_odd ⊢; rw [Nat.mod_mod_of_dvd N h2dvd]; exact hN_odd
        exact ⟨⟨Nat.mod_lt _ (Nat.two_pow_pos M), hr_odd⟩, fun hgt => hP ((hmod_inv_1 N hN_odd).mpr hgt)⟩
      · rcases hP with ⟨r, hr, hmod⟩
        have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
        intro hgt
        have hgt' := (hmod_inv_1 N hN_odd).mp hgt
        rw [hmod] at hgt'
        exact (Finset.mem_filter.mp hr).2 hgt'
    rw [heq_p]
    exact logOddProb_finset_disjoint_sum_4b y (y ^ taoAlpha) R1 (fun r N => N % 2 ^ M = r)
      (fun r₁ _ r₂ _ hne _ _ ⟨h1, h2⟩ => hne (h1.symm.trans h2))
  have htv := logOddProb_mod_two_pow_tv hy4 h2y_le hM_ge1 h2M_le_y4
  set w : ℝ := (2 : ℝ) ^ (-((M : ℤ) - 1))
  have hdiff_d : |∑ r ∈ Rd, logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) - (Rd.card : ℝ) * w| ≤
      6 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) := by
    have hrew : ∑ r ∈ Rd, logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) - (Rd.card : ℝ) * w =
        ∑ r ∈ Rd, (logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) - w) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)) htv)
  have hdiff_1 : |∑ r ∈ R1, logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) - (R1.card : ℝ) * w| ≤
      6 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) := by
    have hrew : ∑ r ∈ R1, logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) - (R1.card : ℝ) * w =
        ∑ r ∈ R1, (logOddProb y (y ^ taoAlpha) (fun N => N % 2 ^ M = r) - w) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)) htv)
  have herr_le : 12 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) ≤
      12 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have hlog_ratio : (1 / 1000 : ℝ) * Real.log x ≤ Real.log (y ^ taoAlpha / y) := by
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hy_pos), Real.log_rpow hy_pos]
      have hta : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
      have h1 : taoAlpha * Real.log y - Real.log y = (taoAlpha - 1) * Real.log y := by ring
      rw [h1, hta]
      have hta_ge1 : 1 ≤ taoAlpha := le_of_lt taoAlpha_gt_one
      nlinarith only [hy_log_lo, hta_ge1, hL_pos]
    have hlog_pos : 0 < Real.log (y ^ taoAlpha / y) := by linarith only [hlog_ratio, hL_pos]
    have hnum_le : 12 * ((2 ^ M : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * y := by linarith only [h2M_le_x03, hx03_le, hx_lt_y]
    have hdiv1 : 12 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) ≤ 1 / Real.log x := by
      rw [div_le_div_iff₀ (mul_pos hy_pos hlog_pos) hL_pos]
      have hden : y * ((1 / 1000 : ℝ) * Real.log x) ≤ y * Real.log (y ^ taoAlpha / y) :=
        mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hy_pos)
      nlinarith only [hnum_le, hden, hL_pos]
    have hinv : 1 / Real.log x ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num at hL; linarith only [hL]) (by norm_num)
    have hnn : 0 ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hL_pos _)
    linarith only [hdiv1, hinv, hnn]
  have h1_bound := hgt1 x hx_X₁ y hy_lo hy_hi n₀ le_rfl
  rw [hsum_d]; rw [hsum_1] at h1_bound
  rw [hcard_eq] at hdiff_d
  have hd_hi := (abs_le.mp hdiff_d).2
  have h1_lo := (abs_le.mp hdiff_1).1
  have h12 : 6 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) +
      6 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) =
      12 * ((2 ^ M : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) := by ring
  linarith only [hd_hi, h1_lo, h12, herr_le, h1_bound]

/-- Deterministic descent on `goodTube x n₀` for `3n + d` (`x ≥ genS4Threshold d`). -/
private theorem gen_syrIter_n0_le_of_goodTube {d : ℤ} {x y : ℝ} {N : ℕ}
    (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hN : N ∈ logOddSet y (y ^ taoAlpha))
    (hgt : goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))) :
    ((genSyrIter d (taoN0 x) (N : ℤ)).natAbs : ℝ) ≤ x := by
  have ⟨hx_S4, _, _, _, _, hD3_x⟩ := gen_s4_bounds hx
  set L : ℝ := Real.log x
  set n₀ : ℕ := taoN0 x
  have hx_pos := s4_x_pos hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have ⟨hy_pos, _, _, _, _⟩ := s4_y_log_bounds hx_S4 hy_lo hy_hi
  have hN_le_ya : (N : ℝ) ≤ y ^ taoAlpha :=
    le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).2)
      (Nat.floor_le (by positivity))
  have hN_le_x3 : (N : ℝ) ≤ x ^ (taoAlpha ^ 3) := by
    have hya : y ^ taoAlpha ≤ (x ^ (taoAlpha ^ 2)) ^ taoAlpha :=
      Real.rpow_le_rpow (le_of_lt hy_pos) hy_hi (le_of_lt taoAlpha_pos)
    rw [← Real.rpow_mul (le_of_lt hx_pos), show taoAlpha ^ 2 * taoAlpha = taoAlpha ^ 3 by ring] at hya
    exact le_trans hN_le_ya hya
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le hy_pos (le_trans (Nat.le_ceil y) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1))
  set as := genSyrVals d n₀ (N : ℤ)
  have haff := genSyrIter_affine_eq d n₀ (N : ℤ)
  have haffR : (2 : ℝ) ^ as.sum * (genSyrIter d n₀ (N : ℤ) : ℝ) =
      (3 : ℝ) ^ n₀ * (N : ℝ) + (d : ℝ) * (syrAffineConst as : ℝ) := by exact_mod_cast haff
  have hc_le : (syrAffineConst as : ℝ) ≤ (3 : ℝ) ^ n₀ * (2 : ℝ) ^ as.sum := by
    have h := syrAffineConst_le as; rw [genSyrVals_length] at h; exact_mod_cast h
  have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hpert : |(d : ℝ) * (syrAffineConst as : ℝ)| ≤ (x / 16) * (2 : ℝ) ^ as.sum := by
    rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
    have h2 : (d.natAbs : ℝ) * ((3 : ℝ) ^ n₀ * (2 : ℝ) ^ as.sum) =
        ((d.natAbs : ℝ) * ((3 ^ n₀ : ℕ) : ℝ)) * (2 : ℝ) ^ as.sum := by push_cast; ring
    have h3 := mul_le_mul_of_nonneg_right (hD3_x n₀ le_rfl) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ as.sum)
    linarith only [h1, h2, h3]
  -- Show `(3^n₀ / 2^as.sum) * N < x / 2` by taking logs.
  have hfirst_lt : (3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ) < x / 2 := by
    have hdev := hgt.2.2 n₀ le_rfl
    have htake : as.take n₀ = as := List.take_of_length_le (le_of_eq (genSyrVals_length d n₀ (N : ℤ)))
    rw [htake] at hdev
    have hsum_gt : 2 * (n₀ : ℝ) - L ^ ((3 : ℝ) / 5) < (as.sum : ℝ) := by linarith only [(abs_lt.mp hdev).1]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
    have hn0_gt : L / 7 - 1 < (n₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (L / (10 * Real.log 2))
      change L / (10 * Real.log 2) < (n₀ : ℝ) + 1 at hfl
      have hdiv_ge : L / 7 ≤ L / (10 * Real.log 2) :=
        div_le_div_of_nonneg_left (le_of_lt hL_pos) (by positivity) (by linarith only [hlog2_hi])
      linarith only [hfl, hdiv_ge]
    have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
    have hhier := s4_log_hierarchy hx_S4
    have hL35_small : L ^ ((3 : ℝ) / 5) ≤ L / 1000000 := by
      have h1 : L ^ ((3 : ℝ) / 5) ≤ L ^ ((4 : ℝ) / 5) := by
        linarith only [hhier.1, hhier.2.1, Real.rpow_nonneg (le_of_lt hL_pos) ((7 : ℝ) / 10)]
      have h2 := hhier.2.2.1
      norm_num at h2; linarith only [h1, h2]
    have hta3 : taoAlpha ^ 3 < (1004 / 1000 : ℝ) := by unfold taoAlpha; norm_num
    have hlog_N : Real.log (N : ℝ) ≤ taoAlpha ^ 3 * L := by
      have h := Real.log_le_log hN_pos hN_le_x3; rwa [Real.log_rpow hx_pos] at h
    have hlog_lhs : Real.log ((3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ)) < Real.log (x / 2) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_div (ne_of_gt hx_pos) (by norm_num)]
      have hmul_sum := mul_lt_mul_of_pos_right hsum_gt hlog2_pos
      have hn0_43 : (L / 7 - 1) * (1 / 4 : ℝ) < (n₀ : ℝ) * Real.log (4 / 3 : ℝ) := by
        have h1 : (L / 7 - 1) * (1 / 4 : ℝ) < (n₀ : ℝ) * (1 / 4 : ℝ) := by linarith only [hn0_gt]
        have h2 : (n₀ : ℝ) * (1 / 4 : ℝ) ≤ (n₀ : ℝ) * Real.log (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt h43_gt) (Nat.cast_nonneg n₀)
        linarith only [h1, h2]
      have hL35_log2 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ L ^ ((3 : ℝ) / 5) := by
        nlinarith only [hlog2_hi, Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
      have hcoeff : (n₀ : ℝ) * Real.log 3 - (2 * (n₀ : ℝ)) * Real.log 2 =
          -((n₀ : ℝ) * Real.log (4 / 3 : ℝ)) := by rw [← h43_eq]; ring
      norm_num at hL
      nlinarith only [hlog_N, hmul_sum, hn0_43, hL35_log2, hL35_small, hcoeff, hta3, hlog2_hi, hL]
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lhs
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ as.sum := by positivity
  have h3N_lt : (3 : ℝ) ^ n₀ * (N : ℝ) < (x / 2) * (2 : ℝ) ^ as.sum := by
    have h1 := mul_lt_mul_of_pos_right hfirst_lt h2_pos
    have hrew : (3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ) * (2 : ℝ) ^ as.sum = (3 : ℝ) ^ n₀ * (N : ℝ) := by
      field_simp [ne_of_gt h2_pos]
    linarith only [h1, hrew]
  have habs_prod : |(2 : ℝ) ^ as.sum * (genSyrIter d n₀ (N : ℤ) : ℝ)| ≤ x * (2 : ℝ) ^ as.sum := by
    rw [haffR]
    have htri := abs_add_le ((3 : ℝ) ^ n₀ * (N : ℝ)) ((d : ℝ) * (syrAffineConst as : ℝ))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n₀ * (N : ℝ))] at htri
    nlinarith only [htri, h3N_lt, hpert, h2_pos, hx_pos]
  rw [abs_mul, abs_of_pos h2_pos] at habs_prod
  have habs_le : |(genSyrIter d n₀ (N : ℤ) : ℝ)| ≤ x :=
    le_of_mul_le_mul_left (by linarith only [habs_prod]) h2_pos
  have hcast_abs : ((genSyrIter d n₀ (N : ℤ)).natAbs : ℝ) = |(genSyrIter d n₀ (N : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  linarith only [habs_le, hcast_abs]

/-- **Section 4 Failure Tail for `3n + d` (`(d, 6) = 1`)**. -/
private theorem gen_tao_prop_110_fail {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ X₀ : ℝ, genS4Threshold d ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
          logOddProb y (y ^ taoAlpha) (fun N => ¬ genReachesLe d x N) ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  rcases gen_logOddProb_not_goodTube hd with ⟨X₁, _, C, hC, hgt_prob⟩
  refine ⟨max X₁ (genS4Threshold d), le_max_right _ _, C, hC, fun x hx y hy_lo hy_hi => ?_⟩
  have hmono : logOddProb y (y ^ taoAlpha) (fun N => ¬ genReachesLe d x N) ≤
      logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))) :=
    logOddProb_mono_on_4b fun N hN hnot hgt =>
      hnot ⟨taoN0 x, gen_syrIter_n0_le_of_goodTube (le_trans (le_max_right _ _) hx) hy_lo hy_hi hN hgt⟩
  exact le_trans hmono (hgt_prob x (le_trans (le_max_left _ _) hx) y hy_lo hy_hi)

/-- Deterministic interior first-passage inclusion `genFirstPassageTime d x N ∈ taoIy x y` for `3n + d`. -/
private theorem gen_firstPassageTime_mem_Iy_of_goodTube {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {N : ℕ}
    (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hN : N ∈ logOddSet y (y ^ taoAlpha))
    (hN_lo : y * Real.exp (2 * (Real.log x) ^ ((4 : ℝ) / 5)) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ y ^ taoAlpha * Real.exp (-(2 * (Real.log x) ^ ((4 : ℝ) / 5))))
    (hgt : goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))) :
    genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y := by
  have ⟨hx_S4, _, h2D1_lt, _, _, hD3_x⟩ := gen_s4_bounds hx
  set L : ℝ := Real.log x
  set n₀ : ℕ := taoN0 x
  have hx_pos := s4_x_pos hx_S4
  have hx_gt1 := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have ⟨hy_pos, _, _, _, _⟩ := s4_y_log_bounds hx_S4 hy_lo hy_hi
  have hx_lt_y : x < y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ < x ^ taoAlpha := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 taoAlpha_gt_one
      _ ≤ y := hy_lo
  have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
  have hN_ge_y : y ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil y) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hy_pos hN_ge_y
  have hreach : genReachesLe d x N := ⟨n₀, gen_syrIter_n0_le_of_goodTube hx hy_lo hy_hi hN hgt⟩
  refine ⟨hreach, ?_⟩
  set T : ℕ := genFirstPassageTime d x N
  have hT_le_n0 : T ≤ n₀ := by
    unfold T genFirstPassageTime; simp only [hreach, ↓reduceDIte]
    exact Nat.find_min' hreach (gen_syrIter_n0_le_of_goodTube hx hy_lo hy_hi hN hgt)
  have hT_pos : 1 ≤ T := by
    by_contra h0; have hTz : T = 0 := by omega
    have hle : ((genSyrIter d T (N : ℤ)).natAbs : ℝ) ≤ x := by
      have := genFirstPassageLoc_le hreach; rwa [genFirstPassageLoc_eq hreach] at this
    rw [hTz, genSyrIter_zero, Int.natAbs_natCast] at hle
    linarith only [hle, hx_lt_y, hN_ge_y]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith only [h43_gt]
  have h43_le : Real.log (4 / 3 : ℝ) ≤ (1 / 3 : ℝ) := log_four_thirds_le_third
  have hhier := s4_log_hierarchy hx_S4
  have hL45_pos : 0 < L ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hL_pos _
  have hL35_le_half_L45 : L ^ ((3 : ℝ) / 5) ≤ (1 / 2 : ℝ) * L ^ ((4 : ℝ) / 5) := by
    linarith only [hhier.1, hhier.2.1, Real.rpow_nonneg (le_of_lt hL_pos) ((7 : ℝ) / 10)]
  have hL45_ge10 : 10 ≤ L ^ ((4 : ℝ) / 5) := by
    have h10 := s4_log_rpow_tenth_ge hx_S4
    have hpow : L ^ ((1 : ℝ) / 10) ≤ L ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hL; linarith only [hL]) (by norm_num)
    linarith only [h10, hpow]
  have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  -- Lower bound on `T`: at `j = T`, `(3^T / 2^{S_T}) * N ≤ 2 * x`.
  have hT_lo : ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + L ^ ((4 : ℝ) / 5)⌉₊ ≤ T := by
    apply Nat.ceil_le.mpr
    set asT := genSyrVals d T (N : ℤ)
    have hiter_le : ((genSyrIter d T (N : ℤ)).natAbs : ℝ) ≤ x := by
      have := genFirstPassageLoc_le hreach; rwa [genFirstPassageLoc_eq hreach] at this
    have hiter_pos : 0 < genSyrIter d T (N : ℤ) := by
      have h1 := (genFirstPassageLoc_int_eq hd (by linarith only [h2D1_lt]) hN_odd
        (by linarith only [h2D1_lt, hx_lt_y, hN_ge_y]) hreach).1
      have hstay : ∀ j < T, x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := fun j hj => by
        unfold T genFirstPassageTime at hj; simp only [hreach, ↓reduceDIte] at hj
        exact lt_of_not_ge (Nat.find_min hreach hj)
      exact (genSyrIter_pos_and_odd_up_to hd (by linarith only [h2D1_lt]) hN_odd
        (by linarith only [h2D1_lt, hx_lt_y, hN_ge_y]) hstay T le_rfl).1
    have haffR : (2 : ℝ) ^ asT.sum * (genSyrIter d T (N : ℤ) : ℝ) =
        (3 : ℝ) ^ T * (N : ℝ) + (d : ℝ) * (syrAffineConst asT : ℝ) := by
      exact_mod_cast genSyrIter_affine_eq d T (N : ℤ)
    have hc_le : (syrAffineConst asT : ℝ) ≤ (3 : ℝ) ^ T * (2 : ℝ) ^ asT.sum := by
      have h := syrAffineConst_le asT; rw [genSyrVals_length] at h; exact_mod_cast h
    have hpert : |(d : ℝ) * (syrAffineConst asT : ℝ)| ≤ (x / 16) * (2 : ℝ) ^ asT.sum := by
      rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
      have h2 : (d.natAbs : ℝ) * ((3 : ℝ) ^ T * (2 : ℝ) ^ asT.sum) =
          ((d.natAbs : ℝ) * ((3 ^ T : ℕ) : ℝ)) * (2 : ℝ) ^ asT.sum := by push_cast; ring
      have h3 := mul_le_mul_of_nonneg_right (hD3_x T hT_le_n0) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ asT.sum)
      linarith only [h1, h2, h3]
    have hiterR : (genSyrIter d T (N : ℤ) : ℝ) ≤ x := by
      have hcast : ((genSyrIter d T (N : ℤ)).natAbs : ℝ) = (genSyrIter d T (N : ℤ) : ℝ) := by
        have hR := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (le_of_lt hiter_pos))
        rwa [Int.cast_natCast] at hR
      linarith only [hiter_le, hcast]
    have h3N_le : (3 : ℝ) ^ T * (N : ℝ) ≤ (2 * x) * (2 : ℝ) ^ asT.sum := by
      have hneg := (abs_le.mp hpert).1
      have hmul := mul_le_mul_of_nonneg_left hiterR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ asT.sum)
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ asT.sum := by positivity
      nlinarith only [haffR, hneg, hmul, hx_pos, h2p]
    have hlog_ineq := Real.log_le_log (by positivity) h3N_le
    rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hx_pos),
      Real.log_pow] at hlog_ineq
    have hdevT := hgt.2.2 T hT_le_n0
    rw [genSyrVals_take d hT_le_n0 (N : ℤ)] at hdevT
    have hsum_lt : (asT.sum : ℝ) < 2 * (T : ℝ) + L ^ ((3 : ℝ) / 5) := by linarith only [(abs_lt.mp hdevT).2]
    have hmul_sum := mul_lt_mul_of_pos_right hsum_lt hlog2_pos
    have hlog_N_ge : Real.log y + 2 * L ^ ((4 : ℝ) / 5) ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hN_lo
      rw [Real.log_mul (ne_of_gt hy_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h; exact h
    have hlog_yx : Real.log (y / x) = Real.log y - L := Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)
    have hL35_log2 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ (1 / 2 : ℝ) * L ^ ((4 : ℝ) / 5) := by
      nlinarith only [hlog2_hi, hL35_le_half_L45, Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
    have hT_43 : Real.log (y / x) + L ^ ((4 : ℝ) / 5) ≤ (T : ℝ) * Real.log (4 / 3 : ℝ) := by
      rw [hlog_yx, ← h43_eq]
      linarith only [hlog_ineq, hmul_sum, hlog_N_ge, hL35_log2, hlog2_hi, hL45_ge10]
    have hdiv_ge : Real.log (y / x) / Real.log (4 / 3 : ℝ) + L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) ≤ (T : ℝ) := by
      rw [← add_div, div_le_iff₀ h43_pos]; exact hT_43
    have hgap : L ^ ((4 : ℝ) / 5) ≤ L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) := by
      rw [le_div_iff₀ h43_pos]; nlinarith only [hL45_pos, h43_le]
    linarith only [hdiv_ge, hgap]
  -- Upper bound on `T`: at `j = T - 1`, `(3^(T-1) / 2^{S_{T-1}}) * N > x / 2`.
  have hT_hi : T ≤ ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - L ^ ((4 : ℝ) / 5)⌋₊ := by
    apply Nat.le_floor
    set T' := T - 1
    have hT'_lt : T' < T := by omega
    have hT'_le_n0 : T' ≤ n₀ := by omega
    set asT' := genSyrVals d T' (N : ℤ)
    have hiter_gt : x < ((genSyrIter d T' (N : ℤ)).natAbs : ℝ) := by
      have hmin := Nat.find_min hreach (by
        unfold T genFirstPassageTime at hT'_lt; simp only [hreach, ↓reduceDIte] at hT'_lt; exact hT'_lt)
      exact lt_of_not_ge hmin
    have hiter_pos : 0 < genSyrIter d T' (N : ℤ) := by
      have hstay : ∀ j < T, x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := fun j hj => by
        unfold T genFirstPassageTime at hj; simp only [hreach, ↓reduceDIte] at hj
        exact lt_of_not_ge (Nat.find_min hreach hj)
      exact (genSyrIter_pos_and_odd_up_to hd (by linarith only [h2D1_lt]) hN_odd
        (by linarith only [h2D1_lt, hx_lt_y, hN_ge_y]) hstay T' (le_of_lt hT'_lt)).1
    have hiterR_gt : x < (genSyrIter d T' (N : ℤ) : ℝ) := by
      have hcast : ((genSyrIter d T' (N : ℤ)).natAbs : ℝ) = (genSyrIter d T' (N : ℤ) : ℝ) := by
        have hR := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (le_of_lt hiter_pos))
        rwa [Int.cast_natCast] at hR
      linarith only [hiter_gt, hcast]
    have haffR : (2 : ℝ) ^ asT'.sum * (genSyrIter d T' (N : ℤ) : ℝ) =
        (3 : ℝ) ^ T' * (N : ℝ) + (d : ℝ) * (syrAffineConst asT' : ℝ) := by
      exact_mod_cast genSyrIter_affine_eq d T' (N : ℤ)
    have hc_le : (syrAffineConst asT' : ℝ) ≤ (3 : ℝ) ^ T' * (2 : ℝ) ^ asT'.sum := by
      have h := syrAffineConst_le asT'; rw [genSyrVals_length] at h; exact_mod_cast h
    have hpert : |(d : ℝ) * (syrAffineConst asT' : ℝ)| ≤ (x / 16) * (2 : ℝ) ^ asT'.sum := by
      rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
      have h2 : (d.natAbs : ℝ) * ((3 : ℝ) ^ T' * (2 : ℝ) ^ asT'.sum) =
          ((d.natAbs : ℝ) * ((3 ^ T' : ℕ) : ℝ)) * (2 : ℝ) ^ asT'.sum := by push_cast; ring
      have h3 := mul_le_mul_of_nonneg_right (hD3_x T' hT'_le_n0) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ asT'.sum)
      linarith only [h1, h2, h3]
    have hhalf_lt : (x / 2) * (2 : ℝ) ^ asT'.sum < (3 : ℝ) ^ T' * (N : ℝ) := by
      have hpos_d := (abs_le.mp hpert).2
      have hmul := mul_lt_mul_of_pos_left hiterR_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ asT'.sum)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ asT'.sum := by positivity
      nlinarith only [haffR, hpos_d, hmul, hx_pos, h2p]
    have hlog_ineq := Real.log_lt_log (by positivity) hhalf_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (ne_of_gt hx_pos) (by norm_num),
      Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow] at hlog_ineq
    have hdevT' := hgt.2.2 T' hT'_le_n0
    rw [genSyrVals_take d hT'_le_n0 (N : ℤ)] at hdevT'
    have hsum_gt : 2 * (T' : ℝ) - L ^ ((3 : ℝ) / 5) < (asT'.sum : ℝ) := by linarith only [(abs_lt.mp hdevT').1]
    have hmul_sum := mul_lt_mul_of_pos_right hsum_gt hlog2_pos
    have hlog_N_le : Real.log (N : ℝ) ≤ Real.log (y ^ taoAlpha) - 2 * L ^ ((4 : ℝ) / 5) := by
      have h := Real.log_le_log hN_pos hN_hi
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h
      linarith only [h]
    have hlog_yax : Real.log (y ^ taoAlpha / x) = Real.log (y ^ taoAlpha) - L :=
      Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos)
    have hT_eq : (T : ℝ) = (T' : ℝ) + 1 := by exact_mod_cast (by omega : T = T' + 1)
    have hL35_log2 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ (1 / 2 : ℝ) * L ^ ((4 : ℝ) / 5) := by
      nlinarith only [hlog2_hi, hL35_le_half_L45, Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
    have hT_43 : (T : ℝ) * Real.log (4 / 3 : ℝ) ≤ Real.log (y ^ taoAlpha / x) - L ^ ((4 : ℝ) / 5) := by
      have h43_b : 2 * Real.log 2 - Real.log 3 ≤ 1 / 3 := by rw [h43_eq]; exact h43_le
      rw [hT_eq, hlog_yax, ← h43_eq]
      linarith only [hlog_ineq, hmul_sum, hlog_N_le, hL35_log2, hlog2_hi, h43_b, hL45_ge10]
    have hdiv_le : (T : ℝ) ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) -
        L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) := by
      rw [← sub_div, le_div_iff₀ h43_pos]; exact hT_43
    have hgap : L ^ ((4 : ℝ) / 5) ≤ L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) := by
      rw [le_div_iff₀ h43_pos]; nlinarith only [hL45_pos, h43_le]
    linarith only [hdiv_le, hgap]
  exact Finset.mem_Icc.mpr ⟨hT_lo, hT_hi⟩

/-- **Section 4 Boundary-Strip Tail Bound for `3n + d` (`(d, 6) = 1`)**. -/
private theorem gen_logOddProb_firstPassageTime_not_mem_Iy {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ X₀ : ℝ, genS4Threshold d ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
          logOddProb y (y ^ taoAlpha) (fun N => ¬ (genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y)) ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  rcases gen_logOddProb_not_goodTube hd with ⟨X₁, _, C₁, hC₁, hgt_prob⟩
  refine ⟨max X₁ (genS4Threshold d), le_max_right _ _, C₁ + 16000, by linarith only [hC₁],
    fun x hx y hy_lo hy_hi => ?_⟩
  have hx_X₁ : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx_gen : genS4Threshold d ≤ x := le_trans (le_max_right _ _) hx
  have hx_S4 : taoS4Threshold ≤ x := (gen_s4_bounds hx_gen).1
  set L : ℝ := Real.log x
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have ⟨hy_pos, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx_S4 hy_lo hy_hi
  have hx_gt1 := s4_x_gt_one hx_S4
  have hx_lt_y : x < y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ < x ^ taoAlpha := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 taoAlpha_gt_one
      _ ≤ y := hy_lo
  have hy_ge_2pow : (2 : ℝ) ^ (1001 : ℕ) ≤ y := le_trans taoS4Threshold_ge_two_pow (le_trans hx_S4 (le_of_lt hx_lt_y))
  have hy4 : 4 ≤ y := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans h4 hy_ge_2pow
  have h2y_le : 2 * y ≤ y ^ taoAlpha := by
    have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy_ge_2pow (by norm_num)
    have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
      have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
      rw [hsum, Real.rpow_add hy_pos, Real.rpow_one]
    rw [hsplit]; nlinarith only [hpow, hy_pos]
  set E_lo : ℝ := y * Real.exp (2 * L ^ ((4 : ℝ) / 5))
  set E_hi : ℝ := y ^ taoAlpha * Real.exp (-(2 * L ^ ((4 : ℝ) / 5)))
  have hcov :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ (genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y)) ≤
        logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))) +
        logOddProb y (y ^ taoAlpha) (fun N => (N : ℝ) < E_lo) +
        logOddProb y (y ^ taoAlpha) (fun N => E_hi < (N : ℝ)) := by
    have h1 :
        logOddProb y (y ^ taoAlpha) (fun N => ¬ (genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y)) ≤
        logOddProb y (y ^ taoAlpha)
          (fun N => (¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)) ∨ (N : ℝ) < E_lo) ∨ E_hi < (N : ℝ)) := by
      apply logOddProb_mono_on_4b
      intro N hN hnot
      by_cases hgt : goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))
      · by_cases hlo : E_lo ≤ (N : ℝ)
        · by_cases hhi : (N : ℝ) ≤ E_hi
          · exact absurd (gen_firstPassageTime_mem_Iy_of_goodTube hd hx_gen hy_lo hy_hi hN hlo hhi hgt) hnot
          · exact Or.inr (lt_of_not_ge hhi)
        · exact Or.inl (Or.inr (lt_of_not_ge hlo))
      · exact Or.inl (Or.inl hgt)
    have h2 := logOddProb_or_le y (y ^ taoAlpha)
      (fun N => ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)) ∨ (N : ℝ) < E_lo)
      (fun N => E_hi < (N : ℝ))
    have h3 := logOddProb_or_le y (y ^ taoAlpha)
      (fun N => ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)))
      (fun N => (N : ℝ) < E_lo)
    linarith only [h1, h2, h3]
  -- Bound the two logarithmic boundary strips `≤ 8000 * L^(-1/5)` each using `logOddSum_approx_sharp`.
  have hS_pos : 0 < logOddSum y (y ^ taoAlpha) := logOddSum_pos_of_ge_four hy4 h2y_le
  have hS_ge : (1 / 4000 : ℝ) * L ≤ logOddSum y (y ^ taoAlpha) := by
    have hlo := (abs_le.mp (logOddSum_approx_sharp hy4 h2y_le)).1
    have hlog_ratio : (1 / 1000 : ℝ) * L ≤ Real.log (y ^ taoAlpha / y) := by
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hy_pos), Real.log_rpow hy_pos]
      have hta : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
      have h1 : taoAlpha * Real.log y - Real.log y = (taoAlpha - 1) * Real.log y := by ring
      rw [h1, hta]; nlinarith only [hy_log_lo, taoAlpha_gt_one, hL_pos]
    have h1y : 1 / y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hy4
    norm_num at hL; linarith only [hlo, hlog_ratio, h1y, hL]
  have hL45_ge10 : 10 ≤ L ^ ((4 : ℝ) / 5) := by
    have h10 := s4_log_rpow_tenth_ge hx_S4
    have hpow : L ^ ((1 : ℝ) / 10) ≤ L ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hL; linarith only [hL]) (by norm_num)
    linarith only [h10, hpow]
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (2 * L ^ ((4 : ℝ) / 5)) := by
    have := Real.add_one_le_exp (2 * L ^ ((4 : ℝ) / 5)); linarith only [this, hL45_ge10]
  have hstrip1 : logOddProb y (y ^ taoAlpha) (fun N => (N : ℝ) < E_lo) ≤ 8000 * L ^ (-(1 / 5 : ℝ)) := by
    unfold logOddProb
    have hsub : (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < E_lo) ⊆ logOddSet y E_lo := by
      intro N hN
      simp only [logOddSet, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨hN.1.1.1, Nat.le_floor (le_of_lt hN.2)⟩, hN.1.2⟩
    have hsum_le : ∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < E_lo), (1 : ℝ) / (N : ℝ) ≤
        logOddSum y E_lo :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hElo_approx := (abs_le.mp (logOddSum_approx_sharp (b := E_lo) hy4 (by dsimp only [E_lo]; nlinarith only [hexp_ge2, hy_pos]))).2
    have hlog_Elo : Real.log (E_lo / y) = 2 * L ^ ((4 : ℝ) / 5) := by
      dsimp only [E_lo]; rw [mul_div_cancel_left₀ _ (ne_of_gt hy_pos), Real.log_exp]
    rw [hlog_Elo] at hElo_approx
    have h1y : 1 / y ≤ 1 := by
      have : (1 : ℝ) ≤ y := by linarith only [hy4]
      exact (div_le_one hy_pos).mpr this
    have hnum : logOddSum y E_lo ≤ 2 * L ^ ((4 : ℝ) / 5) := by linarith only [hElo_approx, h1y, hL45_ge10]
    have hdiv := div_le_div₀ (by positivity) (le_trans hsum_le hnum) (by positivity) hS_ge
    have hrew : 2 * L ^ ((4 : ℝ) / 5) / ((1 / 4000 : ℝ) * L) = 8000 * L ^ (-(1 / 5 : ℝ)) := by
      have hpow : L ^ ((4 : ℝ) / 5) / L = L ^ (-(1 / 5 : ℝ)) := by
        rw [div_eq_iff (ne_of_gt hL_pos)]
        conv_rhs => rhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      rw [show 2 * L ^ ((4 : ℝ) / 5) / ((1 / 4000 : ℝ) * L) = 8000 * (L ^ ((4 : ℝ) / 5) / L) by ring, hpow]
    linarith only [hdiv, hrew]
  have hstrip2 : logOddProb y (y ^ taoAlpha) (fun N => E_hi < (N : ℝ)) ≤ 8000 * L ^ (-(1 / 5 : ℝ)) := by
    unfold logOddProb
    have hEhi_ge4 : 4 ≤ E_hi := by
      have hlog_ge : Real.log 4 ≤ Real.log E_hi := by
        dsimp only [E_hi]
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt (Real.exp_pos _)),
          Real.log_rpow hy_pos, Real.log_exp]
        have hlog4 : Real.log 4 ≤ 4 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith only [this]
        have hhier := (s4_log_hierarchy hx_S4).2.2.1
        have h1 : L ≤ taoAlpha * Real.log y := by
          have hly : L ≤ Real.log y := by
            dsimp only [L] at hL_pos ⊢; nlinarith only [hy_log_lo, taoAlpha_gt_one, hL_pos]
          nlinarith only [hly, taoAlpha_gt_one, hL_pos]
        norm_num at hhier hL; linarith only [hlog4, hhier, h1, hL]
      exact (Real.log_le_log_iff (by norm_num) (by dsimp only [E_hi]; positivity)).mp hlog_ge
    have h2Ehi : 2 * E_hi ≤ y ^ taoAlpha := by
      dsimp only [E_hi]
      have hinv : Real.exp (-(2 * L ^ ((4 : ℝ) / 5))) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp_ge2
      nlinarith only [hinv, Real.rpow_pos_of_pos hy_pos taoAlpha]
    have hsub : (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => E_hi < (N : ℝ)) ⊆ logOddSet E_hi (y ^ taoAlpha) := by
      intro N hN
      simp only [logOddSet, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨Nat.ceil_le.mpr (le_of_lt hN.2), hN.1.1.2⟩, hN.1.2⟩
    have hsum_le : ∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => E_hi < (N : ℝ)), (1 : ℝ) / (N : ℝ) ≤
        logOddSum E_hi (y ^ taoAlpha) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hEhi_approx := (abs_le.mp (logOddSum_approx_sharp hEhi_ge4 h2Ehi)).2
    have hlog_Ehi : Real.log (y ^ taoAlpha / E_hi) = 2 * L ^ ((4 : ℝ) / 5) := by
      dsimp only [E_hi]
      rw [div_mul_eq_div_div, div_self (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)),
        one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog_Ehi] at hEhi_approx
    have h1e : 1 / E_hi ≤ 1 := (div_le_one (by linarith only [hEhi_ge4])).mpr (by linarith only [hEhi_ge4])
    have hnum : logOddSum E_hi (y ^ taoAlpha) ≤ 2 * L ^ ((4 : ℝ) / 5) := by linarith only [hEhi_approx, h1e, hL45_ge10]
    have hdiv := div_le_div₀ (by positivity) (le_trans hsum_le hnum) (by positivity) hS_ge
    have hrew : 2 * L ^ ((4 : ℝ) / 5) / ((1 / 4000 : ℝ) * L) = 8000 * L ^ (-(1 / 5 : ℝ)) := by
      have hpow : L ^ ((4 : ℝ) / 5) / L = L ^ (-(1 / 5 : ℝ)) := by
        rw [div_eq_iff (ne_of_gt hL_pos)]
        conv_rhs => rhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      rw [show 2 * L ^ ((4 : ℝ) / 5) / ((1 / 4000 : ℝ) * L) = 8000 * (L ^ ((4 : ℝ) / 5) / L) by ring, hpow]
    linarith only [hdiv, hrew]
  have hgt_b := hgt_prob x hx_X₁ y hy_lo hy_hi
  linarith only [hcov, hgt_b, hstrip1, hstrip2]

/-! ### 4B.3 Mid-Window Equivalences, Affine Inversion, Zeno Replacement, and `gen_tao_prop_110` -/

/-- Mid-window target set `E'` for `3n + d`. -/
private noncomputable def genTaoEPrime (d : ℤ) (x : ℝ) (E : ℕ → Prop) : Finset ℕ :=
  (Finset.Icc
    ⌈Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x⌉₊
    ⌊Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x⌋₊).filter
    (fun M : ℕ => Odd M ∧ genReachesLe d x M ∧ genFirstPassageTime d x M = taoM0 x ∧
      E (genFirstPassageLoc d x M))

/-- `3`-adic weighted count `c_n(X)` on `genTaoEPrime d x E` twisted by `invDModThreePow d (n - m₀)`. -/
private noncomputable def genTaoCn (d : ℤ) (x : ℝ) (E : ℕ → Prop) (n : ℕ)
    (X : ZMod (3 ^ (n - taoM0 x))) : ℝ :=
  ((3 ^ (n - taoM0 x) : ℕ) : ℝ) *
    ∑ M ∈ (genTaoEPrime d x E).filter
      (fun M : ℕ => invDModThreePow d (n - taoM0 x) * (M : ZMod (3 ^ (n - taoM0 x))) = X),
      (1 : ℝ) / (M : ℝ)

/-- `y`-independent transport target `Z_d(x, E)` for `3n + d`. -/
private noncomputable def genTaoZ (d : ℤ) (x : ℝ) (E : ℕ → Prop) : ℝ :=
  ∑ M ∈ genTaoEPrime d x E,
    ((3 ^ taoM0 x : ℕ) : ℝ) *
      syrMeasure (taoM0 x) (invDModThreePow d (taoM0 x) * (M : ZMod (3 ^ taoM0 x))) / (M : ℝ)

private theorem genTaoEPrime_mem_bounds {d : ℤ} {x : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    {M : ℕ} (hM : M ∈ genTaoEPrime d x E) :
    Odd M ∧ genReachesLe d x M ∧ genFirstPassageTime d x M = taoM0 x ∧ E (genFirstPassageLoc d x M) ∧
    Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x ≤ (M : ℝ) ∧
    (M : ℝ) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x ∧
    x ≤ (M : ℝ) ∧ (M : ℝ) ≤ x ^ ((101 : ℝ) / 100) := by
  have hx_pos := s4_x_pos hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) (s4_log_ge hx)
  have hm0 := taoM0_bounds hx
  have hL710 := (s4_log_hierarchy hx).2.2.2
  have h43_lo := log_four_thirds_gt_quarter
  have h43_hi := log_four_thirds_le_third
  unfold genTaoEPrime at hM
  have hflt := Finset.mem_filter.mp hM
  have hIcc := Finset.mem_Icc.mp hflt.1
  have hM_lo : Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hIcc.1)
  have hM_hi : (M : ℝ) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x :=
    le_trans (Nat.cast_le.mpr hIcc.2) (Nat.floor_le (by positivity))
  have h43_pow : ((4 / 3 : ℝ) ^ taoM0 x) = Real.exp ((taoM0 x : ℝ) * Real.log (4 / 3)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hx_le_M : x ≤ (M : ℝ) := by
    have h1 : 1 ≤ Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) := by
      rw [h43_pow, ← Real.exp_add]; apply Real.one_le_exp
      have hprod : Real.log x / (8 * (10 : ℝ) ^ (5 : ℕ)) ≤ (taoM0 x : ℝ) * Real.log (4 / 3) := by
        nlinarith only [hm0.2.1, h43_lo]
      norm_num at hL710 hprod ⊢; linarith only [hL710, hprod, hL_pos]
    linarith only [hM_lo, mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)]
  have hM_le_x101 : (M : ℝ) ≤ x ^ ((101 : ℝ) / 100) := by
    have h1 : Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) ≤ x ^ ((1 : ℝ) / 100) := by
      rw [h43_pow, ← Real.exp_add, Real.rpow_def_of_pos hx_pos]; apply Real.exp_le_exp.mpr
      have hprod : (taoM0 x : ℝ) * Real.log (4 / 3) ≤ Real.log x / (3 * (10 : ℝ) ^ (5 : ℕ)) := by
        nlinarith only [hm0.2.2, h43_hi]
      norm_num at hL710 hprod ⊢; linarith only [hL710, hprod, hL_pos]
    have hsplit : x ^ ((101 : ℝ) / 100) = x ^ ((1 : ℝ) / 100) * x := by
      rw [show ((101 : ℝ) / 100) = (1 : ℝ) / 100 + 1 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
    rw [hsplit]; exact le_trans hM_hi (mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos))
  exact ⟨hflt.2.1, hflt.2.2.1, hflt.2.2.2.1, hflt.2.2.2.2, hM_lo, hM_hi, hx_le_M, hM_le_x101⟩

/-- Forward mid-window equivalence for `3n + d`. -/
private theorem gen_goodTube_firstPassage_implies_mid_window {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {N : ℕ} (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hN : N ∈ logOddSet y (y ^ taoAlpha))
    (hgt : goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)))
    (hn_mem : genFirstPassageTime d x N ∈ taoIy x y) :
    let n := genFirstPassageTime d x N
    let k := n - taoM0 x
    let M := (genSyrIter d k (N : ℤ)).natAbs
    ((M : ℕ) : ℤ) = genSyrIter d k (N : ℤ) ∧
    Odd M ∧ genReachesLe d x M ∧ genFirstPassageTime d x M = taoM0 x ∧
    genFirstPassageLoc d x M = genFirstPassageLoc d x N ∧
    Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x ≤ (M : ℝ) ∧
    (M : ℝ) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x ∧
    goodTube x k (genSyrVals d k (N : ℤ)) := by
  intro n k M
  have ⟨hx_S4, _, h2D1_lt, _, _, hD3_x⟩ := gen_s4_bounds hx
  set L : ℝ := Real.log x
  set m₀ := taoM0 x
  set n₀ := taoN0 x
  have hx_pos := s4_x_pos hx_S4
  have hx_gt1 := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx_S4
  have hIy := taoIy_mem_bounds hx_S4 hy_lo hy_hi hn_mem
  have hn_le_n0 : n ≤ n₀ := hIy.2.2.2.2.1
  have hk_lt_n : k < n := by omega
  have hk_add_m0 : k + m₀ = n := Nat.sub_add_cancel (by omega)
  have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
  have hx_lt_y : x < y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ < x ^ taoAlpha := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 taoAlpha_gt_one
      _ ≤ y := hy_lo
  have hN_ge_y : y ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil y) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
  have hreach : genReachesLe d x N := ⟨n₀, gen_syrIter_n0_le_of_goodTube hx hy_lo hy_hi hN hgt⟩
  have hstay : ∀ j < n, x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := fun j hj => by
    unfold n genFirstPassageTime at hj; simp only [hreach, ↓reduceDIte] at hj
    exact lt_of_not_ge (Nat.find_min hreach hj)
  have ⟨hM_posZ, hM_oddZ⟩ := genSyrIter_pos_and_odd_up_to hd (by linarith only [h2D1_lt]) hN_odd
    (by linarith only [h2D1_lt, hx_lt_y, hN_ge_y]) hstay k (le_of_lt hk_lt_n)
  have hM_eqZ : ((M : ℕ) : ℤ) = genSyrIter d k (N : ℤ) := Int.natAbs_of_nonneg (le_of_lt hM_posZ)
  have hM_odd : Odd M := by rw [Nat.odd_iff]; rcases hM_oddZ with ⟨r, hr⟩; omega
  have hM_iter : ∀ j : ℕ, genSyrIter d j (M : ℤ) = genSyrIter d (j + k) (N : ℤ) := fun j => by
    rw [hM_eqZ, genSyrIter_add]
  have hM_reach : genReachesLe d x M := by
    refine ⟨m₀, ?_⟩
    rw [hM_iter m₀, add_comm, hk_add_m0]
    have := genFirstPassageLoc_le hreach; rwa [genFirstPassageLoc_eq hreach] at this
  have hM_time : genFirstPassageTime d x M = m₀ := by
    unfold genFirstPassageTime; simp only [hM_reach, ↓reduceDIte]
    apply le_antisymm
    · apply Nat.find_min' hM_reach
      rw [hM_iter m₀, add_comm, hk_add_m0]
      have := genFirstPassageLoc_le hreach; rwa [genFirstPassageLoc_eq hreach] at this
    · by_contra hlt; push Not at hlt
      have hspec := Nat.find_spec hM_reach
      rw [hM_iter _] at hspec
      have := hstay (Nat.find hM_reach + k) (by omega)
      linarith only [hspec, this]
  have hM_loc : genFirstPassageLoc d x M = genFirstPassageLoc d x N := by
    rw [genFirstPassageLoc_eq hM_reach, genFirstPassageLoc_eq hreach, hM_time, hM_iter m₀, add_comm, hk_add_m0]
  have hgt_k : goodTube x k (genSyrVals d k (N : ℤ)) := by
    refine ⟨genSyrVals_length d k (N : ℤ), genSyrVals_pos hd (by rcases hN_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩),
      fun j hj => ?_⟩
    have h1 := hgt.2.2 j (by omega)
    rwa [genSyrVals_take d (by omega : j ≤ n₀), ← genSyrVals_take d hj] at h1
  -- Size bounds on `M`: use `genSyrIter d m₀ M ≤ x` and `genSyrIter d (m₀ - 1) M > x`.
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have h43_le : Real.log (4 / 3 : ℝ) ≤ (1 / 3 : ℝ) := log_four_thirds_le_third
  have hhier := s4_log_hierarchy hx_S4
  have hL710_ge10 : 10 ≤ L ^ ((7 : ℝ) / 10) := by
    have h10 := s4_log_rpow_tenth_ge hx_S4
    have hpow : L ^ ((1 : ℝ) / 10) ≤ L ^ ((7 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hL; linarith only [hL]) (by norm_num)
    linarith only [h10, hpow]
  have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  -- Upper bound on `M`.
  have hM_hi : (M : ℝ) ≤ Real.exp (L ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ m₀) * x := by
    set asM := genSyrVals d m₀ (M : ℤ)
    have hsum_add : (genSyrVals d k (N : ℤ)).sum + asM.sum = (genSyrVals d n (N : ℤ)).sum := by
      have h := genSyrVals_add d k m₀ (N : ℤ)
      rw [hk_add_m0, ← hM_eqZ] at h
      rw [h, List.sum_append]
    have hdev_n := hgt.2.2 n hn_le_n0; rw [genSyrVals_take d hn_le_n0] at hdev_n
    have hdev_k := hgt.2.2 k (by omega); rw [genSyrVals_take d (by omega : k ≤ n₀)] at hdev_k
    have hsum_asM : (asM.sum : ℝ) < 2 * (m₀ : ℝ) + 2 * L ^ ((3 : ℝ) / 5) := by
      have h1 := (abs_lt.mp hdev_n).2; have h2 := (abs_lt.mp hdev_k).1
      have hkm : (k : ℝ) + (m₀ : ℝ) = (n : ℝ) := by exact_mod_cast hk_add_m0
      have hsumR : ((genSyrVals d k (N : ℤ)).sum : ℝ) + (asM.sum : ℝ) = ((genSyrVals d n (N : ℤ)).sum : ℝ) := by
        exact_mod_cast hsum_add
      linarith only [h1, h2, hkm, hsumR]
    have hiter_pos := (genSyrIter_pos_and_odd_up_to hd (by linarith only [h2D1_lt]) hN_odd
      (by linarith only [h2D1_lt, hx_lt_y, hN_ge_y]) hstay n le_rfl).1
    have hiter_le : (genSyrIter d m₀ (M : ℤ) : ℝ) ≤ x := by
      rw [hM_iter m₀, add_comm, hk_add_m0]
      have h1 : ((genSyrIter d n (N : ℤ)).natAbs : ℝ) ≤ x := by
        have := genFirstPassageLoc_le hreach; rwa [genFirstPassageLoc_eq hreach] at this
      have h2 : ((genSyrIter d n (N : ℤ)).natAbs : ℝ) = (genSyrIter d n (N : ℤ) : ℝ) := by
        have hR := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (le_of_lt hiter_pos))
        rwa [Int.cast_natCast] at hR
      linarith only [h1, h2]
    have haffR : (2 : ℝ) ^ asM.sum * (genSyrIter d m₀ (M : ℤ) : ℝ) =
        (3 : ℝ) ^ m₀ * (M : ℝ) + (d : ℝ) * (syrAffineConst asM : ℝ) := by
      exact_mod_cast genSyrIter_affine_eq d m₀ (M : ℤ)
    have hc_le : (syrAffineConst asM : ℝ) ≤ (3 : ℝ) ^ m₀ * (2 : ℝ) ^ asM.sum := by
      have h := syrAffineConst_le asM; rw [genSyrVals_length] at h; exact_mod_cast h
    have hpert : |(d : ℝ) * (syrAffineConst asM : ℝ)| ≤ (x / 16) * (2 : ℝ) ^ asM.sum := by
      rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
      have h2 : (d.natAbs : ℝ) * ((3 : ℝ) ^ m₀ * (2 : ℝ) ^ asM.sum) =
          ((d.natAbs : ℝ) * ((3 ^ m₀ : ℕ) : ℝ)) * (2 : ℝ) ^ asM.sum := by push_cast; ring
      have h3 := mul_le_mul_of_nonneg_right (hD3_x m₀ (by omega)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ asM.sum)
      linarith only [h1, h2, h3]
    have h3M_le : (3 : ℝ) ^ m₀ * (M : ℝ) ≤ (2 * x) * (2 : ℝ) ^ asM.sum := by
      have hneg := (abs_le.mp hpert).1
      have hmul := mul_le_mul_of_nonneg_left hiter_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ asM.sum)
      nlinarith only [haffR, hneg, hmul, hx_pos, show (0 : ℝ) ≤ (2 : ℝ) ^ asM.sum by positivity]
    rw [← Real.log_le_log_iff hM_pos (by positivity)]
    have hlog_ineq := Real.log_le_log (by positivity) h3M_le
    rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hx_pos),
      Real.log_pow] at hlog_ineq
    rw [Real.log_mul (by positivity) (ne_of_gt hx_pos), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, ← h43_eq]
    have hmul_sum := mul_lt_mul_of_pos_right hsum_asM hlog2_pos
    have hL35_le : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 + Real.log 2 ≤ L ^ ((7 : ℝ) / 10) := by
      have h1 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ 2 * L ^ ((3 : ℝ) / 5) := by
        nlinarith only [hlog2_hi, Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
      linarith only [h1, hhier.1, hlog2_hi, hL710_ge10]
    linarith only [hlog_ineq, hmul_sum, hL35_le]
  -- Lower bound on `M`.
  have hM_lo : Real.exp (-(L ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ m₀) * x ≤ (M : ℝ) := by
    set m' := m₀ - 1
    have hm'_lt : m' < m₀ := by omega
    set asM' := genSyrVals d m' (M : ℤ)
    have hsum_add : (genSyrVals d k (N : ℤ)).sum + asM'.sum = (genSyrVals d (k + m') (N : ℤ)).sum := by
      have h := genSyrVals_add d k m' (N : ℤ); rw [← hM_eqZ] at h; rw [h, List.sum_append]
    have hdev_km' := hgt.2.2 (k + m') (by omega); rw [genSyrVals_take d (by omega : k + m' ≤ n₀)] at hdev_km'
    have hdev_k := hgt.2.2 k (by omega); rw [genSyrVals_take d (by omega : k ≤ n₀)] at hdev_k
    have hsum_asM' : 2 * (m' : ℝ) - 2 * L ^ ((3 : ℝ) / 5) < (asM'.sum : ℝ) := by
      have h1 := (abs_lt.mp hdev_km').1; have h2 := (abs_lt.mp hdev_k).2
      have hsumR : ((genSyrVals d k (N : ℤ)).sum : ℝ) + (asM'.sum : ℝ) = ((genSyrVals d (k + m') (N : ℤ)).sum : ℝ) := by
        exact_mod_cast hsum_add
      have hkm' : ((k + m' : ℕ) : ℝ) = (k : ℝ) + (m' : ℝ) := by push_cast; ring
      rw [hkm'] at h1; linarith only [h1, h2, hsumR]
    have hiter_pos := (genSyrIter_pos_and_odd_up_to hd (by linarith only [h2D1_lt]) hN_odd
      (by linarith only [h2D1_lt, hx_lt_y, hN_ge_y]) hstay (k + m') (by omega)).1
    have hiter_gt : x < (genSyrIter d m' (M : ℤ) : ℝ) := by
      rw [hM_iter m', add_comm]
      have h1 := hstay (k + m') (by omega)
      have h2 : ((genSyrIter d (k + m') (N : ℤ)).natAbs : ℝ) = (genSyrIter d (k + m') (N : ℤ) : ℝ) := by
        have hR := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (le_of_lt hiter_pos))
        rwa [Int.cast_natCast] at hR
      linarith only [h1, h2]
    have haffR : (2 : ℝ) ^ asM'.sum * (genSyrIter d m' (M : ℤ) : ℝ) =
        (3 : ℝ) ^ m' * (M : ℝ) + (d : ℝ) * (syrAffineConst asM' : ℝ) := by
      exact_mod_cast genSyrIter_affine_eq d m' (M : ℤ)
    have hc_le : (syrAffineConst asM' : ℝ) ≤ (3 : ℝ) ^ m' * (2 : ℝ) ^ asM'.sum := by
      have h := syrAffineConst_le asM'; rw [genSyrVals_length] at h; exact_mod_cast h
    have hpert : |(d : ℝ) * (syrAffineConst asM' : ℝ)| ≤ (x / 16) * (2 : ℝ) ^ asM'.sum := by
      rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
      have h2 : (d.natAbs : ℝ) * ((3 : ℝ) ^ m' * (2 : ℝ) ^ asM'.sum) =
          ((d.natAbs : ℝ) * ((3 ^ m' : ℕ) : ℝ)) * (2 : ℝ) ^ asM'.sum := by push_cast; ring
      have h3 := mul_le_mul_of_nonneg_right (hD3_x m' (by omega)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ asM'.sum)
      linarith only [h1, h2, h3]
    have hhalf_lt : (x / 2) * (2 : ℝ) ^ asM'.sum < (3 : ℝ) ^ m' * (M : ℝ) := by
      have hpos_d := (abs_le.mp hpert).2
      have hmul := mul_lt_mul_of_pos_left hiter_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ asM'.sum)
      nlinarith only [haffR, hpos_d, hmul, hx_pos, show (0 : ℝ) < (2 : ℝ) ^ asM'.sum by positivity]
    rw [← Real.log_le_log_iff (by positivity) hM_pos]
    have hlog_ineq := Real.log_lt_log (by positivity) hhalf_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (ne_of_gt hx_pos) (by norm_num),
      Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow] at hlog_ineq
    rw [Real.log_mul (by positivity) (ne_of_gt hx_pos), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, ← h43_eq]
    have hm0_eq : (m₀ : ℝ) = (m' : ℝ) + 1 := by exact_mod_cast (by omega : m₀ = m' + 1)
    have hmul_sum := mul_lt_mul_of_pos_right hsum_asM' hlog2_pos
    have h43_b : 2 * Real.log 2 - Real.log 3 ≤ 1 / 3 := by rw [h43_eq]; exact h43_le
    have hL35_le : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 + Real.log 2 + 1 / 3 ≤ L ^ ((7 : ℝ) / 10) := by
      have h1 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ 2 * L ^ ((3 : ℝ) / 5) := by
        nlinarith only [hlog2_hi, Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
      linarith only [h1, hhier.1, hlog2_hi, hL710_ge10]
    rw [hm0_eq]; linarith only [hlog_ineq, hmul_sum, h43_b, hL35_le]
  exact ⟨hM_eqZ, hM_odd, hM_reach, hM_time, hM_loc, hM_lo, hM_hi, hgt_k⟩

/-- Backward mid-window equivalence for `3n + d`. -/
private theorem gen_mid_window_goodTube_implies_firstPassage {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {n N M : ℕ} {as : List ℕ}
    (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hn_mem : n ∈ taoIy x y) (hN_odd : Odd N) (hM_odd : Odd M)
    (hgt : goodTube x (n - taoM0 x) as)
    (hM_lo : Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x ≤ (M : ℝ))
    (hM_reach : genReachesLe d x M) (hM_time : genFirstPassageTime d x M = taoM0 x)
    (haff : (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) + d * (syrAffineConst as : ℤ)) :
    genReachesLe d x N ∧ genFirstPassageTime d x N = n ∧ genFirstPassageLoc d x N = genFirstPassageLoc d x M := by
  have ⟨hx_S4, _, _, _, _, hD3_x⟩ := gen_s4_bounds hx
  set L : ℝ := Real.log x
  set m₀ := taoM0 x
  set k := n - m₀
  have hx_pos := s4_x_pos hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx_S4
  have hIy := taoIy_mem_bounds hx_S4 hy_lo hy_hi hn_mem
  have hk_add_m0 : k + m₀ = n := Nat.sub_add_cancel (by omega)
  have hN_oddZ : Odd (N : ℤ) := by rcases hN_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
  have hM_oddZ : Odd (M : ℤ) := by rcases hM_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
  have ⟨hvals_eq, hiter_eq⟩ : genSyrVals d k (N : ℤ) = as ∧ genSyrIter d k (N : ℤ) = (M : ℤ) := by
    have hiff := gen_syracuseVals_eq_iff_affine hd hN_oddZ hM_oddZ as hgt.2.1
    rw [hgt.1] at hiff
    exact hiff.mpr haff
  have hM_ge_x : x ≤ (M : ℝ) := by
    have h43_pow : ((4 / 3 : ℝ) ^ m₀) = Real.exp ((m₀ : ℝ) * Real.log (4 / 3)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h1 : 1 ≤ Real.exp (-(L ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ m₀) := by
      rw [h43_pow, ← Real.exp_add]; apply Real.one_le_exp
      have hprod : L / (8 * (10 : ℝ) ^ (5 : ℕ)) ≤ (m₀ : ℝ) * Real.log (4 / 3) := by
        nlinarith only [hm0.2.1, log_four_thirds_gt_quarter]
      have hL710 := (s4_log_hierarchy hx_S4).2.2.2
      dsimp only [L] at hprod hL_pos ⊢
      norm_num at hL710 hprod ⊢; linarith only [hL710, hprod, hL_pos]
    linarith only [hM_lo, mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)]
  -- Show `x < |(genSyrIter d j N)|` for every `j < k`.
  have hgt_before_k : ∀ j < k, x < ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := by
    intro j hj
    set as_j := genSyrVals d (k - j) (genSyrIter d j (N : ℤ))
    have hdrop : as_j = as.drop j := by
      rw [← hvals_eq, genSyrVals_drop d (le_of_lt hj) (N : ℤ)]
    have hsum_j : (as.take j).sum + as_j.sum = as.sum := by
      rw [hdrop, ← List.sum_append, List.take_append_drop]
    have hdev_k := hgt.2.2 k le_rfl
    rw [List.take_of_length_le (le_of_eq hgt.1)] at hdev_k
    have hdev_j := hgt.2.2 j (le_of_lt hj)
    have hsum_gt : 2 * ((k - j : ℕ) : ℝ) - 2 * L ^ ((3 : ℝ) / 5) < (as_j.sum : ℝ) := by
      have h1 := (abs_lt.mp hdev_k).1; have h2 := (abs_lt.mp hdev_j).2
      have hsumR : ((as.take j).sum : ℝ) + (as_j.sum : ℝ) = (as.sum : ℝ) := by exact_mod_cast hsum_j
      have hkj : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hj)]
      linarith only [h1, h2, hsumR, hkj]
    have haff_j := genSyrIter_affine_eq d (k - j) (genSyrIter d j (N : ℤ))
    rw [← genSyrIter_add d (k - j) j, Nat.sub_add_cancel (le_of_lt hj), hiter_eq] at haff_j
    have haffR : (2 : ℝ) ^ as_j.sum * (M : ℝ) =
        (3 : ℝ) ^ (k - j) * (genSyrIter d j (N : ℤ) : ℝ) + (d : ℝ) * (syrAffineConst as_j : ℝ) := by
      exact_mod_cast haff_j
    have hc_le : (syrAffineConst as_j : ℝ) ≤ (3 : ℝ) ^ (k - j) * (2 : ℝ) ^ as_j.sum := by
      have h := syrAffineConst_le as_j; rw [genSyrVals_length] at h; exact_mod_cast h
    have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hpert : |(d : ℝ) * (syrAffineConst as_j : ℝ)| ≤ (M / 2 : ℝ) * (2 : ℝ) ^ as_j.sum := by
      rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
      have h2 : (d.natAbs : ℝ) * ((3 : ℝ) ^ (k - j) * (2 : ℝ) ^ as_j.sum) =
          ((d.natAbs : ℝ) * ((3 ^ (k - j) : ℕ) : ℝ)) * (2 : ℝ) ^ as_j.sum := by push_cast; ring
      have h3 := hD3_x (k - j) (by omega)
      have h4 : (d.natAbs : ℝ) * ((3 ^ (k - j) : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by linarith only [h3, hM_ge_x, hx_pos]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ as_j.sum)
      linarith only [h1, h2, h5]
    have h3z_ge : (2 : ℝ) ^ as_j.sum * ((M : ℝ) / 2) ≤ (3 : ℝ) ^ (k - j) * ((genSyrIter d j (N : ℤ)).natAbs : ℝ) := by
      have hcast_abs : ((genSyrIter d j (N : ℤ)).natAbs : ℝ) = |(genSyrIter d j (N : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast_abs]
      have hle_abs : (3 : ℝ) ^ (k - j) * (genSyrIter d j (N : ℤ) : ℝ) ≤
          (3 : ℝ) ^ (k - j) * |(genSyrIter d j (N : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have hpos_d := (abs_le.mp hpert).2
      linarith only [haffR, hpos_d, hle_abs]
    have hlog_gt : Real.log ((3 : ℝ) ^ (k - j) * x) < Real.log ((2 : ℝ) ^ as_j.sum * ((M : ℝ) / 2)) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos), Real.log_pow,
        Real.log_mul (by positivity) (by linarith only [hM_ge_x, hx_pos]), Real.log_pow,
        Real.log_div (by linarith only [hM_ge_x, hx_pos]) (by norm_num)]
      have hlogM_lo : -(L ^ ((7 : ℝ) / 10)) + (m₀ : ℝ) * Real.log (4 / 3) + L ≤ Real.log (M : ℝ) := by
        have h := Real.log_le_log (by positivity) hM_lo
        rw [Real.log_mul (by positivity) (ne_of_gt hx_pos), Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_pow] at h; exact h
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
      have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
      have hmul_sum := mul_lt_mul_of_pos_right hsum_gt hlog2_pos
      have hkj_43 : (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) * (2 * Real.log 2 - Real.log 3) := by
        rw [h43_eq]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [h43_gt])
      have hm0_43 : L / (8 * (10 : ℝ) ^ (5 : ℕ)) ≤ (m₀ : ℝ) * Real.log (4 / 3) := by
        nlinarith only [hm0.2.1, h43_gt]
      have hhier := s4_log_hierarchy hx_S4
      have hL35_log2 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ 2 * L ^ ((3 : ℝ) / 5) := by
        nlinarith only [hlog2_hi, Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
      norm_num at hm0_43 hL hhier
      linarith only [hlogM_lo, hmul_sum, hkj_43, hm0_43, hL35_log2, hlog2_hi, hhier.1, hhier.2.2.2, hL]
    have hprod_lt : (3 : ℝ) ^ (k - j) * x < (2 : ℝ) ^ as_j.sum * ((M : ℝ) / 2) :=
      (Real.log_lt_log_iff (by positivity) (mul_pos (by positivity) (by linarith only [hM_ge_x, hx_pos]))).mp hlog_gt
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hprod_lt h3z_ge) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (k - j))
  -- Also `x < |(genSyrIter d j N)|` for `k ≤ j < n`, and `≤ x` at `j = n`.
  have hreach_N : genReachesLe d x N := by
    refine ⟨n, ?_⟩
    rw [← hk_add_m0, add_comm, genSyrIter_add, hiter_eq]
    have := genFirstPassageLoc_le hM_reach
    rwa [genFirstPassageLoc_eq hM_reach, hM_time] at this
  have htime_N : genFirstPassageTime d x N = n := by
    unfold genFirstPassageTime; simp only [hreach_N, ↓reduceDIte]
    apply le_antisymm
    · apply Nat.find_min' hreach_N
      rw [← hk_add_m0, add_comm, genSyrIter_add, hiter_eq]
      have := genFirstPassageLoc_le hM_reach
      rwa [genFirstPassageLoc_eq hM_reach, hM_time] at this
    · by_contra hlt; push Not at hlt
      have hspec := Nat.find_spec hreach_N
      by_cases hjk : Nat.find hreach_N < k
      · linarith only [hspec, hgt_before_k _ hjk]
      · have hge : k ≤ Nat.find hreach_N := by omega
        have hrew : Nat.find hreach_N = (Nat.find hreach_N - k) + k := by omega
        rw [hrew, genSyrIter_add, hiter_eq] at hspec
        have hltM : Nat.find hreach_N - k < Nat.find hM_reach := by
          unfold genFirstPassageTime at hM_time; simp only [hM_reach, ↓reduceDIte] at hM_time; omega
        have hminM := Nat.find_min hM_reach hltM
        exact hminM hspec
  have hloc_N : genFirstPassageLoc d x N = genFirstPassageLoc d x M := by
    rw [genFirstPassageLoc_eq hreach_N, genFirstPassageLoc_eq hM_reach, htime_N, hM_time,
      ← hk_add_m0, add_comm, genSyrIter_add, hiter_eq]
  exact ⟨hreach_N, htime_N, hloc_N⟩

/-- Elementary AP bound `genTaoCn d x E n X ≤ 3 * (Real.log x)^(7/10)` via `sum_inv_ap_Icc_le`! -/
private theorem genTaoCn_le_three_L710 {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) (X : ZMod (3 ^ (n - taoM0 x))) :
    genTaoCn d x E n X ≤ 3 * (Real.log x) ^ ((7 : ℝ) / 10) := by
  let k := n - taoM0 x
  set A_x : ℝ := Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x
  set B_x : ℝ := Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x
  have hx_pos := s4_x_pos hx
  have hx_gt1 := s4_x_gt_one hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have hA_ge_x : x ≤ A_x := by
    have h43_pow : ((4 / 3 : ℝ) ^ taoM0 x) = Real.exp ((taoM0 x : ℝ) * Real.log (4 / 3)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h1 : 1 ≤ Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) := by
      rw [h43_pow, ← Real.exp_add]; apply Real.one_le_exp
      have hprod : Real.log x / (8 * (10 : ℝ) ^ (5 : ℕ)) ≤ (taoM0 x : ℝ) * Real.log (4 / 3) := by
        nlinarith only [hm0.2.1, log_four_thirds_gt_quarter]
      have hL710 := (s4_log_hierarchy hx).2.2.2
      norm_num at hL710 hprod ⊢; linarith only [hL710, hprod, hL_pos]
    dsimp only [A_x]; linarith only [mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)]
  have hA_ge1 : 1 ≤ A_x := le_trans (le_of_lt hx_gt1) hA_ge_x
  have hA_le_B : A_x ≤ B_x := by
    dsimp only [A_x, B_x]
    have h1 : Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) :=
      Real.exp_le_exp.mpr (by linarith only [Real.rpow_pos_of_pos hL_pos ((7 : ℝ) / 10)])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (le_of_lt hx_pos)
  set X' : ZMod (3 ^ k) := (d : ZMod (3 ^ k)) * X
  have hne : NeZero (3 ^ k) := ⟨by positivity⟩
  have hsub : (genTaoEPrime d x E).filter
        (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X) ⊆
      (Finset.Icc ⌈A_x⌉₊ ⌊B_x⌋₊).filter (fun M : ℕ => M % 3 ^ k = X'.val) := by
    intro M hM
    simp only [genTaoEPrime, Finset.mem_filter] at hM ⊢
    refine ⟨hM.1.1, ?_⟩
    have hM_eq : (M : ZMod (3 ^ k)) = X' := by
      calc (M : ZMod (3 ^ k)) = ((d : ZMod (3 ^ k)) * invDModThreePow d k) * (M : ZMod (3 ^ k)) := by
            rw [mul_invDModThreePow hd k, one_mul]
        _ = (d : ZMod (3 ^ k)) * (invDModThreePow d k * (M : ZMod (3 ^ k))) := by ring
        _ = X' := by rw [hM.2]
    have hval := congrArg ZMod.val hM_eq
    rwa [ZMod.val_natCast] at hval
  have hsum_ap := sum_inv_ap_Icc_le hA_ge1 hA_le_B (Nat.one_le_pow k 3 (by decide)) (ZMod.val_lt X')
  have hsum_le : ∑ M ∈ (genTaoEPrime d x E).filter
        (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X), (1 : ℝ) / (M : ℝ) ≤
      1 / A_x + (1 / ((3 ^ k : ℕ) : ℝ)) * Real.log (B_x / A_x) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hsum_ap
  have hlog_BA : Real.log (B_x / A_x) = 2 * (Real.log x) ^ ((7 : ℝ) / 10) := by
    dsimp only [A_x, B_x]
    have hrew : Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x /
        (Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x) =
        Real.exp (2 * (Real.log x) ^ ((7 : ℝ) / 10)) := by
      have hne1 : ((4 / 3 : ℝ) ^ taoM0 x) ≠ 0 := by positivity
      have hne2 : x ≠ 0 := ne_of_gt hx_pos
      have hne3 : Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) ≠ 0 := ne_of_gt (Real.exp_pos _)
      rw [mul_div_mul_right _ _ hne2, mul_div_mul_right _ _ hne1, ← Real.exp_sub]
      congr 1; ring
    rw [hrew, Real.log_exp]
  have h3k_le_x : ((3 ^ k : ℕ) : ℝ) ≤ x := by
    have h1 : 3 ^ k ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n (taoM0 x))
    have h2 : ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) := le_trans (by exact_mod_cast h1) hIy.2.2.2.2.2.1
    have h3 : x ^ ((1 : ℝ) / 50) ≤ x := by
      calc x ^ ((1 : ℝ) / 50) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by norm_num)
        _ = x := Real.rpow_one x
    linarith only [h2, h3]
  have h3k_div : ((3 ^ k : ℕ) : ℝ) * (1 / A_x) ≤ 1 := by
    rw [mul_one_div, div_le_one (lt_of_lt_of_le hx_pos hA_ge_x)]
    linarith only [h3k_le_x, hA_ge_x]
  have hL710_ge1 : (1 : ℝ) ≤ (Real.log x) ^ ((7 : ℝ) / 10) :=
    Real.one_le_rpow (by norm_num at hL; linarith only [hL]) (by norm_num)
  unfold genTaoCn
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((3 ^ k : ℕ) : ℝ))
  have hrew : ((3 ^ k : ℕ) : ℝ) * (1 / A_x + 1 / ((3 ^ k : ℕ) : ℝ) * Real.log (B_x / A_x)) =
      ((3 ^ k : ℕ) : ℝ) * (1 / A_x) + Real.log (B_x / A_x) := by
    field_simp [show ((3 ^ k : ℕ) : ℝ) ≠ 0 by positivity]
  rw [hrew, hlog_BA] at hmul
  dsimp only [k] at hmul h3k_div
  linarith only [hmul, h3k_div, hL710_ge1]

private theorem genTaoCn_nonneg (d : ℤ) (x : ℝ) (E : ℕ → Prop) (n : ℕ)
    (X : ZMod (3 ^ (n - taoM0 x))) : 0 ≤ genTaoCn d x E n X := by
  unfold genTaoCn
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem genTaoZ_nonneg (d : ℤ) (x : ℝ) (E : ℕ → Prop) : 0 ≤ genTaoZ d x E := by
  unfold genTaoZ
  exact Finset.sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (by positivity) (syrMeasure_nonneg _ _)) (Nat.cast_nonneg _)

/-- Exact identity relating scale-`m₀` averaged `syrMeasure` weighted by `genTaoCn` to `genTaoZ`. -/
private theorem sum_genTaoCn_mul_avg3_eq_genTaoZ {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x : ℝ} {E : ℕ → Prop} {n : ℕ} (hmk : taoM0 x ≤ n - taoM0 x) :
    ∑ X : ZMod (3 ^ (n - taoM0 x)),
      genTaoCn d x E n X * avg3 (taoM0 x) (n - taoM0 x) hmk (syrMeasure (n - taoM0 x)) X =
    genTaoZ d x E := by
  let m₀ := taoM0 x
  let k := n - m₀
  have hpow_cancel : ((3 ^ k : ℕ) : ℝ) * (((3 ^ (k - m₀) : ℕ) : ℝ))⁻¹ = ((3 ^ m₀ : ℕ) : ℝ) := by
    have hpow : 3 ^ k = 3 ^ m₀ * 3 ^ (k - m₀) := by rw [← pow_add, Nat.add_sub_of_le hmk]
    have hcast : ((3 ^ k : ℕ) : ℝ) = ((3 ^ m₀ : ℕ) : ℝ) * ((3 ^ (k - m₀) : ℕ) : ℝ) := by exact_mod_cast hpow
    rw [hcast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hstep :
      ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * avg3 m₀ k hmk (syrMeasure k) X =
      ∑ X : ZMod (3 ^ k),
        ∑ M ∈ (genTaoEPrime d x E).filter (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X),
          ((3 ^ m₀ : ℕ) : ℝ) * syrMeasure m₀ (invDModThreePow d m₀ * (M : ZMod (3 ^ m₀))) / (M : ℝ) := by
    apply Finset.sum_congr rfl; intro X _
    unfold genTaoCn; rw [avg3_syrMeasure hmk X]
    have hpull :
        ((3 ^ k : ℕ) : ℝ) *
          (∑ M ∈ (genTaoEPrime d x E).filter (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X),
            (1 : ℝ) / (M : ℝ)) *
          ((((3 ^ (k - m₀) : ℕ) : ℝ))⁻¹ * syrMeasure m₀ (projThreePow m₀ k hmk X)) =
        (((3 ^ m₀ : ℕ) : ℝ) * syrMeasure m₀ (projThreePow m₀ k hmk X)) *
          ∑ M ∈ (genTaoEPrime d x E).filter (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X),
            (1 : ℝ) / (M : ℝ) := by rw [← hpow_cancel]; ring
    rw [hpull, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro M hM
    have hMX : invDModThreePow d k * (M : ZMod (3 ^ k)) = X := (Finset.mem_filter.mp hM).2
    have hproj : projThreePow m₀ k hmk X = invDModThreePow d m₀ * (M : ZMod (3 ^ m₀)) := by
      rw [← hMX, map_mul, projThreePow_invDModThreePow hd hmk, map_natCast]
    rw [hproj]; ring
  rw [hstep]; unfold genTaoZ
  exact Finset.sum_fiberwise_of_maps_to (g := fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)))
    (fun _ _ => Finset.mem_univ _) _

/-- Exact affine inversion for `3n + d` on `logOddSet y (y ^ taoAlpha)`. -/
private theorem gen_tao_affine_inversion_iff {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {E : ℕ → Prop} (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) {M : ℕ} (hM : M ∈ genTaoEPrime d x E)
    (as : List ℕ) (hlen : as.length = n - taoM0 x) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hsum_tube : |(as.sum : ℝ) - 2 * ((n - taoM0 x : ℕ) : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)) :
    (∃ N ∈ logOddSet y (y ^ taoAlpha),
      (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) + d * (syrAffineConst as : ℤ)) ↔
    invDModThreePow d (n - taoM0 x) * (M : ZMod (3 ^ (n - taoM0 x))) = syrWalkMod (n - taoM0 x) as 0 := by
  have ⟨hx_S4, hD_rpow, _, _, _, _⟩ := gen_s4_bounds hx
  set k := n - taoM0 x
  have hx_pos := s4_x_pos hx_S4
  have hx_gt1 := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx_S4
  have hIy := taoIy_mem_bounds hx_S4 hy_lo hy_hi hn
  have hEp := genTaoEPrime_mem_bounds hx_S4 hM
  have ⟨hy_pos, _, _, _, _⟩ := s4_y_log_bounds hx_S4 hy_lo hy_hi
  have hk_pos : 1 ≤ k := by omega
  constructor
  · rintro ⟨N, _, heq⟩
    have hcast : (((2 : ℤ) ^ as.sum * (M : ℤ) : ℤ) : ZMod (3 ^ k)) =
        (((3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ) : ℤ) : ZMod (3 ^ k)) :=
      congrArg Int.cast heq
    push_cast at hcast
    have h3k0 : ((3 : ZMod (3 ^ k)) ^ k) = 0 := by
      have : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
      push_cast at this; exact this
    rw [h3k0, zero_mul, zero_add, syrAffineConst_mod_three_pow k as] at hcast
    have hmul := congrArg (fun z => invDModThreePow d k * inv2ModThreePow k ^ as.sum * z) hcast
    have h2c : inv2ModThreePow k ^ as.sum * (2 : ZMod (3 ^ k)) ^ as.sum = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    have hdc : invDModThreePow d k * (d : ZMod (3 ^ k)) = 1 := invDModThreePow_mul hd k
    calc invDModThreePow d k * (M : ZMod (3 ^ k))
        = invDModThreePow d k * (inv2ModThreePow k ^ as.sum * (2 : ZMod (3 ^ k)) ^ as.sum) * (M : ZMod (3 ^ k)) := by
            rw [h2c, mul_one]
      _ = invDModThreePow d k * inv2ModThreePow k ^ as.sum * ((2 : ZMod (3 ^ k)) ^ as.sum * (M : ZMod (3 ^ k))) := by ring
      _ = invDModThreePow d k * inv2ModThreePow k ^ as.sum *
            ((d : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k)) ^ as.sum * syrWalkMod k as 0)) := hmul
      _ = (invDModThreePow d k * (d : ZMod (3 ^ k))) *
            (inv2ModThreePow k ^ as.sum * (2 : ZMod (3 ^ k)) ^ as.sum) * syrWalkMod k as 0 := by ring
      _ = syrWalkMod k as 0 := by rw [hdc, h2c, one_mul, one_mul]
  · intro hcong
    -- Divisibility by `3^k` in `ℤ`.
    have hcast0 : (((2 : ℤ) ^ as.sum * (M : ℤ) - d * (syrAffineConst as : ℤ) : ℤ) : ZMod (3 ^ k)) = 0 := by
      push_cast
      rw [syrAffineConst_mod_three_pow k as, ← hcong]
      calc (2 : ZMod (3 ^ k)) ^ as.sum * (M : ZMod (3 ^ k)) -
            (d : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k)) ^ as.sum * (invDModThreePow d k * (M : ZMod (3 ^ k))))
          = (2 : ZMod (3 ^ k)) ^ as.sum * (M : ZMod (3 ^ k)) -
            ((d : ZMod (3 ^ k)) * invDModThreePow d k) * ((2 : ZMod (3 ^ k)) ^ as.sum * (M : ZMod (3 ^ k))) := by ring
        _ = 0 := by rw [mul_invDModThreePow hd k, one_mul, sub_self]
    have hdvd : ((3 : ℤ) ^ k) ∣ ((2 : ℤ) ^ as.sum * (M : ℤ) - d * (syrAffineConst as : ℤ)) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ k)).mp hcast0
      simpa using h
    set Nz : ℤ := ((2 : ℤ) ^ as.sum * (M : ℤ) - d * (syrAffineConst as : ℤ)) / (3 : ℤ) ^ k
    have hNeqZ : (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * Nz + d * (syrAffineConst as : ℤ) := by
      have h := Int.mul_ediv_cancel' hdvd; linarith only [h]
    -- Relative perturbation `|d * syrAffineConst as| / (2^as.sum * M) ≤ 1 / 2`.
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hx_pos hEp.2.2.2.2.2.2.1
    have h3k_le_x150 : ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) :=
      le_trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le n (taoM0 x))) hIy.2.2.2.2.2.1
    have hD3k_div_M : (d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) / 16 := by
      have hD_le : (d.natAbs : ℝ) ≤ x ^ ((1 : ℝ) / 4) / 16 := by
        have hcast : ((d.natAbs + 1 : ℕ) : ℝ) = (d.natAbs : ℝ) + 1 := by push_cast; ring
        linarith only [hD_rpow, hcast]
      have hnum : (d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 2) / 16 := by
        have h1 := mul_le_mul hD_le h3k_le_x150 (by positivity) (by positivity)
        have h2 : x ^ ((1 : ℝ) / 4) / 16 * x ^ ((1 : ℝ) / 50) = x ^ ((27 : ℝ) / 100) / 16 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hx_pos]; norm_num
        have h3 : x ^ ((27 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by norm_num)
        linarith only [h1, h2, h3]
      have hdiv := div_le_div₀ (by positivity) hnum hx_pos hEp.2.2.2.2.2.2.1
      have hrew : x ^ ((1 : ℝ) / 2) / 16 / x = x ^ (-(1 / 2 : ℝ)) / 16 := by
        rw [div_right_comm]; congr 1
        conv_lhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx_pos]; norm_num
      linarith only [hdiv, hrew]
    have hx_m12_le1 : x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (le_of_lt hx_pos)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_of_lt hx_gt1) (by norm_num))
    have hc_le : (syrAffineConst as : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum := by
      have h := syrAffineConst_le as; rw [hlen] at h; exact_mod_cast h
    have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hpert : |(d : ℝ) * (syrAffineConst as : ℝ)| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum * (M : ℝ)) := by
      rw [abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
      have h2 : (d.natAbs : ℝ) * (((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum) =
          ((d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) * ((2 : ℝ) ^ as.sum * (M : ℝ)) := by
        field_simp [ne_of_gt hM_pos]
      have h3 : (d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ) ≤ 1 / 2 := by linarith only [hD3k_div_M, hx_m12_le1]
      nlinarith only [h1, h2, h3, show (0 : ℝ) ≤ (2 : ℝ) ^ as.sum * (M : ℝ) by positivity]
    have h3p : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
    have hNeqR : ((3 ^ k : ℕ) : ℝ) * (Nz : ℝ) = (2 : ℝ) ^ as.sum * (M : ℝ) - (d : ℝ) * (syrAffineConst as : ℝ) := by
      have hcast : ((2 : ℤ) ^ as.sum * (M : ℤ) : ℝ) =
          ((3 : ℤ) ^ k * Nz + d * (syrAffineConst as : ℤ) : ℝ) := by exact_mod_cast hNeqZ
      push_cast at hcast ⊢; linarith only [hcast]
    have hNz_lo : (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ) ≤ (Nz : ℝ) := by
      have hpos_d := (abs_le.mp hpert).2
      have hmul : ((3 ^ k : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum * (M : ℝ)) := by field_simp [ne_of_gt h3p]
      nlinarith only [hNeqR, hpos_d, hmul, h3p]
    have hNz_hi : (Nz : ℝ) ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ) := by
      have hneg_d := (abs_le.mp hpert).1
      have hmul : ((3 ^ k : ℕ) : ℝ) * ((3 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) =
          (3 / 2 : ℝ) * ((2 : ℝ) ^ as.sum * (M : ℝ)) := by field_simp [ne_of_gt h3p]
      nlinarith only [hNeqR, hneg_d, hmul, h3p]
    have hNz_pos : 0 < Nz := by
      have : (0 : ℝ) < (Nz : ℝ) := lt_of_lt_of_le (by positivity) hNz_lo
      exact_mod_cast this
    set N : ℕ := Nz.toNat
    have hN_eqZ : (N : ℤ) = Nz := Int.toNat_of_nonneg (le_of_lt hNz_pos)
    have hN_eqR : (N : ℝ) = (Nz : ℝ) := by exact_mod_cast hN_eqZ
    have hNeq : (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ) := by
      rwa [hN_eqZ]
    -- `Odd N`.
    have has_ne : as ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
    have hsum_pos : 1 ≤ as.sum := by
      cases as with | nil => exact absurd rfl has_ne | cons a _ => simp only [List.sum_cons]; have := hpos a (by simp); omega
    have hN_odd : Odd N := by
      have h2ev : ((2 : ℤ) ^ as.sum * (M : ℤ)) % 2 = 0 := by
        rcases dvd_pow_self (2 : ℤ) (by omega : as.sum ≠ 0) with ⟨q, hq⟩; rw [hq, mul_assoc]; exact Int.mul_emod_right 2 _
      have haff_odd : syrAffineConst as % 2 = 1 := syrAffineConst_odd has_ne hpos
      have hd_odd := odd_of_coprime_six hd
      have h3odd : ((3 : ℤ) ^ k) % 2 = 1 := by
        clear * -; induction k with | zero => rfl | succ r ih => rw [pow_succ, Int.mul_emod, ih]; decide
      have hmod : ((3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ)) % 2 = 0 := by rw [← hNeq]; exact h2ev
      rcases hd_odd with ⟨qd, hqd⟩
      have hda_odd : (d * (syrAffineConst as : ℤ)) % 2 = 1 := by
        rw [hqd, show (2 * qd + 1) * (syrAffineConst as : ℤ) = 2 * (qd * (syrAffineConst as : ℤ)) + (syrAffineConst as : ℤ) by ring]
        omega
      rw [Int.add_emod, Int.mul_emod, h3odd, hda_odd] at hmod
      rw [Nat.odd_iff]; omega
    -- `y ≤ N ≤ y ^ taoAlpha`.
    have hlog_main :
        Real.log (((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) =
          ((as.sum : ℝ) - 2 * (k : ℝ)) * Real.log 2 + (k : ℝ) * Real.log (4 / 3) + Real.log (M : ℝ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_div (by positivity) (ne_of_gt h3p),
        Real.log_pow, Nat.cast_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      rw [h4]; push_cast; ring
    have hlogM_lo : -((Real.log x) ^ ((7 : ℝ) / 10)) + (taoM0 x : ℝ) * Real.log (4 / 3) + Real.log x ≤ Real.log (M : ℝ) := by
      have h := Real.log_le_log (by positivity) hEp.2.2.2.2.1
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow] at h; exact h
    have hlogM_hi : Real.log (M : ℝ) ≤ (Real.log x) ^ ((7 : ℝ) / 10) + (taoM0 x : ℝ) * Real.log (4 / 3) + Real.log x := by
      have h := Real.log_le_log hM_pos hEp.2.2.2.2.2.1
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow] at h; exact h
    have hkm0 : (k : ℝ) + (taoM0 x : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : taoM0 x ≤ n)
    have h43_lo := log_four_thirds_gt_quarter
    have h43_pos : 0 < Real.log (4 / 3) := by linarith only [h43_lo]
    have hhier := s4_log_hierarchy hx_S4
    have hL710_gt1 : (1 : ℝ) ≤ (Real.log x) ^ ((7 : ℝ) / 10) :=
      Real.one_le_rpow (by norm_num at hL; linarith only [hL]) (by norm_num)
    have hgap : (Real.log x) ^ ((7 : ℝ) / 10) + (Real.log x) ^ ((3 : ℝ) / 5) + 1 ≤
        (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) := by
      have h1 : (Real.log x) ^ ((7 : ℝ) / 10) + (Real.log x) ^ ((3 : ℝ) / 5) + 1 ≤
          3 * (Real.log x) ^ ((7 : ℝ) / 10) := by linarith only [hhier.1, hL710_gt1]
      have h2 : 3 * (Real.log x) ^ ((7 : ℝ) / 10) ≤ (1 / 4 : ℝ) * (Real.log x) ^ ((4 : ℝ) / 5) := by
        linarith only [hhier.2.1, Real.rpow_nonneg (le_of_lt hL_pos) ((4 : ℝ) / 5)]
      nlinarith only [h1, h2, h43_lo, Real.rpow_nonneg (le_of_lt hL_pos) ((4 : ℝ) / 5)]
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_070 (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL35_nn : 0 ≤ (Real.log x) ^ ((3 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
    have htube_lo : -((Real.log x) ^ ((3 : ℝ) / 5)) ≤ ((as.sum : ℝ) - 2 * (k : ℝ)) * Real.log 2 := by
      nlinarith only [(abs_lt.mp hsum_tube).1, hlog2_lt1, hlog2_pos, hL35_nn]
    have htube_hi : ((as.sum : ℝ) - 2 * (k : ℝ)) * Real.log 2 ≤ (Real.log x) ^ ((3 : ℝ) / 5) := by
      nlinarith only [(abs_lt.mp hsum_tube).2, hlog2_lt1, hlog2_pos, hL35_nn]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge_y : y ≤ (N : ℝ) := by
      rw [← Real.log_le_log_iff hy_pos hN_pos, hN_eqR]
      have hlog_lo := Real.log_le_log (by positivity) hNz_lo
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, hlog_main] at hlog_lo
      have hn_lo_mul : Real.log (y / x) + (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) ≤
          (n : ℝ) * Real.log (4 / 3) := by
        have h1 := mul_le_mul_of_nonneg_right hIy.1 (le_of_lt h43_pos)
        rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt h43_pos)] at h1
      rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)] at hn_lo_mul
      have hcomb : (k : ℝ) * Real.log (4 / 3) + (taoM0 x : ℝ) * Real.log (4 / 3) = (n : ℝ) * Real.log (4 / 3) := by
        rw [← add_mul, hkm0]
      linarith only [hlog_lo, hlogM_lo, hn_lo_mul, hcomb, htube_lo, hgap, hlog2_lt1]
    have hN_le_ya : (N : ℝ) ≤ y ^ taoAlpha := by
      rw [← Real.log_le_log_iff hN_pos (Real.rpow_pos_of_pos hy_pos _), Real.log_rpow hy_pos, hN_eqR]
      have hlog_hi := Real.log_le_log (by rwa [← hN_eqR]) hNz_hi
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity), hlog_main] at hlog_hi
      have hlog32_lt1 : Real.log (3 / 2 : ℝ) < 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith only [this]
      have hn_hi_mul : (n : ℝ) * Real.log (4 / 3) ≤
          Real.log (y ^ taoAlpha / x) - (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) := by
        have h1 := mul_le_mul_of_nonneg_right hIy.2.1 (le_of_lt h43_pos)
        rwa [sub_mul, div_mul_cancel₀ _ (ne_of_gt h43_pos)] at h1
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos),
        Real.log_rpow hy_pos] at hn_hi_mul
      have hcomb : (k : ℝ) * Real.log (4 / 3) + (taoM0 x : ℝ) * Real.log (4 / 3) = (n : ℝ) * Real.log (4 / 3) := by
        rw [← add_mul, hkm0]
      linarith only [hlog_hi, hlogM_hi, hn_hi_mul, hcomb, htube_hi, hgap, hlog32_lt1]
    exact ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hN_ge_y, Nat.le_floor hN_le_ya⟩, hN_odd⟩, hNeq⟩

/-- Exact inversion weight approximation for `3n + d` (relative error `≤ 6 * x ^ (-1/2)`). -/
private theorem gen_tao_inversion_weight_approx {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {E : ℕ → Prop} (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) {M : ℕ} (hM : M ∈ genTaoEPrime d x E)
    (as : List ℕ) (hlen : as.length = n - taoM0 x) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hsum_tube : |(as.sum : ℝ) - 2 * ((n - taoM0 x : ℕ) : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)) :
    let k := n - taoM0 x
    let main : ℝ :=
      if invDModThreePow d k * (M : ZMod (3 ^ k)) = syrWalkMod k as 0 then
        ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / (((taoAlpha - 1) / 2) * Real.log y)
      else 0
    |logOddProb y (y ^ taoAlpha)
        (fun N => (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ)) - main| ≤
      6 * x ^ (-(1 / 2 : ℝ)) * main := by
  intro k main
  have ⟨hx_S4, hD_rpow, _, _, _, _⟩ := gen_s4_bounds hx
  have hx_pos := s4_x_pos hx_S4
  have hx_gt1 := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hIy := taoIy_mem_bounds hx_S4 hy_lo hy_hi hn
  have hEp := genTaoEPrime_mem_bounds hx_S4 hM
  have ⟨hy_pos, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx_S4 hy_lo hy_hi
  have hiff := gen_tao_affine_inversion_iff hd hx hy_lo hy_hi hn hM as hlen hpos hsum_tube
  by_cases hcong : invDModThreePow d k * (M : ZMod (3 ^ k)) = syrWalkMod k as 0
  · rcases hiff.mpr hcong with ⟨N₀, hN₀_mem, hN₀_eq⟩
    have hflt_eq :
        (logOddSet y (y ^ taoAlpha)).filter
          (fun N : ℕ => (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ)) = {N₀} := by
      ext N; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hNeq⟩
        have h3 : (3 : ℤ) ^ k * (N : ℤ) = (3 : ℤ) ^ k * (N₀ : ℤ) := by linarith only [hNeq, hN₀_eq]
        exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℤ) ^ k ≠ 0) h3
      · rintro rfl; exact ⟨hN₀_mem, hN₀_eq⟩
    have hprob_eq :
        logOddProb y (y ^ taoAlpha)
          (fun N : ℕ => (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ)) =
        ((1 : ℝ) / (N₀ : ℝ)) / logOddSum y (y ^ taoAlpha) := by
      unfold logOddProb
      rw [Finset.sum_congr (s₂ := {N₀}) (by rw [← hflt_eq]; ext N; simp) (fun _ _ => rfl), Finset.sum_singleton]
    have hmain_eq : main =
        ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / (((taoAlpha - 1) / 2) * Real.log y) := by
      dsimp only [main]; simp only [hcong, ↓reduceIte]
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hx_pos hEp.2.2.2.2.2.2.1
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) :=
      lt_of_lt_of_le hy_pos (le_trans (Nat.le_ceil y) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN₀_mem).1).1))
    set A_val : ℝ := (1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)
    set W_val : ℝ := ((taoAlpha - 1) / 2) * Real.log y
    have hA_pos : 0 < A_val := by positivity
    have hW_pos : 0 < W_val := by
      dsimp only [W_val]
      have hta : 0 < taoAlpha - 1 := sub_pos.mpr taoAlpha_gt_one
      have hlogy : 0 < Real.log y := lt_of_lt_of_le (mul_pos taoAlpha_pos hL_pos) hy_log_lo
      positivity
    -- Relative error in `1 / N₀` vs `A_val`: `|1 / N₀ - A_val| ≤ 2 * x^(-1/2) * A_val`.
    have hrel_N : |((1 : ℝ) / (N₀ : ℝ)) - A_val| ≤ 2 * x ^ (-(1 / 2 : ℝ)) * A_val := by
      have h3k_le_x150 : ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) :=
        le_trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le n (taoM0 x))) hIy.2.2.2.2.2.1
      have hD3k_div : (d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) / 16 := by
        have hD_le : (d.natAbs : ℝ) ≤ x ^ ((1 : ℝ) / 4) / 16 := by
          have hcast : ((d.natAbs + 1 : ℕ) : ℝ) = (d.natAbs : ℝ) + 1 := by push_cast; ring
          linarith only [hD_rpow, hcast]
        have hnum : (d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 2) / 16 := by
          have h1 := mul_le_mul hD_le h3k_le_x150 (by positivity) (by positivity)
          have h2 : x ^ ((1 : ℝ) / 4) / 16 * x ^ ((1 : ℝ) / 50) = x ^ ((27 : ℝ) / 100) / 16 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hx_pos]; norm_num
          have h3 : x ^ ((27 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by norm_num)
          linarith only [h1, h2, h3]
        have hdiv := div_le_div₀ (by positivity) hnum hx_pos hEp.2.2.2.2.2.2.1
        have hrew : x ^ ((1 : ℝ) / 2) / 16 / x = x ^ (-(1 / 2 : ℝ)) / 16 := by
          rw [div_right_comm]; congr 1
          conv_lhs => rhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_sub hx_pos]; norm_num
        linarith only [hdiv, hrew]
      have hNeqR : (2 : ℝ) ^ as.sum * (M : ℝ) =
          ((3 ^ k : ℕ) : ℝ) * (N₀ : ℝ) + (d : ℝ) * (syrAffineConst as : ℝ) := by exact_mod_cast hN₀_eq
      have hc_le : (syrAffineConst as : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum := by
        have h := syrAffineConst_le as; rw [hlen] at h; exact_mod_cast h
      have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      have hratio_err : |(N₀ : ℝ) * A_val - 1| ≤ x ^ (-(1 / 2 : ℝ)) / 16 := by
        have hrew : (N₀ : ℝ) * A_val - 1 =
            -((d : ℝ) * (syrAffineConst as : ℝ)) / ((2 : ℝ) ^ as.sum * (M : ℝ)) := by
          dsimp only [A_val]
          have h2p : (2 : ℝ) ^ as.sum ≠ 0 := by positivity
          rw [one_div_pow]
          field_simp [h2p, ne_of_gt hM_pos]
          linarith only [hNeqR]
        rw [hrew, abs_div, abs_neg, abs_mul, hd_abs, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ as.sum * (M : ℝ))]
        have h1 : (d.natAbs : ℝ) * (syrAffineConst as : ℝ) / ((2 : ℝ) ^ as.sum * (M : ℝ)) ≤
            (d.natAbs : ℝ) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hM_pos]
          have h2 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) d.natAbs)
          nlinarith only [h2, hM_pos]
        exact le_trans h1 hD3k_div
      have hx_m12_le1 : x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hx_pos)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_of_lt hx_gt1) (by norm_num))
      have hNA_ge_half : (1 / 2 : ℝ) ≤ (N₀ : ℝ) * A_val := by linarith only [(abs_le.mp hratio_err).1, hx_m12_le1]
      have hdiff_eq : (1 : ℝ) / (N₀ : ℝ) - A_val = -((N₀ : ℝ) * A_val - 1) / ((N₀ : ℝ) * A_val) * A_val := by
        field_simp [ne_of_gt hN₀_pos, ne_of_gt hA_pos]; ring
      rw [hdiff_eq, abs_mul, abs_div, abs_neg, abs_of_pos hA_pos, abs_of_pos (mul_pos hN₀_pos hA_pos)]
      have hdiv_le : |(N₀ : ℝ) * A_val - 1| / ((N₀ : ℝ) * A_val) ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by
        rw [div_le_iff₀ (mul_pos hN₀_pos hA_pos)]
        nlinarith only [hratio_err, hNA_ge_half, show (0 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) by positivity]
      exact mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hA_pos)
    -- Relative error in `logOddSum y (y^α)` vs `W_val`: `|S - W| ≤ x^(-1/2) * W`.
    have hx_lt_y : x < y := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ < x ^ taoAlpha := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 taoAlpha_gt_one
        _ ≤ y := hy_lo
    have hy_ge_2pow : (2 : ℝ) ^ (1001 : ℕ) ≤ y := le_trans taoS4Threshold_ge_two_pow (le_trans hx_S4 (le_of_lt hx_lt_y))
    have hy4 : 4 ≤ y := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      exact le_trans h4 hy_ge_2pow
    have h2y_le : 2 * y ≤ y ^ taoAlpha := by
      have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy_ge_2pow (by norm_num)
      have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
        have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
        rw [hsum, Real.rpow_add hy_pos, Real.rpow_one]
      rw [hsplit]; nlinarith only [hpow, hy_pos]
    set S_val : ℝ := logOddSum y (y ^ taoAlpha)
    have hS_pos : 0 < S_val := logOddSum_pos_of_ge_four hy4 h2y_le
    have hSW : |S_val - W_val| ≤ x ^ (-(1 / 2 : ℝ)) * W_val := by
      have happ := logOddSum_approx_sharp hy4 h2y_le
      have hlog_eq : (1 / 2 : ℝ) * Real.log (y ^ taoAlpha / y) = W_val := by
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hy_pos), Real.log_rpow hy_pos]
        dsimp only [W_val]; ring
      rw [hlog_eq] at happ
      have hW_ge1 : 1 ≤ W_val := by
        dsimp only [W_val]
        have hta : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
        rw [hta]; norm_num at hL; nlinarith only [hy_log_lo, taoAlpha_gt_one, hL]
      have h1y_le : 1 / y ≤ x ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.rpow_neg (le_of_lt hx_pos)]
        apply inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
        have hx12 : x ^ ((1 : ℝ) / 2) ≤ x := by
          calc x ^ ((1 : ℝ) / 2) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by norm_num)
            _ = x := Real.rpow_one x
        linarith only [hx12, hx_lt_y]
      nlinarith only [happ, h1y_le, hW_ge1, show (0 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) by positivity]
    have hx_m12_half : x ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (le_of_lt hx_pos), one_div]
      apply inv_anti₀ (by norm_num)
      have h4_le_x : 4 ≤ x := le_trans (by
        have h1 := taoS4Threshold_ge_two_pow
        have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
        exact le_trans h2 h1) hx_S4
      have hrt := Real.sqrt_le_sqrt h4_le_x
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow] at hrt
      rwa [one_div] at hrt
    have hS_ge_halfW : W_val / 2 ≤ S_val := by nlinarith only [(abs_le.mp hSW).1, hx_m12_half, hW_pos]
    -- Combine `(1/N₀)/S - A/W = (1/N₀ - A)/S + A * (W - S)/(S * W)`.
    rw [hprob_eq, hmain_eq]
    change |((1 : ℝ) / (N₀ : ℝ)) / S_val - A_val / W_val| ≤ 6 * x ^ (-(1 / 2 : ℝ)) * (A_val / W_val)
    have hrew : ((1 : ℝ) / (N₀ : ℝ)) / S_val - A_val / W_val =
        (((1 : ℝ) / (N₀ : ℝ)) - A_val) / S_val + A_val * (W_val - S_val) / (S_val * W_val) := by
      field_simp [ne_of_gt hS_pos, ne_of_gt hW_pos]; ring
    rw [hrew]
    have htri := abs_add_le ((((1 : ℝ) / (N₀ : ℝ)) - A_val) / S_val)
      (A_val * (W_val - S_val) / (S_val * W_val))
    have ht1 : |(((1 : ℝ) / (N₀ : ℝ)) - A_val) / S_val| ≤ 4 * x ^ (-(1 / 2 : ℝ)) * (A_val / W_val) := by
      rw [abs_div, abs_of_pos hS_pos]
      have h1 := div_le_div₀ (by positivity) hrel_N (by positivity) hS_ge_halfW
      have h2 : 2 * x ^ (-(1 / 2 : ℝ)) * A_val / (W_val / 2) = 4 * x ^ (-(1 / 2 : ℝ)) * (A_val / W_val) := by
        field_simp [ne_of_gt hW_pos]; ring
      linarith only [h1, h2]
    have ht2 : |A_val * (W_val - S_val) / (S_val * W_val)| ≤ 2 * x ^ (-(1 / 2 : ℝ)) * (A_val / W_val) := by
      rw [abs_div, abs_mul, abs_of_pos hA_pos, abs_of_pos (mul_pos hS_pos hW_pos), abs_sub_comm]
      have hnum : A_val * |S_val - W_val| ≤ A_val * (x ^ (-(1 / 2 : ℝ)) * W_val) :=
        mul_le_mul_of_nonneg_left hSW (le_of_lt hA_pos)
      have hden : (W_val / 2) * W_val ≤ S_val * W_val := mul_le_mul_of_nonneg_right hS_ge_halfW (le_of_lt hW_pos)
      have h1 := div_le_div₀ (by positivity) hnum (by positivity) hden
      have h2 : A_val * (x ^ (-(1 / 2 : ℝ)) * W_val) / (W_val / 2 * W_val) =
          2 * x ^ (-(1 / 2 : ℝ)) * (A_val / W_val) := by field_simp [ne_of_gt hW_pos]
      linarith only [h1, h2]
    linarith only [htri, ht1, ht2]
  · have hmain0 : main = 0 := by dsimp only [main]; simp only [hcong, ↓reduceIte]
    have hempty : (logOddSet y (y ^ taoAlpha)).filter
        (fun N : ℕ => (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro N hN hNeq
      exact hcong (hiff.mp ⟨N, hN, hNeq⟩)
    have hprob0 : logOddProb y (y ^ taoAlpha)
        (fun N : ℕ => (2 : ℤ) ^ as.sum * (M : ℤ) = (3 : ℤ) ^ k * (N : ℤ) + d * (syrAffineConst as : ℤ)) = 0 := by
      unfold logOddProb
      rw [Finset.sum_congr (s₂ := ∅) (by rw [← hempty]; ext N; simp) (fun _ _ => rfl), Finset.sum_empty, zero_div]
    rw [hprob0, hmain0, sub_self, abs_zero, mul_zero]

private theorem gen_exp_neg_le_div_pow_ten {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ (10 / u) ^ (10 : ℕ) := by
  have h1 : u / 10 ≤ Real.exp (u / 10) := by have := Real.add_one_le_exp (u / 10); linarith only [this]
  have h10 : (u / 10) ^ (10 : ℕ) ≤ Real.exp u := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 10
    have hexp : (Real.exp (u / 10)) ^ (10 : ℕ) = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [hexp] at hpow
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by positivity) h10
  rwa [← inv_pow, inv_div] at hinv

private theorem gen_sum_geomTupleWeight_walkMod_eq_syrMeasure {k : ℕ} (hk : 1 ≤ k) (X : ZMod (3 ^ k)) :
    ∑ t ∈ Finset.univ.filter
        (fun t : Fin k → Fin (syrPeriod k) =>
          syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X),
      geomTupleWeight t =
    (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) ^ k * syrMeasure k X := by
  let e : (Fin k → Fin (syrPeriod k)) ≃ (Fin k → Fin (syrPeriod k)) :=
    { toFun := fun t i => t i.rev, invFun := fun t i => t i.rev,
      left_inv := fun t => by funext i; simp, right_inv := fun t => by funext i; simp }
  rw [Finset.sum_filter]
  have hreidx := Fintype.sum_equiv e
    (fun t => if syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X then geomTupleWeight t else 0)
    (fun s => if syrPrefixMod k s = X then geomTupleWeight s else 0)
    (fun t => by
      have hwalk : syrPrefixMod k (e t) = syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 := by
        rw [syrPrefixMod_eq_syrWalkMod_rev]; congr 1; apply congrArg List.ofFn; funext i; simp [e]
      have hwt : geomTupleWeight (e t) = geomTupleWeight t := by
        unfold geomTupleWeight; congr 1
        exact Fintype.sum_equiv (Fin.revPerm (n := k)) (fun i : Fin k => (t i.rev).val + 1)
          (fun i : Fin k => (t i).val + 1) (fun _ => rfl)
      rw [hwalk, hwt])
  rw [hreidx, ← Finset.sum_filter]
  exact sum_geomTupleWeight_eq_syrMeasure hk le_rfl X

/-- **Oscillation Replacement (`gen_tao_zeno`) for `3n + d`** using `Prop114Decay` at `A = 2`
and the elementary `3 * (log x)^(7/10)` bound on `genTaoCn` (no `TaoLemma42` loam needed!). -/
private theorem gen_tao_zeno {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ), taoS4Threshold ≤ x → x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
        ∀ n ∈ taoIy x y, ∀ E : ℕ → Prop,
          let k := n - taoM0 x
          |∑ t ∈ taoGoodTuples x k,
              geomTupleWeight t *
                genTaoCn d x E n (syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0) -
            genTaoZ d x E| ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := tao_prop_114_of_prop117 tao_prop_117 2
  refine ⟨12 * (120 : ℝ) ^ (10 : ℕ) + 3000 + 12 * (10 : ℝ) ^ (10 : ℕ) * C₂, by positivity, ?_⟩
  intro x y hx hy_lo hy_hi n hn E k
  set m₀ := taoM0 x
  set L := Real.log x
  have hL := s4_log_ge hx
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL1 : 1 ≤ L := by norm_num at hL; linarith only [hL]
  have hm0 := taoM0_bounds hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have ⟨_, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
  have hmk : m₀ ≤ k := hIy.2.2.2.1
  have hk_pos : 1 ≤ k := le_trans hm0.1 hmk
  have hk_le_L : (k : ℝ) ≤ L := by
    have h1 : (n : ℝ) ≤ L / (10 * Real.log 2) :=
      le_trans (Nat.cast_le.mpr hIy.2.2.2.2.1) (Nat.floor_le (by positivity))
    have hlog2 := log_two_gt_069
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n m₀)
    have h2 : L / (10 * Real.log 2) ≤ L :=
      div_le_self (le_of_lt hL_pos) (by linarith only [hlog2])
    linarith only [hkn, h1, h2]
  have hk_ge_L1000 : L / 1000 ≤ (k : ℝ) := by
    have h43_hi := log_four_thirds_le_third
    have h43_pos : 0 < Real.log (4 / 3) := by linarith only [log_four_thirds_gt_quarter]
    have hlog_yx : (1 / 1000 : ℝ) * L ≤ Real.log (y / x) := by
      rw [Real.log_div (ne_of_gt (s4_y_log_bounds hx hy_lo hy_hi).1) (ne_of_gt (s4_x_pos hx))]
      have hta : taoAlpha = 1001 / 1000 := rfl
      rw [hta] at hy_log_lo; linarith only [hy_log_lo, hL_pos]
    have hdiv : (3 / 1000 : ℝ) * L ≤ Real.log (y / x) / Real.log (4 / 3) := by
      rw [le_div_iff₀ h43_pos]; nlinarith only [hlog_yx, h43_hi, hL_pos]
    have hn_ge : (3 / 1000 : ℝ) * L ≤ (n : ℝ) := by
      linarith only [hIy.1, hdiv, Real.rpow_nonneg (le_of_lt hL_pos) ((4 : ℝ) / 5)]
    have hk_eq : (k : ℝ) = (n : ℝ) - (m₀ : ℝ) := Nat.cast_sub (by omega)
    norm_num at hm0
    linarith only [hk_eq, hn_ge, hm0.2.2, hL_pos]
  have hper : 2 * k ≤ syrPeriod k := by
    unfold syrPeriod
    have h3 : 3 ^ k ≥ 3 := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk_pos)
    have h2k : 2 * k ≤ 2 * 3 ^ (k - 1) := by
      have : ∀ r : ℕ, r + 1 ≤ 3 ^ r := fun r => by
        induction r with | zero => simp | succ r ih => rw [pow_succ]; omega
      have := this (k - 1); omega
    omega
  have hCn_le : ∀ X : ZMod (3 ^ k), genTaoCn d x E n X ≤ 3 * L ^ ((7 : ℝ) / 10) :=
    fun X => genTaoCn_le_three_L710 hd hx hy_lo hy_hi hn X
  have hCn_nn : ∀ X : ZMod (3 ^ k), 0 ≤ genTaoCn d x E n X := fun X => genTaoCn_nonneg d x E n X
  let f (t : Fin k → Fin (syrPeriod k)) : ℝ :=
    geomTupleWeight t * genTaoCn d x E n (syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0)
  have hL310_le : L ^ (-(3 / 10 : ℝ)) ≤ L ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- Step A: complement of `taoGoodTuples x k` has weight `≤ 4 * 120^10 * L^(-1)`.
  have hstepA :
      |∑ t ∈ taoGoodTuples x k, f t - ∑ t : Fin k → Fin (syrPeriod k), f t| ≤
        12 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 / 5 : ℝ)) := by
    have hsplit : ∑ t : Fin k → Fin (syrPeriod k), f t =
        ∑ t ∈ taoGoodTuples x k, f t +
        ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), f t := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → Fin (syrPeriod k)))
        (fun t => t ∈ taoGoodTuples x k) f]
      congr 1; apply Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
    have hdiff : ∑ t ∈ taoGoodTuples x k, f t - ∑ t : Fin k → Fin (syrPeriod k), f t =
        -∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), f t := by
      linarith only [hsplit]
    rw [hdiff, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (geomTupleWeight_nonneg t) (hCn_nn _))]
    have hcompl_wt :
        ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), geomTupleWeight t ≤
          4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 : ℝ)) := by
      set lam : ℝ := L ^ ((3 : ℝ) / 5)
      have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hL_pos _
      let badSlice (j : ℕ) : Finset (Fin k → Fin (syrPeriod k)) :=
        Finset.univ.filter (fun t => lam ≤ |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * (j : ℝ)|)
      have hsub : Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k) ⊆
          (Finset.Icc 1 k).biUnion badSlice := by
        intro t ht
        have hnot := (Finset.mem_filter.mp ht).2
        unfold taoGoodTuples at hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        push Not at hnot; obtain ⟨j, hj_le, hbad⟩ := hnot
        have hj_pos : 1 ≤ j := by
          by_contra h0; have hj0 : j = 0 := by omega
          rw [hj0, show tupleSliceSum t 0 0 = 0 by simp [tupleSliceSum]] at hbad
          simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero] at hbad
          dsimp only [lam, L] at hlam_pos
          linarith only [hbad, hlam_pos]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
      have hbi : ∑ t ∈ (Finset.Icc 1 k).biUnion badSlice, geomTupleWeight t ≤
          ∑ j ∈ Finset.Icc 1 k, ∑ t ∈ badSlice j, geomTupleWeight t := by
        have : ∀ s : Finset ℕ, ∑ t ∈ s.biUnion badSlice, geomTupleWeight t ≤
            ∑ j ∈ s, ∑ t ∈ badSlice j, geomTupleWeight t := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hi]
            have hui := Finset.sum_union_inter (s₁ := badSlice i) (s₂ := s.biUnion badSlice) (f := geomTupleWeight)
            have hint : 0 ≤ ∑ t ∈ badSlice i ∩ s.biUnion badSlice, geomTupleWeight t :=
              Finset.sum_nonneg fun t _ => geomTupleWeight_nonneg t
            linarith only [hui, hint, ih]
        exact this _
      have hslice : ∀ j ∈ Finset.Icc 1 k,
          ∑ t ∈ badSlice j, geomTupleWeight t ≤ 4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)) := by
        intro j hj
        have ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        have hch := geomTrunc_slice_chernoff (n := k) (P := syrPeriod k) (i := 0) (j := j) (by omega) hjk (le_of_lt hlam_pos)
        simp only [Nat.sub_zero] at hch
        have hj_le_L : (j : ℝ) ≤ L := le_trans (Nat.cast_le.mpr hjk) hk_le_L
        have hlam_sq : lam ^ 2 = L ^ ((6 : ℝ) / 5) := by
          dsimp only [lam]; rw [sq, ← Real.rpow_add hL_pos]; congr 1; norm_num
        have harg1 : L ^ ((1 : ℝ) / 5) / 12 ≤ lam ^ 2 / (12 * (j : ℝ)) := by
          rw [hlam_sq, div_le_div_iff₀ (by norm_num) (by positivity)]
          have hL65 : L ^ ((1 : ℝ) / 5) * L = L ^ ((6 : ℝ) / 5) := by
            conv_lhs => rhs; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hL_pos]; norm_num
          nlinarith only [hj_le_L, hL65, Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
        have harg2 : L ^ ((1 : ℝ) / 5) / 12 ≤ lam / 6 := by
          have hpow : L ^ ((1 : ℝ) / 5) ≤ L ^ ((3 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          dsimp only [lam]; linarith only [hpow, Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
        have hexp_u : Real.exp (-(L ^ ((1 : ℝ) / 5) / 12)) ≤ (120 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)) := by
          have h1 := gen_exp_neg_le_div_pow_ten (u := L ^ ((1 : ℝ) / 5) / 12) (by positivity)
          have hrew : (10 / (L ^ ((1 : ℝ) / 5) / 12)) ^ (10 : ℕ) = (120 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)) := by
            rw [div_div_eq_mul_div, show (10 : ℝ) * 12 = 120 by norm_num, div_pow, div_eq_mul_inv]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_neg (le_of_lt hL_pos)]
            norm_num
          rwa [hrew] at h1
        have he1 := Real.exp_le_exp.mpr (neg_le_neg harg1)
        have he2 := Real.exp_le_exp.mpr (neg_le_neg harg2)
        exact le_trans hch (by linarith only [he1, he2, hexp_u])
      have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => geomTupleWeight_nonneg t))
        (le_trans hbi (Finset.sum_le_sum hslice))
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_right hk_le_L (by positivity))
      have hrew : L * (4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ))) = 4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 : ℝ)) := by
        have hLp : L * L ^ (-(2 : ℝ)) = L ^ (-(1 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; norm_num
        calc L * (4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)))
            = 4 * (120 : ℝ) ^ (10 : ℕ) * (L * L ^ (-(2 : ℝ))) := by ring
          _ = 4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 : ℝ)) := by rw [hLp]
      linarith only [h2, hrew]
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), f t
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k),
            (3 * L ^ ((7 : ℝ) / 10)) * geomTupleWeight t :=
          Finset.sum_le_sum fun t _ => by
            dsimp only [f]; rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hCn_le _) (geomTupleWeight_nonneg t)
      _ = (3 * L ^ ((7 : ℝ) / 10)) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), geomTupleWeight t := by
          rw [← Finset.mul_sum]
      _ ≤ (3 * L ^ ((7 : ℝ) / 10)) * (4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hcompl_wt (by positivity)
      _ = 12 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(3 / 10 : ℝ)) := by
          have hLp : L ^ ((7 : ℝ) / 10) * L ^ (-(1 : ℝ)) = L ^ (-(3 / 10 : ℝ)) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          calc (3 * L ^ ((7 : ℝ) / 10)) * (4 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 : ℝ)))
              = 12 * (120 : ℝ) ^ (10 : ℕ) * (L ^ ((7 : ℝ) / 10) * L ^ (-(1 : ℝ))) := by ring
            _ = 12 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(3 / 10 : ℝ)) := by rw [hLp]
      _ ≤ 12 * (120 : ℝ) ^ (10 : ℕ) * L ^ (-(1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL310_le (by positivity)
  -- Step B: remove `(1 - 2^(-syrPeriod k))^k` using `k ≥ L / 1000`.
  have hfull_eq :
      ∑ t : Fin k → Fin (syrPeriod k), f t =
        (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) ^ k *
          ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * syrMeasure k X := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ k))))
      (g := fun t : Fin k → Fin (syrPeriod k) => syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro X _
    have hterm : ∑ t ∈ Finset.univ.filter
        (fun t : Fin k → Fin (syrPeriod k) =>
          syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X), f t =
        (∑ t ∈ Finset.univ.filter
          (fun t : Fin k → Fin (syrPeriod k) =>
            syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X), geomTupleWeight t) *
        genTaoCn d x E n X := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t ht; dsimp only [f]; rw [(Finset.mem_filter.mp ht).2]
    rw [hterm, gen_sum_geomTupleWeight_walkMod_eq_syrMeasure hk_pos X]; ring
  have hstepB :
      |∑ t : Fin k → Fin (syrPeriod k), f t - ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * syrMeasure k X| ≤
        3000 * L ^ (-(1 / 5 : ℝ)) := by
    rw [hfull_eq]
    set p : ℝ := (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) ^ k
    set S : ℝ := ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * syrMeasure k X
    have hp_le1 : p ≤ 1 := by
      have h1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
      exact pow_le_one₀ (by linarith only [h1]) (by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ syrPeriod k by positivity])
    have hp_ge : 1 - (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ p := by
      have h1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
      have hbern := one_add_mul_le_pow (by linarith only [h1] : (-2 : ℝ) ≤ -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod k))) k
      have hr1 : 1 + -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) = 1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k) := by ring
      have hr2 : 1 + (k : ℝ) * -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) = 1 - (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) := by ring
      rwa [hr1, hr2] at hbern
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun X _ => mul_nonneg (hCn_nn X) (syrMeasure_nonneg k X)
    have hS_le : S ≤ 3 * L ^ ((7 : ℝ) / 10) := by
      calc S ≤ ∑ X : ZMod (3 ^ k), (3 * L ^ ((7 : ℝ) / 10)) * syrMeasure k X :=
            Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (hCn_le X) (syrMeasure_nonneg k X)
        _ = (3 * L ^ ((7 : ℝ) / 10)) * ∑ X : ZMod (3 ^ k), syrMeasure k X := by rw [← Finset.mul_sum]
        _ = 3 * L ^ ((7 : ℝ) / 10) := by rw [syrMeasure_sum_eq_one, mul_one]
    have hk_div : (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1000 * L ^ (-(1 : ℝ)) := by
      have hk_sq : k * k ≤ 2 ^ syrPeriod k := by
        have h1 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
        have h2 : k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 h1
        rw [← pow_add, ← two_mul] at h2
        exact le_trans h2 (Nat.pow_le_pow_right (by decide) hper)
      have hk_sqR : (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ syrPeriod k := by exact_mod_cast hk_sq
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have h1 : (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_posR]; linarith only [hk_sqR]
      have h2 : 1 / (k : ℝ) ≤ 1000 * L ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div, show 1000 * L⁻¹ = (L / 1000)⁻¹ by field_simp [ne_of_gt hL_pos]]
        exact inv_anti₀ (by positivity) hk_ge_L1000
      exact le_trans h1 h2
    have hdiff_eq : p * S - S = -(1 - p) * S := by ring
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (by linarith only [hp_le1]), abs_of_nonneg hS_nn]
    have h1mp : 1 - p ≤ 1000 * L ^ (-(1 : ℝ)) := by linarith only [hp_ge, hk_div]
    have hprod := mul_le_mul h1mp hS_le hS_nn (by positivity)
    have hrew : 1000 * L ^ (-(1 : ℝ)) * (3 * L ^ ((7 : ℝ) / 10)) = 3000 * L ^ (-(3 / 10 : ℝ)) := by
      have hLp : L ^ (-(1 : ℝ)) * L ^ ((7 : ℝ) / 10) = L ^ (-(3 / 10 : ℝ)) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      calc 1000 * L ^ (-(1 : ℝ)) * (3 * L ^ ((7 : ℝ) / 10))
          = 3000 * (L ^ (-(1 : ℝ)) * L ^ ((7 : ℝ) / 10)) := by ring
        _ = 3000 * L ^ (-(3 / 10 : ℝ)) := by rw [hLp]
    have hfin := mul_le_mul_of_nonneg_left hL310_le (by norm_num : (0 : ℝ) ≤ 3000)
    linarith only [hprod, hrew, hfin]
  -- Step C: `Prop114Decay` at `A = 2` kills `3 * L^(7/10)` with `L^(-2)` → `L^(-13/10) ≤ L^(-1/5)`.
  have hstepC :
      |∑ X : ZMod (3 ^ k), genTaoCn d x E n X * syrMeasure k X - genTaoZ d x E| ≤
        12 * (10 : ℝ) ^ (10 : ℕ) * C₂ * L ^ (-(1 / 5 : ℝ)) := by
    rw [← sum_genTaoCn_mul_avg3_eq_genTaoZ hd (x := x) (E := E) (n := n) hmk]
    have hsub :
        ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * syrMeasure k X -
          ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * avg3 m₀ k hmk (syrMeasure k) X =
        ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro X _; ring
    rw [hsub]
    have hosc_bound :
        |∑ X : ZMod (3 ^ k), genTaoCn d x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X)| ≤
          (3 * L ^ ((7 : ℝ) / 10)) * osc3 m₀ k hmk (syrMeasure k) := by
      calc _ ≤ ∑ X : ZMod (3 ^ k), |genTaoCn d x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ X : ZMod (3 ^ k), genTaoCn d x E n X * |syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X| :=
              Finset.sum_congr rfl fun X _ => by rw [abs_mul, abs_of_nonneg (hCn_nn X)]
        _ ≤ ∑ X : ZMod (3 ^ k), (3 * L ^ ((7 : ℝ) / 10)) * |syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X| :=
              Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (hCn_le X) (abs_nonneg _)
        _ = (3 * L ^ ((7 : ℝ) / 10)) * osc3 m₀ k hmk (syrMeasure k) := by unfold osc3; rw [← Finset.mul_sum]
    have h114_inst := hC₂ m₀ k hm0.1 hmk
    have hm0_inv2 : (m₀ : ℝ) ^ (-((2 : ℕ) : ℝ)) ≤ 4 * (10 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)) := by
      have hm0_posR : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm0.1
      rw [Nat.cast_ofNat]
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < L / (2 * (10 : ℝ) ^ (5 : ℕ))) hm0.2.1 (by norm_num : -(2 : ℝ) ≤ 0)
      have hrew : (L / (2 * (10 : ℝ) ^ (5 : ℕ))) ^ (-(2 : ℝ)) = 4 * (10 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)) := by
        have hc : (2 * (10 : ℝ) ^ (5 : ℕ)) ^ (-(2 : ℝ)) = (4 * (10 : ℝ) ^ (10 : ℕ))⁻¹ := by
          rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        rw [Real.div_rpow (le_of_lt hL_pos) (by positivity), hc, div_inv_eq_mul, mul_comm]
      linarith only [hpow, hrew]
    have hL1310 : L ^ (-(13 / 10 : ℝ)) ≤ L ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc _ ≤ (3 * L ^ ((7 : ℝ) / 10)) * osc3 m₀ k hmk (syrMeasure k) := hosc_bound
      _ ≤ (3 * L ^ ((7 : ℝ) / 10)) * (C₂ * (m₀ : ℝ) ^ (-((2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h114_inst (by positivity)
      _ ≤ (3 * L ^ ((7 : ℝ) / 10)) * (C₂ * (4 * (10 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm0_inv2 (le_of_lt hC₂_pos)) (by positivity)
      _ = 12 * (10 : ℝ) ^ (10 : ℕ) * C₂ * L ^ (-(13 / 10 : ℝ)) := by
            have hLp : L ^ ((7 : ℝ) / 10) * L ^ (-(2 : ℝ)) = L ^ (-(13 / 10 : ℝ)) := by
              rw [← Real.rpow_add hL_pos]; norm_num
            calc (3 * L ^ ((7 : ℝ) / 10)) * (C₂ * (4 * (10 : ℝ) ^ (10 : ℕ) * L ^ (-(2 : ℝ))))
                = 12 * (10 : ℝ) ^ (10 : ℕ) * C₂ * (L ^ ((7 : ℝ) / 10) * L ^ (-(2 : ℝ))) := by ring
              _ = 12 * (10 : ℝ) ^ (10 : ℕ) * C₂ * L ^ (-(13 / 10 : ℝ)) := by rw [hLp]
      _ ≤ 12 * (10 : ℝ) ^ (10 : ℕ) * C₂ * L ^ (-(1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1310 (by positivity)
  have htri1 := abs_sub_le (∑ t ∈ taoGoodTuples x k, f t) (∑ t : Fin k → Fin (syrPeriod k), f t) (genTaoZ d x E)
  have htri2 := abs_sub_le (∑ t : Fin k → Fin (syrPeriod k), f t)
    (∑ X : ZMod (3 ^ k), genTaoCn d x E n X * syrMeasure k X) (genTaoZ d x E)
  change |∑ t ∈ taoGoodTuples x k, f t - genTaoZ d x E| ≤ _
  linarith only [htri1, htri2, hstepA, hstepB, hstepC]

/-- Exact triple-sum event sandwich for `3n + d`. -/
private theorem gen_tao_triple_sum_event_sandwich {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {x y : ℝ} {E : ℕ → Prop} (hx : genS4Threshold d ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2)) :
    let P_good : ℕ → Prop := fun N =>
      genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y ∧
        goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)) ∧ E (genFirstPassageLoc d x N)
    let S_tri : ℝ :=
      ∑ n ∈ taoIy x y,
        ∑ t ∈ taoGoodTuples x (n - taoM0 x),
          ∑ M ∈ genTaoEPrime d x E,
            logOddProb y (y ^ taoAlpha)
              (fun N =>
                (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                  (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                    d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ))
    logOddProb y (y ^ taoAlpha) P_good ≤ S_tri ∧
      S_tri ≤ logOddProb y (y ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) := by
  intro P_good S_tri
  have hx_S4 : taoS4Threshold ≤ x := (gen_s4_bounds hx).1
  let P_triple : (n : ℕ) → (Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x))) → ℕ → ℕ → Prop :=
    fun n t M N =>
      (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
        (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
          d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)
  have htriple_det : ∀ n ∈ taoIy x y, ∀ t ∈ taoGoodTuples x (n - taoM0 x),
      ∀ M ∈ genTaoEPrime d x E, ∀ N ∈ logOddSet y (y ^ taoAlpha), P_triple n t M N →
        genFirstPassageTime d x N = n ∧
        genSyrIter d (n - taoM0 x) (N : ℤ) = (M : ℤ) ∧
        genSyrVals d (n - taoM0 x) (N : ℤ) = List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1) ∧
        E (genFirstPassageLoc d x N) := by
    intro n hn t ht M hM N hN haff
    set as := List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)
    have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
    have hEp := genTaoEPrime_mem_bounds hx_S4 hM
    have hgt_as : goodTube x (n - taoM0 x) as := by
      refine ⟨by simp [as], fun a ha => by rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega, fun j hj => ?_⟩
      simp only [taoGoodTuples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have ht_spec := ht j hj
      rwa [tupleSliceSum_eq_take_ofFn t hj] at ht_spec
    have ⟨_, hN_time, hN_loc⟩ :=
      gen_mid_window_goodTube_implies_firstPassage hd hx hy_lo hy_hi hn hN_odd hEp.1
        hgt_as hEp.2.2.2.2.1 hEp.2.1 hEp.2.2.1 haff
    have hN_oddZ : Odd (N : ℤ) := by rcases hN_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
    have hM_oddZ : Odd (M : ℤ) := by rcases hEp.1 with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
    have hvals_iter : genSyrVals d (n - taoM0 x) (N : ℤ) = as ∧ genSyrIter d (n - taoM0 x) (N : ℤ) = (M : ℤ) := by
      have hiff := gen_syracuseVals_eq_iff_affine hd hN_oddZ hM_oddZ as hgt_as.2.1
      rw [hgt_as.1] at hiff
      exact hiff.mpr haff
    refine ⟨hN_time, hvals_iter.2, hvals_iter.1, ?_⟩
    rw [hN_loc]; exact hEp.2.2.2.1
  let P_sum : ℕ → Prop := fun N =>
    ∃ n ∈ taoIy x y, ∃ t ∈ taoGoodTuples x (n - taoM0 x), ∃ M ∈ genTaoEPrime d x E, P_triple n t M N
  have hS_tri_eq : logOddProb y (y ^ taoAlpha) P_sum = S_tri := by
    have h1 := logOddProb_finset_disjoint_sum_4b y (y ^ taoAlpha) (taoIy x y)
      (fun n N => ∃ t ∈ taoGoodTuples x (n - taoM0 x), ∃ M ∈ genTaoEPrime d x E, P_triple n t M N)
      (fun n₁ hn₁ n₂ hn₂ hne N hN ⟨⟨t₁, ht₁, M₁, hM₁, hP₁⟩, ⟨t₂, ht₂, M₂, hM₂, hP₂⟩⟩ =>
        hne ((htriple_det n₁ hn₁ t₁ ht₁ M₁ hM₁ N hN hP₁).1.symm.trans
          (htriple_det n₂ hn₂ t₂ ht₂ M₂ hM₂ N hN hP₂).1))
    rw [h1]; dsimp only [S_tri]; apply Finset.sum_congr rfl; intro n hn
    have h2 := logOddProb_finset_disjoint_sum_4b y (y ^ taoAlpha) (taoGoodTuples x (n - taoM0 x))
      (fun t N => ∃ M ∈ genTaoEPrime d x E, P_triple n t M N)
      (fun t₁ ht₁ t₂ ht₂ hne N hN ⟨⟨M₁, hM₁, hP₁⟩, ⟨M₂, hM₂, hP₂⟩⟩ => by
        have hlist := (htriple_det n hn t₁ ht₁ M₁ hM₁ N hN hP₁).2.2.1.symm.trans
          (htriple_det n hn t₂ ht₂ M₂ hM₂ N hN hP₂).2.2.1
        apply hne; funext i
        have hget := congrArg (fun l => l[i.val]?) hlist
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
        exact Fin.ext (by omega))
    rw [h2]; apply Finset.sum_congr rfl; intro t ht
    exact logOddProb_finset_disjoint_sum_4b y (y ^ taoAlpha) (genTaoEPrime d x E)
      (fun M N => P_triple n t M N)
      (fun M₁ hM₁ M₂ hM₂ hne N hN ⟨hP₁, hP₂⟩ => by
        have h1 := (htriple_det n hn t ht M₁ hM₁ N hN hP₁).2.1
        have h2 := (htriple_det n hn t ht M₂ hM₂ N hN hP₂).2.1
        exact hne (by exact_mod_cast h1.symm.trans h2))
  rw [← hS_tri_eq]
  constructor
  · apply logOddProb_mono_on_4b
    intro N hN ⟨_, hn_mem, hgt, hE⟩
    set n := genFirstPassageTime d x N
    set M := (genSyrIter d (n - taoM0 x) (N : ℤ)).natAbs
    have ⟨hM_eqZ, hM_odd, hM_reach, hM_time, hM_loc, hM_ge, hM_le, hgt_k⟩ :=
      gen_goodTube_firstPassage_implies_mid_window hd hx hy_lo hy_hi hN hgt hn_mem
    have hM_mem : M ∈ genTaoEPrime d x E := by
      unfold genTaoEPrime
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hM_ge, Nat.le_floor hM_le⟩,
        hM_odd, hM_reach, hM_time, ?_⟩
      change genFirstPassageLoc d x M = genFirstPassageLoc d x N at hM_loc
      rwa [hM_loc]
    rcases exists_unique_taoGoodTuples hx_S4 hy_lo hy_hi hn_mem hgt_k.1 hgt_k.2.1 hgt_k.2.2 with
      ⟨t, ⟨ht_mem, ht_eq⟩, _⟩
    refine ⟨n, hn_mem, t, ht_mem, M, hM_mem, ?_⟩
    dsimp only [P_triple]
    rw [ht_eq, hM_eqZ]
    exact genSyrIter_affine_eq d (n - taoM0 x) (N : ℤ)
  · apply logOddProb_mono_on_4b
    intro N hN ⟨n, hn, t, ht, M, hM, hP⟩
    exact (htriple_det n hn t ht M hM N hN hP).2.2.2

/-- **Master Triple-Sum Approximation for `3n + d` (`(d, 6) = 1`)**:
uses `gen_tao_zeno` + the 5-line `S_tri ≤ 1 ⇒ genTaoZ ≤ 1` bound! -/
private theorem gen_tao_triple_sum_approx {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ X₀ : ℝ, genS4Threshold d ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ), X₀ ≤ x → x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
        ∀ E : ℕ → Prop,
          |∑ n ∈ taoIy x y,
              ∑ t ∈ taoGoodTuples x (n - taoM0 x),
                ∑ M ∈ genTaoEPrime d x E,
                  logOddProb y (y ^ taoAlpha)
                    (fun N =>
                      (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                        (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                          d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)) -
            (2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E| ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨C_z, hC_z_pos, hzeno⟩ := gen_tao_zeno hd
  set C₁₂ : ℝ := 324 + 9 * C_z
  set X₀ : ℝ := max (genS4Threshold d) (Real.exp ((C₁₂ + 1) ^ (5 : ℕ)))
  refine ⟨X₀, le_max_left _ _, C₁₂ + 6000, by positivity, ?_⟩
  intro x y hx hy_lo hy_hi E
  have hx_gen : genS4Threshold d ≤ x := le_trans (le_max_left _ _) hx
  have hx_S4 : taoS4Threshold ≤ x := (gen_s4_bounds hx_gen).1
  have hx_expC : Real.exp ((C₁₂ + 1) ^ (5 : ℕ)) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos := s4_x_pos hx_S4
  have hx_gt1 := s4_x_gt_one hx_S4
  have hL := s4_log_ge hx_S4
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hL1 : 1 ≤ Real.log x := by norm_num at hL; linarith only [hL]
  have h43_lo := log_four_thirds_gt_quarter
  have h43_hi := log_four_thirds_le_third
  have h43_pos : 0 < Real.log (4 / 3) := by linarith only [h43_lo]
  -- Helper proving Steps 1 + 2 at ANY `y' ∈ [x^α, x^(α^2)]` (used both for `y` and for `y' = x^α`!).
  have hstep12_at : ∀ y' : ℝ, x ^ taoAlpha ≤ y' → y' ≤ x ^ (taoAlpha ^ 2) →
      let W' : ℝ := ((taoAlpha - 1) / 2) * Real.log y'
      |((taoIy x y').card : ℝ) / W' - 2 / Real.log (4 / 3 : ℝ)| ≤ 6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
      |∑ n ∈ taoIy x y',
          ∑ t ∈ taoGoodTuples x (n - taoM0 x),
            ∑ M ∈ genTaoEPrime d x E,
              logOddProb y' (y' ^ taoAlpha)
                (fun N =>
                  (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                    (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                      d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)) -
        (((taoIy x y').card : ℝ) / W') * genTaoZ d x E| ≤ C₁₂ * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    intro y' hy'_lo hy'_hi W'
    have ⟨_, hy'_log_lo, _, _, _⟩ := s4_y_log_bounds hx_S4 hy'_lo hy'_hi
    have hW'_ge : Real.log x / 2000 ≤ W' := by
      dsimp only [W']
      have hta1 : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
      have hta2 : taoAlpha = 1001 / 1000 := rfl
      rw [hta1]; rw [hta2] at hy'_log_lo; linarith only [hy'_log_lo, hL_pos]
    have hW'_pos : 0 < W' := lt_of_lt_of_le (by positivity) hW'_ge
    have hcard_ratio : |((taoIy x y').card : ℝ) / W' - 2 / Real.log (4 / 3 : ℝ)| ≤
        6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hcard := taoIy_card_approx hx_S4 hy'_lo hy'_hi
      have hmain_cancel : (((taoAlpha - 1) / Real.log (4 / 3 : ℝ)) * Real.log y') / W' = 2 / Real.log (4 / 3 : ℝ) := by
        dsimp only [W']
        have hta_ne : taoAlpha - 1 ≠ 0 := ne_of_gt (sub_pos.mpr taoAlpha_gt_one)
        have hlogy_ne : Real.log y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (mul_pos taoAlpha_pos hL_pos) hy'_log_lo)
        field_simp [hta_ne, hlogy_ne, ne_of_gt h43_pos]
      rw [← hmain_cancel, ← sub_div, abs_div, abs_of_pos hW'_pos]
      have hdiv_le := div_le_div₀ (by positivity) hcard (by positivity) hW'_ge
      have h2_le : (2 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 5) := by
        have h10 := s4_log_rpow_tenth_ge hx_S4
        have hpow : (Real.log x) ^ ((1 : ℝ) / 10) ≤ (Real.log x) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        linarith only [h10, hpow]
      have hrew : (3 * (Real.log x) ^ ((4 : ℝ) / 5)) / (Real.log x / 2000) = 6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
        have hpow : (Real.log x) ^ ((4 : ℝ) / 5) / Real.log x = (Real.log x) ^ (-(1 / 5 : ℝ)) := by
          rw [div_eq_iff (ne_of_gt hL_pos)]
          conv_rhs => rhs; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add hL_pos]; congr 1; norm_num
        rw [show (3 * (Real.log x) ^ ((4 : ℝ) / 5)) / (Real.log x / 2000) =
          6000 * ((Real.log x) ^ ((4 : ℝ) / 5) / Real.log x) by ring, hpow]
      have hstep := div_le_div_of_nonneg_right (by linarith only [h2_le] :
        2 * (Real.log x) ^ ((4 : ℝ) / 5) + 2 ≤ 3 * (Real.log x) ^ ((4 : ℝ) / 5)) (by positivity : (0 : ℝ) ≤ Real.log x / 2000)
      linarith only [hdiv_le, hstep, hrew]
    refine ⟨hcard_ratio, ?_⟩
    have hcard_div_le9 : ((taoIy x y').card : ℝ) / W' ≤ 9 := by
      have h1 := (abs_le.mp hcard_ratio).2
      have h2 : 2 / Real.log (4 / 3 : ℝ) ≤ 8 := by rw [div_le_iff₀ h43_pos]; linarith only [h43_lo]
      have h3 : 6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤ 1 := by
        have h10 := s4_log_rpow_tenth_ge hx_S4
        have hL15 : (10 : ℝ) ^ (6 : ℕ) ≤ (Real.log x) ^ ((1 : ℝ) / 5) := by
          have hsq : (Real.log x) ^ ((1 : ℝ) / 5) = (Real.log x) ^ ((1 : ℝ) / 10) * (Real.log x) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          rw [hsq]; norm_num; nlinarith only [h10]
        rw [Real.rpow_neg (le_of_lt hL_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
        norm_num at hL15; linarith only [hL15]
      linarith only [h1, h2, h3]
    let S_n (n : ℕ) : ℝ :=
      ∑ t ∈ taoGoodTuples x (n - taoM0 x),
        geomTupleWeight t *
          genTaoCn d x E n (syrWalkMod (n - taoM0 x) (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) 0)
    let mainTerm (n : ℕ) (t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x))) (M : ℕ) : ℝ :=
      let k := n - taoM0 x
      let as := List.ofFn (fun i : Fin k => (t i).val + 1)
      if invDModThreePow d k * (M : ZMod (3 ^ k)) = syrWalkMod k as 0 then
        ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / W'
      else 0
    have hMsum_eq :
        ∑ n ∈ taoIy x y', ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E, mainTerm n t M =
          (∑ n ∈ taoIy x y', S_n n) / W' := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro n _
      dsimp only [S_n]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro t _
      let k := n - taoM0 x; let as := List.ofFn (fun i : Fin k => (t i).val + 1); let X := syrWalkMod k as 0
      dsimp only [mainTerm]; rw [← Finset.sum_filter]; unfold genTaoCn geomTupleWeight
      have hsum_as : as.sum = ∑ i : Fin k, ((t i).val + 1) := List.sum_ofFn
      rw [hsum_as]
      have hfac :
          ∑ M ∈ (genTaoEPrime d x E).filter (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X),
            ((1 / 2 : ℝ) ^ (∑ i : Fin k, ((t i).val + 1)) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / W' =
          (((1 / 2 : ℝ) ^ (∑ i : Fin k, ((t i).val + 1)) * ((3 ^ k : ℕ) : ℝ)) / W') *
            ∑ M ∈ (genTaoEPrime d x E).filter (fun M : ℕ => invDModThreePow d k * (M : ZMod (3 ^ k)) = X),
              (1 : ℝ) / (M : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro M _; ring
      rw [hfac]; ring
    have hMsum_le : (∑ n ∈ taoIy x y', S_n n) / W' ≤ 27 * (Real.log x) ^ ((7 : ℝ) / 10) := by
      have hSn_le : ∀ n ∈ taoIy x y', S_n n ≤ 3 * (Real.log x) ^ ((7 : ℝ) / 10) := by
        intro n hn; dsimp only [S_n]
        calc _ ≤ ∑ t ∈ taoGoodTuples x (n - taoM0 x), geomTupleWeight t * (3 * (Real.log x) ^ ((7 : ℝ) / 10)) :=
                Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
                  (genTaoCn_le_three_L710 hd hx_S4 hy'_lo hy'_hi hn _) (geomTupleWeight_nonneg t)
          _ ≤ ∑ t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)),
                geomTupleWeight t * (3 * (Real.log x) ^ ((7 : ℝ) / 10)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => mul_nonneg (geomTupleWeight_nonneg t) (by positivity))
          _ = (∑ t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)), geomTupleWeight t) *
                (3 * (Real.log x) ^ ((7 : ℝ) / 10)) := by rw [← Finset.sum_mul]
          _ ≤ 1 * (3 * (Real.log x) ^ ((7 : ℝ) / 10)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [sum_geomTupleWeight]
                have hle1 : (1 / 2 : ℝ) ^ syrPeriod (n - taoM0 x) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                exact pow_le_one₀ (by linarith only [hle1]) (by linarith only [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ syrPeriod (n - taoM0 x) by positivity])
          _ = 3 * (Real.log x) ^ ((7 : ℝ) / 10) := one_mul _
      have h1 : ∑ n ∈ taoIy x y', S_n n ≤ ((taoIy x y').card : ℝ) * (3 * (Real.log x) ^ ((7 : ℝ) / 10)) := by
        calc _ ≤ ∑ _n ∈ taoIy x y', (3 * (Real.log x) ^ ((7 : ℝ) / 10)) := Finset.sum_le_sum hSn_le
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hW'_pos)
      rw [mul_div_right_comm] at h2
      nlinarith only [h2, hcard_div_le9, Real.rpow_nonneg (le_of_lt hL_pos) ((7 : ℝ) / 10)]
    have hx_L710 : x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ ((7 : ℝ) / 10) ≤ 2 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hexp_ge : Real.log x / 2 ≤ x ^ ((1 : ℝ) / 2) := by
        have h1 : Real.log x / 2 ≤ Real.exp (Real.log x / 2) := by have := Real.add_one_le_exp (Real.log x / 2); linarith only [this]
        have h2 : x ^ ((1 : ℝ) / 2) = Real.exp (Real.log x / 2) := by rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
        linarith only [h1, h2]
      have hinv : x ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.log x) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hx_pos), Real.rpow_neg_one,
          show 2 * (Real.log x)⁻¹ = (Real.log x / 2)⁻¹ by field_simp [ne_of_gt hL_pos]]
        exact inv_anti₀ (by positivity) hexp_ge
      have hmul := mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (le_of_lt hL_pos) ((7 : ℝ) / 10))
      have hrew : 2 * (Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ ((7 : ℝ) / 10) =
          2 * (Real.log x) ^ (-(3 / 10 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hL_pos]; norm_num
      have h310 : (Real.log x) ^ (-(3 / 10 : ℝ)) ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      linarith only [hmul, hrew, h310]
    have hstep1 :
        |∑ n ∈ taoIy x y', ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
            logOddProb y' (y' ^ taoAlpha)
              (fun N =>
                (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                  (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                    d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)) -
          (∑ n ∈ taoIy x y', S_n n) / W'| ≤ 324 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      rw [← hMsum_eq]
      simp_rw [← Finset.sum_sub_distrib]
      have hpt : ∀ n ∈ taoIy x y', ∀ t ∈ taoGoodTuples x (n - taoM0 x), ∀ M ∈ genTaoEPrime d x E,
          |logOddProb y' (y' ^ taoAlpha)
              (fun N =>
                (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                  (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                    d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)) -
            mainTerm n t M| ≤ 6 * x ^ (-(1 / 2 : ℝ)) * mainTerm n t M := by
        intro n hn t ht M hM
        let k := n - taoM0 x; let as := List.ofFn (fun i : Fin k => (t i).val + 1)
        have hlen : as.length = k := List.length_ofFn
        have hpos_as : ∀ a ∈ as, 1 ≤ a := fun a ha => by rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
        have hsum_tube : |(as.sum : ℝ) - 2 * (k : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5) := by
          have ht_cond : ∀ j ≤ k, |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5) := by
            simpa [taoGoodTuples] using ht
          have hslice := tupleSliceSum_eq_take_ofFn t (j := k) le_rfl
          rw [List.take_of_length_le (le_of_eq hlen)] at hslice
          rw [← hslice]; exact ht_cond k le_rfl
        exact gen_tao_inversion_weight_approx hd hx_gen hy'_lo hy'_hi hn hM as hlen hpos_as hsum_tube
      have habs := calc
        |∑ n ∈ taoIy x y', ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
            (logOddProb y' (y' ^ taoAlpha)
              (fun N =>
                (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                  (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                    d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)) -
              mainTerm n t M)|
            ≤ ∑ n ∈ taoIy x y', ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
                |logOddProb y' (y' ^ taoAlpha)
                  (fun N =>
                    (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
                      (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                        d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)) -
                  mainTerm n t M| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ n ∈ taoIy x y', ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
              (6 * x ^ (-(1 / 2 : ℝ)) * mainTerm n t M) :=
              Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun M hM => hpt n hn t ht M hM
        _ = 6 * x ^ (-(1 / 2 : ℝ)) * ((∑ n ∈ taoIy x y', S_n n) / W') := by simp_rw [← Finset.mul_sum]; rw [hMsum_eq]
      have hMsum_nn : 0 ≤ (∑ n ∈ taoIy x y', S_n n) / W' :=
        div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun t _ =>
          mul_nonneg (geomTupleWeight_nonneg t) (genTaoCn_nonneg _ _ _ _ _)) (le_of_lt hW'_pos)
      have hbd : 6 * x ^ (-(1 / 2 : ℝ)) * ((∑ n ∈ taoIy x y', S_n n) / W') ≤ 324 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hMsum_le (by positivity : (0 : ℝ) ≤ 6 * x ^ (-(1 / 2 : ℝ)))
        have h2 : 6 * x ^ (-(1 / 2 : ℝ)) * (27 * (Real.log x) ^ ((7 : ℝ) / 10)) =
            162 * (x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ ((7 : ℝ) / 10)) := by ring
        linarith only [h1, h2, hx_L710]
      exact le_trans habs hbd
    have hstep2 : |(∑ n ∈ taoIy x y', S_n n) / W' - (((taoIy x y').card : ℝ) / W') * genTaoZ d x E| ≤
        9 * C_z * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hrew : (∑ n ∈ taoIy x y', S_n n) / W' - (((taoIy x y').card : ℝ) / W') * genTaoZ d x E =
          (∑ n ∈ taoIy x y', (S_n n - genTaoZ d x E)) / W' := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, div_mul_eq_mul_div]
      rw [hrew, abs_div, abs_of_pos hW'_pos]
      have hsum_abs : |∑ n ∈ taoIy x y', (S_n n - genTaoZ d x E)| ≤
          ((taoIy x y').card : ℝ) * (C_z * (Real.log x) ^ (-(1 / 5 : ℝ))) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans
          (Finset.sum_le_sum fun n hn => hzeno x y' hx_S4 hy'_lo hy'_hi n hn E)
          (by rw [Finset.sum_const, nsmul_eq_mul]))
      have hdiv := div_le_div_of_nonneg_right hsum_abs (le_of_lt hW'_pos)
      rw [mul_div_right_comm] at hdiv
      have hmul := mul_le_mul_of_nonneg_right hcard_div_le9 (by positivity : (0 : ℝ) ≤ C_z * (Real.log x) ^ (-(1 / 5 : ℝ)))
      linarith only [hdiv, hmul]
    have htri := abs_sub_le
      (∑ n ∈ taoIy x y', ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
        logOddProb y' (y' ^ taoAlpha)
          (fun N =>
            (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
              (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)))
      ((∑ n ∈ taoIy x y', S_n n) / W') ((((taoIy x y').card : ℝ) / W') * genTaoZ d x E)
    dsimp only [C₁₂]; linarith only [htri, hstep1, hstep2]
  -- 5-line `genTaoZ d x E ≤ 1` bound by instantiating `hstep12_at` at `y' = x ^ taoAlpha` + `S_tri ≤ 1`!
  have hZ_le1 : genTaoZ d x E ≤ 1 := by
    have hxa_le : x ^ taoAlpha ≤ x ^ (taoAlpha ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by unfold taoAlpha; norm_num)
    have ⟨hcr_a, h12_a⟩ := hstep12_at (x ^ taoAlpha) le_rfl hxa_le
    have hsand_hi := (gen_tao_triple_sum_event_sandwich hd (E := E) hx_gen le_rfl hxa_le).2
    have hprob_le1 : logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) ≤ 1 :=
      logOddProb_le_one _ _ _
    have hC12_small : C₁₂ * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤ 1 := by
      have hlog_ge : (C₁₂ + 1) ^ (5 : ℕ) ≤ Real.log x := by
        have h := Real.log_le_log (Real.exp_pos _) hx_expC; rwa [Real.log_exp] at h
      have hpow : C₁₂ + 1 ≤ (Real.log x) ^ ((1 : ℝ) / 5) := by
        have h1 := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5)
        have h2 : ((C₁₂ + 1) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = C₁₂ + 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        linarith only [h1, h2]
      rw [Real.rpow_neg (le_of_lt hL_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      linarith only [hpow]
    have h6000_small : 6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤ 1 := by
      have h10 := s4_log_rpow_tenth_ge hx_S4
      have hL15 : (10 : ℝ) ^ (6 : ℕ) ≤ (Real.log x) ^ ((1 : ℝ) / 5) := by
        have hsq : (Real.log x) ^ ((1 : ℝ) / 5) = (Real.log x) ^ ((1 : ℝ) / 10) * (Real.log x) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [hsq]; norm_num; nlinarith only [h10]
      rw [Real.rpow_neg (le_of_lt hL_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      norm_num at hL15; linarith only [hL15]
    have h2div_ge6 : (6 : ℝ) ≤ 2 / Real.log (4 / 3 : ℝ) := by rw [le_div_iff₀ h43_pos]; linarith only [h43_hi]
    have hratio_ge5 : (5 : ℝ) ≤ ((taoIy x (x ^ taoAlpha)).card : ℝ) / (((taoAlpha - 1) / 2) * Real.log (x ^ taoAlpha)) := by
      linarith only [(abs_le.mp hcr_a).1, h2div_ge6, h6000_small]
    have hprod_le2 : (((taoIy x (x ^ taoAlpha)).card : ℝ) / (((taoAlpha - 1) / 2) * Real.log (x ^ taoAlpha))) *
        genTaoZ d x E ≤ 2 := by
      linarith only [(abs_le.mp h12_a).1, hsand_hi, hprob_le1, hC12_small]
    nlinarith only [hratio_ge5, hprod_le2, genTaoZ_nonneg d x E]
  -- Finish at `y` using Steps 1 + 2 + Step 3 (`genTaoZ ≤ 1`)!
  have ⟨hcr_y, h12_y⟩ := hstep12_at y hy_lo hy_hi
  set W : ℝ := ((taoAlpha - 1) / 2) * Real.log y
  have hstep3 : |(((taoIy x y).card : ℝ) / W) * genTaoZ d x E - (2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E| ≤
      6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (genTaoZ_nonneg d x E)]
    nlinarith only [hcr_y, hZ_le1, genTaoZ_nonneg d x E, abs_nonneg (((taoIy x y).card : ℝ) / W - 2 / Real.log (4 / 3 : ℝ))]
  have htri := abs_sub_le
    (∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
      logOddProb y (y ^ taoAlpha)
        (fun N =>
          (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
            (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
              d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ)))
    ((((taoIy x y).card : ℝ) / W) * genTaoZ d x E) ((2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E)
  linarith only [htri, h12_y, hstep3]

/-- **Tao (2019), Proposition 1.10 (`transport`) for EVERY `3n + d` with `Nat.Coprime d.natAbs 6`**. -/
private theorem gen_tao_prop_110 {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ X₀ : ℝ, genS4Threshold d ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => ¬ genReachesLe d x N) ≤
          C * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
        logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha) (fun N => ¬ genReachesLe d x N) ≤
          C * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
        ∀ E : ℕ → Prop,
          |logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) -
           logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N))| ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  rcases gen_tao_prop_110_fail hd with ⟨X_fail, _, C_fail, hC_fail, hfail⟩
  rcases gen_logOddProb_not_goodTube hd with ⟨X_gt, _, C_gt, hC_gt, hgt_prob⟩
  rcases gen_logOddProb_firstPassageTime_not_mem_Iy hd with ⟨X_Iy, _, C_Iy, hC_Iy, hIy_prob⟩
  rcases gen_tao_triple_sum_approx hd with ⟨X_tri, hX_tri, C_tri, hC_tri, htri⟩
  set X₀ : ℝ := max (max (max X_fail X_gt) X_Iy) X_tri
  set C_mid : ℝ := C_Iy + C_gt + C_tri
  set C : ℝ := max C_fail (2 * C_mid)
  refine ⟨X₀, le_trans hX_tri (le_max_right _ _), C, lt_of_lt_of_le hC_fail (le_max_left _ _), fun x hx => ?_⟩
  have hx_tri : X_tri ≤ x := le_trans (le_max_right _ _) hx
  have hx_gen : genS4Threshold d ≤ x := le_trans hX_tri hx_tri
  have hx_S4 : taoS4Threshold ≤ x := (gen_s4_bounds hx_gen).1
  have hx_Iy : X_Iy ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_gt : X_gt ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_fail : X_fail ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_gt1 := s4_x_gt_one hx_S4
  have hxa_le_xa2 : x ^ taoAlpha ≤ x ^ (taoAlpha ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by unfold taoAlpha; norm_num)
  have hLrpow_nn : 0 ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    le_of_lt (Real.rpow_pos_of_pos (Real.log_pos hx_gt1) _)
  have hclause1 : logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => ¬ genReachesLe d x N) ≤
      C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    le_trans (hfail x hx_fail (x ^ taoAlpha) le_rfl hxa_le_xa2) (mul_le_mul_of_nonneg_right (le_max_left _ _) hLrpow_nn)
  have hclause2 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha) (fun N => ¬ genReachesLe d x N) ≤
      C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    le_trans (hfail x hx_fail (x ^ (taoAlpha ^ 2)) hxa_le_xa2 le_rfl) (mul_le_mul_of_nonneg_right (le_max_left _ _) hLrpow_nn)
  have happrox_y : ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) → ∀ E : ℕ → Prop,
      |logOddProb y (y ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) -
        (2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E| ≤ C_mid * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    intro y hy_lo hy_hi E
    set S_tri : ℝ :=
      ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ genTaoEPrime d x E,
        logOddProb y (y ^ taoAlpha)
          (fun N =>
            (2 : ℤ) ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * (M : ℤ) =
              (3 : ℤ) ^ (n - taoM0 x) * (N : ℤ) +
                d * (syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) : ℤ))
    have ⟨hlo, hhi⟩ := gen_tao_triple_sum_event_sandwich hd (E := E) hx_gen hy_lo hy_hi
    let P_good : ℕ → Prop := fun N =>
      genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y ∧
        goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)) ∧ E (genFirstPassageLoc d x N)
    have hdiff_good : logOddProb y (y ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) -
        logOddProb y (y ^ taoAlpha) P_good ≤ (C_Iy + C_gt) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have h1 : logOddProb y (y ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) ≤
          logOddProb y (y ^ taoAlpha)
            (fun N => (P_good N ∨ ¬ (genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y)) ∨
              ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))) := by
        apply logOddProb_mono; intro N hE
        by_cases h1 : genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y
        · by_cases h2 : goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ))
          · exact Or.inl (Or.inl ⟨h1.1, h1.2, h2, hE⟩)
          · exact Or.inr h2
        · exact Or.inl (Or.inr h1)
      have h2 := logOddProb_or_le y (y ^ taoAlpha)
        (fun N => P_good N ∨ ¬ (genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y))
        (fun N => ¬ goodTube x (taoN0 x) (genSyrVals d (taoN0 x) (N : ℤ)))
      have h3 := logOddProb_or_le y (y ^ taoAlpha)
        P_good (fun N => ¬ (genReachesLe d x N ∧ genFirstPassageTime d x N ∈ taoIy x y))
      have hbIy := hIy_prob x hx_Iy y hy_lo hy_hi
      have hbgt := hgt_prob x hx_gt y hy_lo hy_hi
      linarith only [h1, h2, h3, hbIy, hbgt]
    have hsand : |logOddProb y (y ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) - S_tri| ≤
        (C_Iy + C_gt) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      rw [abs_of_nonneg (by linarith only [hhi])]; linarith only [hlo, hdiff_good]
    have htri_y := htri x y hx_tri hy_lo hy_hi E
    have htri_abs := abs_sub_le (logOddProb y (y ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)))
      S_tri ((2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E)
    dsimp only [C_mid]; linarith only [htri_abs, hsand, htri_y]
  refine ⟨hclause1, hclause2, fun E => ?_⟩
  have ha1 := happrox_y (x ^ taoAlpha) le_rfl hxa_le_xa2 E
  have ha2 := happrox_y (x ^ (taoAlpha ^ 2)) hxa_le_xa2 le_rfl E
  have hsub := abs_sub_le
    (logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)))
    ((2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E)
    (logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)))
  rw [abs_sub_comm ((2 / Real.log (4 / 3 : ℝ)) * genTaoZ d x E)] at hsub
  have hmul := mul_le_mul_of_nonneg_right (le_max_right C_fail (2 * C_mid)) hLrpow_nn
  linarith only [hsub, ha1, ha2, hmul]

/-! ### 4B.4 Quantitative Logarithmic Density (`gen_tao_theorem_1_7`) for Every `3n + d` -/

/-- Generalized block probability `B_d(N₀, x)` for `3n + d`. -/
private noncomputable def genTaoGoodBlockProb (d : ℤ) (N₀ : ℕ) (x : ℝ) : ℝ :=
  logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha)
    (fun N => genReachesLe d x N ∧ ∃ k : ℕ, (genSyrIter d k (genFirstPassageLoc d x N : ℤ)).natAbs ≤ N₀)

/-- Section 2 one-step recursion `gen_B_step` for `3n + d`. -/
private theorem gen_B_step {d : ℤ} (hd : Nat.Coprime d.natAbs 6) {C x : ℝ} {N₀ : ℕ}
    (hx1 : 1 ≤ x) (hxD : 2 * (d.natAbs : ℝ) < x)
    (hfail2 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => ¬ genReachesLe d x N) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)))
    (hstab : |logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha)
        (fun N => ∃ k : ℕ, (genSyrIter d k (genFirstPassageLoc d x N : ℤ)).natAbs ≤ N₀) -
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => ∃ k : ℕ, (genSyrIter d k (genFirstPassageLoc d x N : ℤ)).natAbs ≤ N₀)| ≤
      C * (Real.log x) ^ (-(1 / 5 : ℝ))) :
    genTaoGoodBlockProb d N₀ x - 2 * C * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤
      genTaoGoodBlockProb d N₀ (x ^ taoAlpha) := by
  have hx_nn : 0 ≤ x := by linarith only [hx1]
  have hsq : (x ^ taoAlpha) ^ taoAlpha = x ^ (taoAlpha ^ 2) := by rw [← Real.rpow_mul hx_nn, sq]
  have hle_xa : x ≤ x ^ taoAlpha := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le hx1 (le_of_lt taoAlpha_gt_one)
  have hle_xa2 : x ≤ x ^ (taoAlpha ^ 2) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (taoAlpha ^ 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by unfold taoAlpha; norm_num)
  let E : ℕ → Prop := fun m => ∃ k : ℕ, (genSyrIter d k (m : ℤ)).natAbs ≤ N₀
  have h1 : genTaoGoodBlockProb d N₀ x ≤
      logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (genFirstPassageLoc d x N)) :=
    logOddProb_mono _ _ (fun _ h => h.2)
  have h2 := (abs_le.mp hstab).2
  have h3 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => E (genFirstPassageLoc d x N)) ≤
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => genReachesLe d x N ∧ E (genFirstPassageLoc d x N)) +
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => ¬ genReachesLe d x N) := by
    refine le_trans (logOddProb_mono _ _ fun N hEN => ?_) (logOddProb_or_le _ _ _ _)
    by_cases hr : genReachesLe d x N
    · exact Or.inl ⟨hr, hEN⟩
    · exact Or.inr hr
  have h4 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => genReachesLe d x N ∧ E (genFirstPassageLoc d x N)) ≤
      genTaoGoodBlockProb d N₀ (x ^ taoAlpha) := by
    unfold genTaoGoodBlockProb
    rw [hsq]
    apply logOddProb_mono_on_4b
    intro N hN ⟨hr, hEN⟩
    have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
    have hN_ge : x ^ (taoAlpha ^ 2) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
    exact genReachesLe_and_eventually_le_mono hd hxD hle_xa hN_odd (by linarith only [hxD, hle_xa2, hN_ge]) hr hEN
  linarith only [h1, h2, h3, h4, hfail2]

private theorem gen_logOddSum_block_pos {y : ℝ} (hy : (2 : ℝ) ^ (1001 : ℕ) ≤ y) :
    0 < logOddSum y (y ^ taoAlpha) := by
  have hy4 : 4 ≤ y := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans h4 hy
  have hy_pos : 0 < y := by linarith only [hy4]
  have h2y : 2 * y ≤ y ^ taoAlpha := by
    have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy (by norm_num)
    have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
      have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
      rw [hsum, Real.rpow_add hy_pos, Real.rpow_one]
    rw [hsplit]; nlinarith only [hpow, hy_pos]
  exact logOddSum_pos_of_ge_four hy4 h2y

/-- Geometric telescoping block tail bound for `3n + d`. -/
private theorem gen_tao_block_tail {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ X₁ : ℝ, (2 : ℝ) ^ (1001 : ℕ) ≤ X₁ ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ N₀ : ℕ, X₁ ^ taoAlpha ≤ (N₀ : ℝ) →
        ∀ x : ℝ, (N₀ : ℝ) ≤ x →
          logOddProb x (x ^ taoAlpha) (fun N => ∀ k : ℕ, N₀ < (genSyrIter d k (N : ℤ)).natAbs) ≤
            C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases gen_tao_prop_110 hd with ⟨X₀, hX₀_gen, C, hC, hbound⟩
  have hX₀_ge2 : (2 : ℝ) ^ (1001 : ℕ) ≤ X₀ :=
    le_trans taoS4Threshold_ge_two_pow (le_trans (le_max_left _ _) hX₀_gen)
  set q : ℝ := taoAlpha ^ (-(1 / 5 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos taoAlpha_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg taoAlpha_gt_one (by norm_num)
  have h1q_pos : 0 < 1 - q := by linarith only [hq_lt1]
  set C' : ℝ := (C + 2 * C / (1 - q)) * taoAlpha ^ ((1 : ℝ) / 5)
  refine ⟨X₀, hX₀_ge2, C', mul_pos (by positivity) (Real.rpow_pos_of_pos taoAlpha_pos _), fun N₀ hN₀ x hx => ?_⟩
  have hX₀_gt1 : 1 < X₀ := lt_of_lt_of_le (by
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)) hX₀_ge2
  have hX₀_pos : 0 < X₀ := lt_trans zero_lt_one hX₀_gt1
  have hN₀_ge_X₀ : X₀ ≤ (N₀ : ℝ) :=
    le_trans (by calc X₀ = X₀ ^ (1 : ℝ) := (Real.rpow_one X₀).symm
      _ ≤ X₀ ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt hX₀_gt1) (le_of_lt taoAlpha_gt_one)) hN₀
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hX₀_gt1 hN₀_ge_X₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans zero_lt_one hN₀_gt1
  have hx_gt1 : 1 < x := lt_of_lt_of_le hN₀_gt1 hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  have hexJ : ∃ m : ℕ, x ^ ((taoAlpha ^ (m + 1))⁻¹) ≤ (N₀ : ℝ) := by
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one))
      (Real.log x / Real.log (N₀ : ℝ))
    refine ⟨m, ?_⟩
    have hm1 : Real.log x / Real.log (N₀ : ℝ) ≤ taoAlpha ^ (m + 1) :=
      le_trans (hm m le_rfl) (by rw [pow_succ]; nlinarith only [taoAlpha_gt_one, pow_pos taoAlpha_pos m])
    have hlog_le : Real.log (x ^ ((taoAlpha ^ (m + 1))⁻¹)) ≤ Real.log (N₀ : ℝ) := by
      rw [Real.log_rpow hx_pos, inv_mul_eq_div, div_le_iff₀ (pow_pos taoAlpha_pos (m + 1))]
      linarith only [(div_le_iff₀ hlogN₀_pos).mp hm1]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx_pos _) hN₀_pos).mp hlog_le
  set J : ℕ := Nat.find hexJ
  set x₀ : ℝ := x ^ ((taoAlpha ^ (J + 1))⁻¹)
  have hx₀_le_N₀ : x₀ ≤ (N₀ : ℝ) := Nat.find_spec hexJ
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hx_pos _
  have hN₀_le_x₀a : (N₀ : ℝ) ≤ x₀ ^ taoAlpha := by
    have hpow_eq : x₀ ^ taoAlpha = x ^ ((taoAlpha ^ J)⁻¹) := by
      dsimp only [x₀]; rw [← Real.rpow_mul (le_of_lt hx_pos)]
      congr 1; rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt taoAlpha_pos), mul_one]
    rw [hpow_eq]
    cases hJ : J with
    | zero => simp only [pow_zero, inv_one, Real.rpow_one]; exact hx
    | succ j => exact le_of_lt (not_le.mp (Nat.find_min hexJ (by omega : j < J)))
  have hX₀_le_x₀ : X₀ ≤ x₀ := by
    have hpow := Real.rpow_le_rpow (by positivity) (le_trans hN₀ hN₀_le_x₀a) (le_of_lt (inv_pos.mpr taoAlpha_pos))
    rwa [← Real.rpow_mul (le_of_lt hX₀_pos), ← Real.rpow_mul (le_of_lt hx₀_pos),
      mul_inv_cancel₀ (ne_of_gt taoAlpha_pos), Real.rpow_one, Real.rpow_one] at hpow
  have hN₀inv_le_x₀ : (N₀ : ℝ) ^ (taoAlpha⁻¹) ≤ x₀ := by
    have hpow := Real.rpow_le_rpow (by positivity) hN₀_le_x₀a (le_of_lt (inv_pos.mpr taoAlpha_pos))
    rwa [← Real.rpow_mul (le_of_lt hx₀_pos), mul_inv_cancel₀ (ne_of_gt taoAlpha_pos), Real.rpow_one] at hpow
  have hx₀_gt1 : 1 < x₀ := lt_of_lt_of_le hX₀_gt1 hX₀_le_x₀
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_gt1
  let u : ℕ → ℝ := fun k => x₀ ^ (taoAlpha ^ k)
  have hu_ge_X₀ : ∀ k, X₀ ≤ u k := fun k => le_trans hX₀_le_x₀ (by
    calc x₀ = x₀ ^ (1 : ℝ) := (Real.rpow_one x₀).symm
      _ ≤ x₀ ^ (taoAlpha ^ k) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx₀_gt1) (one_le_pow₀ (le_of_lt taoAlpha_gt_one)))
  have hu_step : ∀ k, u (k + 1) = (u k) ^ taoAlpha := fun k => by
    dsimp only [u]; rw [← Real.rpow_mul (le_of_lt hx₀_pos), pow_succ]
  have hu_log_rpow : ∀ k, (Real.log (u k)) ^ (-(1 / 5 : ℝ)) = q ^ k * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := fun k => by
    dsimp only [u, q]
    rw [Real.log_rpow hx₀_pos, Real.mul_rpow (le_of_lt (pow_pos taoAlpha_pos k)) (le_of_lt hlogx₀_pos)]
    congr 1
    rw [← Real.rpow_natCast taoAlpha k, ← Real.rpow_mul (le_of_lt taoAlpha_pos),
      mul_comm (k : ℝ), Real.rpow_mul (le_of_lt taoAlpha_pos), Real.rpow_natCast]
  have htele : ∀ k : ℕ,
      genTaoGoodBlockProb d N₀ x₀ - 2 * C * (∑ j ∈ Finset.range k, q ^ j) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
        genTaoGoodBlockProb d N₀ (u k) := by
    intro k; induction k with
    | zero => simp [u]
    | succ k ih =>
      have huk_geX₀ := hu_ge_X₀ k
      have huk_gen : genS4Threshold d ≤ u k := le_trans hX₀_gen huk_geX₀
      have huk_D : 2 * (d.natAbs : ℝ) < u k := by linarith only [(gen_s4_bounds huk_gen).2.2.1]
      have ⟨_, hfail2, hstab_all⟩ := hbound (u k) huk_geX₀
      have hstep := gen_B_step hd (N₀ := N₀) (le_of_lt (lt_of_lt_of_le hX₀_gt1 huk_geX₀)) huk_D hfail2
        (hstab_all (fun m => ∃ j : ℕ, (genSyrIter d j (m : ℤ)).natAbs ≤ N₀))
      rw [← hu_step k, hu_log_rpow k] at hstep
      rw [Finset.sum_range_succ]; linarith only [ih, hstep]
  have hbase : 1 - C * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤ genTaoGoodBlockProb d N₀ x₀ := by
    have ⟨hfail1, _, _⟩ := hbound x₀ hX₀_le_x₀
    have hsum_pos := gen_logOddSum_block_pos (le_trans hX₀_ge2 (le_trans hX₀_le_x₀
      (by calc x₀ = x₀ ^ (1 : ℝ) := (Real.rpow_one x₀).symm
        _ ≤ x₀ ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx₀_gt1) (le_of_lt taoAlpha_gt_one))))
    have hcompl := logOddProb_add_compl hsum_pos (fun N => genReachesLe d x₀ N)
    have hmono : logOddProb (x₀ ^ taoAlpha) ((x₀ ^ taoAlpha) ^ taoAlpha) (fun N => genReachesLe d x₀ N) ≤
        genTaoGoodBlockProb d N₀ x₀ := by
      unfold genTaoGoodBlockProb
      apply logOddProb_mono; intro N hr
      refine ⟨hr, 0, ?_⟩
      rw [genSyrIter_zero, Int.natAbs_natCast]
      exact Nat.cast_le.mp (le_trans (genFirstPassageLoc_le hr) hx₀_le_N₀)
    linarith only [hfail1, hcompl, hmono]
  have huJ_a : (u J) ^ taoAlpha = x := by
    dsimp only [u, x₀]
    rw [← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_mul (le_of_lt hx_pos)]
    have hexp : (taoAlpha ^ (J + 1))⁻¹ * taoAlpha ^ J * taoAlpha = 1 := by
      rw [mul_assoc, ← pow_succ, inv_mul_cancel₀ (ne_of_gt (pow_pos taoAlpha_pos (J + 1)))]
    rw [hexp, Real.rpow_one]
  have htail_le : logOddProb x (x ^ taoAlpha) (fun N => ∀ k : ℕ, N₀ < (genSyrIter d k (N : ℤ)).natAbs) ≤
      1 - genTaoGoodBlockProb d N₀ (u J) := by
    have hsum_pos := gen_logOddSum_block_pos (le_trans hX₀_ge2 (le_trans hN₀_ge_X₀ hx))
    have hcompl := logOddProb_add_compl hsum_pos (fun N => ∀ k : ℕ, N₀ < (genSyrIter d k (N : ℤ)).natAbs)
    have huJ_D : 2 * (d.natAbs : ℝ) < u J := by linarith only [(gen_s4_bounds (le_trans hX₀_gen (hu_ge_X₀ J))).2.2.1]
    have hx_gt_uJ : u J ≤ x := by
      rw [← huJ_a]
      calc u J = (u J) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (u J) ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_lt_of_le hX₀_gt1 (hu_ge_X₀ J))) (le_of_lt taoAlpha_gt_one)
    have hgood_le : genTaoGoodBlockProb d N₀ (u J) ≤
        logOddProb x (x ^ taoAlpha) (fun N => ¬ ∀ k : ℕ, N₀ < (genSyrIter d k (N : ℤ)).natAbs) := by
      unfold genTaoGoodBlockProb; rw [huJ_a]
      apply logOddProb_mono_on_4b
      intro N hN ⟨hr, k, hk⟩ hforall
      have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
      have hN_ge : x ≤ (N : ℝ) := le_trans (Nat.le_ceil x) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
      have hloc := (genFirstPassageLoc_int_eq hd huJ_D hN_odd (by linarith only [huJ_D, hx_gt_uJ, hN_ge]) hr).1
      rw [hloc, ← genSyrIter_add] at hk
      have := hforall (k + genFirstPassageTime d (u J) N)
      omega
    linarith only [hcompl, hgood_le]
  have hlog_comp : (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤ taoAlpha ^ ((1 : ℝ) / 5) * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have hlog_ge : taoAlpha⁻¹ * Real.log (N₀ : ℝ) ≤ Real.log x₀ := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hN₀_pos _) hN₀inv_le_x₀; rwa [Real.log_rpow hN₀_pos] at h
    have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr taoAlpha_pos) hlogN₀_pos) hlog_ge (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    rwa [Real.mul_rpow (le_of_lt (inv_pos.mpr taoAlpha_pos)) (le_of_lt hlogN₀_pos),
      Real.inv_rpow (le_of_lt taoAlpha_pos), ← Real.rpow_neg (le_of_lt taoAlpha_pos), neg_neg] at hrpow
  have hgeom : ∑ j ∈ Finset.range J, q ^ j ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ h1q_pos]
    have hg := geom_sum_mul q J
    have hqn : 0 ≤ q ^ J := pow_nonneg (le_of_lt hq_pos) J
    linarith only [hg, hqn]
  have hlogx₀_rpow_pos : 0 < (Real.log x₀) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hlogx₀_pos _
  have hcomb1 : 1 - genTaoGoodBlockProb d N₀ (u J) ≤ (C + 2 * C / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 2 * C))
      (le_of_lt hlogx₀_rpow_pos)
    have hrew : 2 * C * (1 / (1 - q)) = 2 * C / (1 - q) := by ring
    rw [hrew] at h1
    linarith only [htele J, hbase, h1]
  have hcomb2 : (C + 2 * C / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤ C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hlog_comp (by positivity : (0 : ℝ) ≤ C + 2 * C / (1 - q))
    dsimp only [C']; linarith only [h]
  exact le_trans htail_le (le_trans hcomb1 hcomb2)

/-- **Tao (2019), Theorem 1.7 (`main-alt`) for EVERY `3n + d` with `Nat.Coprime d.natAbs 6`**:
`upperLogDensity {n | Odd n ∧ ∀ k, N₀ < |(genSyrIter d k n)|} ≤ C * (Real.log N₀)^(-1/5)`. -/
theorem gen_tao_theorem_1_7 {d : ℤ} (hd : Nat.Coprime d.natAbs 6) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ,
      ∀ N₀ : ℕ, N₁ ≤ N₀ →
        upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, N₀ < (genSyrIter d k (n : ℤ)).natAbs) ≤
          C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases gen_tao_block_tail hd with ⟨X₁, hX₁_ge2, C', hC'_pos, hblock⟩
  set C'' : ℝ := taoAlpha * C'
  refine ⟨C'', mul_pos taoAlpha_pos hC'_pos, ⌈X₁ ^ taoAlpha⌉₊, fun N₀ hN₀_nat => ?_⟩
  have hN₀ : X₁ ^ taoAlpha ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN₀_nat)
  have hX₁_gt1 : 1 < X₁ := lt_of_lt_of_le (by
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)) hX₁_ge2
  have hN₀_ge_X₁ : X₁ ≤ (N₀ : ℝ) :=
    le_trans (by calc X₁ = X₁ ^ (1 : ℝ) := (Real.rpow_one X₁).symm
      _ ≤ X₁ ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt hX₁_gt1) (le_of_lt taoAlpha_gt_one)) hN₀
  have hN₀_ge2 : (2 : ℝ) ^ (1001 : ℕ) ≤ (N₀ : ℝ) := le_trans hX₁_ge2 hN₀_ge_X₁
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hX₁_gt1 hN₀_ge_X₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans zero_lt_one hN₀_gt1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  set A_bad : ℕ → Prop := fun n => Odd n ∧ ∀ k : ℕ, N₀ < (genSyrIter d k (n : ℤ)).natAbs
  have hlog_le_harm : ∀ X : ℕ, 1 ≤ X → Real.log (X : ℝ) ≤ harmonicSum X := by
    intro X hX1
    have hstep : ∀ n : ℕ, 1 ≤ n → Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
      rw [Real.log_div (by positivity) (ne_of_gt hn_pos)] at h
      have hrew : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]; ring
      push_cast; linarith only [h, hrew]
    have hsum : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ harmonicSum X :=
      Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.mp hn).1
    have htele : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) = Real.log ((X + 1 : ℕ) : ℝ) := by
      have hrange : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
          ∑ j ∈ Finset.range X, (Real.log ((j + 1 + 1 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) :=
        Finset.sum_bij (fun n _ => n - 1)
          (fun n hn => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
          (fun a ha b hb hab => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun n hn => by have := Finset.mem_Icc.mp hn; rw [show n - 1 + 1 = n by omega])
      rw [hrange, Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) X]; simp
    have hmono : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hX1) (by push_cast; linarith)
    linarith only [hsum, htele, hmono]
  have hweight : ∀ X : ℕ, N₀ < X →
      logWeight A_bad X ≤ harmonicSum N₀ + C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
    intro X hX_gt
    have hN₀_1 : 1 ≤ N₀ := by exact_mod_cast le_of_lt hN₀_gt1
    have hX1 : 1 ≤ X := by omega
    have hsplit : logWeight A_bad X ≤ harmonicSum N₀ +
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) := by
      unfold logWeight harmonicSum
      let S1 := (Finset.Icc 1 X).filter A_bad; let S2 := (Finset.Icc (N₀ + 1) X).filter A_bad
      have hsub : S1 ⊆ Finset.Icc 1 N₀ ∪ S2 := fun n hn => by
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
        by_cases hle : n ≤ N₀
        · exact Or.inl ⟨hn.1.1, hle⟩
        · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      have hdisj : Disjoint (Finset.Icc 1 N₀) S2 := Finset.disjoint_left.mpr fun n h1 h2 => by
        simp only [S2, Finset.mem_Icc, Finset.mem_filter] at h1 h2; omega
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) hsub (fun _ _ _ => by positivity)
      rw [Finset.sum_union hdisj] at h1
      exact le_trans (le_of_eq (Finset.sum_congr (by ext x; simp [S1]) fun _ _ => rfl)) h1
    let a : ℕ → ℝ := fun j => (N₀ : ℝ) ^ (taoAlpha ^ j)
    have ha_step : ∀ j, a j ^ taoAlpha = a (j + 1) := fun j => by
      dsimp only [a]; rw [← Real.rpow_mul (le_of_lt hN₀_pos), pow_succ]
    have ha_ge_N₀ : ∀ j, (N₀ : ℝ) ≤ a j := fun j => by
      calc (N₀ : ℝ) = (N₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N₀ : ℝ) ^ (taoAlpha ^ j) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hN₀_gt1) (one_le_pow₀ (le_of_lt taoAlpha_gt_one))
    have ha_ge2 : ∀ j, (2 : ℝ) ^ (1001 : ℕ) ≤ a j := fun j => le_trans hN₀_ge2 (ha_ge_N₀ j)
    have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le (by positivity) (ha_ge2 j)
    have hexM : ∃ m : ℕ, (X : ℝ) ≤ a (m + 1) := by
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one))
        (Real.log (X : ℝ) / Real.log (N₀ : ℝ))
      refine ⟨m, ?_⟩
      have hm1 : Real.log (X : ℝ) / Real.log (N₀ : ℝ) ≤ taoAlpha ^ (m + 1) :=
        le_trans (hm m le_rfl) (by rw [pow_succ]; nlinarith only [taoAlpha_gt_one, pow_pos taoAlpha_pos m])
      have hlog_le : Real.log (X : ℝ) ≤ Real.log (a (m + 1)) := by
        dsimp only [a]; rw [Real.log_rpow hN₀_pos]; exact (div_le_iff₀ hlogN₀_pos).mp hm1
      exact (Real.log_le_log_iff (Nat.cast_pos.mpr hX1) (ha_pos (m + 1))).mp hlog_le
    set M : ℕ := Nat.find hexM
    have hX_le_aM1 : (X : ℝ) ≤ a (M + 1) := Nat.find_spec hexM
    have haM_lt_X : a M < (X : ℝ) := by
      cases hM : M with
      | zero => simp only [a, pow_zero, Real.rpow_one]; exact_mod_cast hX_gt
      | succ m => exact not_le.mp (Nat.find_min hexM (by omega : m < M))
    have haM1_lt_Xa : a (M + 1) < (X : ℝ) ^ taoAlpha := by
      rw [← ha_step M]; exact Real.rpow_lt_rpow (le_of_lt (ha_pos M)) haM_lt_X taoAlpha_pos
    let blk : ℕ → Finset ℕ := fun j =>
      (logOddSet (a j) (a j ^ taoAlpha)).filter (fun n => ∀ k : ℕ, N₀ < (genSyrIter d k (n : ℤ)).natAbs)
    have hcov : (Finset.Icc (N₀ + 1) X).filter A_bad ⊆ (Finset.range (M + 1)).biUnion blk := by
      intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, A_bad] at hn
      have hn_gt_N₀ : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₀ < n)
      have hn_le_aM1 : (n : ℝ) ≤ a (M + 1) := le_trans (Nat.cast_le.mpr hn.1.2) hX_le_aM1
      have hexj : ∃ j : ℕ, (n : ℝ) ≤ a (j + 1) := ⟨M, hn_le_aM1⟩
      set j := Nat.find hexj
      have hj_le_M : j ≤ M := Nat.find_min' hexj hn_le_aM1
      have hn_le_bj : (n : ℝ) ≤ a j ^ taoAlpha := by rw [ha_step j]; exact Nat.find_spec hexj
      have haj_le_n : a j ≤ (n : ℝ) := by
        cases hj : j with
        | zero => simp only [a, pow_zero, Real.rpow_one]; exact le_of_lt hn_gt_N₀
        | succ j' => exact le_of_lt (not_le.mp (Nat.find_min hexj (by omega : j' < j)))
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_M), ?_⟩
      simp only [blk, logOddSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.ceil_le.mpr haj_le_n, Nat.le_floor hn_le_bj⟩, hn.2.1⟩, hn.2.2⟩
    have hbi : ∑ n ∈ (Finset.range (M + 1)).biUnion blk, (1 : ℝ) / (n : ℝ) ≤
        ∑ j ∈ Finset.range (M + 1), ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) := by
      have : ∀ s : Finset ℕ, ∑ n ∈ s.biUnion blk, (1 : ℝ) / (n : ℝ) ≤
          ∑ j ∈ s, ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hi]
          have hui := Finset.sum_union_inter (s₁ := blk i) (s₂ := s.biUnion blk) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
          have hint : 0 ≤ ∑ n ∈ blk i ∩ s.biUnion blk, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith only [hui, hint, ih]
      exact this _
    have hper_j : ∀ j ∈ Finset.range (M + 1),
        ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) ≤
          (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) * (Real.log (a (j + 1)) - Real.log (a j)) := by
      intro j _
      have htail_j := hblock N₀ hN₀ (a j) (ha_ge_N₀ j)
      have hS_pos := gen_logOddSum_block_pos (ha_ge2 j)
      have hblk_eq : ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) =
          logOddProb (a j) (a j ^ taoAlpha) (fun n => ∀ k : ℕ, N₀ < (genSyrIter d k (n : ℤ)).natAbs) *
            logOddSum (a j) (a j ^ taoAlpha) := by
        unfold logOddProb blk; exact (div_mul_cancel₀ _ (ne_of_gt hS_pos)).symm
      rw [hblk_eq]
      have h4 : 4 ≤ a j := by
        have h4' : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
        exact le_trans h4' (ha_ge2 j)
      have h2aj : 2 * a j ≤ a j ^ taoAlpha := by
        have hpow : (2 : ℝ) ≤ a j ^ ((1 : ℝ) / 1000) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ a j ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) (ha_ge2 j) (by norm_num)
        have hsplit : a j ^ taoAlpha = a j * a j ^ ((1 : ℝ) / 1000) := by
          have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
          rw [hsum, Real.rpow_add (ha_pos j), Real.rpow_one]
        rw [hsplit]; nlinarith only [hpow, ha_pos j]
      have hS_le : logOddSum (a j) (a j ^ taoAlpha) ≤ Real.log (a (j + 1)) - Real.log (a j) := by
        have hup := (abs_le.mp (logOddSum_approx_sharp h4 h2aj)).2
        rw [ha_step j, Real.log_div (ne_of_gt (ha_pos (j + 1))) (ne_of_gt (ha_pos j))] at hup
        have hlog_diff : (1 / 2 : ℝ) ≤ Real.log (a (j + 1)) - Real.log (a j) := by
          rw [← Real.log_div (ne_of_gt (ha_pos (j + 1))) (ne_of_gt (ha_pos j)), ← ha_step j]
          have h2le : (2 : ℝ) ≤ a j ^ taoAlpha / a j := (le_div_iff₀ (ha_pos j)).mpr (by linarith only [h2aj])
          exact le_of_lt (lt_of_lt_of_le (by linarith only [log_two_gt_069]) (Real.log_le_log (by norm_num) h2le))
        have h1a : 1 / a j ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
        rw [ha_step j]; linarith only [hup, hlog_diff, h1a]
      exact le_trans (mul_le_mul_of_nonneg_right htail_j (le_of_lt hS_pos))
        (mul_le_mul_of_nonneg_left hS_le (by positivity))
    have hsum_blk := Finset.sum_le_sum hper_j
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Real.log (a j)) (M + 1)] at hsum_blk
    have htele_log : Real.log (a (M + 1)) - Real.log (a 0) ≤ taoAlpha * harmonicSum X := by
      have ha0_nn : 0 ≤ Real.log (a 0) := by simp only [a, pow_zero, Real.rpow_one]; exact le_of_lt hlogN₀_pos
      have htop : Real.log (a (M + 1)) ≤ taoAlpha * Real.log (X : ℝ) := by
        have h := Real.log_le_log (ha_pos (M + 1)) (le_of_lt haM1_lt_Xa)
        rwa [Real.log_rpow (Nat.cast_pos.mpr hX1)] at h
      have hmul := mul_le_mul_of_nonneg_left (hlog_le_harm X hX1) (le_of_lt taoAlpha_pos)
      linarith only [ha0_nn, htop, hmul]
    have hsum_cov := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)) hbi
    have hfin := le_trans (le_trans hsum_cov hsum_blk)
      (mul_le_mul_of_nonneg_left htele_log (by positivity : (0 : ℝ) ≤ C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))))
    have hrew : C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * (taoAlpha * harmonicSum X) =
        C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by dsimp only [C'']; ring
    linarith only [hsplit, hfin, hrew]
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨X₂, hX₂⟩ := (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) (harmonicSum N₀ / ε + 1)
  apply upperLogDensity_le_of_eventually
  refine ⟨max X₂ (N₀ + 1), fun X hX => ?_⟩
  have hX_gt : N₀ < X := by have := le_trans (le_max_right _ _) hX; omega
  have hHX_pos : 0 < harmonicSum X := harmonicSum_pos (by omega)
  have hdiv : logRatio A_bad X ≤ harmonicSum N₀ / harmonicSum X + C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    unfold logRatio
    have h1 := div_le_div_of_nonneg_right (hweight X hX_gt) (le_of_lt hHX_pos)
    rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hHX_pos)] at h1
  have hsmall : harmonicSum N₀ / harmonicSum X ≤ ε := by
    rw [div_le_iff₀ hHX_pos]
    have hbig : harmonicSum N₀ / ε < harmonicSum X := by linarith only [hX₂ X (le_trans (le_max_left _ _) hX)]
    linarith only [(div_lt_iff₀ hε).mp hbig]
  linarith only [hdiv, hsmall]

/-! ### 4B.5 Conditional `3`-Adic Mixing Log-to-Natural Upgrade & Full `HasNatDensityOne` Theorems -/

/-- **Dyadic Pushforward Bound for `3n + d` (`(d, 6) = 1`)** using `ndCondMeasure` oscillation,
reusing `gen_pushforward_fixed_S_to_weight`, `gen_pushMset_weighted_sum_le`, and `avg3_ndCondMeasure_le`. -/
private theorem gen_syr_pushforward_dyadic_bound {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {E : ℕ → Prop} {m n X : ℕ} {C η_osc : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hC : 0 ≤ C) (hX : 16 ≤ X) (hη : 0 ≤ η_osc)
    (hX_pow : 8 * (d.natAbs + 3) * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    (hstep : ∀ N ∈ dyadicOdd X, E N →
      |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      E (genSyrIter d n (N : ℤ)).natAbs)
    (hosc : ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      osc3 m n hmn (ndCondMeasure n S) ≤ η_osc) :
    (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * ((d.natAbs + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) +
      2 * η_osc +
      4 * ((3 ^ m : ℕ) : ℝ) *
        ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
            (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
          ndSumProb n S *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
  set D : ℕ := d.natAbs
  have hn1 : 1 ≤ n := le_trans hm hmn
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  set lam : ℝ := C * Real.sqrt (n : ℝ)
  set Smax : ℕ := ⌊2 * (n : ℝ) + lam⌋₊
  set goodS : Finset ℕ := (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  set stripCut : ℕ := X / 2 + D * 2 ^ Smax
  have hstrip_card : (((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ Smax := by
    have hsub : (dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut) ⊆ Finset.Ioc (X / 2) stripCut := fun N hN => by
      simp only [dyadicOdd, Finset.mem_filter, Finset.mem_Ioc] at hN ⊢; exact ⟨hN.1.1.1, hN.2⟩
    have hle := Finset.card_le_card hsub; rw [Nat.card_Ioc, show stripCut - X / 2 = D * 2 ^ Smax by omega] at hle
    exact_mod_cast hle
  have hsplit_card :
      (((dyadicOdd X).filter E).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N : ℕ => lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) +
        (((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card : ℝ) +
        ∑ S ∈ goodS,
          (((dyadicOdd X).filter (fun N : ℕ => E N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) := by
    have hnat : ((dyadicOdd X).filter E).card ≤
        ((dyadicOdd X).filter (fun N : ℕ => lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card +
        ((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card +
        ∑ S ∈ goodS,
          ((dyadicOdd X).filter (fun N : ℕ => E N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card := by
      have hdisj : Set.PairwiseDisjoint (goodS : Set ℕ)
          (fun S => (dyadicOdd X).filter (fun N : ℕ => E N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)) := by
        intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      rw [← Finset.card_biUnion hdisj]
      refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      intro N hN; simp only [Finset.mem_filter] at hN; rw [Finset.mem_union, Finset.mem_union]
      by_cases htyp : |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)| ≤ lam
      · by_cases hst : N ≤ stripCut
        · left; right; exact Finset.mem_filter.mpr ⟨hN.1, hst⟩
        · right; rw [Finset.mem_biUnion]
          have hle_Smax : (genSyrVals d n (N : ℤ)).sum ≤ Smax := Nat.le_floor (by linarith [(abs_le.mp htyp).2])
          exact ⟨(genSyrVals d n (N : ℤ)).sum, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htyp⟩,
            Finset.mem_filter.mpr ⟨hN.1, hN.2, by omega, rfl⟩⟩
      · left; left; exact Finset.mem_filter.mpr ⟨hN.1, lt_of_not_ge htyp⟩
    exact_mod_cast hnat
  have hS_bound : ∀ S ∈ goodS,
      (((dyadicOdd X).filter (fun N : ℕ => E N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
        ((X : ℝ) / 4) ≤
      2 * ndSumProb n S * η_osc +
      4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
    intro S hS
    have hS_cond : |(S : ℝ) - 2 * (n : ℝ)| ≤ lam := (Finset.mem_filter.mp hS).2
    have hS_le_Smax : S ≤ Smax := by have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1; omega
    set YS : ℝ := targetScale n S X
    have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
    by_cases hSlt : S < n
    · have hempty : (dyadicOdd X).filter (fun N : ℕ => E N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro N hN ⟨_, _, hsum⟩
        have hoddZ : Odd (N : ℤ) := by rcases (Finset.mem_filter.mp hN).2 with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
        have hpos := genSyrVals_pos hd (k := n) hoddZ
        have hge : (genSyrVals d n (N : ℤ)).length ≤ (genSyrVals d n (N : ℤ)).sum := by
          have : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := fun l => by
            induction l with | nil => intro _; simp | cons a r ih => intro hp; simp only [List.length_cons, List.sum_cons]; have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
          exact this _ hpos
        rw [genSyrVals_length] at hge; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      have h1 : 0 ≤ 2 * ndSumProb n S * η_osc := mul_nonneg (mul_nonneg (by norm_num) (ndSumProb_nonneg n S)) hη
      have h2 : 0 ≤ 4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
          ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter (fun M : ℕ => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) :=
        mul_nonneg (mul_nonneg (by positivity) (ndSumProb_nonneg n S)) (by positivity)
      linarith only [h1, h2]
    · have hSn : n ≤ S := by omega
      have h8D_2S' : 8 * (D + 3) * 2 ^ S ≤ X :=
        le_trans (Nat.mul_le_mul_left (8 * (D + 3)) (Nat.pow_le_pow_right (by decide) hS_le_Smax)) hX_pow
      have hD3_le_YS : 8 * ((D + 3 : ℕ) : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ YS := by
        unfold YS targetScale
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hR : 8 * ((D + 3 : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h8D_2S'
        nlinarith only [hR, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
      let Mset := genPushMset d n S X
      have hcard_W :
          (((dyadicOdd X).filter (fun N : ℕ => E N ∧ stripCut < N ∧ (genSyrVals d n (N : ℤ)).sum = S)).card : ℝ) /
            ((X : ℝ) / 4) ≤
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            ∑ M ∈ Mset.filter E, syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) :=
        gen_pushforward_fixed_S_to_weight hd hn1 hSn hS_le_Smax (by omega)
          (fun N hN hE hsum => hstep N hN hE (by rwa [hsum]))
      have hp_pos : 0 < ndSumProb n S := ndSumProb_pos hn1 hSn
      have hw_eq : ∀ Y : ZMod (3 ^ n), syrSumWeight n S Y = ndSumProb n S * ndCondMeasure n S Y := fun Y => by
        rw [← ndSumWeight_eq_syrSumWeight n S Y]; unfold ndCondMeasure
        exact (mul_div_cancel₀ _ (ne_of_gt hp_pos)).symm
      have hsplit_W :
          ∑ M ∈ Mset.filter E, syrSumWeight n S (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
            ndSumProb n S *
              (∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))) +
            ndSumProb n S *
              (∑ M ∈ Mset.filter E, |ndCondMeasure n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
                avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))|) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_le_sum; intro M _
        rw [hw_eq]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hp_pos)
        linarith only [le_abs_self (ndCondMeasure n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
          avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n))))]
      have hosc_term :
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (ndSumProb n S *
            ∑ M ∈ Mset.filter E, |ndCondMeasure n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
              avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))|) ≤
          2 * ndSumProb n S * η_osc := by
        have hM_le : (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            ∑ M ∈ Mset.filter E, |ndCondMeasure n S (invDModThreePow d n * (M : ZMod (3 ^ n))) -
              avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))| ≤
            2 * osc3 m n hmn (ndCondMeasure n S) :=
          gen_pushMset_weighted_sum_le hd (E_out := E) (n := n) (S := S) (X := X) (by omega) hD3_le_YS
            (fun Y => |ndCondMeasure n S Y - avg3 m n hmn (ndCondMeasure n S) Y|) (fun _ => abs_nonneg _)
        have hoscS := hosc S hS_cond
        have hmul := mul_le_mul_of_nonneg_left
          (le_trans hM_le (show 2 * osc3 m n hmn (ndCondMeasure n S) ≤ 2 * η_osc by linarith only [hoscS]))
          (le_of_lt hp_pos)
        linarith only [hmul]
      have havg_term :
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (ndSumProb n S *
            ∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n)))) ≤
          4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
            ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
        have hMsub : Mset.filter E ⊆
            (Finset.range (⌊2 * YS⌋₊ + 1)).filter (fun M : ℕ => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS) := by
          intro M hM; simp only [Mset, genPushMset, Finset.mem_filter, Finset.mem_range] at hM ⊢
          have hD3' : (D : ℝ) * ((3 ^ n : ℕ) : ℝ) ≤ YS := by
            have : (D : ℝ) ≤ ((D + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : D ≤ D + 3)
            nlinarith only [this, hD3_le_YS, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
          have hM2 : (M : ℝ) ≤ 2 * YS := by linarith only [hM.1.2.2.1, hD3']
          exact ⟨by have := Nat.le_floor hM2; omega, hM.2, hM.1.2.1, hM2⟩
        have hsum_le : ∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (invDModThreePow d n * (M : ZMod (3 ^ n))) ≤
            ((Mset.filter E).card : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ :=
          le_trans (Finset.sum_le_sum fun M _ => avg3_ndCondMeasure_le hm hmn hSn _)
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have h3split : ((3 ^ n : ℕ) : ℝ) = ((3 ^ (n - m) : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
          exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hmn] : 3 ^ n = 3 ^ (n - m) * 3 ^ m)
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ndSumProb n S)
        have hrew : (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ndSumProb n S * (((Mset.filter E).card : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹) =
            4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S * (((Mset.filter E).card : ℝ) / YS) := by
          rw [h3split]; field_simp [show ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 by positivity, ne_of_gt hYS_pos]
        have hcard_le : ((Mset.filter E).card : ℝ) / YS ≤
            (((Finset.range (⌊2 * YS⌋₊ + 1)).filter (fun M : ℕ => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hMsub) (le_of_lt hYS_pos)
        have hfinal := mul_le_mul_of_nonneg_left hcard_le (by positivity : (0 : ℝ) ≤ 4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S)
        linarith only [hmul, hrew, hfinal]
      have hmul_split := mul_le_mul_of_nonneg_left hsplit_W (by positivity : (0 : ℝ) ≤ 4 * ((3 ^ n : ℕ) : ℝ) / YS)
      rw [mul_add] at hmul_split
      linarith only [hcard_W, hmul_split, hosc_term, havg_term]
  have hsum_good := Finset.sum_le_sum hS_bound
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div] at hsum_good
  have hprob_sum_le1 : ∑ S ∈ goodS, ndSumProb n S ≤ 1 := sum_ndSumProb_le_one n goodS
  have hosc_tot : (2 * ∑ S ∈ goodS, ndSumProb n S) * η_osc ≤ 2 * η_osc := by
    have h1 := mul_le_mul_of_nonneg_left hprob_sum_le1 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right h1 hη
    linarith only [h2]
  have hrew_bulk : ∑ S ∈ goodS,
      4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) /
          targetScale n S X) =
      4 * ((3 ^ m : ℕ) : ℝ) * ∑ S ∈ goodS,
        ndSumProb n S *
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) /
            targetScale n S X) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
  rw [hrew_bulk] at hsum_good
  have hatyp := gen_syr_atypical_sum_count_le hd hn1 hC (X := X)
  have hdiv_split := div_le_div_of_nonneg_right hsplit_card (le_of_lt hX4_pos)
  rw [add_div, add_div] at hdiv_split
  have hdiv_atyp :
      (((dyadicOdd X).filter (fun N : ℕ => lam < |((genSyrVals d n (N : ℤ)).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) +
      (((dyadicOdd X).filter (fun N : ℕ => N ≤ stripCut)).card : ℝ) / ((X : ℝ) / 4) ≤
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hatyp (le_of_lt hX4_pos)
    have h2 := div_le_div_of_nonneg_right hstrip_card (le_of_lt hX4_pos)
    have hrew :
        (((X : ℝ) / 4) * (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
          (2 : ℝ) ^ Smax + 1) / ((X : ℝ) / 4) + ((D : ℝ) * (2 : ℝ) ^ Smax) / ((X : ℝ) / 4) =
        2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
          (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Smax + 4) / (X : ℝ) := by
      push_cast; field_simp [ne_of_gt hX_pos]; ring
    linarith only [h1, h2, hrew]
  dsimp only [lam] at hdiv_split hdiv_atyp ⊢
  linarith only [hdiv_split, hdiv_atyp, hsum_good, hosc_tot]

/-- **Master Log-to-Natural Density Upgrade for `3n + d` (`(d, 6) = 1`)**:
for every `ε > 0`, there exists `δ > 0` such that every odd `genSyrStep d`-invariant predicate `E`
with `upperLogDensity E < δ` has `upperNatDensity E < ε`! -/
private theorem gen_upperNatDensity_lt_of_upperLogDensity_lt {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E : ℕ → Prop,
        (∀ N : ℕ, E N → Odd N) →
        (∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E N → E (genSyrIter d n (N : ℤ)).natAbs) →
        upperLogDensity E < δ →
        upperNatDensity E < ε := by
  set D : ℕ := d.natAbs
  set C : ℝ := Real.sqrt (12 * (max 0 (Real.log (16 / ε)) + 1))
  have hC_sq : C ^ 2 = 12 * (max 0 (Real.log (16 / ε)) + 1) := Real.sq_sqrt (by positivity)
  have hC_ge3 : 3 ≤ C := by
    have h := Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ max 0 (Real.log (16 / ε)) := le_max_left _ _; linarith :
      (9 : ℝ) ≤ 12 * (max 0 (Real.log (16 / ε)) + 1))
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hC_nn : 0 ≤ C := by linarith only [hC_ge3]
  have hterm1 : 2 * Real.exp (-(C ^ 2 / 12)) < ε / 8 := by
    have hgt : Real.log (16 / ε) < C ^ 2 / 12 := by
      rw [hC_sq]; linarith only [le_max_right (0 : ℝ) (Real.log (16 / ε))]
    have hexp := Real.exp_lt_exp.mpr (by linarith only [hgt] : -(C ^ 2 / 12) < -Real.log (16 / ε))
    rw [Real.exp_neg (Real.log (16 / ε)), Real.exp_log (by positivity), inv_div] at hexp; linarith only [hexp]
  rcases syrCondMixing_unconditional 2 (by decide) C hC_nn with ⟨Cmix, hCmix_pos, Nmix, hmix⟩
  set m : ℕ := max 1 (⌈Real.sqrt (8 * Cmix / ε)⌉₊ + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hterm4 : 2 * (Cmix * (m : ℝ) ^ (-(2 : ℝ))) < ε / 4 := by
    have hm_gt : Real.sqrt (8 * Cmix / ε) < (m : ℝ) := by
      have h1 : ⌈Real.sqrt (8 * Cmix / ε)⌉₊ + 1 ≤ m := le_max_right _ _
      have h2 := Nat.le_ceil (Real.sqrt (8 * Cmix / ε))
      have h3 : ((⌈Real.sqrt (8 * Cmix / ε)⌉₊ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
      linarith only [h2, h3]
    have hm_sq : 8 * Cmix / ε < (m : ℝ) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 * Cmix / ε)]) hm_gt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hrpow : (m : ℝ) ^ (-(2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hm_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, show 2 * (Cmix / (m : ℝ) ^ 2) = (2 * Cmix) / (m : ℝ) ^ 2 by ring,
      div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hε).mp hm_sq]
  set δ : ℝ := ε / (320 * ((3 ^ m : ℕ) : ℝ) * (45 * C + 18))
  refine ⟨δ, by positivity, fun E hE_odd hE_step hlog_lt => ?_⟩
  obtain ⟨X₂, hX₂⟩ := eventually_logRatio_lt_of_upperLogDensity_lt hlog_lt
  rcases syr_scale_average_le_logRatio hC_nn (max Nmix m) (8 * (D + 3)) (by omega) with ⟨X₁, hX₁16, hL33⟩
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set Ltail : ℝ := 100 * (max 0 (Real.log (32 / ε)) + 1) ^ 2
  set X₃ : ℕ := max (⌈Real.exp (Ltail * Real.log 2)⌉₊ + 1) (⌈((64 * ((D + 2 : ℕ) : ℝ)) / ε) ^ 2⌉₊ + 1)
  set X₀ : ℕ := max (max X₁ X₂) X₃
  have hdyad_bound : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter E).card : ℝ) ≤ (3 * ε / 16) * (X : ℝ) := by
    intro X hX
    have hX_X1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX_X2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_X3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hX16 : 16 ≤ X := le_trans hX₁16 hX_X1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
    set L : ℝ := Real.log (X : ℝ) / Real.log 2
    set n₁ : ℕ := ⌊L / 20⌋₊
    set n₂ : ℕ := ⌊L / 5⌋₊
    rcases hL33 X hX_X1 with ⟨hn1_max, _, hn1_le_n2, _, hpow_b, _, havg_le⟩
    change max Nmix m ≤ n₁ at hn1_max; change n₁ ≤ n₂ at hn1_le_n2
    have hn1_Nmix : Nmix ≤ n₁ := le_trans (le_max_left _ _) hn1_max
    have hn1_m : m ≤ n₁ := le_trans (le_max_right _ _) hn1_max
    have hL_ge_tail : Ltail ≤ L := by
      have h1 : ⌈Real.exp (Ltail * Real.log 2)⌉₊ ≤ X := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hX_X3)
      have h3 := Real.log_le_log (Real.exp_pos _) (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1))
      rw [Real.log_exp] at h3; exact (le_div_iff₀ hlog2_pos).mpr h3
    have hL_ge_100 : 100 ≤ L := by
      have h0 : (0 : ℝ) ≤ max 0 (Real.log (32 / ε)) := le_max_left _ _
      have h1 : (100 : ℝ) ≤ Ltail := by dsimp only [Ltail]; nlinarith only [h0]
      linarith only [h1, hL_ge_tail]
    have hterm2 : 2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < ε / 16 := by
      have hn1_ge : L / 25 ≤ (n₁ : ℝ) := by linarith only [Nat.lt_floor_add_one (L / 20), hL_ge_100]
      have hsqrt_L : 10 * (max 0 (Real.log (32 / ε)) + 1) ≤ Real.sqrt L := by
        have hsq : (10 * (max 0 (Real.log (32 / ε)) + 1)) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hL_ge_100])]; dsimp only [Ltail] at hL_ge_tail; nlinarith only [hL_ge_tail]
        nlinarith only [hsq, show 0 ≤ 10 * (max 0 (Real.log (32 / ε)) + 1) by positivity, Real.sqrt_nonneg L]
      have hsqrt_n1 : Real.sqrt L / 5 ≤ Real.sqrt (n₁ : ℝ) := by
        have h := Real.sqrt_le_sqrt hn1_ge
        rwa [Real.sqrt_div (by linarith only [hL_ge_100]), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
      have hgt : Real.log (32 / ε) < C * Real.sqrt (n₁ : ℝ) / 6 := by
        have h3mul := mul_le_mul_of_nonneg_right hC_ge3 (Real.sqrt_nonneg (n₁ : ℝ))
        linarith only [le_max_right (0 : ℝ) (Real.log (32 / ε)), hsqrt_L, hsqrt_n1, h3mul]
      have hexp := Real.exp_lt_exp.mpr (by linarith only [hgt] : -(C * Real.sqrt (n₁ : ℝ) / 6) < -Real.log (32 / ε))
      rw [Real.exp_neg (Real.log (32 / ε)), Real.exp_log (by positivity), inv_div] at hexp; linarith only [hexp]
    have hterm3 : (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) < ε / 16 := by
      have h2le : (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ ≤ Real.sqrt (X : ℝ) := by
        have hfl := Nat.floor_le (by linarith only [hL_ge_100] : (0 : ℝ) ≤ (9 / 20 : ℝ) * L)
        have hpow_exp : (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ = Real.exp ((⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) * Real.log 2) := by
          rw [mul_comm (⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
        have hsqrt_exp : Real.sqrt (X : ℝ) = Real.exp ((L / 2) * Real.log 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1; dsimp only [L]; field_simp [ne_of_gt hlog2_pos]
        rw [hpow_exp, hsqrt_exp]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hfl, hL_ge_100]) (le_of_lt hlog2_pos))
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
      have hnum : 4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4 ≤ 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) := by
        have hD12 : ((D + 2 : ℕ) : ℝ) = ((D + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        nlinarith only [h2le, hsqrt_ge1, hD12, show (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) by positivity]
      have hsqrt_big : 64 * ((D + 2 : ℕ) : ℝ) / ε < Real.sqrt (X : ℝ) := by
        have h1 : ⌈((64 * ((D + 2 : ℕ) : ℝ)) / ε) ^ 2⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX_X3
        have h2 : (64 * ((D + 2 : ℕ) : ℝ) / ε) ^ 2 < (X : ℝ) := by
          have hceil := Nat.le_ceil ((64 * ((D + 2 : ℕ) : ℝ) / ε) ^ 2)
          have hcast : ((⌈((64 * ((D + 2 : ℕ) : ℝ)) / ε) ^ 2⌉₊ : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast h1
          linarith only [hceil, hcast]
        have hsq : (64 * ((D + 2 : ℕ) : ℝ) / ε) ^ 2 < (Real.sqrt (X : ℝ)) ^ 2 := by rwa [Real.sq_sqrt (le_of_lt hX_pos)]
        nlinarith only [hsq, show 0 ≤ 64 * ((D + 2 : ℕ) : ℝ) / ε by positivity, Real.sqrt_nonneg (X : ℝ)]
      have hdiv_le : (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) ≤
          4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
        have h2 : 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) / (X : ℝ) = 4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) := by
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
          calc 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) / (X : ℝ)
              = 4 * ((D + 2 : ℕ) : ℝ) * Real.sqrt (X : ℝ) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by rw [hsq]
            _ = 4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) := by field_simp [ne_of_gt (Real.sqrt_pos.mpr hX_pos)]
        linarith only [h1, h2]
      have hlt_eps : 4 * ((D + 2 : ℕ) : ℝ) / Real.sqrt (X : ℝ) < ε / 16 := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hX_pos) (by norm_num)]
        linarith only [(div_lt_iff₀ hε).mp hsqrt_big]
      linarith only [hdiv_le, hlt_eps]
    have hper_n : ∀ n ∈ Finset.Icc n₁ n₂,
        (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
          (ε / 8 + ε / 16 + ε / 16 + ε / 4) +
          4 * ((3 ^ m : ℕ) : ℝ) *
            ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
              ndSumProb n S *
                ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                    (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                      (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
      intro n hn
      have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
      have hmn : m ≤ n := le_trans hn1_m hn_lo
      have hn_Nmix : Nmix ≤ n := le_trans hn1_Nmix hn_lo
      rcases hpow_b n hn with ⟨_, hBpow, hSm_le⟩
      have h8D_pow : 8 * (D + 3) * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X := by
        have h1 : 8 * (D + 3) * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ =
            2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ * (8 * (D + 3)) := by ring
        omega
      have hL32 := gen_syr_pushforward_dyadic_bound hd (E := E) hm1 hmn hC_nn hX16
        (by positivity : 0 ≤ Cmix * (m : ℝ) ^ (-(2 : ℝ))) h8D_pow
        (fun N _ hEN _ => hE_step n (le_trans hm1 hmn) N hEN)
        (fun S hS_cond => hmix n hn_Nmix m hmn hm1 S hS_cond)
      have h2_le : 2 * Real.exp (-(C * Real.sqrt (n : ℝ) / 6)) ≤ 2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_lo); nlinarith only [hC_nn, hs])) (by norm_num)
      have h3_le : (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
          (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hX_pos)
        have hp : (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ :=
          pow_le_pow_right₀ (by norm_num) hSm_le
        nlinarith only [hp, show (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) by positivity]
      linarith only [hL32, hterm1, hterm2, hterm3, hterm4, h2_le, h3_le]
    have hsum_n := Finset.sum_le_sum hper_n
    rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul] at hsum_n
    have hspan_pos : (0 : ℝ) < ((n₂ + 1 - n₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₂ + 1 - n₁)
    have hdiv_n := div_le_div_of_nonneg_right hsum_n (le_of_lt hspan_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hspan_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hspan_pos),
      mul_div_assoc, show n₂ + 1 - n₁ = n₂ - n₁ + 1 by omega] at hdiv_n
    have havgE := havg_le E
    have hlogE : logRatio E X < δ := hX₂ X hX_X2
    have hterm5 : 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * logRatio E X) < ε / 4 := by
      have h1 : 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * logRatio E X) <
          4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * δ) := by
        nlinarith only [hlogE, show 0 < 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18)) by positivity]
      have h2 : 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * δ) = ε / 4 := by
        dsimp only [δ]; field_simp [show ((3 ^ m : ℕ) : ℝ) ≠ 0 by positivity, show 45 * C + 18 ≠ 0 by positivity]; ring
      linarith only [h1, h2]
    have havg_mul := mul_le_mul_of_nonneg_left havgE (by positivity : (0 : ℝ) ≤ 4 * ((3 ^ m : ℕ) : ℝ))
    have hdyad_le : (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤ 3 * ε / 4 := by
      linarith only [hdiv_n, havg_mul, hterm5]
    have hflt_eq : (dyadicOdd X).filter E = (Finset.Ioc (X / 2) X).filter E := by
      ext N; simp only [dyadicOdd, Finset.mem_filter]
      exact ⟨fun ⟨⟨hI, _⟩, hE⟩ => ⟨hI, hE⟩, fun ⟨hI, hE⟩ => ⟨⟨hI, hE_odd N hE⟩, hE⟩⟩
    rw [hflt_eq, div_le_iff₀ hX4_pos] at hdyad_le
    linarith only [hdyad_le]
  have hup := upperNatDensity_le_of_dyadic_Ioc (A := E) (η := 3 * ε / 16) (by positivity) ⟨X₀, hdyad_bound⟩
  linarith only [hup, hε]

/-- **Natural-Density Cutoff Theorem for EVERY `3n + d` with `Nat.Coprime d.natAbs 6`**:
for every `ε > 0`, there exists `N₀ : ℕ` such that the upper natural density of integers whose
`3n + d` orbit stays strictly above `N₀` in absolute value is `< ε`. -/
theorem gen_collatz_tao_cutoff_natural_density {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, upperNatDensity (fun n : ℕ => ∀ k : ℕ, N₀ < (genCollatzIter d k (n : ℤ)).natAbs) < ε := by
  obtain ⟨δ, hδ_pos, hupgrade⟩ := gen_upperNatDensity_lt_of_upperLogDensity_lt hd (ε := ε / 2) (by linarith)
  obtain ⟨C, hC_pos, N₁, h17⟩ := gen_tao_theorem_1_7 hd
  set B : ℝ := (C / δ + 1) ^ (5 : ℕ)
  set N₀ : ℕ := max (max N₁ d.natAbs) (⌈Real.exp B⌉₊ + 2)
  have hN₀_N1 : N₁ ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN₀_D : d.natAbs ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN₀_gt : Real.exp B < (N₀ : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp B)
    have h2 : (⌈Real.exp B⌉₊ : ℝ) + 2 ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right (max N₁ d.natAbs) _
    linarith only [h1, h2]
  have hlog_gt : B < Real.log (N₀ : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos B) hN₀_gt; rwa [Real.log_exp] at h
  have hC_lt_δ : C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) < δ := by
    have hB_pos : 0 < B := by positivity
    have hrpow := Real.rpow_le_rpow_of_nonpos hB_pos (le_of_lt hlog_gt) (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    have hBeval : B ^ (-(1 / 5 : ℝ)) = (C / δ + 1)⁻¹ := by
      dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; rw [Real.rpow_neg_one]
    have hinv : (C / δ + 1)⁻¹ < δ / C := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have hrew : (δ / C) * (C / δ + 1) = 1 + δ / C := by field_simp [ne_of_gt hC_pos, ne_of_gt hδ_pos]
      rw [hrew]; linarith only [div_pos hδ_pos hC_pos]
    rw [hBeval] at hrpow
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hrpow hinv) hC_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hC_pos)] at hmul
  let E_odd : ℕ → Prop := fun n => Odd n ∧ ∀ k : ℕ, N₀ < (genSyrIter d k (n : ℤ)).natAbs
  have hlog_E : upperLogDensity E_odd < δ := lt_of_le_of_lt (h17 N₀ hN₀_N1) hC_lt_δ
  have hE_inv : ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E_odd N → E_odd (genSyrIter d n (N : ℤ)).natAbs := by
    intro n hn N ⟨hN_odd, hN_stay⟩
    have hstay_D : ∀ j ≤ n, 0 < genSyrIter d j (N : ℤ) ∧ Odd (genSyrIter d j (N : ℤ)) := by
      intro j; induction j with
      | zero =>
        intro _; rw [genSyrIter_zero]
        have hN_gt := hN_stay 0; rw [genSyrIter_zero, Int.natAbs_natCast] at hN_gt
        refine ⟨by exact_mod_cast (by omega : 0 < N), ?_⟩
        rcases hN_odd with ⟨r, rfl⟩; exact ⟨(r : ℤ), by push_cast; ring⟩
      | succ j ih =>
        intro hjn
        have ⟨hpos_j, _⟩ := ih (by omega)
        have hgt_j := hN_stay j
        have hgt_D : (d.natAbs : ℤ) < genSyrIter d j (N : ℤ) := by omega
        rw [genSyrIter_succ']
        exact ⟨genSyrStep_pos_of_gt_natAbs hgt_D, genSyrStep_odd hd _⟩
    have ⟨hpos_n, hodd_n⟩ := hstay_D n le_rfl
    have heqZ : ((genSyrIter d n (N : ℤ)).natAbs : ℤ) = genSyrIter d n (N : ℤ) := Int.natAbs_of_nonneg (le_of_lt hpos_n)
    refine ⟨by rw [Nat.odd_iff]; rcases hodd_n with ⟨r, hr⟩; omega, fun k => ?_⟩
    rw [heqZ, ← genSyrIter_add]; exact hN_stay (k + n)
  have hnat_odd : upperNatDensity E_odd < ε / 2 := hupgrade E_odd (fun _ h => h.1) hE_inv hlog_E
  -- Lift from odd `genSyrIter` to all `ℕ` under `genCollatzIter` via `stripTwos`.
  have hstrip_iter : ∀ n : ℕ, genCollatzIter d (twoVal n) (n : ℤ) = (stripTwos n : ℤ) := by
    intro n
    have hdiv : ∀ (a m : ℕ), genCollatzIter d a ((2 ^ a * m : ℕ) : ℤ) = (m : ℤ) := fun a => by
      induction a with
      | zero => intro m; simp
      | succ a ih =>
        intro m; rw [genCollatzIter_succ]
        have hev : (((2 ^ (a + 1) * m : ℕ) : ℤ)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        have hstep : genCollatzStep d (((2 ^ (a + 1) * m : ℕ) : ℤ)) = ((2 ^ a * m : ℕ) : ℤ) := by
          unfold genCollatzStep; simp only [hev, ↓reduceIte]
          rw [pow_succ', mul_assoc]; push_cast; exact Int.mul_ediv_cancel_left _ (by norm_num)
        rw [hstep, ih m]
    have h1 := hdiv (twoVal n) (stripTwos n); rwa [twoVal_mul_stripTwos n] at h1
  have hlift : upperNatDensity (fun n : ℕ => ∀ k : ℕ, N₀ < (genCollatzIter d k (n : ℤ)).natAbs) ≤
      2 * upperNatDensity E_odd := by
    apply upperNatDensity_le_two_mul_of_stripTwos
    intro n hn1 hall
    have hst_odd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
    have hst_oddZ : Odd (stripTwos n : ℤ) := by rcases hst_odd with ⟨r, hr⟩; exact ⟨(r : ℤ), by exact_mod_cast hr⟩
    refine ⟨hst_odd, fun k => ?_⟩
    rcases exists_genCollatzIter_eq_genSyrIter hd k hst_oddZ with ⟨t, ht⟩
    rw [← ht, ← hstrip_iter n, ← genCollatzIter_add]
    exact hall (t + twoVal n)
  exact ⟨N₀, by linarith only [hlift, hnat_odd]⟩

/-- **Full Coprime-to-`6` `3n + d` Extension of Tao (2019/2022) Theorem 1.1 & Remark 1.16**:
for EVERY `d : ℤ` with `Nat.Coprime d.natAbs 6` (covering `3n + 1`, `3n - 1`, `3n + 5`, `3n - 5`,
`3n + 7`, etc.) and EVERY diverging function `f : ℕ → ℝ` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
almost all positive integers in **natural density** drop below `f n` in absolute value:
`HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, ((genCollatzIter d k (n : ℤ)).natAbs : ℝ) < f n)`! -/
theorem gen_collatz_tao_natDensityOne {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, ((genCollatzIter d k (n : ℤ)).natAbs : ℝ) < f n) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨N₀, hN₀⟩ := gen_collatz_tao_cutoff_natural_density hd hε
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hf ((N₀ + 1 : ℕ) : ℝ)
  have hmono : upperNatDensity (fun n : ℕ => ¬ ∃ k : ℕ, ((genCollatzIter d k (n : ℤ)).natAbs : ℝ) < f n) ≤
      upperNatDensity (fun n : ℕ => ∀ k : ℕ, N₀ < (genCollatzIter d k (n : ℤ)).natAbs) := by
    apply upperNatDensity_mono_eventually (N₀ := M)
    intro n hn hnot k
    push Not at hnot
    have h1 : ((N₀ + 1 : ℕ) : ℝ) ≤ ((genCollatzIter d k (n : ℤ)).natAbs : ℝ) := le_trans (hM n hn) (hnot k)
    have hnat : N₀ + 1 ≤ (genCollatzIter d k (n : ℤ)).natAbs := by exact_mod_cast h1
    omega
  linarith only [hmono, hN₀]

/-- **Tao Remark 1.16 in Natural Density for `3n - 1` on `ℕ_{>0}`**:
for every diverging `f : ℕ → ℝ`, almost all `n : ℕ` in natural density have a `3n - 1` iterate
with `|(genCollatzIter (-1) k n)| < f n`. -/
theorem three_n_minus_one_natDensityOne
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, ((genCollatzIter (-1) k (n : ℤ)).natAbs : ℝ) < f n) :=
  gen_collatz_tao_natDensityOne (d := -1) (by decide) f hf

/-- **Tao Remark 1.16 in Natural Density for Standard `3n + 1` on Negative Integers `ℤ_{<0}`**:
for every diverging `f : ℕ → ℝ`, almost all `n : ℕ` in natural density have a `collatzIterInt`
iterate of `-n` with `|(collatzIterInt k (-n))| < f n`. -/
theorem collatz_negative_integers_natDensityOne
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, ((collatzIterInt k (-(n : ℤ))).natAbs : ℝ) < f n) := by
  have h := three_n_minus_one_natDensityOne f hf
  have heq : (fun n : ℕ => ∃ k : ℕ, ((collatzIterInt k (-(n : ℤ))).natAbs : ℝ) < f n) =
      (fun n : ℕ => ∃ k : ℕ, ((genCollatzIter (-1) k (n : ℤ)).natAbs : ℝ) < f n) := by
    funext n; apply propext
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · rwa [genCollatzIter_neg_one, Int.natAbs_neg]
    · rwa [genCollatzIter_neg_one, Int.natAbs_neg] at hk
  rwa [heq]

/-- **Full `ℤ` Two-Sided Tao Remark 1.16 in Natural Density (`±n` Simultaneously)**:
for every diverging `f : ℕ → ℝ`, almost all `n : ℕ` in natural density simultaneously drop below
`f n` in absolute value for BOTH `+n` and `-n` under the standard `3n + 1` integer Collatz map
`collatzIterInt`! -/
theorem collatz_all_integers_natDensityOne
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      (∃ k : ℕ, ((collatzIterInt k (n : ℤ)).natAbs : ℝ) < f n) ∧
      (∃ k : ℕ, ((collatzIterInt k (-(n : ℤ))).natAbs : ℝ) < f n)) := by
  have hpos : HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, ((collatzIterInt k (n : ℤ)).natAbs : ℝ) < f n) := by
    have h1 := tao_remark_1_16_natural_density_iter f hf
    have heq : (fun n : ℕ => ∃ k : ℕ, ((collatzIterInt k (n : ℤ)).natAbs : ℝ) < f n) =
        (fun n : ℕ => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
      funext n; apply propext
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · rwa [collatzIterInt_ofNat, Int.natAbs_natCast] at hk
      · rwa [collatzIterInt_ofNat, Int.natAbs_natCast]
    rwa [heq]
  have hneg := collatz_negative_integers_natDensityOne f hf
  rw [hasNatDensityOne_iff_compl_zero] at hpos hneg ⊢
  refine hasNatDensityZero_mono (hasNatDensityZero_or hpos hneg) fun n _ hnot => ?_
  by_cases hp : ∃ k : ℕ, ((collatzIterInt k (n : ℤ)).natAbs : ℝ) < f n
  · exact Or.inr fun hn => hnot ⟨hp, hn⟩
  · exact Or.inl hp

end Part4BTaoNatDensityFor3nPlusD

end
