module

public import Collatz.SturmianCycles
public import Collatz.BernsteinTwoAdic
public import Collatz.RecordRhinAndPostPNTCycles
public import Collatz.DeepCycleBound
public import Collatz.Density

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Halbeisen–Hungerbühler (1997) Exact Optimal Combinatorial Cycle Bounds & Generalized `q n + 1` Maps

This module establishes two completely unconditional, elementary `Finset`-only pillars
using strictly standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`):

## Part 1 — Halbeisen–Hungerbühler (1997) Exact Optimal Combinatorial Cycle Bounds
For every base `q ≥ 1` (specializing to `q = 3` for Collatz and `q = 5` for `5n + 1`) and every
parameters `0 < k < S`:
1. **Universal `Δ`-Extremum Theorem (`qHH_exists_shift_le`, `qHH_exists_shift_ge`)**:
   For ANY monotone quasi-periodic exponent sequence `A : ℕ → ℕ` (`A (j + k) = A j + S`),
   maximizing/minimizing the periodic height deviation `Δ(i) = k * A_i - i * S` yields cyclic
   shifts satisfying `A(i_max + j) - A(i_max) ≤ ⌊j * S / k⌋` and
   `⌈j * S / k⌉ ≤ A(i_min + j) - A(i_min)` **simultaneously for all `j < k`**, proving
   - `min_i W_i(A) ≤ qHHUpperNum q S k := ∑_{j < k} q^{k-1-j} * 2^{⌊j S / k⌋}`,
   - `qHHLowerNum q S k := ∑_{j < k} q^{k-1-j} * 2^{⌈j S / k⌉} ≤ max_i W_i(A)`,
   with exact characterization of equality (Sturmian floor / ceiling words).
2. **`1`-Cycle Extremality (`oneCycle_min_numerator`, `oneCycle_max_numerator`)**:
   Across all odd-starting words `0 = A_0 < A_1 < ... < A_{k-1} < S`, `cycleSum k A` is uniquely
   minimized by the Steiner `1`-cycle word `1^k 0^{S-k}` (`3^k - 2^k`) and uniquely maximized by
   `1 0^{S-k} 1^{k-1}`.
3. **Exact Realization & Sharpness on `ℤ_{(2)}` Rational Cycles (`BernsteinTwoAdic`)**:
   - `halbeisen_hungerbuhler_rational_cycle_bounds`: sharpest upper bound on `q_min` and lower
     bound on `q_max` across ALL `2`-local rational `compStepQ`-cycles of parameters `(k, S)`.
   - `halbeisen_hungerbuhler_sturmian_exact_tightness`: exact attainment of BOTH `hhUpperNum S k`
     (minimum over all shifts) and `hhLowerNum S k` (maximum over all odd shifts) on the Sturmian
     rational cycle `rationalCyclePoint (sturmWord S k)`.
4. **Strict Upgrade on Positive Integer Collatz Cycles & Record Diophantine Links**:
   - `halbeisen_hungerbuhler_syracuse_cycle_bounds`: combining `SturmianCycles.no_nontrivial_sturmian_cycle`
     upgrades BOTH bounds to **strict inequalities** on every nontrivial positive odd Syracuse cycle:
     `(2^S - 3^k) * syrCycleMin n₀ k < hhUpperNum S k` and
     `hhLowerNum S k < (2^S - 3^k) * syrCycleMax n₀ k`.
   - `hhUpperNum_le_eliahou_closed_form`: derives Eliahou's closed-form bound
     `hhUpperNum S k / (2^S - 3^k) ≤ 1 / (2^(S/k) - 3)` directly from `M_HH(S, k)`.
   - `halbeisen_hungerbuhler_deep_cycle_bound`: `917505 * (2^S - 3^k) < hhUpperNum S k`
     (via `Collatz/DeepCycleBound.lean`).
   - `halbeisen_hungerbuhler_rhin_739_upper_bound`: links `M_HH(S, k)` to our record `κ = 7.39`
     measure (`Collatz/RecordRhinAndPostPNTCycles.lean`), proving
     `hhUpperNum S k / (2^S - 3^k) ≤ C * k^(839/100)` for all `1 ≤ k, 1 ≤ S` with `3^k < 2^S`.

## Part 2 — Generalized `q n + 1` Maps (`q ≥ 5` Odd, Especially `5n + 1`)
1. **Multi-Cycle Phenomenon for `5n + 1` (`five_n_plus_one_two_distinct_nontrivial_cycles_same_params`)**:
   Pure-kernel `rfl`/`decide` verification of THREE pairwise-disjoint positive cycles of `5n + 1`:
   `{1, 3}` (`(k, S) = (2, 5)`) and TWO DISTINCT nontrivial cycles `{13, 33, 83}` and `{17, 43, 27}`
   sharing the **exact same `(k, S) = (3, 7)`** (`2^7 - 5^3 = 3`, `39 < 51 < 61 = qHHUpperNum 5 7 3`).
2. **Unconditional Power-Saving Almost-All-Escape (`∀ q ≥ 5` Odd)**:
   - Terras's exact `2`-adic parity-vector bijection holds for EVERY odd `q` (`qCompParityVec_bijective`),
     giving exact binomial distribution `card {r : Fin (2^T) | qCompOddCount q T r = m} = choose T m`.
   - `qComp_power_saving_escape_general`: for EVERY odd `q ≥ 5` and EVERY
     `0 < δ < Real.log q / (2 * Real.log 2) - 1`, there exist `C, η > 0` such that
     `#{n ∈ Icc 1 X | ∀ t ≤ ⌊2 log X⌋₊, qCompIter q t n < n^(1 + δ)} ≤ C * X^(1 - η)`.
   - `qComp_power_saving_escape_explicit_eleven_tenths` & `qComp_escape_hasNatDensityOne`:
     explicit uniform bound `≤ 1024 * X^(999/1000)` past `n^(11/10)` for ALL odd `q ≥ 5`
     (especially `5n + 1`), plus `HasNatDensityOne`.
3. **Formal `q`-Adic Tao Singularity Barrier (`∀ q ≥ 5` Odd vs Unique Non-Singularity of `q = 3`)**:
   - `qSyrIter_zmod_eq_qTaoWordResidue`: `(qSyrIter q r N : ZMod (q^r))` depends ONLY on the
     `r`-step valuation word `v`, independently of `N`.
   - `q_adic_tao_singularity_density_zero` & `q_adic_tao_pushforward_asymptotically_singular`:
     for EVERY odd `q ≥ 5` and EVERY `ε > 0` with `2 + ε < Real.log q / Real.log 2` (e.g., `ε = 1/10`
     for `5n + 1`), the set `E = qTaoReachableSet q r ⌊(2 + ε) r⌋₊ ⊆ ZMod (q^r)` has exponentially
     vanishing `q`-adic density `≤ (2^(2+ε) / q)^r → 0` while capturing `1 - C * θ^r → 1` of all
     odd `2`-adic residues — proving that Tao's `q`-adic pushforward measure is asymptotically
     singular (total variation distance `→ 1` from uniform on `ZMod (q^r)`).
   - `three_unique_odd_nonsingular_tao_threshold`: proves `q = 3` is the UNIQUE odd integer
     `q ≥ 3` with `q < 4`, contrasting `(4/3)^r / (2r+1) ≤ choose (2r) r / 3^r → ∞` against
     `choose (2r) r / q^r ≤ (4/5)^r → 0` for every odd `q ≥ 5`.
-/

@[expose] public section

/-!
## Part 1. Halbeisen–Hungerbühler (1997) Exact Optimal Combinatorial Cycle Bounds
-/

section HalbeisenHungerbuhler

/-- General base-`q` cycle numerator `W_q(A) = ∑_{j < k} q^(k - 1 - j) * 2^(A j)`. -/
def qCycleSum (q k : ℕ) (A : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * 2 ^ (A j)

/-- Halbeisen–Hungerbühler upper-bound numerator `M_q(S, k) = ∑_{j < k} q^(k - 1 - j) * 2^(⌊j*S/k⌋)`
for general base `q` (attained by the floor-Sturmian word). -/
def qHHUpperNum (q S k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * 2 ^ ((j * S) / k)

/-- Halbeisen–Hungerbühler lower-bound numerator `m_q(S, k) = ∑_{j < k} q^(k - 1 - j) * 2^(⌈j*S/k⌉)`
for general base `q` (attained by the ceiling-Sturmian word). -/
def qHHLowerNum (q S k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * 2 ^ ((j * S + k - 1) / k)

/-- Collatz (`q = 3`) Halbeisen–Hungerbühler upper-bound numerator `M_HH(S, k)`. -/
def hhUpperNum (S k : ℕ) : ℕ := qHHUpperNum 3 S k

/-- Collatz (`q = 3`) Halbeisen–Hungerbühler lower-bound numerator `m_HH(S, k)`. -/
def hhLowerNum (S k : ℕ) : ℕ := qHHLowerNum 3 S k

theorem qCycleSum_three_eq_cycleSum (k : ℕ) (A : ℕ → ℕ) :
    qCycleSum 3 k A = cycleSum k A := rfl

private theorem iter_mod_period {α : Type*} (f : α → α) {x : α} {p : ℕ}
    (_hp : 0 < p) (hper : (f^[p]) x = x) (k : ℕ) :
    (f^[k]) x = (f^[k % p]) x := by
  have hmul : ∀ q : ℕ, (f^[q * p]) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper]
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [Nat.mul_comm, Function.iterate_add_apply, hmul (k / p)]

private theorem quasiPeriodic_eq_mod_add_div {k S : ℕ} {A : ℕ → ℕ}
    (_hk : 0 < k) (hqper : ∀ j, A (j + k) = A j + S) (m : ℕ) :
    A m = A (m % k) + (m / k) * S := by
  have hmul : ∀ t r : ℕ, A (r + t * k) = A r + t * S := by
    intro t
    induction t with
    | zero => intro r; simp
    | succ t ih =>
      intro r
      rw [show r + (t + 1) * k = (r + t * k) + k by ring, hqper, ih r]
      ring
  have hdm : m % k + (m / k) * k = m := by
    rw [add_comm, mul_comm]; exact Nat.div_add_mod m k
  conv_lhs => rw [← hdm]
  exact hmul (m / k) (m % k)

private theorem delta_periodic {k S : ℕ} {A : ℕ → ℕ}
    (hk : 0 < k) (hqper : ∀ j, A (j + k) = A j + S) (m : ℕ) :
    (k : ℤ) * (A m : ℤ) - (m : ℤ) * (S : ℤ) =
      (k : ℤ) * (A (m % k) : ℤ) - ((m % k : ℕ) : ℤ) * (S : ℤ) := by
  have hA := quasiPeriodic_eq_mod_add_div hk hqper m
  have hdm : m = m % k + (m / k) * k := by
    rw [add_comm, mul_comm]; exact (Nat.div_add_mod m k).symm
  rw [hA]
  conv_lhs => rhs; rw [hdm]
  push_cast; ring

private theorem sum_eq_iff_of_le {k : ℕ} {f g : ℕ → ℕ}
    (hle : ∀ j < k, f j ≤ g j) :
    (∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.range k, g j) ↔ ∀ j < k, f j = g j := by
  constructor
  · intro heq j hj
    by_contra hne
    have hlt : f j < g j := lt_of_le_of_ne (hle j hj) hne
    have hsum_lt : ∑ i ∈ Finset.range k, f i < ∑ i ∈ Finset.range k, g i :=
      Finset.sum_lt_sum (fun i hi => hle i (Finset.mem_range.mp hi))
        ⟨j, Finset.mem_range.mpr hj, hlt⟩
    omega
  · intro hall
    exact Finset.sum_congr rfl fun j hj => hall j (Finset.mem_range.mp hj)

/-- **Universal Halbeisen–Hungerbühler Min-Upper-Bound Theorem (General Base `q ≥ 1`)**:
for any monotone quasi-periodic exponent sequence `A` (`A (j + k) = A j + S`), maximizing the
periodic height deviation `Δ(i) = k * A_i - i * S` gives a cyclic shift `i < k` where
`A (i + j) - A i ≤ ⌊j * S / k⌋` holds **simultaneously for all `j < k`**, yielding
`qCycleSum q k (fun j => A (i + j) - A i) ≤ qHHUpperNum q S k` (with equality iff the shift
coincides with the floor-Sturmian word `j ↦ ⌊j * S / k⌋`). -/
theorem qHH_exists_shift_le {q k S : ℕ} (hq : 1 ≤ q) (hk : 0 < k) {A : ℕ → ℕ}
    (hmono : Monotone A) (hqper : ∀ j, A (j + k) = A j + S) :
    ∃ i < k,
      (∀ j < k, A (i + j) - A i ≤ (j * S) / k) ∧
      qCycleSum q k (fun j => A (i + j) - A i) ≤ qHHUpperNum q S k ∧
      (qCycleSum q k (fun j => A (i + j) - A i) = qHHUpperNum q S k ↔
        ∀ j < k, A (i + j) - A i = (j * S) / k) := by
  let Δ : ℕ → ℤ := fun m => (k : ℤ) * (A m : ℤ) - (m : ℤ) * (S : ℤ)
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  rcases Finset.exists_max_image (Finset.range k) Δ hne with ⟨i, hi_mem, hi_max⟩
  have hi_lt : i < k := Finset.mem_range.mp hi_mem
  have hstep : ∀ j < k, A (i + j) - A i ≤ (j * S) / k := by
    intro j _
    have hmod_mem : (i + j) % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt _ hk)
    have hleZ : Δ (i + j) ≤ Δ i := by
      dsimp only [Δ]
      rw [delta_periodic hk hqper (i + j)]
      exact hi_max ((i + j) % k) hmod_mem
    have hAi : A i ≤ A (i + j) := hmono (Nat.le_add_right i j)
    have hmul : k * (A (i + j) - A i) ≤ j * S := by
      dsimp only [Δ] at hleZ
      zify [hAi] at hleZ ⊢
      linarith
    exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hmul)
  have hterm_le : ∀ j < k,
      q ^ (k - 1 - j) * 2 ^ (A (i + j) - A i) ≤ q ^ (k - 1 - j) * 2 ^ ((j * S) / k) := by
    intro j hj
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hstep j hj))
  refine ⟨i, hi_lt, hstep, ?_, ?_⟩
  · exact Finset.sum_le_sum fun j hj => hterm_le j (Finset.mem_range.mp hj)
  · unfold qCycleSum qHHUpperNum
    rw [sum_eq_iff_of_le hterm_le]
    constructor
    · intro hall j hj
      have hqpos : 0 < q ^ (k - 1 - j) := Nat.pow_pos (by omega)
      have h2eq : 2 ^ (A (i + j) - A i) = 2 ^ ((j * S) / k) :=
        Nat.eq_of_mul_eq_mul_left hqpos (hall j hj)
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq
    · intro hall j hj
      rw [hall j hj]

/-- **Universal Halbeisen–Hungerbühler Max-Lower-Bound Theorem (General Base `q ≥ 1`)**:
for any monotone quasi-periodic exponent sequence `A` (`A (j + k) = A j + S`), minimizing the
periodic height deviation `Δ(i) = k * A_i - i * S` gives a cyclic shift `i < k` where
`⌈j * S / k⌉ ≤ A (i + j) - A i` holds **simultaneously for all `j < k`**, yielding
`qHHLowerNum q S k ≤ qCycleSum q k (fun j => A (i + j) - A i)` (with equality iff the shift
coincides with the ceiling-Sturmian word `j ↦ ⌈j * S / k⌉`). -/
theorem qHH_exists_shift_ge {q k S : ℕ} (hq : 1 ≤ q) (hk : 0 < k) {A : ℕ → ℕ}
    (hmono : Monotone A) (hqper : ∀ j, A (j + k) = A j + S) :
    ∃ i < k,
      (∀ j < k, (j * S + k - 1) / k ≤ A (i + j) - A i) ∧
      qHHLowerNum q S k ≤ qCycleSum q k (fun j => A (i + j) - A i) ∧
      (qHHLowerNum q S k = qCycleSum q k (fun j => A (i + j) - A i) ↔
        ∀ j < k, A (i + j) - A i = (j * S + k - 1) / k) := by
  let Δ : ℕ → ℤ := fun m => (k : ℤ) * (A m : ℤ) - (m : ℤ) * (S : ℤ)
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  rcases Finset.exists_min_image (Finset.range k) Δ hne with ⟨i, hi_mem, hi_min⟩
  have hi_lt : i < k := Finset.mem_range.mp hi_mem
  have hstep : ∀ j < k, (j * S + k - 1) / k ≤ A (i + j) - A i := by
    intro j _
    have hmod_mem : (i + j) % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt _ hk)
    have hleZ : Δ i ≤ Δ (i + j) := by
      dsimp only [Δ]
      rw [delta_periodic hk hqper (i + j)]
      exact hi_min ((i + j) % k) hmod_mem
    have hAi : A i ≤ A (i + j) := hmono (Nat.le_add_right i j)
    have hmul : j * S ≤ k * (A (i + j) - A i) := by
      dsimp only [Δ] at hleZ
      zify [hAi] at hleZ ⊢
      linarith
    have hlt : j * S + k - 1 < k * (A (i + j) - A i + 1) := by
      rw [mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  have hterm_le : ∀ j < k,
      q ^ (k - 1 - j) * 2 ^ ((j * S + k - 1) / k) ≤ q ^ (k - 1 - j) * 2 ^ (A (i + j) - A i) := by
    intro j hj
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hstep j hj))
  refine ⟨i, hi_lt, hstep, ?_, ?_⟩
  · exact Finset.sum_le_sum fun j hj => hterm_le j (Finset.mem_range.mp hj)
  · unfold qHHLowerNum qCycleSum
    rw [sum_eq_iff_of_le hterm_le]
    constructor
    · intro hall j hj
      have hqpos : 0 < q ^ (k - 1 - j) := Nat.pow_pos (by omega)
      have h2eq : 2 ^ ((j * S + k - 1) / k) = 2 ^ (A (i + j) - A i) :=
        Nat.eq_of_mul_eq_mul_left hqpos (hall j hj)
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq).symm
    · intro hall j hj
      rw [hall j hj]

/-! ### Exact `1`-Cycle Extremality (`1^k 0^{S-k}` and `1 0^{S-k} 1^{k-1}`) -/

private theorem sum_three_two_geom (k : ℕ) :
    ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hhead : ∑ j ∈ Finset.range k, 3 ^ (k - j) * 2 ^ j =
        3 * ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']; ring
    rw [hhead, ih]
    have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    zify [h23, Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k + 1)]
    rw [pow_succ, pow_succ]; ring

/-- **Minimal-Numerator Extremality of the Steiner `1`-Cycle Word `1^k 0^{S-k}`**:
for any strictly increasing sequence `A` with `A 0 = 0`, `3^k - 2^k ≤ cycleSum k A`, with
equality iff `∀ j < k, A j = j`. -/
theorem oneCycle_min_numerator {k : ℕ} {A : ℕ → ℕ}
    (hstrict : ∀ j, j + 1 < k → A j < A (j + 1)) :
    3 ^ k - 2 ^ k ≤ cycleSum k A ∧
    (cycleSum k A = 3 ^ k - 2 ^ k ↔ ∀ j < k, A j = j) := by
  have hj_le : ∀ j < k, j ≤ A j := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstrict j hj
      omega
  have hterm : ∀ j < k, 3 ^ (k - 1 - j) * 2 ^ j ≤ 3 ^ (k - 1 - j) * 2 ^ (A j) := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hj_le j hj))
  refine ⟨?_, ?_⟩
  · rw [← sum_three_two_geom k]; exact Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)
  · rw [eq_comm, ← sum_three_two_geom k]
    unfold cycleSum
    rw [sum_eq_iff_of_le hterm]
    constructor
    · intro hall j hj
      have h2eq : 2 ^ j = 2 ^ A j := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (hall j hj)
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq).symm
    · intro hall j hj; rw [hall j hj]

/-- **Maximal-Numerator Extremality over Odd-Starting Words (`1 0^{S-k} 1^{k-1}`)**:
for `1 ≤ k ≤ S` and any strictly increasing sequence `0 = A 0 < A 1 < ... < A (k - 1) < S`,
`cycleSum k A ≤ 3^(k - 1) + 2^(S - k + 1) * (3^(k - 1) - 2^(k - 1))`, with equality iff
`A j = S - k + j` for all `1 ≤ j < k`. -/
theorem oneCycle_max_numerator {k S : ℕ} (hk : 1 ≤ k) (hkS : k ≤ S) {A : ℕ → ℕ}
    (hA0 : A 0 = 0) (hstrict : ∀ j, j + 1 < k → A j < A (j + 1)) (hhi : A (k - 1) < S) :
    cycleSum k A ≤ 3 ^ (k - 1) + 2 ^ (S - k + 1) * (3 ^ (k - 1) - 2 ^ (k - 1)) ∧
    (cycleSum k A = 3 ^ (k - 1) + 2 ^ (S - k + 1) * (3 ^ (k - 1) - 2 ^ (k - 1)) ↔
      ∀ j, 1 ≤ j → j < k → A j = S - k + j) := by
  have hj_le : ∀ j < k, A j ≤ S - k + j := by
    intro j hj
    have hdown : ∀ d, d < k → A (k - 1 - d) ≤ S - 1 - d := by
      intro d
      induction d with
      | zero => intro _; simpa using Nat.le_sub_one_of_lt hhi
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hstrict (k - 1 - (d + 1)) (by omega)
        rw [show k - 1 - (d + 1) + 1 = k - 1 - d by omega] at h2
        omega
    have := hdown (k - 1 - j) (by omega)
    rw [show k - 1 - (k - 1 - j) = j by omega] at this
    omega
  let B : ℕ → ℕ := fun j => if j = 0 then 0 else S - k + j
  have hAB : ∀ j < k, A j ≤ B j := by
    intro j hj; dsimp only [B]; split_ifs with h0
    · rw [h0, hA0]
    · exact hj_le j hj
  have hBsum : cycleSum k B = 3 ^ (k - 1) + 2 ^ (S - k + 1) * (3 ^ (k - 1) - 2 ^ (k - 1)) := by
    unfold cycleSum
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_one, Nat.sub_zero, B, ↓reduceIte, pow_zero, mul_one,
      Nat.succ_ne_zero, add_comm]
    congr 1
    rw [← sum_three_two_geom m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [show m - (j + 1) = m - 1 - j by omega,
      show S - m.succ + (j + 1) = (S - m.succ + 1) + j by omega, pow_add]
    ring
  have hterm : ∀ j < k, 3 ^ (k - 1 - j) * 2 ^ (A j) ≤ 3 ^ (k - 1 - j) * 2 ^ (B j) := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hAB j hj))
  refine ⟨?_, ?_⟩
  · rw [← hBsum]; exact Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)
  · rw [← hBsum]
    unfold cycleSum
    rw [sum_eq_iff_of_le hterm]
    constructor
    · intro hall j hj1 hjk
      have h2eq : 2 ^ (A j) = 2 ^ (B j) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (hall j hjk)
      have hAj := Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq
      simpa [B, show j ≠ 0 by omega] using hAj
    · intro hall j hj
      by_cases h0 : j = 0
      · subst h0; simp [B, hA0]
      · simp [B, h0, hall j (by omega) hj]

/-! ### Exact Realization & Tightness on `ℤ_{(2)}` Rational Cycles (`Collatz/BernsteinTwoAdic.lean`) -/

/-- Cyclic left shift of a binary word `w : Fin S → Bool` by `s` steps. -/
def rotWord {S : ℕ} (w : Fin S → Bool) (s : ℕ) : Fin S → Bool :=
  fun i => w ⟨(i.1 + s) % S, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Floor-Sturmian binary word of length `S` and weight `k` (`0 < k ≤ S`), placing `true` at
positions `⌊j * S / k⌋` for `j = 0, ..., k - 1`. -/
def sturmWord (S k : ℕ) : Fin S → Bool :=
  fun i => decide (i.1 ∈ (Finset.range k).image (fun j => (j * S) / k))

private theorem rotWord_zero {S : ℕ} (w : Fin S → Bool) : rotWord w 0 = w := by
  funext i; unfold rotWord; simp [Nat.mod_eq_of_lt i.2]

private theorem rotWord_add {S : ℕ} (w : Fin S → Bool) (s₁ s₂ : ℕ) :
    rotWord (rotWord w s₁) s₂ = rotWord w (s₁ + s₂) := by
  funext i; unfold rotWord
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) i.2
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.mod_add_mod, show i.1 + s₂ + s₁ = i.1 + (s₁ + s₂) by omega]

private theorem bit2_shift2_iter_mod {y : ℤ_[2]} {S : ℕ} (_hS : 0 < S) (hper : (shift2^[S]) y = y)
    (s j : ℕ) :
    bit2 ((shift2^[s]) y) j = bit2 y ((j + s) % S) := by
  have hper_bit : ∀ m : ℕ, bit2 y m = bit2 y (m % S) := by
    intro m
    have hmul : ∀ q : ℕ, (shift2^[q * S]) y = y := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hper]
    have hdm : (m / S) * S + m % S = m := by rw [mul_comm]; exact Nat.div_add_mod m S
    conv_lhs => rw [← hdm, ← bit2_shift2_iter y ((m / S) * S) (m % S), hmul (m / S)]
  rw [bit2_shift2_iter y s j, add_comm s j, hper_bit (j + s)]

/-- Exact shift equivariance of `rationalCyclePoint`: iterating `compStepQ` by `s` steps
corresponds to cyclically shifting the parity word `w` by `s` steps! -/
theorem compStepQ_iter_rationalCyclePoint {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) (s : ℕ) :
    (compStepQ^[s]) (rationalCyclePoint w) = rationalCyclePoint (rotWord w s) := by
  have hbij := rational_cycle_bijection hS
  rcases hbij.1 w with ⟨hloc_w, hsh_w, hbits_w, hpsi_w, hper_w⟩
  let q' := (compStepQ^[s]) (rationalCyclePoint w)
  have hloc' : IsTwoLocal q' := isTwoLocal_compStepQ_iter s hloc_w
  have hper' : (compStepQ^[S]) q' = q' := by
    dsimp only [q']
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper_w]
  rcases hbij.2 q' hloc' hper' with ⟨hq'_eq, _⟩
  have hw' : (fun j : Fin S => decide (bit2 (Phi (ratToPadicInt q')) j.1 = 1)) = rotWord w s := by
    funext j
    dsimp only [q', rotWord]
    rw [ratToPadicInt_compStepQ_iter s hloc_w, ← hpsi_w, Phi_compStep2_iter, Phi_Psi,
      bit2_shift2_iter_mod hS hsh_w s j.1]
    have hb := hbits_w ⟨(j.1 + s) % S, Nat.mod_lt _ hS⟩
    rw [hb]
    cases w ⟨(j.1 + s) % S, Nat.mod_lt _ hS⟩ <;> rfl
  rwa [hw'] at hq'_eq

private theorem vecOddCount_rotWord {S : ℕ} (w : Fin S → Bool) (s : ℕ) :
    vecOddCount (rotWord w s) = vecOddCount w := by
  unfold vecOddCount rotWord
  have hS : 0 < S ∨ S = 0 := Nat.eq_zero_or_pos S |>.symm
  rcases hS with hS | rfl
  · have hs_cancel : (s + (S - s % S)) % S = 0 := by
      have hdm := Nat.div_add_mod s S
      have hlt : s % S < S := Nat.mod_lt s hS
      have heq : s + (S - s % S) = (s / S + 1) * S := by
        rw [add_mul, one_mul, mul_comm (s / S) S]; omega
      rw [heq, Nat.mul_mod_left]
    refine Finset.card_bij (fun (i : Fin S) _ => (⟨(i.1 + s) % S, Nat.mod_lt _ hS⟩ : Fin S))
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun i₁ _ i₂ _ heq => by
        have hval := congrArg Fin.val heq
        dsimp only at hval
        apply Fin.ext
        have h1 : (i₁.1 + s) % S = (i₂.1 + s) % S := hval
        have h2 : ((i₁.1 + s) + (S - s % S)) % S = ((i₂.1 + s) + (S - s % S)) % S := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        have hred : ∀ a < S, ((a + s) + (S - s % S)) % S = a := by
          intro a ha
          rw [add_assoc, Nat.add_mod, hs_cancel, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]
        rw [hred i₁.1 i₁.2, hred i₂.1 i₂.2] at h2
        exact h2)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let i : Fin S := ⟨(j.1 + (S - s % S)) % S, Nat.mod_lt _ hS⟩
        have his : (i.1 + s) % S = j.1 := by
          dsimp only [i]
          rw [Nat.mod_add_mod, add_assoc, add_comm (S - s % S) s, Nat.add_mod, hs_cancel,
            add_zero, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
        refine ⟨i, ?_, Fin.ext his⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfin : (⟨(i.1 + s) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext his
        rwa [hfin])
  · simp

/-- Given a binary word `w : Fin S → Bool` with `k = vecOddCount w > 0`, extract its strictly
increasing quasi-periodic `1`-position sequence `wordPos w : ℕ → ℕ` satisfying
`wordPos w (j + k) = wordPos w j + S` and matching `wordConstOfVec` on every odd shift! -/
private theorem word_to_quasiPeriodic_pos {S : ℕ} (w : Fin S → Bool) (hk : 0 < vecOddCount w) :
    ∃ A : ℕ → ℕ,
      StrictMono A ∧
      (∀ j, A (j + vecOddCount w) = A j + S) ∧
      (∀ j < vecOddCount w, ∃ h : A j < S, w ⟨A j, h⟩ = true) ∧
      (∀ i < vecOddCount w,
        wordConstOfVec (rotWord w (A i)) =
          cycleSum (vecOddCount w) (fun j => A (i + j) - A i)) := by
  set k := vecOddCount w
  let ones : Finset ℕ := (Finset.univ.filter (fun p : Fin S => w p = true)).image Fin.val
  have hcard : ones.card = k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]; rfl
  let emb : Fin k ↪o ℕ := ones.orderEmbOfFin hcard
  let A : ℕ → ℕ := fun m => emb ⟨m % k, Nat.mod_lt _ hk⟩ + (m / k) * S
  have hemb_mem : ∀ j : Fin k, emb j ∈ ones := fun j => Finset.orderEmbOfFin_mem ones hcard j
  have hemb_lt : ∀ j : Fin k, emb j < S := by
    intro j
    rcases Finset.mem_image.mp (hemb_mem j) with ⟨p, _, hp⟩
    rw [← hp]; exact p.2
  have hemb_true : ∀ j : Fin k, w ⟨emb j, hemb_lt j⟩ = true := by
    intro j
    rcases Finset.mem_image.mp (hemb_mem j) with ⟨p, hp, hpeq⟩
    have hpt : w p = true := (Finset.mem_filter.mp hp).2
    have hfin : (⟨emb j, hemb_lt j⟩ : Fin S) = p := Fin.ext hpeq.symm
    rwa [hfin]
  have hstrict : StrictMono A := by
    intro a b hab
    dsimp only [A]
    by_cases hdiv : a / k = b / k
    · rw [hdiv]
      have hmod : a % k < b % k := by
        have hda := Nat.div_add_mod a k
        have hdb := Nat.div_add_mod b k
        rw [hdiv] at hda; omega
      have hlt : emb ⟨a % k, Nat.mod_lt _ hk⟩ < emb ⟨b % k, Nat.mod_lt _ hk⟩ := emb.strictMono hmod
      omega
    · have hdiv_lt : a / k < b / k :=
        lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt hab)) hdiv
      have h1 : emb ⟨a % k, Nat.mod_lt _ hk⟩ < S := hemb_lt _
      have h2 : (a / k + 1) * S ≤ (b / k) * S := Nat.mul_le_mul_right S (by omega)
      linarith
  have hqper : ∀ j, A (j + k) = A j + S := by
    intro j; dsimp only [A]
    have hfin : (⟨(j + k) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨j % k, Nat.mod_lt _ hk⟩ :=
      Fin.ext (Nat.add_mod_right j k)
    rw [hfin, Nat.add_div_right _ hk, add_mul, one_mul]; omega
  have hlt_S : ∀ j < k, ∃ h : A j < S, w ⟨A j, h⟩ = true := by
    intro j hj
    have hAj : A j = emb ⟨j, hj⟩ := by
      dsimp only [A]
      have hfin : (⟨j % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hfin, Nat.div_eq_of_lt hj, zero_mul, add_zero]
    have hltj : A j < S := by rw [hAj]; exact hemb_lt ⟨j, hj⟩
    refine ⟨hltj, ?_⟩
    have hfin : (⟨A j, hltj⟩ : Fin S) = ⟨emb ⟨j, hj⟩, hemb_lt ⟨j, hj⟩⟩ := Fin.ext hAj
    rw [hfin]; exact hemb_true ⟨j, hj⟩
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) (hlt_S 0 hk).1
  have hrot_const : ∀ i < k,
      wordConstOfVec (rotWord w (A i)) = cycleSum k (fun j => A (i + j) - A i) := by
    intro i hi
    unfold wordConstOfVec cycleSum
    have hpos_lt : ∀ j < k, A (i + j) - A i < S := by
      intro j hj
      have hlt_ik : A (i + j) < A (i + k) := hstrict (by omega)
      rw [hqper] at hlt_ik; omega
    have hpos_mod : ∀ j < k, ((A (i + j) - A i) + A i) % S = A ((i + j) % k) := by
      intro j _
      have hle : A i ≤ A (i + j) := hstrict.monotone (Nat.le_add_right i j)
      rw [Nat.sub_add_cancel hle, quasiPeriodic_eq_mod_add_div hk hqper (i + j), Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hlt_S ((i + j) % k) (Nat.mod_lt _ hk)).1
    have hpos_true : ∀ (j : ℕ) (hj : j < k), rotWord w (A i) ⟨A (i + j) - A i, hpos_lt j hj⟩ = true := by
      intro j hj
      unfold rotWord
      have hfin : (⟨((A (i + j) - A i) + A i) % S, Nat.mod_lt _ hS⟩ : Fin S) =
          ⟨A ((i + j) % k), (hlt_S _ (Nat.mod_lt _ hk)).1⟩ := Fin.ext (hpos_mod j hj)
      rw [hfin]
      exact (hlt_S _ (Nat.mod_lt _ hk)).2
    have hpos_strict : ∀ j₁ < k, ∀ j₂ < k, j₁ < j₂ → A (i + j₁) - A i < A (i + j₂) - A i := by
      intro j₁ _ j₂ _ hlt
      have hle1 : A i ≤ A (i + j₁) := hstrict.monotone (Nat.le_add_right i j₁)
      have h12 : A (i + j₁) < A (i + j₂) := hstrict (by omega)
      omega
    have hsum_filter :
        ∑ p : Fin S, (if rotWord w (A i) p = true then
          3 ^ (Finset.univ.filter (fun t : Fin S => p.1 < t.1 ∧ rotWord w (A i) t = true)).card * 2 ^ p.1
          else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin S => rotWord w (A i) p = true),
          3 ^ (Finset.univ.filter (fun t : Fin S => p.1 < t.1 ∧ rotWord w (A i) t = true)).card * 2 ^ p.1 := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    let f : ℕ → Fin S := fun j =>
      if h : j < k then ⟨A (i + j) - A i, hpos_lt j h⟩ else ⟨0, hS⟩
    have hf_inj : Set.InjOn f (Finset.range k) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < k := Finset.mem_range.mp hj₁
      have h2 : j₂ < k := Finset.mem_range.mp hj₂
      simp only [f, h1, h2, ↓reduceDIte] at heq
      have hval : A (i + j₁) - A i = A (i + j₂) - A i := congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hval (ne_of_lt (hpos_strict j₁ h1 j₂ h2 hlt))
      · exact absurd hval (ne_of_gt (hpos_strict j₂ h2 j₁ h1 hgt))
    have hset_eq : (Finset.range k).image f =
        Finset.univ.filter (fun p : Fin S => rotWord w (A i) p = true) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hj' : j < k := Finset.mem_range.mp hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hj', ↓reduceDIte]
        exact hpos_true j hj'
      · rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
        exact le_of_eq (vecOddCount_rotWord w (A i))
    rw [← hset_eq, Finset.sum_image hf_inj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hf_val : (f j).1 = A (i + j) - A i := by simp [f, hj_lt]
    rw [hf_val]
    congr 2
    have hgt_eq :
        Finset.univ.filter (fun t : Fin S => A (i + j) - A i < t.1 ∧ rotWord w (A i) t = true) =
        (Finset.Ioo j k).image f := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · intro ⟨hlt, ht⟩
        have ht_mem : t ∈ (Finset.range k).image f := by
          rw [hset_eq]; simp [ht]
        rcases Finset.mem_image.mp ht_mem with ⟨j', hj', rfl⟩
        have hj'_lt : j' < k := Finset.mem_range.mp hj'
        have hf_val' : (f j').1 = A (i + j') - A i := by simp [f, hj'_lt]
        rw [hf_val'] at hlt
        refine ⟨j', ⟨?_, hj'_lt⟩, rfl⟩
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact absurd hlt (not_lt_of_gt (hpos_strict j' hj'_lt j hj_lt hgt))
      · rintro ⟨j', ⟨hjj', hj'k⟩, rfl⟩
        have hf_val' : (f j').1 = A (i + j') - A i := by simp [f, hj'k]
        rw [hf_val']
        refine ⟨hpos_strict j hj_lt j' hj'k hjj', ?_⟩
        simp only [f, hj'k, ↓reduceDIte]
        exact hpos_true j' hj'k
    have hsub_rng : Finset.Ioo j k ⊆ Finset.range k := fun x hx =>
      Finset.mem_range.mpr (Finset.mem_Ioo.mp hx).2
    rw [hgt_eq, Finset.card_image_of_injOn (hf_inj.mono hsub_rng), Nat.card_Ioo]
    omega
  exact ⟨A, hstrict, hqper, hlt_S, hrot_const⟩

/-- **Halbeisen–Hungerbühler (1997) Sharpest Combinatorial Bounds on Rational `ℤ_{(2)}` Cycles**:
for every `0 < k < S` with `3^k < 2^S` and every `2`-local rational cycle `q : ℚ` of `compStepQ`
with period `S` and `k` odd steps (`vecOddCount w = k`),
1. `q_min ≤ hhUpperNum S k / (2^S - 3^k)` (attained at an odd iterate), and
2. `hhLowerNum S k / (2^S - 3^k) ≤ q_max` (attained at an odd iterate)! -/
theorem halbeisen_hungerbuhler_rational_cycle_bounds {S k : ℕ}
    (hk : 0 < k) (hpow : 3 ^ k < 2 ^ S) {q : ℚ} (hq : IsTwoLocal q) (hper : (compStepQ^[S]) q = q)
    (hw_cnt : vecOddCount (fun j : Fin S => decide (bit2 (Phi (ratToPadicInt q)) j.1 = 1)) = k) :
    let w : Fin S → Bool := fun j => decide (bit2 (Phi (ratToPadicInt q)) j.1 = 1)
    (∃ s : Fin S, w s = true ∧
      (compStepQ^[s.1]) q ≤ (hhUpperNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k)) ∧
    (∃ s : Fin S, w s = true ∧
      (hhLowerNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k) ≤ (compStepQ^[s.1]) q) := by
  have hS : 0 < S := by
    by_contra h0; push Not at h0
    have hS0 : S = 0 := by omega
    subst hS0
    have h3 : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    simp at hpow
  let w : Fin S → Bool := fun j => decide (bit2 (Phi (ratToPadicInt q)) j.1 = 1)
  have hq_eq : q = rationalCyclePoint w := ((rational_cycle_bijection hS).2 q hq hper).1
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ k := by
    have : (3 : ℚ) ^ k < (2 : ℚ) ^ S := by exact_mod_cast hpow
    linarith
  rcases word_to_quasiPeriodic_pos w (by rwa [hw_cnt]) with ⟨A, hstrict, hqper, hlt_S, hrot_const⟩
  rw [hw_cnt] at hqper hlt_S hrot_const
  constructor
  · rcases qHH_exists_shift_le (q := 3) (by decide) hk hstrict.monotone hqper with ⟨i, hi, _, hle, _⟩
    rcases hlt_S i hi with ⟨hAi_lt, hAi_true⟩
    refine ⟨⟨A i, hAi_lt⟩, hAi_true, ?_⟩
    rw [hq_eq, compStepQ_iter_rationalCyclePoint hS w (A i)]
    unfold rationalCyclePoint
    rw [vecOddCount_rotWord, hw_cnt, hrot_const i hi]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hden_pos.le
  · rcases qHH_exists_shift_ge (q := 3) (by decide) hk hstrict.monotone hqper with ⟨i, hi, _, hge, _⟩
    rcases hlt_S i hi with ⟨hAi_lt, hAi_true⟩
    refine ⟨⟨A i, hAi_lt⟩, hAi_true, ?_⟩
    rw [hq_eq, compStepQ_iter_rationalCyclePoint hS w (A i)]
    unfold rationalCyclePoint
    rw [vecOddCount_rotWord, hw_cnt, hrot_const i hi]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hge) hden_pos.le

private theorem sturm_floor_strictMono {S k : ℕ} (hk : 0 < k) (hkS : k ≤ S) :
    StrictMono (fun j => (j * S) / k) := by
  intro a b hab
  dsimp only
  have hle : (a * S) / k + 1 ≤ (b * S) / k := by
    rw [← Nat.add_div_right _ hk]
    exact Nat.div_le_div_right (by nlinarith)
  omega

private theorem sturm_floor_shift_ge {S k : ℕ} (hk : 0 < k) (i j : ℕ) :
    (j * S) / k ≤ ((i + j) * S) / k - (i * S) / k := by
  have h1 := Nat.div_add_mod (i * S) k
  have h2 := Nat.div_add_mod (j * S) k
  have hsum : (i + j) * S = k * ((i * S) / k + (j * S) / k) + (i * S % k + j * S % k) := by
    linarith [show (i + j) * S = i * S + j * S by ring]
  have hge : (i * S) / k + (j * S) / k ≤ ((i + j) * S) / k := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm]; omega
  omega

private theorem sturm_floor_shift_le_ceil {S k : ℕ} (hk : 0 < k) (i j : ℕ) :
    ((i + j) * S) / k - (i * S) / k ≤ (j * S + k - 1) / k := by
  have h1 := Nat.div_add_mod (i * S) k
  have h2 := Nat.div_add_mod (j * S) k
  have hr1 : i * S % k < k := Nat.mod_lt _ hk
  have hr2 : j * S % k < k := Nat.mod_lt _ hk
  have hsum : (i + j) * S = k * ((i * S) / k + (j * S) / k) + (i * S % k + j * S % k) := by
    linarith [show (i + j) * S = i * S + j * S by ring]
  by_cases h0 : j * S % k = 0
  · have hdiv : ((i + j) * S) / k = (i * S) / k + (j * S) / k := by
      rw [hsum, h0, add_zero, Nat.mul_add_div hk, Nat.div_eq_of_lt hr1, add_zero]
    have hceil : (j * S + k - 1) / k = (j * S) / k := by
      rw [show j * S + k - 1 = k * (j * S / k) + (k - 1) by omega,
        Nat.mul_add_div hk, Nat.div_eq_of_lt (show k - 1 < k by omega), add_zero]
    rw [hdiv, hceil, Nat.add_sub_cancel_left]
  · have hdiv : ((i + j) * S) / k ≤ (i * S) / k + (j * S) / k + 1 := by
      have hlt : (i + j) * S < k * ((i * S) / k + (j * S) / k + 2) := by
        rw [hsum]; nlinarith
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
    have hceil : (j * S + k - 1) / k = (j * S) / k + 1 := by
      have hjm : j * S + k - 1 = k * (j * S / k + 1) + (j * S % k - 1) := by
        rw [mul_add, mul_one]; omega
      rw [hjm, Nat.mul_add_div hk, Nat.div_eq_of_lt (show j * S % k - 1 < k by omega), add_zero]
    rw [hceil]
    exact Nat.sub_le_of_le_add (by linarith)

private theorem exists_sturm_max_rem {S k : ℕ} (hk : 0 < k) :
    ∃ i < k, ∀ j : ℕ, ((i + j) * S) / k - (i * S) / k = (j * S + k - 1) / k := by
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S hk
  have hd_le : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right S k)
  have hex_i : ∃ i < k, (i * S) % k = k - d := by
    have hbez := Nat.gcd_eq_gcd_ab S k
    set u : ℤ := Nat.gcdA S k
    let iZ : ℤ := (-u) % (k : ℤ)
    have hkZ : (0 : ℤ) < k := Int.natCast_pos.mpr hk
    have hiZ_nn : 0 ≤ iZ := Int.emod_nonneg (-u) hkZ.ne'
    have hiZ_lt : iZ < k := Int.emod_lt_of_pos (-u) hkZ
    refine ⟨iZ.toNat, by omega, ?_⟩
    have hi_cast : (iZ.toNat : ℤ) = iZ := Int.toNat_of_nonneg hiZ_nn
    have hmodZ : ((iZ.toNat : ℤ) * (S : ℤ)) % (k : ℤ) = ((k - d : ℕ) : ℤ) := by
      rw [hi_cast]
      have h1 : (iZ * (S : ℤ)) % (k : ℤ) = ((-u) * (S : ℤ)) % (k : ℤ) := by
        dsimp only [iZ]; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [h1]
      have h2 : (-u) * (S : ℤ) = ((k - d : ℕ) : ℤ) + (k : ℤ) * (Nat.gcdB S k - 1) := by
        rw [Nat.cast_sub hd_le]; dsimp only [u, d] at hbez ⊢; linarith
      rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by
        rw [Nat.cast_sub hd_le]; omega)]
    exact_mod_cast hmodZ
  rcases hex_i with ⟨i, hi, himod⟩
  refine ⟨i, hi, fun j => ?_⟩
  have hd_dvd_r : d ∣ (j * S) % k := by
    have h1 : d ∣ j * S := dvd_mul_of_dvd_right (Nat.gcd_dvd_left S k) j
    have h2 : d ∣ k * (j * S / k) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right S k) _
    have hdm := Nat.div_add_mod (j * S) k
    exact (Nat.dvd_add_right h2).mp (by rwa [hdm])
  have h1 := Nat.div_add_mod (i * S) k
  have h2 := Nat.div_add_mod (j * S) k
  have hr2 : j * S % k < k := Nat.mod_lt _ hk
  have hsum : (i + j) * S = k * ((i * S) / k + (j * S) / k) + ((k - d) + j * S % k) := by
    rw [← himod]; linarith [show (i + j) * S = i * S + j * S by ring]
  by_cases h0 : j * S % k = 0
  · have hdiv : ((i + j) * S) / k = (i * S) / k + (j * S) / k := by
      rw [hsum, h0, add_zero, Nat.mul_add_div hk, Nat.div_eq_of_lt (show k - d < k by omega), add_zero]
    have hceil : (j * S + k - 1) / k = (j * S) / k := by
      rw [show j * S + k - 1 = k * (j * S / k) + (k - 1) by omega,
        Nat.mul_add_div hk, Nat.div_eq_of_lt (show k - 1 < k by omega), add_zero]
    rw [hdiv, hceil, Nat.add_sub_cancel_left]
  · have hr2_ge : d ≤ j * S % k := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd_dvd_r
    have hdiv : ((i + j) * S) / k = (i * S) / k + (j * S) / k + 1 := by
      have hrew : (i + j) * S = k * ((i * S) / k + (j * S) / k + 1) + (j * S % k - d) := by
        rw [hsum]; rw [mul_add k _ 1, mul_one]; omega
      rw [hrew, Nat.mul_add_div hk, Nat.div_eq_of_lt (show j * S % k - d < k by omega), add_zero]
    have hceil : (j * S + k - 1) / k = (j * S) / k + 1 := by
      have hjm : j * S + k - 1 = k * (j * S / k + 1) + (j * S % k - 1) := by
        rw [mul_add, mul_one]; omega
      rw [hjm, Nat.mul_add_div hk, Nat.div_eq_of_lt (show j * S % k - 1 < k by omega), add_zero]
    rw [hdiv, hceil, add_assoc, Nat.add_sub_cancel_left]

/-- **Exact Tightness of Halbeisen–Hungerbühler Bounds on Sturmian Rational `ℤ_{(2)}` Cycles**:
for ALL `0 < k < S` with `3^k < 2^S`, the Sturmian rational cycle `q_sturm = rationalCyclePoint (sturmWord S k)`
is a genuine `2`-local `compStepQ`-cycle of period `S` and weight `k` that **simultaneously attains**:
1. exact global minimum `q_sturm = hhUpperNum S k / (2^S - 3^k) ≤ (compStepQ^[s]) q_sturm` for ALL `s`,
2. exact odd-iterate maximum `hhLowerNum S k / (2^S - 3^k)` (and every odd iterate is `≤ hhLowerNum S k / (2^S - 3^k)`). -/
theorem halbeisen_hungerbuhler_sturmian_exact_tightness {S k : ℕ}
    (hk : 0 < k) (hkS : k < S) (hpow : 3 ^ k < 2 ^ S) :
    let w := sturmWord S k
    let q_sturm := rationalCyclePoint w
    IsTwoLocal q_sturm ∧
    (compStepQ^[S]) q_sturm = q_sturm ∧
    vecOddCount w = k ∧
    q_sturm = (hhUpperNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k) ∧
    (∀ s : ℕ, q_sturm ≤ (compStepQ^[s]) q_sturm) ∧
    (∃ s : Fin S, w s = true ∧
      (compStepQ^[s.1]) q_sturm = (hhLowerNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k)) ∧
    (∀ s : ℕ, w ⟨s % S, Nat.mod_lt _ (by omega)⟩ = true →
      (compStepQ^[s]) q_sturm ≤ (hhLowerNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k)) := by
  have hS : 0 < S := by omega
  let w := sturmWord S k
  let q_sturm := rationalCyclePoint w
  have hst_mono : StrictMono (fun j => (j * S) / k) := sturm_floor_strictMono hk (le_of_lt hkS)
  have hst_lt : ∀ j < k, (j * S) / k < S := fun j hj =>
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hj hS)
  have hcnt : vecOddCount w = k := by
    unfold vecOddCount w sturmWord
    have hbij : (Finset.univ.filter (fun i : Fin S => decide (i.1 ∈ (Finset.range k).image (fun j => (j * S) / k)) = true)).image Fin.val =
        (Finset.range k).image (fun j => (j * S) / k) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨j, hj, hjeq⟩, rfl⟩; exact ⟨j, hj, hjeq⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨(j * S) / k, hst_lt j hj⟩, ⟨j, hj, rfl⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij,
      Finset.card_image_of_injective _ hst_mono.injective, Finset.card_range]
  rcases (rational_cycle_bijection hS).1 w with ⟨hloc, _, _, _, hper⟩
  rcases word_to_quasiPeriodic_pos w (by rwa [hcnt]) with ⟨A, hA_strict, hA_qper, hA_lt, hA_rot⟩
  rw [hcnt] at hA_qper hA_lt hA_rot
  have hA_eq : ∀ j, A j = (j * S) / k := by
    have hbase : ∀ j < k, A j = (j * S) / k := by
      have himg : (Finset.range k).image A = (Finset.range k).image (fun j => (j * S) / k) := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have ht := (hA_lt j (Finset.mem_range.mp hj)).2
          simpa [w, sturmWord] using ht
        · rw [Finset.card_image_of_injective _ hA_strict.injective,
            Finset.card_image_of_injective _ hst_mono.injective]
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        have hmemA : A j ∈ (Finset.range k).image (fun t => (t * S) / k) := by
          rw [← himg]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        rcases Finset.mem_image.mp hmemA with ⟨t, ht, ht_eq⟩
        have ht_lt : t < k := Finset.mem_range.mp ht
        by_cases hjt : j = t
        · rw [← ht_eq, hjt]
        · exfalso
          rcases lt_or_gt_of_ne hjt with hlt | hgt
          · have hmemS : (j * S) / k ∈ (Finset.range k).image A := by
              rw [himg]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
            rcases Finset.mem_image.mp hmemS with ⟨r, hr, hr_eq⟩
            have hr_lt : r < k := Finset.mem_range.mp hr
            have hlt1 : (j * S) / k < (t * S) / k := hst_mono hlt
            rw [ht_eq, ← hr_eq] at hlt1
            have hrj : r < j := hA_strict.lt_iff_lt.mp hlt1
            have heq_r := ih r hrj hr_lt
            rw [hr_eq] at heq_r
            exact absurd (hst_mono.injective heq_r) (ne_of_gt hrj)
          · have heq_t := ih t hgt ht_lt
            rw [ht_eq] at heq_t
            exact absurd (hA_strict.injective heq_t) (ne_of_lt hgt)
    intro j
    rw [quasiPeriodic_eq_mod_add_div hk hA_qper j, hbase (j % k) (Nat.mod_lt _ hk)]
    have hdm : j = (j / k) * k + j % k := by rw [mul_comm]; exact (Nat.div_add_mod j k).symm
    conv_rhs => rw [hdm, add_mul, show (j / k) * k * S = k * ((j / k) * S) by ring, add_comm,
      Nat.add_mul_div_left _ _ hk]
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ k := by
    have : (3 : ℚ) ^ k < (2 : ℚ) ^ S := by exact_mod_cast hpow
    linarith
  have hq0_eq : q_sturm = (hhUpperNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k) := by
    have h0 := hA_rot 0 hk
    have hA0 : A 0 = 0 := by rw [hA_eq 0]; simp
    rw [hA0, rotWord_zero] at h0
    unfold q_sturm rationalCyclePoint hhUpperNum qHHUpperNum
    rw [hcnt, h0]
    congr 1; exact_mod_cast (Finset.sum_congr rfl fun j _ => by simp [hA_eq])
  have hodd_bounds : ∀ i < k,
      q_sturm ≤ (compStepQ^[A i]) q_sturm ∧
      (compStepQ^[A i]) q_sturm ≤ (hhLowerNum S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k) := by
    intro i hi
    rw [compStepQ_iter_rationalCyclePoint hS w (A i), hq0_eq]
    unfold rationalCyclePoint
    rw [vecOddCount_rotWord, hcnt, hA_rot i hi]
    constructor
    · refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hle_nat : hhUpperNum S k ≤ cycleSum k (fun j => A (i + j) - A i) := by
        unfold hhUpperNum qHHUpperNum cycleSum
        refine Finset.sum_le_sum fun j _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by
            dsimp only; rw [hA_eq, hA_eq]; exact sturm_floor_shift_ge hk i j))
      exact_mod_cast hle_nat
    · refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hle_nat : cycleSum k (fun j => A (i + j) - A i) ≤ hhLowerNum S k := by
        unfold hhLowerNum qHHLowerNum cycleSum
        refine Finset.sum_le_sum fun j _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by
            dsimp only; rw [hA_eq, hA_eq]; exact sturm_floor_shift_le_ceil hk i j))
      exact_mod_cast hle_nat
  have hall_min : ∀ s : ℕ, q_sturm ≤ (compStepQ^[s]) q_sturm := by
    have hmod_step : ∀ r : ℕ, (compStepQ^[r]) q_sturm = (compStepQ^[r % S]) q_sturm := fun r =>
      iter_mod_period compStepQ hS hper r
    have hpos_all : ∀ s : ℕ, 0 ≤ (compStepQ^[s]) q_sturm := by
      intro s
      rw [compStepQ_iter_rationalCyclePoint hS w s]
      unfold rationalCyclePoint
      rw [vecOddCount_rotWord, hcnt]
      exact div_nonneg (Nat.cast_nonneg _) hden_pos.le
    have hge_odd : ∀ s : ℕ, w ⟨s % S, Nat.mod_lt _ hS⟩ = true → q_sturm ≤ (compStepQ^[s]) q_sturm := by
      intro s hs
      rw [hmod_step s]
      have hmem : s % S ∈ (Finset.range k).image (fun j => (j * S) / k) := by
        simpa [w, sturmWord] using hs
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hi_eq⟩
      have hi_lt : i < k := Finset.mem_range.mp hi
      rw [← hi_eq, ← hA_eq i]
      exact (hodd_bounds i hi_lt).1
    intro s
    have hex_d : ∃ d ≤ S, w ⟨(s + d) % S, Nat.mod_lt _ hS⟩ = true := by
      refine ⟨(S - s % S) % S, le_of_lt (Nat.mod_lt _ hS), ?_⟩
      have h0 : (s + (S - s % S) % S) % S = 0 := by
        rw [Nat.add_mod_mod]
        have hdm := Nat.div_add_mod s S
        have hlt : s % S < S := Nat.mod_lt s hS
        have heq : s + (S - s % S) = (s / S + 1) * S := by
          rw [add_mul, one_mul, mul_comm (s / S) S]; omega
        rw [heq, Nat.mul_mod_left]
      have hfin : (⟨(s + (S - s % S) % S) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext h0
      rw [hfin]
      simp only [w, sturmWord, decide_eq_true_eq, Finset.mem_image, Finset.mem_range]
      exact ⟨0, hk, by simp⟩
    have hdown : ∀ d : ℕ, ∀ t : ℕ, w ⟨(t + d) % S, Nat.mod_lt _ hS⟩ = true →
        q_sturm ≤ (compStepQ^[t]) q_sturm := by
      intro d
      induction d with
      | zero => intro t ht; exact hge_odd t (by simpa using ht)
      | succ d ih =>
        intro t ht
        by_cases hnow : w ⟨t % S, Nat.mod_lt _ hS⟩ = true
        · exact hge_odd t hnow
        · have hnext : q_sturm ≤ (compStepQ^[t + 1]) q_sturm :=
            ih (t + 1) (by rwa [show t + 1 + d = t + (d + 1) by omega])
          have heven : ((compStepQ^[t]) q_sturm).num % 2 = 0 := by
            have hloc_t := isTwoLocal_compStepQ_iter t hloc
            rw [← two_dvd_ratToPadicInt_iff hloc_t]
            rcases (rational_cycle_bijection hS).1 w with ⟨_, hsh_w, hbits_w, hpsi_w, _⟩
            have hb0 : bit2 (Phi (ratToPadicInt ((compStepQ^[t]) q_sturm))) 0 = 0 := by
              rw [ratToPadicInt_compStepQ_iter t hloc, ← hpsi_w, Phi_compStep2_iter, Phi_Psi,
                bit2_shift2_iter_mod hS hsh_w t 0, zero_add, hbits_w ⟨t % S, Nat.mod_lt _ hS⟩]
              cases hwt : w ⟨t % S, Nat.mod_lt _ hS⟩
              · rfl
              · exact absurd hwt hnow
            rw [bit2_Phi_eq_collatzBit2] at hb0
            unfold collatzBit2 at hb0
            simp only [Function.iterate_zero, id_eq] at hb0
            by_cases hd : (2 : ℤ_[2]) ∣ ratToPadicInt ((compStepQ^[t]) q_sturm)
            · exact hd
            · simp only [hd, ↓reduceIte] at hb0
              exact absurd hb0 one_ne_zero
          have hhalf : (compStepQ^[t + 1]) q_sturm = (compStepQ^[t]) q_sturm / 2 := by
            rw [Function.iterate_succ_apply']
            change (if ((compStepQ^[t]) q_sturm).num % 2 = 0 then ((compStepQ^[t]) q_sturm) / 2
              else (3 * ((compStepQ^[t]) q_sturm) + 1) / 2) = _
            simp only [heven, ↓reduceIte]
          have hnn := hpos_all t
          linarith
    rcases hex_d with ⟨d, _, hd⟩
    exact hdown d s hd
  refine ⟨hloc, hper, hcnt, hq0_eq, hall_min, ?_, ?_⟩
  · rcases exists_sturm_max_rem (S := S) hk with ⟨i, hi, himax⟩
    rcases hA_lt i hi with ⟨hAi_lt, hAi_true⟩
    refine ⟨⟨A i, hAi_lt⟩, hAi_true, ?_⟩
    rw [compStepQ_iter_rationalCyclePoint hS w (A i)]
    unfold rationalCyclePoint hhLowerNum qHHLowerNum
    rw [vecOddCount_rotWord, hcnt, hA_rot i hi]
    congr 1
    have heq_nat : cycleSum k (fun j => A (i + j) - A i) =
        ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ ((j * S + k - 1) / k) := by
      unfold cycleSum
      exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [hA_eq (i + j), hA_eq i, himax j]
    exact_mod_cast heq_nat
  · intro s hs
    rw [iter_mod_period compStepQ hS hper s]
    have hmem : s % S ∈ (Finset.range k).image (fun j => (j * S) / k) := by
      simpa [w, sturmWord] using hs
    rcases Finset.mem_image.mp hmem with ⟨i, hi, hi_eq⟩
    have hi_lt : i < k := Finset.mem_range.mp hi
    rw [← hi_eq, ← hA_eq i]
    exact (hodd_bounds i hi_lt).2

/-! ### Strict Halbeisen–Hungerbühler Bounds on Positive Integer Collatz Cycles & Record Links -/

private theorem syracuseExpSum_qper {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseExpSum (j + k) n₀ = syracuseExpSum j n₀ + syracuseExpSum k n₀ := by
  induction j with
  | zero => simp [syracuseExpSum]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, syracuseExpSum, syracuseExpSum, ih,
      syracuseIter_add, hcyc]
    omega

private theorem syracuseExpSum_mono (n₀ : ℕ) : Monotone (fun j => syracuseExpSum j n₀) := by
  intro a b hab
  dsimp only
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, syracuseExpSum]; omega

private theorem syracuseExpSum_shift_eq {n₀ : ℕ} (i j : ℕ) :
    syracuseExpSum j (syracuseIter i n₀) = syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀ := by
  induction j with
  | zero => simp [syracuseExpSum]
  | succ j ih =>
    rw [syracuseExpSum, ih, ← add_assoc, syracuseExpSum, add_comm i j, syracuseIter_add]
    have hle : syracuseExpSum i n₀ ≤ syracuseExpSum (j + i) n₀ :=
      syracuseExpSum_mono n₀ (by omega)
    omega

/-- **Halbeisen–Hungerbühler (1997) Strict Integer Cycle Bounds (Upgraded via `SturmianCycles`)**:
for EVERY nontrivial positive odd Syracuse cycle (`1 < n₀`, `Odd n₀`, `0 < k`, `syracuseIter k n₀ = n₀`,
`S := syracuseExpSum k n₀`), BOTH combinatorial bounds are **strict**:
1. `(2^S - 3^k) * syrCycleMin n₀ k < hhUpperNum S k`,
2. `hhLowerNum S k < (2^S - 3^k) * syrCycleMax n₀ k`! -/
theorem halbeisen_hungerbuhler_syracuse_cycle_bounds {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    let S := syracuseExpSum k n₀
    (2 ^ S - 3 ^ k) * syrCycleMin n₀ k < hhUpperNum S k ∧
    hhLowerNum S k < (2 ^ S - 3 ^ k) * syrCycleMax n₀ k := by
  set S := syracuseExpSum k n₀
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hqper := syracuseExpSum_qper hcyc
  have hmono := syracuseExpSum_mono n₀
  have hshift_eq : ∀ i < k,
      (2 ^ S - 3 ^ k) * syracuseIter i n₀ =
        cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) := by
    intro i _
    have hrot_cyc := syracuse_cycle_rot_period hcyc i
    have hrot_S : syracuseExpSum k (syracuseIter i n₀) = S := syracuse_cycle_rot_expSum hcyc i
    have heq := syracuse_cycle_equation (syracuseIter_pos (by omega) i) (syracuseIter_odd hodd i) hk hrot_cyc
    rw [hrot_S] at heq
    have hsum : ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ syracuseExpSum j (syracuseIter i n₀) =
        cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) := by
      unfold cycleSum
      exact Finset.sum_congr rfl fun j _ => by rw [syracuseExpSum_shift_eq i j]
    have heq2 := heq.2
    rw [syracuseNum_eq_sum, hsum] at heq2
    rw [mul_comm]
    exact heq2
  constructor
  · rcases qHH_exists_shift_le (q := 3) (by decide) hk hmono hqper with ⟨i, hi, _, hle, hiff⟩
    rw [qCycleSum_three_eq_cycleSum] at hle hiff
    change cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) ≤ hhUpperNum S k at hle
    change (cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) = hhUpperNum S k) ↔ _ at hiff
    have hmin_le : syrCycleMin n₀ k ≤ syracuseIter i n₀ := syrCycleMin_le hi
    have hle_min : (2 ^ S - 3 ^ k) * syrCycleMin n₀ k ≤ hhUpperNum S k :=
      le_trans (Nat.mul_le_mul_left _ hmin_le) (by rw [hshift_eq i hi]; exact hle)
    refine lt_of_le_of_ne hle_min fun heq => ?_
    have hWi_eq : cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) =
        hhUpperNum S k := by
      have h1 : (2 ^ S - 3 ^ k) * syrCycleMin n₀ k ≤ (2 ^ S - 3 ^ k) * syracuseIter i n₀ :=
        Nat.mul_le_mul_left _ hmin_le
      rw [hshift_eq i hi] at h1
      omega
    have hsturm := hiff.mp hWi_eq
    have hm_gt1 : 1 < syracuseIter i n₀ := syracuseIter_gt_one_of_cycle hn hodd hk hcyc i
    have hm_odd : Odd (syracuseIter i n₀) := syracuseIter_odd hodd i
    have hm_cyc : syracuseIter k (syracuseIter i n₀) = syracuseIter i n₀ :=
      syracuse_cycle_rot_period hcyc i
    have hbal : ∀ a < k, ∀ b < k,
        cycleDelta k (syracuseExpSum k (syracuseIter i n₀))
          (fun j => syracuseExpSum j (syracuseIter i n₀)) a -
        cycleDelta k (syracuseExpSum k (syracuseIter i n₀))
          (fun j => syracuseExpSum j (syracuseIter i n₀)) b ≤ (k : ℤ) - 1 := by
      intro a ha b hb
      unfold cycleDelta; dsimp only
      rw [syracuse_cycle_rot_expSum hcyc i, syracuseExpSum_shift_eq i a, syracuseExpSum_shift_eq i b,
        hsturm a ha, hsturm b hb]
      have hda : (k : ℤ) * ((a * S / k : ℕ) : ℤ) + ((a * S % k : ℕ) : ℤ) = (a : ℤ) * (S : ℤ) := by
        exact_mod_cast Nat.div_add_mod (a * S) k
      have hdb : (k : ℤ) * ((b * S / k : ℕ) : ℤ) + ((b * S % k : ℕ) : ℤ) = (b : ℤ) * (S : ℤ) := by
        exact_mod_cast Nat.div_add_mod (b * S) k
      have hma : ((a * S % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt (a * S) hk
      have hmb : ((b * S % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt (b * S) hk
      change ((k : ℤ) * ((a * S / k : ℕ) : ℤ) - (a : ℤ) * (S : ℤ)) -
        ((k : ℤ) * ((b * S / k : ℕ) : ℤ) - (b : ℤ) * (S : ℤ)) ≤ (k : ℤ) - 1
      omega
    have hm1 := no_nontrivial_sturmian_cycle (by omega) hm_odd hk hm_cyc hbal
    omega
  · rcases qHH_exists_shift_ge (q := 3) (by decide) hk hmono hqper with ⟨i, hi, _, hge, hiff⟩
    rw [qCycleSum_three_eq_cycleSum] at hge hiff
    change hhLowerNum S k ≤ cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) at hge
    change (hhLowerNum S k = cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀)) ↔ _ at hiff
    have hmax_ge : syracuseIter i n₀ ≤ syrCycleMax n₀ k := le_syrCycleMax hi
    have hge_max : hhLowerNum S k ≤ (2 ^ S - 3 ^ k) * syrCycleMax n₀ k :=
      le_trans (by rw [hshift_eq i hi]; exact hge) (Nat.mul_le_mul_left _ hmax_ge)
    refine lt_of_le_of_ne hge_max fun heq => ?_
    have hWi_eq : hhLowerNum S k =
        cycleSum k (fun j => syracuseExpSum (i + j) n₀ - syracuseExpSum i n₀) := by
      have h1 : (2 ^ S - 3 ^ k) * syracuseIter i n₀ ≤ (2 ^ S - 3 ^ k) * syrCycleMax n₀ k :=
        Nat.mul_le_mul_left _ hmax_ge
      rw [hshift_eq i hi] at h1
      omega
    have hsturm := hiff.mp hWi_eq
    have hm_gt1 : 1 < syracuseIter i n₀ := syracuseIter_gt_one_of_cycle hn hodd hk hcyc i
    have hm_odd : Odd (syracuseIter i n₀) := syracuseIter_odd hodd i
    have hm_cyc : syracuseIter k (syracuseIter i n₀) = syracuseIter i n₀ :=
      syracuse_cycle_rot_period hcyc i
    have hbal : ∀ a < k, ∀ b < k,
        cycleDelta k (syracuseExpSum k (syracuseIter i n₀))
          (fun j => syracuseExpSum j (syracuseIter i n₀)) a -
        cycleDelta k (syracuseExpSum k (syracuseIter i n₀))
          (fun j => syracuseExpSum j (syracuseIter i n₀)) b ≤ (k : ℤ) - 1 := by
      intro a ha b hb
      unfold cycleDelta; dsimp only
      rw [syracuse_cycle_rot_expSum hcyc i, syracuseExpSum_shift_eq i a, syracuseExpSum_shift_eq i b,
        hsturm a ha, hsturm b hb]
      have hda : (k : ℤ) * (((a * S + k - 1) / k : ℕ) : ℤ) + (((a * S + k - 1) % k : ℕ) : ℤ) =
          (a : ℤ) * (S : ℤ) + (k : ℤ) - 1 := by
        have h1 : (a * S + k - 1 : ℕ) = k * ((a * S + k - 1) / k) + (a * S + k - 1) % k :=
          (Nat.div_add_mod _ k).symm
        have h1Z : ((a * S + k - 1 : ℕ) : ℤ) = (a : ℤ) * (S : ℤ) + (k : ℤ) - 1 := by
          have : 1 ≤ a * S + k := by omega
          omega
        linarith [show ((a * S + k - 1 : ℕ) : ℤ) =
          (k : ℤ) * (((a * S + k - 1) / k : ℕ) : ℤ) + (((a * S + k - 1) % k : ℕ) : ℤ) by exact_mod_cast h1]
      have hdb : (k : ℤ) * (((b * S + k - 1) / k : ℕ) : ℤ) + (((b * S + k - 1) % k : ℕ) : ℤ) =
          (b : ℤ) * (S : ℤ) + (k : ℤ) - 1 := by
        have h1 : (b * S + k - 1 : ℕ) = k * ((b * S + k - 1) / k) + (b * S + k - 1) % k :=
          (Nat.div_add_mod _ k).symm
        have h1Z : ((b * S + k - 1 : ℕ) : ℤ) = (b : ℤ) * (S : ℤ) + (k : ℤ) - 1 := by
          have : 1 ≤ b * S + k := by omega
          omega
        linarith [show ((b * S + k - 1 : ℕ) : ℤ) =
          (k : ℤ) * (((b * S + k - 1) / k : ℕ) : ℤ) + (((b * S + k - 1) % k : ℕ) : ℤ) by exact_mod_cast h1]
      have hma : (((a * S + k - 1) % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt _ hk
      have hmb : (((b * S + k - 1) % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt _ hk
      change ((k : ℤ) * (((a * S + k - 1) / k : ℕ) : ℤ) - (a : ℤ) * (S : ℤ)) -
        ((k : ℤ) * (((b * S + k - 1) / k : ℕ) : ℤ) - (b : ℤ) * (S : ℤ)) ≤ (k : ℤ) - 1
      omega
    have hm1 := no_nontrivial_sturmian_cycle (by omega) hm_odd hk hm_cyc hbal
    omega

/-- **Exact Closed-Form Geometric Upper Bound (Eliahou's Bound from `M_HH(S, k)`)**:
for ALL `1 ≤ k`, `1 ≤ S` with `3^k < 2^S`,
`(hhUpperNum S k : ℝ) / ((2 : ℝ) ^ S - (3 : ℝ) ^ k) ≤ 1 / ((2 : ℝ) ^ ((S : ℝ) / k) - 3)`! -/
theorem hhUpperNum_le_eliahou_closed_form {S k : ℕ} (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    (hhUpperNum S k : ℝ) / ((2 : ℝ) ^ S - (3 : ℝ) ^ k) ≤
      1 / ((2 : ℝ) ^ ((S : ℝ) / (k : ℝ)) - 3) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set α : ℝ := (2 : ℝ) ^ ((S : ℝ) / (k : ℝ))
  have hα_pow : α ^ k = (2 : ℝ) ^ S := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ hk_pos.ne', Real.rpow_natCast]
  have hα_gt3 : 3 < α := by
    by_contra hle; push Not at hle
    have h1 : α ^ k ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by dsimp only [α]; positivity) hle k
    rw [hα_pow] at h1
    have h2 : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hpow
    linarith
  have hdiff_pos : 0 < α - 3 := sub_pos.mpr hα_gt3
  have hden_pos : 0 < (2 : ℝ) ^ S - (3 : ℝ) ^ k := by
    have : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hpow
    linarith
  have hgeom : (∑ j ∈ Finset.range k, (3 : ℝ) ^ (k - 1 - j) * α ^ j) * (α - 3) =
      (2 : ℝ) ^ S - (3 : ℝ) ^ k := by
    rw [← hα_pow]
    have hgen : ∀ (x : ℝ) (n : ℕ),
        (∑ j ∈ Finset.range n, (3 : ℝ) ^ (n - 1 - j) * x ^ j) * (x - 3) = x ^ n - (3 : ℝ) ^ n := by
      intro x n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_mul]
        have hhead : ∑ j ∈ Finset.range n, (3 : ℝ) ^ (n - j) * x ^ j =
            3 * ∑ j ∈ Finset.range n, (3 : ℝ) ^ (n - 1 - j) * x ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < n := Finset.mem_range.mp hj
          rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']; ring
        rw [hhead, mul_assoc, ih, pow_succ, pow_succ]; ring
    exact hgen α k
  have hsum_le : (hhUpperNum S k : ℝ) ≤ ∑ j ∈ Finset.range k, (3 : ℝ) ^ (k - 1 - j) * α ^ j := by
    unfold hhUpperNum qHHUpperNum
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiv_le : (((j * S) / k : ℕ) : ℝ) ≤ (j : ℝ) * ((S : ℝ) / (k : ℝ)) := by
      have hnat : ((j * S) / k) * k ≤ j * S := Nat.div_mul_le_self (j * S) k
      have hR : (((j * S) / k : ℕ) : ℝ) * (k : ℝ) ≤ (j : ℝ) * (S : ℝ) := by exact_mod_cast hnat
      rw [mul_div_assoc', le_div_iff₀ hk_pos]; linarith
    dsimp only [α]
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((S : ℝ) / (k : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
  rw [div_le_div_iff₀ hden_pos hdiff_pos, one_mul]
  linarith [mul_le_mul_of_nonneg_right hsum_le hdiff_pos.le]

/-- **Halbeisen–Hungerbühler + `DeepCycleBound` (`917505`) Diophantine Restriction**:
for EVERY nontrivial positive odd Syracuse cycle (`1 < n₀`, `Odd n₀`, `0 < k`, `syracuseIter k n₀ = n₀`,
`S := syracuseExpSum k n₀`), `917505 * (2^S - 3^k) < hhUpperNum S k`! -/
theorem halbeisen_hungerbuhler_deep_cycle_bound {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    let S := syracuseExpSum k n₀
    917505 * (2 ^ S - 3 ^ k) < hhUpperNum S k := by
  have hhh := (halbeisen_hungerbuhler_syracuse_cycle_bounds hn hodd hk hcyc).1
  have hmin_ge : 917505 ≤ syrCycleMin n₀ k := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, _, himin⟩
    have hgt1 : 1 < syrCycleMin n₀ k := by rw [← himin]; exact syracuseIter_gt_one_of_cycle hn hodd hk hcyc imin
    have hodd_m : Odd (syrCycleMin n₀ k) := by rw [← himin]; exact syracuseIter_odd hodd imin
    have hper : SyracusePeriodic (syrCycleMin n₀ k) :=
      ⟨k, hk, by rw [← himin]; exact syracuse_cycle_rot_period hcyc imin⟩
    by_contra hlt; push Not at hlt
    have := syracuse_no_nontrivial_cycle_le_917504 hodd_m (by omega) hper; omega
  have hmul : (2 ^ syracuseExpSum k n₀ - 3 ^ k) * 917505 ≤
      (2 ^ syracuseExpSum k n₀ - 3 ^ k) * syrCycleMin n₀ k := Nat.mul_le_mul_left _ hmin_ge
  rw [mul_comm] at hmul
  exact lt_of_le_of_lt hmul hhh

/-- **Halbeisen–Hungerbühler + Record `κ = 7.39` (`RecordRhinAndPostPNTCycles`) Upper Bound**:
there exists `C > 0` such that for ALL `k ≥ 1, S ≥ 1` with `3^k < 2^S`, even the sharpest
combinatorial Halbeisen–Hungerbühler cycle-minimum ceiling satisfies
`(hhUpperNum S k : ℝ) / ((2 : ℝ) ^ S - (3 : ℝ) ^ k) ≤ C * (k : ℝ) ^ ((839 : ℝ) / 100)`! -/
theorem halbeisen_hungerbuhler_rhin_739_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S → 3 ^ k < 2 ^ S →
      (hhUpperNum S k : ℝ) / ((2 : ℝ) ^ S - (3 : ℝ) ^ k) ≤ C * (k : ℝ) ^ ((839 : ℝ) / 100) := by
  rcases record_pnt_rhin_log2_log3_739 with ⟨c, hc, hRhin⟩
  refine ⟨(3 * c)⁻¹, by positivity, fun k S hk hS hpow => ?_⟩
  have h1 := hhUpperNum_le_eliahou_closed_form hk hpow
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hR : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hlow := hRhin k S hk hS
  rw [abs_of_pos hgap_pos] at hlow
  -- `2^(S/k) - 3 = 3 * (exp((S log 2 - k log 3) / k) - 1) ≥ 3 * (S log 2 - k log 3) / k ≥ 3 * c * k^(-839/100)`!
  have h2_sub_3 : 3 * c * (k : ℝ) ^ (-(839 / 100 : ℝ)) ≤ (2 : ℝ) ^ ((S : ℝ) / (k : ℝ)) - 3 := by
    have hexp_eq : (2 : ℝ) ^ ((S : ℝ) / (k : ℝ)) =
        3 * Real.exp (((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) / (k : ℝ)) := by
      rw [sub_div, mul_div_cancel_left₀ _ hk_pos.ne', Real.exp_sub, Real.exp_log (by norm_num),
        mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hexp_ge := Real.add_one_le_exp (((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) / (k : ℝ))
    have h3exp : 3 * (((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) / (k : ℝ)) ≤
        (2 : ℝ) ^ ((S : ℝ) / (k : ℝ)) - 3 := by
      rw [hexp_eq]; linarith
    have hk_comb : (k : ℝ) ^ (-(739 / 100 : ℝ)) / (k : ℝ) = (k : ℝ) ^ (-(839 / 100 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos]; norm_num
    have hdiv := div_le_div_of_nonneg_right hlow hk_pos.le
    rw [mul_div_assoc, hk_comb] at hdiv
    linarith
  have hinv_le : 1 / ((2 : ℝ) ^ ((S : ℝ) / (k : ℝ)) - 3) ≤
      (3 * c)⁻¹ * (k : ℝ) ^ ((839 : ℝ) / 100) := by
    have hpos_l : 0 < 3 * c * (k : ℝ) ^ (-(839 / 100 : ℝ)) := by positivity
    calc 1 / ((2 : ℝ) ^ ((S : ℝ) / (k : ℝ)) - 3)
        ≤ 1 / (3 * c * (k : ℝ) ^ (-(839 / 100 : ℝ))) := one_div_le_one_div_of_le hpos_l h2_sub_3
      _ = (3 * c)⁻¹ * ((k : ℝ) ^ (-(839 / 100 : ℝ)))⁻¹ := by rw [one_div, mul_inv]
      _ = (3 * c)⁻¹ * (k : ℝ) ^ ((839 : ℝ) / 100) := by
          rw [← Real.rpow_neg hk_pos.le, neg_neg]
  exact le_trans h1 hinv_le

end HalbeisenHungerbuhler

/-!
## Part 2. Generalized `q n + 1` Maps (`q ≥ 5` Odd, Especially `5n + 1`)
-/

section QMapsCore

/-- One step of the uncompressed `q n + 1` map on `ℕ`. -/
def qCollatzStep (q n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else q * n + 1

/-- The `k`-th iterate of `qCollatzStep q`. -/
def qCollatzIter (q k n : ℕ) : ℕ :=
  ((qCollatzStep q)^[k]) n

/-- One step of the compressed `q n + 1` map on `ℕ`. -/
def qCompStep (q n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (q * n + 1) / 2

/-- The `k`-th iterate of `qCompStep q`. -/
def qCompIter (q k n : ℕ) : ℕ :=
  ((qCompStep q)^[k]) n

/-- Number of odd iterates among `qCompIter q 0 n, ..., qCompIter q (k - 1) n`. -/
def qCompOddCount (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + qCompOddCount q k (qCompStep q n)

/-- Exact additive affine term `c_q(k, n)` in `2^k * qCompIter q k n = q^(qCompOddCount q k n) * n + c_q(k, n)`. -/
def qCompConst (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
    if n % 2 = 0 then 2 * qCompConst q k (qCompStep q n)
    else q ^ qCompOddCount q k (qCompStep q n) + 2 * qCompConst q k (qCompStep q n)

/-- The `2`-adic valuation `v₂(q * n + 1)` (computable via `twoVal`, matching `padicValNat 2`). -/
def qSyrVal (q n : ℕ) : ℕ :=
  twoVal (q * n + 1)

/-- The accelerated `q`-Syracuse map `(q * n + 1) / 2^{v₂(q * n + 1)}`. -/
def qSyrStep (q n : ℕ) : ℕ :=
  stripTwos (q * n + 1)

/-- The `k`-th iterate of `qSyrStep q`. -/
def qSyrIter (q k n : ℕ) : ℕ :=
  ((qSyrStep q)^[k]) n

/-- Cumulative `2`-adic exponent sum `∑_{j < k} qSyrVal q (qSyrIter q j n)`. -/
def qSyrExpSum (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => qSyrExpSum q k n + qSyrVal q (qSyrIter q k n)

/-- Parity vector `Fin k → Bool` of `n` under `qCompStep q`. -/
def qCompParityVec (q k n : ℕ) : Fin k → Bool :=
  fun i => decide (qCompIter q i.1 n % 2 = 1)

theorem qCompStep_even {q n : ℕ} (h : n % 2 = 0) : qCompStep q n = n / 2 := by
  simp [qCompStep, h]

theorem qCompStep_odd {q n : ℕ} (h : n % 2 = 1) : qCompStep q n = (q * n + 1) / 2 := by
  simp [qCompStep, h]

theorem qCompIter_zero (q n : ℕ) : qCompIter q 0 n = n := rfl

theorem qCompIter_succ (q k n : ℕ) : qCompIter q (k + 1) n = qCompIter q k (qCompStep q n) :=
  Function.iterate_succ_apply (qCompStep q) k n

theorem qCompIter_succ' (q k n : ℕ) : qCompIter q (k + 1) n = qCompStep q (qCompIter q k n) :=
  Function.iterate_succ_apply' (qCompStep q) k n

theorem qCompIter_add (q j k n : ℕ) : qCompIter q (j + k) n = qCompIter q j (qCompIter q k n) :=
  Function.iterate_add_apply (qCompStep q) j k n

theorem qCompOddCount_succ_right (q k n : ℕ) :
    qCompOddCount q (k + 1) n = qCompOddCount q k n + if qCompIter q k n % 2 = 0 then 0 else 1 := by
  induction k generalizing n with
  | zero => simp only [zero_add, qCompOddCount, qCompIter_zero, add_zero]
            rfl
  | succ k ih =>
    conv_lhs => rw [qCompOddCount]
    rw [qCompIter_succ, ih (qCompStep q n)]
    conv_rhs => rw [qCompOddCount]
    omega

theorem qCompOddCount_add (q j k n : ℕ) :
    qCompOddCount q (j + k) n = qCompOddCount q j n + qCompOddCount q k (qCompIter q j n) := by
  induction j generalizing n with
  | zero => simp only [zero_add, qCompOddCount, qCompIter_zero]
  | succ j ih =>
    rw [Nat.succ_add, qCompOddCount, qCompOddCount, qCompIter_succ, ih (qCompStep q n)]
    omega

theorem qCompOddCount_mono (q n : ℕ) : Monotone (fun k => qCompOddCount q k n) := by
  intro a b hab
  dsimp only
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [qCompOddCount_add]; omega

/-- Exact affine identity for `qCompIter q` whenever `Odd q`:
`2^k * qCompIter q k n = q^(qCompOddCount q k n) * n + qCompConst q k n`. -/
theorem qComp_affine {q : ℕ} (hq : Odd q) (k n : ℕ) :
    2 ^ k * qCompIter q k n = q ^ qCompOddCount q k n * n + qCompConst q k n := by
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq
  induction k generalizing n with
  | zero => simp [qCompIter_zero, qCompOddCount, qCompConst]
  | succ k ih =>
    rw [qCompIter_succ, qCompOddCount, qCompConst]
    have hih := ih (qCompStep q n)
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, zero_add]
      have h2s : 2 * qCompStep q n = n := by rw [qCompStep_even he]; omega
      calc 2 ^ (k + 1) * qCompIter q k (qCompStep q n)
          = 2 * (2 ^ k * qCompIter q k (qCompStep q n)) := by ring
        _ = 2 * (q ^ qCompOddCount q k (qCompStep q n) * qCompStep q n +
              qCompConst q k (qCompStep q n)) := by rw [hih]
        _ = q ^ qCompOddCount q k (qCompStep q n) * (2 * qCompStep q n) +
              2 * qCompConst q k (qCompStep q n) := by ring
        _ = q ^ qCompOddCount q k (qCompStep q n) * n + 2 * qCompConst q k (qCompStep q n) := by
              rw [h2s]
    · have hodd : n % 2 = 1 := by omega
      simp only [he, ↓reduceIte]
      have h2s : 2 * qCompStep q n = q * n + 1 := by
        rw [qCompStep_odd hodd]
        have hev : (q * n + 1) % 2 = 0 := by
          have hqm : (q * n) % 2 = 1 := by rw [Nat.mul_mod, hq_mod, hodd]
          omega
        omega
      calc 2 ^ (k + 1) * qCompIter q k (qCompStep q n)
          = 2 * (2 ^ k * qCompIter q k (qCompStep q n)) := by ring
        _ = 2 * (q ^ qCompOddCount q k (qCompStep q n) * qCompStep q n +
              qCompConst q k (qCompStep q n)) := by rw [hih]
        _ = q ^ qCompOddCount q k (qCompStep q n) * (2 * qCompStep q n) +
              2 * qCompConst q k (qCompStep q n) := by ring
        _ = q ^ qCompOddCount q k (qCompStep q n) * (q * n + 1) +
              2 * qCompConst q k (qCompStep q n) := by rw [h2s]
        _ = q ^ (1 + qCompOddCount q k (qCompStep q n)) * n +
              (q ^ qCompOddCount q k (qCompStep q n) + 2 * qCompConst q k (qCompStep q n)) := by
              rw [add_comm 1, pow_succ]; ring

/-- Immediate multiplicative lower bound for `qCompIter q` (dropping the nonnegative `+ qCompConst`!). -/
theorem qComp_mul_lower {q : ℕ} (hq : Odd q) (k n : ℕ) :
    q ^ qCompOddCount q k n * n ≤ 2 ^ k * qCompIter q k n := by
  rw [qComp_affine hq k n]; exact Nat.le_add_right _ _

/-- Exact mod-`2^k` affine translation formula for `qCompIter q` (valid for EVERY odd `q`!). -/
theorem qCompIter_add_pow_two {q : ℕ} (hq : Odd q) (k n t : ℕ) :
    qCompIter q k (n + 2 ^ k * t) = qCompIter q k n + q ^ qCompOddCount q k n * t ∧
    qCompOddCount q k (n + 2 ^ k * t) = qCompOddCount q k n := by
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq
  induction k generalizing n t with
  | zero => simp [qCompIter_zero, qCompOddCount]
  | succ k ih =>
    have hpar : (n + 2 ^ (k + 1) * t) % 2 = n % 2 := by
      have : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
      omega
    have hstep : qCompStep q (n + 2 ^ (k + 1) * t) =
        qCompStep q n + 2 ^ k * (if n % 2 = 0 then t else q * t) := by
      by_cases he : n % 2 = 0
      · have he' : (n + 2 ^ (k + 1) * t) % 2 = 0 := by omega
        simp only [he, ↓reduceIte]
        rw [qCompStep_even he', qCompStep_even he]
        have : n + 2 ^ (k + 1) * t = n + 2 * (2 ^ k * t) := by ring
        omega
      · have hodd : n % 2 = 1 := by omega
        have hodd' : (n + 2 ^ (k + 1) * t) % 2 = 1 := by omega
        simp only [he, ↓reduceIte]
        rw [qCompStep_odd hodd', qCompStep_odd hodd]
        have hrew : q * (n + 2 ^ (k + 1) * t) + 1 = (q * n + 1) + 2 * (2 ^ k * (q * t)) := by ring
        omega
    rw [qCompIter_succ, qCompIter_succ, qCompOddCount, qCompOddCount, hpar, hstep]
    rcases ih (qCompStep q n) (if n % 2 = 0 then t else q * t) with ⟨hiter, hcnt⟩
    rw [hiter, hcnt]
    refine ⟨?_, rfl⟩
    by_cases he : n % 2 = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      rw [add_comm 1, pow_succ]; ring

/-- `qCompParityVec q k` depends only on `n % 2^k` (for every odd `q`). -/
theorem qCompParityVec_add_pow_two {q : ℕ} (hq : Odd q) (k n t : ℕ) :
    qCompParityVec q k (n + 2 ^ k * t) = qCompParityVec q k n := by
  funext i
  simp only [qCompParityVec]
  have hsplit : k = i.1 + (k - i.1) := by omega
  have hpow : 2 ^ k * t = 2 ^ i.1 * (2 ^ (k - i.1) * t) := by
    conv_lhs => rw [hsplit, pow_add]
    ring
  rw [hpow, (qCompIter_add_pow_two hq i.1 n (2 ^ (k - i.1) * t)).1]
  have h2dvd : 2 ∣ 2 ^ (k - i.1) := dvd_pow_self 2 (by omega)
  rcases h2dvd with ⟨u, hu⟩
  have hmod : (qCompIter q i.1 n + q ^ qCompOddCount q i.1 n * (2 ^ (k - i.1) * t)) % 2 =
      qCompIter q i.1 n % 2 := by
    rw [hu]
    have : q ^ qCompOddCount q i.1 n * (2 * u * t) = 2 * (q ^ qCompOddCount q i.1 n * u * t) := by ring
    omega
  rw [hmod]

theorem qCompParityVec_mod {q : ℕ} (hq : Odd q) (k n : ℕ) :
    qCompParityVec q k (n % 2 ^ k) = qCompParityVec q k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (qCompParityVec_add_pow_two hq k (n % 2 ^ k) (n / 2 ^ k)).symm

private theorem odd_pow_mod_two {q : ℕ} (hq : Odd q) (m : ℕ) : q ^ m % 2 = 1 := by
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hq1]

/-- **Terras's Exact `2`-Adic Parity-Vector Bijection for EVERY Odd `q`**:
`r : Fin (2^k) ↦ qCompParityVec q k r.1` is a bijection onto `Fin k → Bool`! -/
theorem qCompParityVec_bijective {q : ℕ} (hq : Odd q) (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => qCompParityVec q k r.1) := by
  have hinj : Function.Injective (fun r : Fin (2 ^ k) => qCompParityVec q k r.1) := by
    induction k with
    | zero => intro r₁ r₂ _; exact Fin.ext (by omega)
    | succ k ih =>
      intro r₁ r₂ heq
      have hpre : qCompParityVec q k r₁.1 = qCompParityVec q k r₂.1 := by
        funext i; simpa [qCompParityVec] using congrFun heq i.castSucc
      have hmod_vec : qCompParityVec q k (r₁.1 % 2 ^ k) = qCompParityVec q k (r₂.1 % 2 ^ k) := by
        rw [qCompParityVec_mod hq, qCompParityVec_mod hq, hpre]
      let f₁ : Fin (2 ^ k) := ⟨r₁.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let f₂ : Fin (2 ^ k) := ⟨r₂.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      have hfeq : f₁ = f₂ := ih hmod_vec
      have hmod_eq : r₁.1 % 2 ^ k = r₂.1 % 2 ^ k := congrArg Fin.val hfeq
      set r₀ := r₁.1 % 2 ^ k
      set t₁ := r₁.1 / 2 ^ k
      set t₂ := r₂.1 / 2 ^ k
      have hr₁ : r₁.1 = r₀ + 2 ^ k * t₁ := (Nat.mod_add_div r₁.1 (2 ^ k)).symm
      have hr₂ : r₂.1 = r₀ + 2 ^ k * t₂ := by rw [hmod_eq]; exact (Nat.mod_add_div r₂.1 (2 ^ k)).symm
      have ht₁ : t₁ < 2 := Nat.div_lt_of_lt_mul (by
        have h : r₁.1 < 2 ^ k * 2 := by calc r₁.1 < 2 ^ (k + 1) := r₁.2
          _ = 2 ^ k * 2 := pow_succ 2 k
        linarith)
      have ht₂ : t₂ < 2 := Nat.div_lt_of_lt_mul (by
        have h : r₂.1 < 2 ^ k * 2 := by calc r₂.1 < 2 ^ (k + 1) := r₂.2
          _ = 2 ^ k * 2 := pow_succ 2 k
        linarith)
      have hlast := congrFun heq (Fin.last k)
      simp only [qCompParityVec, Fin.val_last] at hlast
      simp only [hr₁, hr₂, (qCompIter_add_pow_two hq k r₀ t₁).1, (qCompIter_add_pow_two hq k r₀ t₂).1] at hlast
      have hqodd : q ^ qCompOddCount q k r₀ % 2 = 1 := odd_pow_mod_two hq _
      have ht_eq : t₁ = t₂ := by
        by_contra hne
        have hpar_ne : (qCompIter q k r₀ + q ^ qCompOddCount q k r₀ * t₁) % 2 ≠
            (qCompIter q k r₀ + q ^ qCompOddCount q k r₀ * t₂) % 2 := by
          by_cases h0 : t₁ = 0
          · have h2 : t₂ = 1 := by
              have : t₂ ≠ 0 := fun hz => hne (h0.trans hz.symm)
              exact Nat.le_antisymm (Nat.lt_succ_iff.mp ht₂) (Nat.pos_of_ne_zero this)
            rw [h0, h2, mul_zero, add_zero, mul_one]; omega
          · have h1 : t₁ = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp ht₁) (Nat.pos_of_ne_zero h0)
            have h2 : t₂ = 0 := by
              by_contra hz
              have h21 : t₂ = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp ht₂) (Nat.pos_of_ne_zero hz)
              exact hne (h1.trans h21.symm)
            rw [h1, h2, mul_zero, add_zero, mul_one]; omega
        have hpar_eq : ((qCompIter q k r₀ + q ^ qCompOddCount q k r₀ * t₁) % 2 = 1) ↔
            ((qCompIter q k r₀ + q ^ qCompOddCount q k r₀ * t₂) % 2 = 1) := by
          simpa using congrArg (· = true) hlast
        omega
      exact Fin.ext (by rw [hr₁, hr₂, ht_eq])
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩

/-- Exact binomial distribution of `qCompOddCount q k` over `Fin (2^k)` for EVERY odd `q`! -/
theorem card_qCompOddCount_eq {q : ℕ} (hq : Odd q) (k m : ℕ) :
    (Finset.univ.filter (fun r : Fin (2 ^ k) => qCompOddCount q k r.1 = m)).card =
      Nat.choose k m := by
  have hcnt_vec : ∀ n : ℕ, qCompOddCount q k n =
      (Finset.univ.filter (fun i : Fin k => qCompParityVec q k n i = true)).card := by
    intro n
    have hsum : qCompOddCount q k n = ∑ i ∈ Finset.range k, if qCompIter q i n % 2 = 1 then 1 else 0 := by
      induction k with
      | zero => simp [qCompOddCount]
      | succ k ih =>
        rw [qCompOddCount_succ_right, ih, Finset.sum_range_succ]
        have : (if qCompIter q k n % 2 = 0 then 0 else 1) =
            if qCompIter q k n % 2 = 1 then 1 else 0 := by split_ifs <;> omega
        rw [this]
    unfold qCompParityVec
    rw [hsum, Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if decide (qCompIter q i n % 2 = 1) = true then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ => by simp
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) := Equiv.ofBijective _ (qCompParityVec_bijective hq k)
  have h1 : (Finset.univ.filter (fun r : Fin (2 ^ k) => qCompOddCount q k r.1 = m)).card =
      (Finset.univ.filter (fun v : Fin k → Bool =>
        (Finset.univ.filter (fun i : Fin k => v i = true)).card = m)).card := by
    refine Finset.card_bij (fun r _ => e r)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        simpa [e, hcnt_vec] using hr)
      (fun r₁ _ r₂ _ h => e.injective h)
      (fun v hv => by
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hcnt_vec]
        have : qCompParityVec q k (e.symm v).1 = v := e.apply_symm_apply v
        rwa [this])
  rw [h1]
  have h2 : (Finset.univ.filter (fun v : Fin k → Bool =>
      (Finset.univ.filter (fun i : Fin k => v i = true)).card = m)).card =
      (Finset.univ.powersetCard m : Finset (Finset (Fin k))).card := by
    refine Finset.card_bij (fun v _ => Finset.univ.filter (fun i : Fin k => v i = true))
      (fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩)
      (fun v₁ _ v₂ _ heq => by
        funext i
        have hi : i ∈ Finset.univ.filter (fun j : Fin k => v₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin k => v₂ j = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all)
      (fun s hs => by
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : Finset.univ.filter (fun i : Fin k => decide (i ∈ s) = true) = s := by
            ext i; simp
          rw [this]; exact hs.2
        · ext i; simp)
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Exact `q`-Syracuse Identities, Affine Formula, & `qCompIter` Correspondence -/

theorem qSyrVal_mul_qSyrStep (q n : ℕ) : 2 ^ qSyrVal q n * qSyrStep q n = q * n + 1 :=
  twoVal_mul_stripTwos (q * n + 1)

theorem qSyrVal_pos {q n : ℕ} (hq : Odd q) (hodd : Odd n) : 1 ≤ qSyrVal q n := by
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
  have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hev : (q * n + 1) % 2 = 0 := by
    have : (q * n) % 2 = 1 := by rw [Nat.mul_mod, hq1, hn1]
    omega
  unfold qSyrVal
  rw [twoVal_even (by omega) hev]; omega

theorem qSyrStep_odd (q n : ℕ) : Odd (qSyrStep q n) :=
  Nat.odd_iff.mpr (stripTwos_mod_two (by omega))

theorem qSyrIter_odd {q n : ℕ} (hodd : Odd n) (r : ℕ) : Odd (qSyrIter q r n) := by
  induction r generalizing n with
  | zero => exact hodd
  | succ r ih => rw [qSyrIter, Function.iterate_succ_apply]; exact ih (qSyrStep_odd q n)

theorem qSyrIter_zero (q n : ℕ) : qSyrIter q 0 n = n := rfl

theorem qSyrIter_succ (q k n : ℕ) : qSyrIter q (k + 1) n = qSyrIter q k (qSyrStep q n) :=
  Function.iterate_succ_apply (qSyrStep q) k n

theorem qSyrIter_succ' (q k n : ℕ) : qSyrIter q (k + 1) n = qSyrStep q (qSyrIter q k n) :=
  Function.iterate_succ_apply' (qSyrStep q) k n

theorem qSyrIter_add (q j k n : ℕ) : qSyrIter q (j + k) n = qSyrIter q j (qSyrIter q k n) :=
  Function.iterate_add_apply (qSyrStep q) j k n

theorem qSyrExpSum_eq_sum (q r n : ℕ) :
    qSyrExpSum q r n = ∑ j ∈ Finset.range r, qSyrVal q (qSyrIter q j n) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [qSyrExpSum, ih, Finset.sum_range_succ]

/-- Exact `q`-Syracuse affine identity:
`2^(qSyrExpSum q r n) * qSyrIter q r n = q^r * n + qCycleSum q r (fun j => qSyrExpSum q j n)`. -/
theorem qSyr_affine (q r n : ℕ) :
    2 ^ qSyrExpSum q r n * qSyrIter q r n =
      q ^ r * n + qCycleSum q r (fun j => qSyrExpSum q j n) := by
  induction r with
  | zero => simp [qSyrExpSum, qSyrIter_zero, qCycleSum]
  | succ r ih =>
    rw [qSyrExpSum, pow_add, mul_assoc, qSyrIter_succ', qSyrVal_mul_qSyrStep]
    have hmul : 2 ^ qSyrExpSum q r n * (q * qSyrIter q r n + 1) =
        q * (2 ^ qSyrExpSum q r n * qSyrIter q r n) + 2 ^ qSyrExpSum q r n := by ring
    rw [hmul, ih]
    have hsum : qCycleSum q (r + 1) (fun j => qSyrExpSum q j n) =
        q * qCycleSum q r (fun j => qSyrExpSum q j n) + 2 ^ qSyrExpSum q r n := by
      unfold qCycleSum
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < r := Finset.mem_range.mp hj
      rw [show r - j = (r - 1 - j) + 1 by omega, pow_succ']; ring
    rw [hsum, pow_succ']; ring

/-- Exact one-step correspondence between `qSyrStep q` and `qCompIter q (qSyrVal q n)` for odd `n`. -/
private theorem qCompIter_qSyrVal_eq {q n : ℕ} (hq : Odd q) (hodd : Odd n) :
    qCompIter q (qSyrVal q n) n = qSyrStep q n ∧ qCompOddCount q (qSyrVal q n) n = 1 := by
  have hv_pos : 1 ≤ qSyrVal q n := qSyrVal_pos hq hodd
  have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
  -- Helper: dividing out `d` factors of `2` from `2^d * m` takes `d` even `qCompStep`s!
  have heven_strip : ∀ d m : ℕ, qCompIter q d (2 ^ d * m) = m ∧ qCompOddCount q d (2 ^ d * m) = 0 := by
    intro d
    induction d with
    | zero => intro m; simp [qCompIter_zero, qCompOddCount]
    | succ d ih =>
      intro m
      have h2m : (2 ^ (d + 1) * m) % 2 = 0 := by
        have : 2 ^ (d + 1) * m = 2 * (2 ^ d * m) := by ring
        omega
      have hdiv : (2 ^ (d + 1) * m) / 2 = 2 ^ d * m := by
        have : 2 ^ (d + 1) * m = 2 * (2 ^ d * m) := by ring
        omega
      rw [qCompIter_succ, qCompOddCount, qCompStep_even h2m, hdiv]
      simp only [h2m, ↓reduceIte, zero_add]
      exact ih m
  have h1step : qCompStep q n = 2 ^ (qSyrVal q n - 1) * qSyrStep q n := by
    rw [qCompStep_odd hn1]
    have hmul := qSyrVal_mul_qSyrStep q n
    have hpow : 2 ^ qSyrVal q n = 2 * 2 ^ (qSyrVal q n - 1) := by
      have hv1 : qSyrVal q n = (qSyrVal q n - 1) + 1 := by omega
      conv_lhs => rw [hv1, pow_succ']
    rw [hpow, mul_assoc] at hmul
    omega
  rw [show qSyrVal q n = (qSyrVal q n - 1) + 1 by omega, qCompIter_succ, qCompOddCount]
  simp only [show n % 2 ≠ 0 by omega, ↓reduceIte, h1step]
  rcases heven_strip (qSyrVal q n - 1) (qSyrStep q n) with ⟨hi, hc⟩
  exact ⟨hi, by omega⟩

/-- Exact multi-step correspondence: `qCompIter q (qSyrExpSum q r n) n = qSyrIter q r n` and
`qCompOddCount q (qSyrExpSum q r n) n = r` for every odd `q` and odd `n`! -/
theorem qCompIter_qSyrExpSum_eq {q n : ℕ} (hq : Odd q) (hodd : Odd n) (r : ℕ) :
    qCompIter q (qSyrExpSum q r n) n = qSyrIter q r n ∧
    qCompOddCount q (qSyrExpSum q r n) n = r := by
  induction r with
  | zero => simp [qSyrExpSum, qCompIter_zero, qSyrIter_zero, qCompOddCount]
  | succ r ih =>
    rw [qSyrExpSum, qSyrIter_succ']
    rcases ih with ⟨hiter, hcnt⟩
    rw [add_comm (qSyrExpSum q r n), qCompIter_add, hiter]
    rw [add_comm (qSyrVal q _), qCompOddCount_add, hcnt, hiter]
    rcases qCompIter_qSyrVal_eq hq (qSyrIter_odd hodd r) with ⟨hstep, hsc⟩
    exact ⟨hstep, by omega⟩

/-- **Exact Equivalence between `q`-Syracuse Valuation Sum and `qCompOddCount`**:
for EVERY odd `q`, EVERY odd `n`, and EVERY `r, M : ℕ`:
`qSyrExpSum q r n ≤ M ↔ r + 1 ≤ qCompOddCount q (M + 1) n`! -/
theorem qSyrExpSum_le_iff_qCompOddCount {q n : ℕ} (hq : Odd q) (hodd : Odd n) (r M : ℕ) :
    qSyrExpSum q r n ≤ M ↔ r + 1 ≤ qCompOddCount q (M + 1) n := by
  set S := qSyrExpSum q r n
  rcases qCompIter_qSyrExpSum_eq hq hodd r with ⟨hiter, hcnt⟩
  change qCompIter q S n = qSyrIter q r n at hiter
  change qCompOddCount q S n = r at hcnt
  have hS_odd : qCompIter q S n % 2 = 1 := by
    rw [hiter]; exact Nat.odd_iff.mp (qSyrIter_odd hodd r)
  have hS1_cnt : qCompOddCount q (S + 1) n = r + 1 := by
    rw [qCompOddCount_succ_right, hcnt]; simp [show qCompIter q S n % 2 ≠ 0 by omega]
  constructor
  · intro hle
    have h1 : qCompOddCount q (S + 1) n ≤ qCompOddCount q (M + 1) n :=
      qCompOddCount_mono q n (show S + 1 ≤ M + 1 by omega)
    omega
  · intro hge
    by_contra hlt; push Not at hlt
    have hM1_le : M + 1 ≤ S := by omega
    have h1 : qCompOddCount q (M + 1) n ≤ qCompOddCount q S n := qCompOddCount_mono q n hM1_le
    omega

end QMapsCore

/-!
### 2B. Concrete Multi-Cycle Phenomenon for `5n + 1` (Pure Kernel `rfl` / `decide`)
-/

section FiveNPlusOneCycles

/-- Cycle 0 of `5n + 1`: odd Syracuse orbit `{1, 3}` (`k = 2, S = 5`, uncompressed length `7`). -/
theorem five_cycle_one_syr : qSyrIter 5 2 1 = 1 ∧ qSyrExpSum 5 2 1 = 5 := by decide
theorem five_cycle_one_comp : qCompIter 5 5 1 = 1 := by decide
theorem five_cycle_one_collatz : qCollatzIter 5 7 1 = 1 := by decide

/-- Nontrivial Cycle 1 of `5n + 1`: `{13, 33, 83}` (`k = 3, S = 7`, `2^7 - 5^3 = 3`, uncompressed length `10`). -/
theorem five_cycle_thirteen_syr :
    qSyrIter 5 1 13 = 33 ∧ qSyrIter 5 2 13 = 83 ∧ qSyrIter 5 3 13 = 13 ∧ qSyrExpSum 5 3 13 = 7 := by
  decide
theorem five_cycle_thirteen_comp : qCompIter 5 7 13 = 13 := by decide
theorem five_cycle_thirteen_collatz : qCollatzIter 5 10 13 = 13 := by decide

/-- Nontrivial Cycle 2 of `5n + 1`: `{17, 43, 27}` (`k = 3, S = 7`, `2^7 - 5^3 = 3`, uncompressed length `10`). -/
theorem five_cycle_seventeen_syr :
    qSyrIter 5 1 17 = 43 ∧ qSyrIter 5 2 17 = 27 ∧ qSyrIter 5 3 17 = 17 ∧ qSyrExpSum 5 3 17 = 7 := by
  decide
theorem five_cycle_seventeen_comp : qCompIter 5 7 17 = 17 := by decide
theorem five_cycle_seventeen_collatz : qCollatzIter 5 10 17 = 17 := by decide

/-- **Multi-Cycle Phenomenon for `5n + 1` (Pure Kernel Verification)**:
the positive `5n + 1` map has THREE pairwise-disjoint positive cycles (`{1, 3}`, `{13, 33, 83}`,
and `{17, 43, 27}`), with the two nontrivial cycles `{13, 33, 83}` and `{17, 43, 27}` sharing the
**exact same parameters `(k, S) = (3, 7)`** (`2^7 - 5^3 = 3`) and both strictly below the
Halbeisen–Hungerbühler ceiling `qHHUpperNum 5 7 3 = 61` (`39 < 51 < 61`)! -/
theorem five_n_plus_one_two_distinct_nontrivial_cycles_same_params :
    (qSyrIter 5 2 1 = 1 ∧ qSyrExpSum 5 2 1 = 5 ∧ qCollatzIter 5 7 1 = 1) ∧
    (qSyrIter 5 3 13 = 13 ∧ qSyrExpSum 5 3 13 = 7 ∧ qCollatzIter 5 10 13 = 13) ∧
    (qSyrIter 5 3 17 = 17 ∧ qSyrExpSum 5 3 17 = 7 ∧ qCollatzIter 5 10 17 = 17) ∧
    (∀ j : ℕ, qSyrIter 5 j 13 ≠ 17) ∧
    (∀ j : ℕ, qSyrIter 5 j 13 ≠ 1) ∧
    (∀ j : ℕ, qSyrIter 5 j 17 ≠ 1) ∧
    ((2 ^ 7 - 5 ^ 3) * 13 < (2 ^ 7 - 5 ^ 3) * 17 ∧
      (2 ^ 7 - 5 ^ 3) * 17 < qHHUpperNum 5 7 3) := by
  have h13_mod : ∀ j : ℕ, qSyrIter 5 j 13 = qSyrIter 5 (j % 3) 13 := fun j =>
    iter_mod_period (qSyrStep 5) (by decide) five_cycle_thirteen_syr.2.2.1 j
  have h17_mod : ∀ j : ℕ, qSyrIter 5 j 17 = qSyrIter 5 (j % 3) 17 := fun j =>
    iter_mod_period (qSyrStep 5) (by decide) five_cycle_seventeen_syr.2.2.1 j
  refine ⟨⟨five_cycle_one_syr.1, five_cycle_one_syr.2, five_cycle_one_collatz⟩,
    ⟨five_cycle_thirteen_syr.2.2.1, five_cycle_thirteen_syr.2.2.2, five_cycle_thirteen_collatz⟩,
    ⟨five_cycle_seventeen_syr.2.2.1, five_cycle_seventeen_syr.2.2.2, five_cycle_seventeen_collatz⟩,
    ?_, ?_, ?_, by decide⟩
  · intro j; rw [h13_mod j]
    have hfin : ∀ r : Fin 3, qSyrIter 5 r.1 13 ≠ 17 := by decide
    exact hfin ⟨j % 3, Nat.mod_lt j (by decide)⟩
  · intro j; rw [h13_mod j]
    have hfin : ∀ r : Fin 3, qSyrIter 5 r.1 13 ≠ 1 := by decide
    exact hfin ⟨j % 3, Nat.mod_lt j (by decide)⟩
  · intro j; rw [h17_mod j]
    have hfin : ∀ r : Fin 3, qSyrIter 5 r.1 17 ≠ 1 := by decide
    exact hfin ⟨j % 3, Nat.mod_lt j (by decide)⟩

end FiveNPlusOneCycles

/-!
### 2C. Unconditional Power-Saving Almost-All-Escape for ALL Odd `q ≥ 5`
-/

section QMapsPowerSavingEscape

/-- Elementary Chernoff lower-tail bound for `qCompOddCount q T` over `Fin (2^T)` (pure `Finset` proof!):
for EVERY odd `q`, EVERY `0 < u ≤ 1`, and EVERY real threshold `M_r`,
`((Finset.univ.filter (fun r : Fin (2^T) => (qCompOddCount q T r.1 : ℝ) ≤ M_r)).card : ℝ) * u ^ M_r ≤ (1 + u) ^ T`! -/
private theorem chernoff_qCompOddCount_lower_tail {q : ℕ} (hq : Odd q) (T : ℕ)
    {u M_r : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((Finset.univ.filter (fun r : Fin (2 ^ T) => (qCompOddCount q T r.1 : ℝ) ≤ M_r)).card : ℝ) *
      u ^ M_r ≤ (1 + u) ^ T := by
  have hsum_all : ∑ r : Fin (2 ^ T), u ^ (qCompOddCount q T r.1) = (1 + u) ^ T := by
    have hfib : ∑ r : Fin (2 ^ T), u ^ (qCompOddCount q T r.1) =
        ∑ m ∈ Finset.range (T + 1),
          ((Finset.univ.filter (fun r : Fin (2 ^ T) => qCompOddCount q T r.1 = m)).card : ℝ) * u ^ m := by
      have hcnt_le : ∀ r : Fin (2 ^ T), qCompOddCount q T r.1 ∈ Finset.range (T + 1) := by
        have hle_all : ∀ t x, qCompOddCount q t x ≤ t := by
          intro t
          induction t with
          | zero => intro x; simp [qCompOddCount]
          | succ t ih => intro x; rw [qCompOddCount]; split_ifs <;> have := ih (qCompStep q x) <;> omega
        intro r
        exact Finset.mem_range.mpr (by have := hle_all T r.1; omega)
      rw [← Finset.sum_fiberwise_of_maps_to (fun r _ => hcnt_le r)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ T) => qCompOddCount q T r.1 = m),
          u ^ qCompOddCount q T r.1 =
          ∑ _ ∈ Finset.univ.filter (fun r : Fin (2 ^ T) => qCompOddCount q T r.1 = m), u ^ m :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    have hbin := add_pow u 1 T
    rw [add_comm] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [card_qCompOddCount_eq hq T m, one_pow, mul_one, mul_comm]
  have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ T) => (qCompOddCount q T r.1 : ℝ) ≤ M_r),
      u ^ M_r ≤ ∑ r : Fin (2 ^ T), u ^ (qCompOddCount q T r.1) := by
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ T) => (qCompOddCount q T r.1 : ℝ) ≤ M_r), u ^ M_r
        ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ T) => (qCompOddCount q T r.1 : ℝ) ≤ M_r),
            u ^ (qCompOddCount q T r.1) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hle : (qCompOddCount q T r.1 : ℝ) ≤ M_r := (Finset.mem_filter.mp hr).2
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hle
      _ ≤ ∑ r : Fin (2 ^ T), u ^ (qCompOddCount q T r.1) :=
          Finset.sum_le_univ_sum_of_nonneg fun r => pow_nonneg hu0.le _
  rw [Finset.sum_const, nsmul_eq_mul] at hsub
  linarith

/-- Elementary Chernoff strict contraction: for EVERY `0 < β < 1 / 2`, setting `u := β / (1 - β) ∈ (0, 1)`,
`ρ := ((1 + u) / 2) / u ^ β` satisfies `0 < ρ < 1` (four-line proof via `Real.log_lt_sub_one_of_pos`)! -/
private theorem chernoff_rho_lt_one {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    let u := β / (1 - β)
    0 < u ∧ u < 1 ∧ 0 < ((1 + u) / 2) / u ^ β ∧ ((1 + u) / 2) / u ^ β < 1 := by
  have h1m : 0 < 1 - β := by linarith
  set u := β / (1 - β)
  have hu0 : 0 < u := div_pos hβ0 h1m
  have hu1 : u < 1 := (div_lt_one h1m).mpr (by linarith)
  have hρ_pos : 0 < ((1 + u) / 2) / u ^ β := by positivity
  refine ⟨hu0, hu1, hρ_pos, ?_⟩
  rw [← Real.log_lt_log_iff hρ_pos (by norm_num : (0 : ℝ) < 1), Real.log_one]
  have h1u : (1 + u) / 2 = 1 / (2 * (1 - β)) := by
    dsimp only [u]; field_simp [h1m.ne']; ring
  rw [Real.log_div (by positivity) (by positivity), h1u, Real.log_rpow hu0]
  have hlog_u : Real.log u = Real.log (2 * β) - Real.log (2 * (1 - β)) := by
    dsimp only [u]
    rw [show β / (1 - β) = (2 * β) / (2 * (1 - β)) by field_simp [h1m.ne'],
      Real.log_div (by positivity) (by positivity)]
  have hlog_eq : Real.log (1 / (2 * (1 - β))) - β * Real.log u =
      β * Real.log (1 / (2 * β)) + (1 - β) * Real.log (1 / (2 * (1 - β))) := by
    rw [hlog_u, one_div, one_div, Real.log_inv, Real.log_inv]; ring
  rw [hlog_eq]
  have hne1 : (1 : ℝ) / (2 * β) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq (by positivity)] at h; linarith
  have hne2 : (1 : ℝ) / (2 * (1 - β)) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq (by positivity)] at h; linarith
  have hl1 := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (2 * β)) hne1
  have hl2 := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (1 - β))) hne2
  have hm1 : β * Real.log (1 / (2 * β)) < β * (1 / (2 * β) - 1) := mul_lt_mul_of_pos_left hl1 hβ0
  have hm2 : (1 - β) * Real.log (1 / (2 * (1 - β))) < (1 - β) * (1 / (2 * (1 - β)) - 1) :=
    mul_lt_mul_of_pos_left hl2 h1m
  have hsum0 : β * (1 / (2 * β) - 1) + (1 - β) * (1 / (2 * (1 - β)) - 1) = 0 := by
    field_simp [hβ0.ne', h1m.ne']; ring
  linarith

/-- Residue-class counting helper: if `X < 2^(T + 1)`, at most `2 * |bad|` integers in `Icc 1 X`
have `n % 2^T ∈ bad`! -/
private theorem card_Icc_mod_pow_two_le {X T : ℕ} (hX : X < 2 ^ (T + 1)) (P : ℕ → Prop)
    [DecidablePred P] (hmod : ∀ n, P n ↔ P (n % 2 ^ T)) :
    ((Finset.Icc 1 X).filter P).card ≤
      2 * (Finset.univ.filter (fun r : Fin (2 ^ T) => P r.1)).card := by
  have h2T : 0 < 2 ^ T := Nat.two_pow_pos T
  -- Map `n ∈ (Icc 1 X).filter P` injectively into `(Fin 2) × (univ.filter P)` via `(n / 2^T, n % 2^T)`!
  let f : ℕ → Fin 2 × Fin (2 ^ T) := fun n =>
    (⟨if n / 2 ^ T < 2 then n / 2 ^ T else 0, by split_ifs <;> omega⟩, ⟨n % 2 ^ T, Nat.mod_lt n h2T⟩)
  have hf_maps : ∀ n ∈ (Finset.Icc 1 X).filter P,
      f n ∈ (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ.filter (fun r : Fin (2 ^ T) => P r.1)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, f]
    exact (hmod n).mp hn.2
  have hf_inj : Set.InjOn f ((Finset.Icc 1 X).filter P) := by
    intro a ha b hb heq
    have haX : a ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    have hbX : b ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    have ha_div : a / 2 ^ T < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hX; omega)
    have hb_div : b / 2 ^ T < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hX; omega)
    have h1 := congrArg (fun p => p.1.1) heq
    have h2 := congrArg (fun p => p.2.1) heq
    simp only [f, ha_div, hb_div, ↓reduceIte] at h1 h2
    have hda := Nat.div_add_mod a (2 ^ T)
    have hdb := Nat.div_add_mod b (2 ^ T)
    rw [h1, h2] at hda
    omega
  have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
  simpa [Finset.card_product] using hcard

private theorem nat_log_two_le_two_mul_log {X : ℕ} (hX : 2 ≤ X) :
    Nat.log 2 X ≤ ⌊2 * Real.log (X : ℝ)⌋₊ := by
  have h2pow : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) h2pow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := log2_gt_lo
    have hn : (1 / 2 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by norm_num [log2NumLo]
    linarith
  have hle : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
  exact Nat.le_floor hle

/-- **Unconditional General Power-Saving Almost-All-Escape (`∀ q ≥ 5` Odd)**:
for EVERY odd `q ≥ 5` and EVERY `0 < δ < Real.log q / (2 * Real.log 2) - 1`, there exist
`C > 0` and `η > 0` such that for ALL `X ≥ 2`:
`#{n ∈ Icc 1 X | ∀ t ≤ ⌊2 * Real.log X⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ)} ≤ C * X^(1 - η)`! -/
theorem qComp_power_saving_escape_general {q : ℕ} (hq5 : 5 ≤ q) (hq : Odd q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_ub : δ < Real.log (q : ℝ) / (2 * Real.log 2) - 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ))).card : ℝ) ≤
      C * (X : ℝ) ^ (1 - η) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set α : ℝ := (1 + δ) * Real.log 2 / Real.log (q : ℝ)
  have hα_lt : α < 1 / 2 := by
    dsimp only [α]
    rw [div_lt_iff₀ hlogq_pos]
    have h1 : (1 + δ) * (2 * Real.log 2) < Real.log (q : ℝ) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp (by linarith : 1 + δ < Real.log (q : ℝ) / (2 * Real.log 2))
      linarith
    linarith
  set β : ℝ := (α + 1 / 2) / 2
  have hβ0 : 0 < β := by dsimp only [β, α]; positivity
  have hαβ : α < β := by dsimp only [β]; linarith
  have hβhalf : β < 1 / 2 := by dsimp only [β]; linarith
  set u : ℝ := β / (1 - β)
  rcases chernoff_rho_lt_one hβ0 hβhalf with ⟨hu0, hu1, hρ_pos, hρ_lt1⟩
  set ρ : ℝ := ((1 + u) / 2) / u ^ β
  set η : ℝ := -Real.log ρ / Real.log 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact div_pos (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)) hlog2_pos
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one hlog2_pos]
    have hρ_ge : (1 : ℝ) / 2 ≤ ρ := by
      dsimp only [ρ]
      have h1u : (1 : ℝ) ≤ 1 + u := by linarith
      have huβ : u ^ β ≤ 1 := Real.rpow_le_one hu0.le hu1.le hβ0.le
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hlog := Real.log_le_log (by norm_num) hρ_ge
    rw [one_div, Real.log_inv] at hlog; linarith
  -- Choose `T₀` so that `T ≥ T₀` forces `(q^β / 2^(1+δ))^T ≥ 2^δ`!
  set gap : ℝ := β * Real.log (q : ℝ) - (1 + δ) * Real.log 2
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h2 : (1 + δ) * Real.log 2 < β * Real.log (q : ℝ) := by
      have := mul_lt_mul_of_pos_right hαβ hlogq_pos
      dsimp only [α] at this
      rwa [div_mul_cancel₀ _ hlogq_pos.ne'] at this
    linarith
  set T₀ : ℕ := ⌈δ * Real.log 2 / gap⌉₊ + 1
  set C : ℝ := max (2 * (2 : ℝ) ^ η) ((2 : ℝ) ^ (T₀ + 1))
  refine ⟨C, η, by positivity, hη_pos, fun X hX => ?_⟩
  set T : ℕ := Nat.log 2 X
  by_cases hT : T < T₀
  · -- Small `X < 2^(T₀ + 1)`: trivially `card ≤ X ≤ 2^(T₀+1) * X^(1 - η)`!
    have hX_lt : X < 2 ^ (T + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hX_le : (X : ℝ) ≤ (2 : ℝ) ^ (T₀ + 1) := by
      have : X ≤ 2 ^ (T₀ + 1) := le_trans (le_of_lt hX_lt) (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast this
    have hcard_le : (((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ))).card : ℝ) ≤ (X : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 X)
        (fun n => ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ))
      have h2 : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
      exact_mod_cast (h2 ▸ h1)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) := Real.one_le_rpow hX_ge1 (by linarith)
    calc (((Finset.Icc 1 X).filter (fun n =>
            ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ))).card : ℝ)
        ≤ (X : ℝ) := hcard_le
      _ ≤ (2 : ℝ) ^ (T₀ + 1) * 1 := by linarith
      _ ≤ C * (X : ℝ) ^ (1 - η) := mul_le_mul (le_max_right _ _) hpow_ge1 (by norm_num) (by positivity)
  · push Not at hT
    have hT_le : T ≤ ⌊2 * Real.log (X : ℝ)⌋₊ := nat_log_two_le_two_mul_log hX
    have hX_lt : X < 2 ^ (T + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have h2T_le : 2 ^ T ≤ X := Nat.pow_log_le_self 2 (by omega)
    -- Every `n ∈ Icc 1 X` with `(qCompOddCount q T n : ℝ) > β * T` escapes past `n^(1 + δ)` at step `T`!
    have hsub :
        (Finset.Icc 1 X).filter (fun n =>
          ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ)) ⊆
        (Finset.Icc 1 X).filter (fun n => (qCompOddCount q T n : ℝ) ≤ β * (T : ℝ)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgt; push Not at hgt
      have hfail := hn.2 T hT_le
      -- Show `(n : ℝ) ^ (1 + δ) ≤ (qCompIter q T n : ℝ)`!
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have haffR : (q : ℝ) ^ qCompOddCount q T n * (n : ℝ) ≤ (2 : ℝ) ^ T * (qCompIter q T n : ℝ) := by
        exact_mod_cast qComp_mul_lower hq T n
      have hlog_ge : δ * Real.log 2 + (1 + δ) * (T : ℝ) * Real.log 2 ≤
          (qCompOddCount q T n : ℝ) * Real.log (q : ℝ) := by
        have hT0 : δ * Real.log 2 / gap ≤ (T : ℝ) := by
          have h1 : δ * Real.log 2 / gap ≤ (⌈δ * Real.log 2 / gap⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (T₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          dsimp only [T₀] at h2; push_cast at h2; linarith
        have hgapT : δ * Real.log 2 ≤ (T : ℝ) * gap := by
          rw [div_le_iff₀ hgap_pos] at hT0; linarith
        have hqgt : β * (T : ℝ) * Real.log (q : ℝ) < (qCompOddCount q T n : ℝ) * Real.log (q : ℝ) :=
          mul_lt_mul_of_pos_right hgt hlogq_pos
        dsimp only [gap] at hgapT; nlinarith
      have h2n : (n : ℝ) ≤ (2 : ℝ) ^ (T + 1) := by exact_mod_cast le_of_lt (lt_of_le_of_lt hn.1.2 hX_lt)
      have hnδ : (n : ℝ) ^ δ ≤ (2 : ℝ) ^ (δ * (T + 1 : ℝ)) := by
        have h1 := Real.rpow_le_rpow hn_pos.le h2n hδ0.le
        rw [← Real.rpow_natCast (2 : ℝ) (T + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm ((T + 1 : ℕ) : ℝ)] at h1
        push_cast at h1; exact h1
      have hratio : (2 : ℝ) ^ (δ * (T + 1 : ℝ)) * (2 : ℝ) ^ T ≤ (q : ℝ) ^ qCompOddCount q T n := by
        have hl1 : Real.log ((2 : ℝ) ^ (δ * (T + 1 : ℝ)) * (2 : ℝ) ^ T) =
            (δ * Real.log 2 + (1 + δ) * (T : ℝ) * Real.log 2) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_pow]; ring
        have hl2 : Real.log ((q : ℝ) ^ qCompOddCount q T n) =
            (qCompOddCount q T n : ℝ) * Real.log (q : ℝ) := Real.log_pow _ _
        rw [← Real.log_le_log_iff (by positivity) (by positivity), hl1, hl2]
        exact hlog_ge
      have hpow_n : (n : ℝ) ^ (1 + δ) = (n : ℝ) * (n : ℝ) ^ δ := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      have hstep1 : (2 : ℝ) ^ T * (n : ℝ) ^ (1 + δ) ≤ (q : ℝ) ^ qCompOddCount q T n * (n : ℝ) := by
        rw [hpow_n]
        calc (2 : ℝ) ^ T * ((n : ℝ) * (n : ℝ) ^ δ)
            = ((n : ℝ) ^ δ * (2 : ℝ) ^ T) * (n : ℝ) := by ring
          _ ≤ ((2 : ℝ) ^ (δ * (T + 1 : ℝ)) * (2 : ℝ) ^ T) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnδ h2T_pos.le) hn_pos.le
          _ ≤ (q : ℝ) ^ qCompOddCount q T n * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hratio hn_pos.le
      have hstep2 : (n : ℝ) ^ (1 + δ) ≤ (qCompIter q T n : ℝ) :=
        le_of_mul_le_mul_left (le_trans hstep1 haffR) h2T_pos
      linarith
    have hmod_P : ∀ n, ((qCompOddCount q T n : ℝ) ≤ β * (T : ℝ)) ↔
        ((qCompOddCount q T (n % 2 ^ T) : ℝ) ≤ β * (T : ℝ)) := by
      intro n
      have h1 : qCompOddCount q T n = qCompOddCount q T (n % 2 ^ T) := by
        conv_lhs => rw [← Nat.mod_add_div n (2 ^ T)]
        exact (qCompIter_add_pow_two hq T (n % 2 ^ T) (n / 2 ^ T)).2
      rw [h1]
    have hcard_nat := le_trans (Finset.card_le_card hsub)
      (card_Icc_mod_pow_two_le hX_lt (fun n => (qCompOddCount q T n : ℝ) ≤ β * (T : ℝ)) hmod_P)
    have hchern := chernoff_qCompOddCount_lower_tail hq T hu0 hu1.le (M_r := β * (T : ℝ))
    have hbad_le : ((Finset.univ.filter (fun r : Fin (2 ^ T) =>
        (qCompOddCount q T r.1 : ℝ) ≤ β * (T : ℝ))).card : ℝ) ≤ (2 : ℝ) ^ T * ρ ^ T := by
      have h1 : u ^ (β * (T : ℝ)) = (u ^ β) ^ T := by
        rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
      rw [h1] at hchern
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (u ^ β) ^ T)).mpr hchern
      have hrew : (1 + u) ^ T / (u ^ β) ^ T = (2 : ℝ) ^ T * ρ ^ T := by
        dsimp only [ρ]; rw [div_pow, div_pow, ← mul_div_assoc]; field_simp
      linarith
    have hρT_eq : ρ ^ T = ((2 : ℝ) ^ T) ^ (-η) := by
      rw [← Real.rpow_natCast ρ T, ← Real.rpow_natCast (2 : ℝ) T,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos hρ_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [η]; field_simp [hlog2_pos.ne']
    have h2T_ge : (X : ℝ) / 2 ≤ (2 : ℝ) ^ T := by
      have : (X : ℝ) < (2 : ℝ) ^ (T + 1) := by exact_mod_cast hX_lt
      rw [pow_succ] at this; linarith
    have h2T_leR : (2 : ℝ) ^ T ≤ (X : ℝ) := by exact_mod_cast h2T_le
    have hcomb : (2 : ℝ) ^ T * ρ ^ T ≤ (2 : ℝ) ^ η * (X : ℝ) ^ (1 - η) := by
      rw [hρT_eq]
      have hpow_neg : ((2 : ℝ) ^ T) ^ (-η) ≤ ((X : ℝ) / 2) ^ (-η) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h2T_ge hη_pos.le)
      have hdiv_neg : ((X : ℝ) / 2) ^ (-η) = (2 : ℝ) ^ η * (X : ℝ) ^ (-η) := by
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      rw [hdiv_neg] at hpow_neg
      calc (2 : ℝ) ^ T * ((2 : ℝ) ^ T) ^ (-η)
          ≤ (X : ℝ) * ((2 : ℝ) ^ η * (X : ℝ) ^ (-η)) :=
            mul_le_mul h2T_leR hpow_neg (by positivity) (by positivity)
        _ = (2 : ℝ) ^ η * ((X : ℝ) * (X : ℝ) ^ (-η)) := by ring
        _ = (2 : ℝ) ^ η * (X : ℝ) ^ (1 - η) := by
            congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (X : ℝ)), sub_eq_add_neg]
    have hcardR : (((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ))).card : ℝ) ≤
        2 * ((Finset.univ.filter (fun r : Fin (2 ^ T) =>
          (qCompOddCount q T r.1 : ℝ) ≤ β * (T : ℝ))).card : ℝ) := by exact_mod_cast hcard_nat
    have hC1 : 2 * (2 : ℝ) ^ η ≤ C := le_max_left _ _
    have hX1η_nn : 0 ≤ (X : ℝ) ^ (1 - η) := by positivity
    calc (((Finset.Icc 1 X).filter (fun n =>
            ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ))).card : ℝ)
        ≤ 2 * ((2 : ℝ) ^ T * ρ ^ T) := by linarith
      _ ≤ 2 * ((2 : ℝ) ^ η * (X : ℝ) ^ (1 - η)) := by linarith
      _ = (2 * (2 : ℝ) ^ η) * (X : ℝ) ^ (1 - η) := by ring
      _ ≤ C * (X : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right hC1 hX1η_nn

-- Pure-`ℕ` kernel certificates for explicit uniform `(δ = 1/10, η = 1/1000)` bound for ALL odd `q ≥ 5`!
private theorem chernoff_12_25_nat : 25 ^ 25 * 1000 ≤ 981 * (2 ^ 25 * 13 ^ 13 * 12 ^ 12) := by decide
private theorem pow_981_40_nat : 981 ^ 40 * 2 ≤ 1000 ^ 40 := by decide
private theorem pow_5_24_nat : 3 * 2 ^ 55 ≤ 5 ^ 24 * 2 := by decide
private theorem pow_3_9_nat : 32 * 2 ^ 9 ≤ 3 ^ 9 := by decide

/-- **Explicit Uniform Power-Saving Escape Past `n^(11/10)` for ALL Odd `q ≥ 5` (Including `5n + 1`)**:
for EVERY odd `q ≥ 5` and EVERY `X ≥ 2`,
`#{n ∈ Icc 1 X | ∀ t ≤ ⌊2 * Real.log X⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (11 / 10)} ≤ 1024 * X^(999 / 1000)`! -/
theorem qComp_power_saving_escape_explicit_eleven_tenths {q : ℕ} (hq5 : 5 ≤ q) (hq : Odd q)
    {X : ℕ} (hX : 2 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n =>
      ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊,
        (qCompIter q t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10))).card : ℝ) ≤
    1024 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
  set T : ℕ := Nat.log 2 X
  by_cases hT9 : T < 9
  · have hX_lt : X < 2 ^ (T + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hX_le : X ≤ 1024 :=
      le_trans (le_of_lt hX_lt) (le_trans (Nat.pow_le_pow_right (by decide) (show T + 1 ≤ 10 by omega)) (by decide))
    have hcard_le : (((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊,
          (qCompIter q t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10))).card : ℝ) ≤ (X : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 X)
        (fun n => ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10))
      have h2 : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
      exact_mod_cast (h2 ▸ h1)
    have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((999 : ℝ) / 1000) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have hXR : (X : ℝ) ≤ 1024 := by exact_mod_cast hX_le
    nlinarith
  · push Not at hT9
    have hT_le : T ≤ ⌊2 * Real.log (X : ℝ)⌋₊ := nat_log_two_le_two_mul_log hX
    have hX_lt : X < 2 ^ (T + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have h2T_le : 2 ^ T ≤ X := Nat.pow_log_le_self 2 (by omega)
    set β : ℝ := 12 / 25
    set u : ℝ := 12 / 13
    set ρ : ℝ := ((1 + u) / 2) / u ^ β
    have hρ_pos : 0 < ρ := by dsimp only [ρ, u, β]; positivity
    -- Pure-`ℕ` proof of `ρ ≤ 2 ^ (-1 / 1000)` (`ρ ^ 1000 ≤ 1 / 2`)!
    have hρ25_le : ρ ^ 25 ≤ 981 / 1000 := by
      have hpow25 : ρ ^ 25 = (25 : ℝ) ^ 25 / ((2 : ℝ) ^ 25 * (13 : ℝ) ^ 13 * (12 : ℝ) ^ 12) := by
        dsimp only [ρ, u, β]
        rw [div_pow, ← Real.rpow_natCast ((12 / 13 : ℝ) ^ (12 / 25 : ℝ)) 25,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12 / 13), Nat.cast_ofNat,
          show (12 / 25 : ℝ) * 25 = (12 : ℕ) by norm_num, Real.rpow_natCast]
        have h1 : (1 + (12 : ℝ) / 13) / 2 = 25 / (2 * 13) := by norm_num
        rw [h1, div_pow, div_pow, mul_pow, div_div_div_eq]
        have h13 : (13 : ℝ) ^ 25 = (13 : ℝ) ^ 13 * (13 : ℝ) ^ 12 := by rw [← pow_add]
        rw [h13]; field_simp
      rw [hpow25, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hnatR : ((25 ^ 25 * 1000 : ℕ) : ℝ) ≤ ((981 * (2 ^ 25 * 13 ^ 13 * 12 ^ 12) : ℕ) : ℝ) :=
        Nat.cast_le.mpr chernoff_12_25_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnatR
    have hρ1000_le : ρ ^ 1000 ≤ 1 / 2 := by
      have h40 : (981 / 1000 : ℝ) ^ 40 ≤ 1 / 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        have hnatR : ((981 ^ 40 * 2 : ℕ) : ℝ) ≤ ((1000 ^ 40 : ℕ) : ℝ) := Nat.cast_le.mpr pow_981_40_nat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnatR
      calc ρ ^ 1000 = (ρ ^ 25) ^ 40 := by rw [← pow_mul]
        _ ≤ (981 / 1000 : ℝ) ^ 40 := pow_le_pow_left₀ (by positivity) hρ25_le 40
        _ ≤ 1 / 2 := h40
    have hρ_le_2 : ρ ≤ (2 : ℝ) ^ (-(1 / 1000 : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hρ1000_le (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      rw [← Real.rpow_natCast ρ 1000, ← Real.rpow_mul hρ_pos.le, Nat.cast_ofNat,
        show (1000 : ℝ) * (1 / 1000) = 1 by norm_num, Real.rpow_one, one_div,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    -- Every `n ∈ Icc 1 X` with `(qCompOddCount q T n : ℝ) > (12/25) * T` escapes past `n^(11/10)` at step `T`!
    have hsub :
        (Finset.Icc 1 X).filter (fun n =>
          ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10)) ⊆
        (Finset.Icc 1 X).filter (fun n => (qCompOddCount q T n : ℝ) ≤ β * (T : ℝ)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgt; push Not at hgt
      have hfail := hn.2 T hT_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_nat : 12 * T ≤ 25 * qCompOddCount q T n := by
        dsimp only [β] at hgt
        have hR : (12 : ℝ) * (T : ℝ) ≤ 25 * (qCompOddCount q T n : ℝ) := by linarith
        exact_mod_cast hR
      -- Pure-`ℕ` proof: `32 * 2^(55*T) ≤ 5^(50 * m)` (since `50*m ≥ 24*T` and `(5^24 / 2^55)^T ≥ (3/2)^9 ≥ 32`)!
      have hpow_nat : 32 * 2 ^ (55 * T) ≤ q ^ (50 * qCompOddCount q T n) := by
        have h5q : 5 ^ (50 * qCompOddCount q T n) ≤ q ^ (50 * qCompOddCount q T n) :=
          Nat.pow_le_pow_left hq5 _
        have h24 : 24 * T ≤ 50 * qCompOddCount q T n := by omega
        have h5_24 : (5 ^ 24) ^ T ≤ 5 ^ (50 * qCompOddCount q T n) := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h24
        have h32_step : 32 * 2 ^ (55 * T) ≤ (5 ^ 24) ^ T := by
          have h1 : (3 * 2 ^ 55) ^ T ≤ (5 ^ 24 * 2) ^ T := Nat.pow_le_pow_left pow_5_24_nat T
          rw [mul_pow, mul_pow, ← pow_mul] at h1
          have h3_ge : 32 * 2 ^ T ≤ 3 ^ T := by
            have hTsub : T = 9 + (T - 9) := by omega
            rw [hTsub, pow_add, pow_add, ← mul_assoc]
            exact Nat.mul_le_mul pow_3_9_nat (Nat.pow_le_pow_left (by decide) (T - 9))
          have h2 : (32 * 2 ^ T) * 2 ^ (55 * T) ≤ (5 ^ 24) ^ T * 2 ^ T :=
            le_trans (Nat.mul_le_mul_right _ h3_ge) h1
          have h3 : (32 * 2 ^ (55 * T)) * 2 ^ T ≤ (5 ^ 24) ^ T * 2 ^ T := by
            calc (32 * 2 ^ (55 * T)) * 2 ^ T = (32 * 2 ^ T) * 2 ^ (55 * T) := by ring
              _ ≤ (5 ^ 24) ^ T * 2 ^ T := h2
          exact Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos T)
        exact le_trans h32_step (le_trans h5_24 h5q)
      have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ (T + 1) := by exact_mod_cast le_of_lt (lt_of_le_of_lt hn.1.2 hX_lt)
      have h50 : ((n : ℝ) ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ T) ^ 50 ≤ ((q : ℝ) ^ qCompOddCount q T n) ^ 50 := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 50, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
          show ((1 : ℝ) / 10) * 50 = (5 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul, ← pow_mul]
        calc (n : ℝ) ^ 5 * (2 : ℝ) ^ (T * 50)
            ≤ ((2 : ℝ) ^ (T + 1)) ^ 5 * (2 : ℝ) ^ (T * 50) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn_pos.le hn_le_2 5) (by positivity)
          _ = 32 * (2 : ℝ) ^ (55 * T) := by
              rw [← pow_mul, show (T + 1) * 5 = 5 + 5 * T by omega, pow_add,
                mul_assoc, ← pow_add, show 5 * T + T * 50 = 55 * T by omega]; norm_num
          _ ≤ (q : ℝ) ^ (50 * qCompOddCount q T n) := by exact_mod_cast hpow_nat
          _ = (q : ℝ) ^ (qCompOddCount q T n * 50) := by rw [mul_comm]
      have h10 : (n : ℝ) ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ T ≤ (q : ℝ) ^ qCompOddCount q T n := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 50 ≠ 0)
        linarith
      have haffR : (q : ℝ) ^ qCompOddCount q T n * (n : ℝ) ≤ (2 : ℝ) ^ T * (qCompIter q T n : ℝ) := by
        exact_mod_cast qComp_mul_lower hq T n
      have hpow_n : (n : ℝ) ^ ((11 : ℝ) / 10) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
        conv_lhs => rw [show (11 : ℝ) / 10 = 1 + 1 / 10 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
      have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      have hstep : (2 : ℝ) ^ T * (n : ℝ) ^ ((11 : ℝ) / 10) ≤ (2 : ℝ) ^ T * (qCompIter q T n : ℝ) := by
        rw [hpow_n]
        calc (2 : ℝ) ^ T * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10))
            = ((n : ℝ) ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ T) * (n : ℝ) := by ring
          _ ≤ (q : ℝ) ^ qCompOddCount q T n * (n : ℝ) := mul_le_mul_of_nonneg_right h10 hn_pos.le
          _ ≤ (2 : ℝ) ^ T * (qCompIter q T n : ℝ) := haffR
      linarith [le_of_mul_le_mul_left hstep h2T_pos]
    have hmod_P : ∀ n, ((qCompOddCount q T n : ℝ) ≤ β * (T : ℝ)) ↔
        ((qCompOddCount q T (n % 2 ^ T) : ℝ) ≤ β * (T : ℝ)) := by
      intro n
      have h1 : qCompOddCount q T n = qCompOddCount q T (n % 2 ^ T) := by
        conv_lhs => rw [← Nat.mod_add_div n (2 ^ T)]
        exact (qCompIter_add_pow_two hq T (n % 2 ^ T) (n / 2 ^ T)).2
      rw [h1]
    have hcard_nat := le_trans (Finset.card_le_card hsub)
      (card_Icc_mod_pow_two_le hX_lt (fun n => (qCompOddCount q T n : ℝ) ≤ β * (T : ℝ)) hmod_P)
    have hchern := chernoff_qCompOddCount_lower_tail hq T (u := u) (by dsimp only [u]; norm_num)
      (by dsimp only [u]; norm_num) (M_r := β * (T : ℝ))
    have hbad_le : ((Finset.univ.filter (fun r : Fin (2 ^ T) =>
        (qCompOddCount q T r.1 : ℝ) ≤ β * (T : ℝ))).card : ℝ) ≤ (2 : ℝ) ^ T * ρ ^ T := by
      have h1 : u ^ (β * (T : ℝ)) = (u ^ β) ^ T := by
        rw [Real.rpow_mul (by dsimp only [u]; norm_num), Real.rpow_natCast]
      rw [h1] at hchern
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (u ^ β) ^ T)).mpr hchern
      have hrew : (1 + u) ^ T / (u ^ β) ^ T = (2 : ℝ) ^ T * ρ ^ T := by
        dsimp only [ρ]; rw [div_pow, div_pow, ← mul_div_assoc]; field_simp
      linarith
    have h2T_ge : (X : ℝ) / 2 ≤ (2 : ℝ) ^ T := by
      have : (X : ℝ) < (2 : ℝ) ^ (T + 1) := by exact_mod_cast hX_lt
      rw [pow_succ] at this; linarith
    have h2T_leR : (2 : ℝ) ^ T ≤ (X : ℝ) := by exact_mod_cast h2T_le
    have hρT_le : ρ ^ T ≤ (2 : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ (-(1 / 1000 : ℝ)) := by
      calc ρ ^ T
          ≤ ((2 : ℝ) ^ (-(1 / 1000 : ℝ))) ^ T := pow_le_pow_left₀ hρ_pos.le hρ_le_2 T
        _ = ((2 : ℝ) ^ T) ^ (-(1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast (2 : ℝ),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm]
        _ ≤ ((X : ℝ) / 2) ^ (-(1 / 1000 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h2T_ge (by norm_num))
        _ = (2 : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ (-(1 / 1000 : ℝ)) := by
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    have h2pow_le : 2 * (2 : ℝ) ^ ((1 : ℝ) / 1000) ≤ 1024 := by
      have h1 : (2 : ℝ) ^ ((1 : ℝ) / 1000) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h1; linarith
    have hcardR : (((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊,
          (qCompIter q t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10))).card : ℝ) ≤
        2 * ((Finset.univ.filter (fun r : Fin (2 ^ T) =>
          (qCompOddCount q T r.1 : ℝ) ≤ β * (T : ℝ))).card : ℝ) := by exact_mod_cast hcard_nat
    have hX_comb : (X : ℝ) * (X : ℝ) ^ (-(1 / 1000 : ℝ)) = (X : ℝ) ^ ((999 : ℝ) / 1000) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (X : ℝ))]; norm_num
    calc (((Finset.Icc 1 X).filter (fun n =>
            ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊,
              (qCompIter q t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10))).card : ℝ)
        ≤ 2 * ((2 : ℝ) ^ T * ρ ^ T) := by linarith
      _ ≤ 2 * ((X : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ (-(1 / 1000 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2T_leR hρT_le (by positivity) (by positivity)) (by norm_num)
      _ = (2 * (2 : ℝ) ^ ((1 : ℝ) / 1000)) * ((X : ℝ) * (X : ℝ) ^ (-(1 / 1000 : ℝ))) := by ring
      _ = (2 * (2 : ℝ) ^ ((1 : ℝ) / 1000)) * (X : ℝ) ^ ((999 : ℝ) / 1000) := by rw [hX_comb]
      _ ≤ 1024 * (X : ℝ) ^ ((999 : ℝ) / 1000) := mul_le_mul_of_nonneg_right h2pow_le (by positivity)

/-- Concrete `5n + 1` corollary: almost all `n` escape past `n^(11/10)` within `⌊2 log X⌋₊` steps,
with explicit power-saving exceptional set `≤ 1024 * X^(999/1000)`! -/
theorem five_n_plus_one_escape_eleven_tenths_power_saving {X : ℕ} (hX : 2 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n =>
      ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊,
        (qCompIter 5 t n : ℝ) < (n : ℝ) ^ ((11 : ℝ) / 10))).card : ℝ) ≤
    1024 * (X : ℝ) ^ ((999 : ℝ) / 1000) :=
  qComp_power_saving_escape_explicit_eleven_tenths (q := 5) (by decide) ⟨2, rfl⟩ hX

/-- **Natural Density `1` Escape for ALL Odd `q ≥ 5`**:
for EVERY odd `q ≥ 5` and EVERY `0 < δ < Real.log q / (2 * Real.log 2) - 1`, the set of
positive integers escaping past `n^(1 + δ)` under `qCompIter q` has `HasNatDensityOne`! -/
theorem qComp_escape_hasNatDensityOne {q : ℕ} (hq5 : 5 ≤ q) (hq : Odd q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_ub : δ < Real.log (q : ℝ) / (2 * Real.log 2) - 1) :
    HasNatDensityOne (fun n => ∃ t : ℕ, (n : ℝ) ^ (1 + δ) ≤ (qCompIter q t n : ℝ)) := by
  classical
  rcases qComp_power_saving_escape_general hq5 hq hδ0 hδ_ub with ⟨C, η, hC, hη, hbound⟩
  intro M hM
  -- Choose `N₀ ≥ 2` such that `M * C ≤ N₀ ^ η`!
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set N₀ : ℕ := max 2 (⌈((M : ℝ) * C) ^ (1 / η)⌉₊ + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub :
      (Finset.Icc 1 N).filter (fun n : ℕ => ¬ ∃ t : ℕ, (n : ℝ) ^ (1 + δ) ≤ (qCompIter q t n : ℝ)) ⊆
      (Finset.Icc 1 N).filter (fun n : ℕ =>
        ∀ t ≤ ⌊2 * Real.log (N : ℝ)⌋₊, (qCompIter q t n : ℝ) < (n : ℝ) ^ (1 + δ)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun t _ => ?_⟩
    by_contra hge; push Not at hge
    exact hn.2 ⟨t, hge⟩
  have hcard_le : (((Finset.Icc 1 N).filter
      (fun n : ℕ => ¬ ∃ t : ℕ, (n : ℝ) ^ (1 + δ) ≤ (qCompIter q t n : ℝ))).card : ℝ) ≤
      C * (N : ℝ) ^ (1 - η) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbound N hN2)
  have hMC_le : (M : ℝ) * C ≤ (N : ℝ) ^ η := by
    have hN_ge : ((M : ℝ) * C) ^ (1 / η) ≤ (N : ℝ) := by
      have h1 : ((M : ℝ) * C) ^ (1 / η) ≤ (⌈((M : ℝ) * C) ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈((M : ℝ) * C) ^ (1 / η)⌉₊ + 1 : ℕ) ≤ N := le_trans (le_max_right _ _) hN
      have h2R : ((⌈((M : ℝ) * C) ^ (1 / η)⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      push_cast at h2R; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hN_ge hη.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at hpow
    exact hpow
  have hfinR : ((M * ((Finset.Icc 1 N).filter
      (fun n : ℕ => ¬ ∃ t : ℕ, (n : ℝ) ^ (1 + δ) ≤ (qCompIter q t n : ℝ))).card : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc (M : ℝ) * (((Finset.Icc 1 N).filter
          (fun n : ℕ => ¬ ∃ t : ℕ, (n : ℝ) ^ (1 + δ) ≤ (qCompIter q t n : ℝ))).card : ℝ)
        ≤ (M : ℝ) * (C * (N : ℝ) ^ (1 - η)) := mul_le_mul_of_nonneg_left hcard_le hM_pos.le
      _ = ((M : ℝ) * C) * (N : ℝ) ^ (1 - η) := by ring
      _ ≤ (N : ℝ) ^ η * (N : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right hMC_le (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  exact Nat.cast_le.mp hfinR

/-- Concrete `5n + 1` density-1 escape past `n^(11/10)`. -/
theorem five_n_plus_one_escape_eleven_tenths_hasNatDensityOne :
    HasNatDensityOne (fun n => ∃ t : ℕ, (n : ℝ) ^ ((11 : ℝ) / 10) ≤ (qCompIter 5 t n : ℝ)) := by
  have h11 : (11 : ℝ) / 10 = 1 + (1 : ℝ) / 10 := by norm_num
  simp only [h11]
  refine qComp_escape_hasNatDensityOne (q := 5) (δ := (1 : ℝ) / 10) (by decide) ⟨2, rfl⟩ (by norm_num) ?_
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  have hpow : ((2 : ℝ) ^ 11) < ((5 : ℝ) ^ 5) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog; linarith

end QMapsPowerSavingEscape

/-!
### 2D. Formal `q`-Adic Tao Singularity Barrier (`∀ q ≥ 5` Odd vs Unique Non-Singularity of `q = 3`)
-/

section QAdicTaoSingularityBarrier

/-- The exact `q`-adic Tao pushforward residue mod `q^r` determined solely by an `r`-step
valuation word `v : Fin r → ℕ` (completely independent of the starting integer `N`!). -/
def qTaoWordResidue (q r : ℕ) (v : Fin r → ℕ) : ZMod (q ^ r) :=
  ((2 : ZMod (q ^ r)) ^ (∑ j : Fin r, v j))⁻¹ *
    ∑ j : Fin r, (q : ZMod (q ^ r)) ^ (r - 1 - j.1) *
      (2 : ZMod (q ^ r)) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1), v i)

/-- **Exact `q`-Adic Independence of Initial Condition (`qSyrIter_zmod_eq_qTaoWordResidue`)**:
for EVERY odd `q`, EVERY `r`, and EVERY `N`, `(qSyrIter q r N : ZMod (q^r))` equals
`qTaoWordResidue q r (fun j => qSyrVal q (qSyrIter q j N))`! -/
theorem qSyrIter_zmod_eq_qTaoWordResidue {q : ℕ} (hq : Odd q) (r N : ℕ) :
    (qSyrIter q r N : ZMod (q ^ r)) =
      qTaoWordResidue q r (fun j : Fin r => qSyrVal q (qSyrIter q j.1 N)) := by
  have haff := congrArg (Nat.cast (R := ZMod (q ^ r))) (qSyr_affine q r N)
  push_cast at haff
  have hqr0 : ((q : ZMod (q ^ r)) ^ r) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hqr0, zero_mul, zero_add] at haff
  have hcop : Nat.Coprime 2 (q ^ r) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
      omega)).pow_right r
  have hcopS : Nat.Coprime (2 ^ qSyrExpSum q r N) (q ^ r) := hcop.pow_left _
  have hunit : IsUnit ((2 : ZMod (q ^ r)) ^ qSyrExpSum q r N) := by
    rw [show (2 : ZMod (q ^ r)) = ((2 : ℕ) : ZMod (q ^ r)) from rfl, ← Nat.cast_pow]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcopS
  have hmul_inv : ((2 : ZMod (q ^ r)) ^ qSyrExpSum q r N)⁻¹ *
      ((2 : ZMod (q ^ r)) ^ qSyrExpSum q r N) = 1 := by
    have := ZMod.mul_inv_of_unit _ hunit
    rwa [mul_comm] at this
  have hsum_v : (∑ j : Fin r, qSyrVal q (qSyrIter q j.1 N)) = qSyrExpSum q r N := by
    rw [qSyrExpSum_eq_sum, Fin.sum_univ_eq_sum_range (fun j => qSyrVal q (qSyrIter q j N))]
  have hsum_pre : ∀ j : Fin r,
      (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1), qSyrVal q (qSyrIter q i.1 N)) =
        qSyrExpSum q j.1 N := by
    intro j
    rw [qSyrExpSum_eq_sum]
    refine Finset.sum_bij (fun i _ => i.1)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.mp ht) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      (fun _ _ => rfl)
  have hcyc_eq : (qCycleSum q r (fun j => qSyrExpSum q j N) : ZMod (q ^ r)) =
      ∑ j : Fin r, (q : ZMod (q ^ r)) ^ (r - 1 - j.1) *
        (2 : ZMod (q ^ r)) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1),
          qSyrVal q (qSyrIter q i.1 N)) := by
    have hcongr : ∑ j : Fin r, (q : ZMod (q ^ r)) ^ (r - 1 - j.1) *
          (2 : ZMod (q ^ r)) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1),
            qSyrVal q (qSyrIter q i.1 N)) =
        ∑ j : Fin r, (q : ZMod (q ^ r)) ^ (r - 1 - j.1) * (2 : ZMod (q ^ r)) ^ qSyrExpSum q j.1 N :=
      Finset.sum_congr rfl fun j _ => by rw [hsum_pre j]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j =>
      (q : ZMod (q ^ r)) ^ (r - 1 - j) * (2 : ZMod (q ^ r)) ^ qSyrExpSum q j N)]
    unfold qCycleSum
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold qTaoWordResidue
  rw [hsum_v, ← hcyc_eq, ← haff, ← mul_assoc, hmul_inv, one_mul]

/-- The finite set of all positive valuation words `v : Fin r → Fin (M + 1)` with `1 ≤ v j` and
`∑ j, v j ≤ M`. -/
def qTaoTypicalWords (r M : ℕ) : Finset (Fin r → Fin (M + 1)) :=
  Finset.univ.filter (fun v => (∀ j : Fin r, 1 ≤ (v j).1) ∧ (∑ j : Fin r, (v j).1) ≤ M)

/-- The set of residue classes mod `q^r` reachable by `qTaoWordResidue q r` over all typical
valuation words of total sum `≤ M`. -/
def qTaoReachableSet (q r M : ℕ) : Finset (ZMod (q ^ r)) :=
  (qTaoTypicalWords r M).image (fun v => qTaoWordResidue q r (fun j => (v j).1))

/-- Every odd `N` with `qSyrExpSum q r N ≤ M` lands in `qTaoReachableSet q r M`! -/
theorem qSyrIter_mem_qTaoReachableSet {q N : ℕ} (hq : Odd q) (hodd : Odd N) {r M : ℕ}
    (hle : qSyrExpSum q r N ≤ M) :
    (qSyrIter q r N : ZMod (q ^ r)) ∈ qTaoReachableSet q r M := by
  have hv_le : ∀ j : Fin r, qSyrVal q (qSyrIter q j.1 N) < M + 1 := by
    intro j
    have h1 : qSyrVal q (qSyrIter q j.1 N) ≤ qSyrExpSum q r N := by
      rw [qSyrExpSum_eq_sum]
      exact Finset.single_le_sum (f := fun t => qSyrVal q (qSyrIter q t N))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.2)
    omega
  let v : Fin r → Fin (M + 1) := fun j => ⟨qSyrVal q (qSyrIter q j.1 N), hv_le j⟩
  rw [qSyrIter_zmod_eq_qTaoWordResidue hq r N]
  refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
  simp only [qTaoTypicalWords, Finset.mem_filter, Finset.mem_univ, true_and, v]
  refine ⟨fun j => qSyrVal_pos hq (qSyrIter_odd hodd j.1), ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => qSyrVal q (qSyrIter q j N)), ← qSyrExpSum_eq_sum]
  exact hle

/-- **Stars-and-Bars Cardinality Bound**: `(qTaoReachableSet q r M).card ≤ Nat.choose M r ≤ 2^M`! -/
theorem card_qTaoReachableSet_le_choose (q r M : ℕ) :
    (qTaoReachableSet q r M).card ≤ Nat.choose M r := by
  refine le_trans Finset.card_image_le ?_
  -- Inject `qTaoTypicalWords r M` into `(Finset.range M).powersetCard r` via prefix sums `s_j - 1`!
  let ps : (Fin r → Fin (M + 1)) → Fin r → ℕ := fun v j =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1), (v i).1) - 1
  have hps_strict : ∀ v ∈ qTaoTypicalWords r M, StrictMono (ps v) := by
    intro v hv a b hab
    have hv1 : ∀ j, 1 ≤ (v j).1 := (Finset.mem_filter.mp hv).2.1
    dsimp only [ps]
    have hsub : Finset.univ.filter (fun i : Fin r => i.1 ≤ a.1) ⊆
        Finset.univ.filter (fun i : Fin r => i.1 ≤ b.1) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hb_mem : b ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ b.1) := by simp
    have hb_not : b ∉ Finset.univ.filter (fun i : Fin r => i.1 ≤ a.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsum_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ a.1), (v i).1 <
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ b.1), (v i).1 := by
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ a.1), (v i).1 + (v b).1 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ b.1), (v i).1 := by
        rw [add_comm, ← Finset.sum_insert (f := fun i : Fin r => (v i).1) hb_not]
        exact Finset.sum_le_sum_of_subset (Finset.insert_subset hb_mem hsub)
      have := hv1 b; omega
    have ha_pos : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ a.1), (v i).1 :=
      le_trans (hv1 a) (Finset.single_le_sum (f := fun i : Fin r => (v i).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
    omega
  have hps_lt : ∀ v ∈ qTaoTypicalWords r M, ∀ j : Fin r, ps v j < M := by
    intro v hv j
    have hv1 : ∀ i, 1 ≤ (v i).1 := (Finset.mem_filter.mp hv).2.1
    have hsum_le : (∑ i : Fin r, (v i).1) ≤ M := (Finset.mem_filter.mp hv).2.2
    have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1), (v i).1 ≤ ∑ i : Fin r, (v i).1 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hj_pos : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1), (v i).1 :=
      le_trans (hv1 j) (Finset.single_le_sum (f := fun i : Fin r => (v i).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
    dsimp only [ps]; omega
  let F : (Fin r → Fin (M + 1)) → Finset ℕ := fun v => Finset.univ.image (ps v)
  have hF_maps : ∀ v ∈ qTaoTypicalWords r M, F v ∈ (Finset.range M).powersetCard r := by
    intro v hv
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_range.mpr (hps_lt v hv j)
    · rw [Finset.card_image_of_injective _ (hps_strict v hv).injective, Finset.card_univ, Fintype.card_fin]
  have hF_inj : Set.InjOn F (qTaoTypicalWords r M) := by
    intro v₁ hv₁ v₂ hv₂ heq
    -- Two strictly increasing `Fin r → ℕ` with the same image must be equal!
    have hps_eq : ps v₁ = ps v₂ := by
      have hm1 := hps_strict v₁ hv₁
      have hm2 := hps_strict v₂ hv₂
      have haux : ∀ n : ℕ, ∀ hn : n < r, ps v₁ ⟨n, hn⟩ = ps v₂ ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          have hmem : ps v₁ ⟨n, hn⟩ ∈ F v₂ := by
            rw [← heq]; exact Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
          by_cases hnt : n = t.1
          · rw [← ht]; congr 1; exact Fin.ext hnt.symm
          · exfalso
            rcases lt_or_gt_of_ne hnt with hlt | hgt
            · have hmem2 : ps v₂ ⟨n, hn⟩ ∈ F v₁ := by
                rw [heq]; exact Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩
              rcases Finset.mem_image.mp hmem2 with ⟨s, _, hs⟩
              have h1 : ps v₂ ⟨n, hn⟩ < ps v₂ t := hm2 hlt
              rw [← hs, ht] at h1
              have hsn : s.1 < n := hm1.lt_iff_lt.mp h1
              have hih := ih s.1 hsn s.2
              rw [hs] at hih
              exact absurd (hm2.injective hih) (fun h => ne_of_lt hsn (congrArg Fin.val h).symm)
            · have hih := ih t.1 hgt t.2
              rw [ht] at hih
              exact absurd (hm1.injective hih) (fun h => ne_of_lt hgt (congrArg Fin.val h))
      funext j; exact haux j.1 j.2
    -- Recover each `v j` from consecutive prefix sums `ps v j`!
    funext j
    apply Fin.ext
    have hS : ∀ v ∈ qTaoTypicalWords r M, ∀ k : Fin r,
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ k.1), (v i).1 = ps v k + 1 := by
      intro v hv k
      have hpos : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ k.1), (v i).1 :=
        le_trans ((Finset.mem_filter.mp hv).2.1 k) (Finset.single_le_sum (f := fun i : Fin r => (v i).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
      dsimp only [ps]; omega
    by_cases hj0 : j.1 = 0
    · have hfilt : Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
      have h1 := hS v₁ hv₁ j; have h2 := hS v₂ hv₂ j
      rw [hfilt, Finset.sum_singleton] at h1 h2
      rw [h1, h2, hps_eq]
    · let jprev : Fin r := ⟨j.1 - 1, by omega⟩
      have hsplit : Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1) =
          insert j (Finset.univ.filter (fun i : Fin r => i.1 ≤ jprev.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jprev]
        constructor
        · intro h; by_cases he : i.1 = j.1
          · left; exact Fin.ext he
          · right; omega
        · rintro (rfl | h) <;> omega
      have hnot : j ∉ Finset.univ.filter (fun i : Fin r => i.1 ≤ jprev.1) := by
        simp [jprev]; omega
      have h1 := hS v₁ hv₁ j; have h2 := hS v₂ hv₂ j
      have hp1 := hS v₁ hv₁ jprev; have hp2 := hS v₂ hv₂ jprev
      rw [hsplit, Finset.sum_insert hnot, hp1] at h1
      rw [hsplit, Finset.sum_insert hnot, hp2] at h2
      rw [hps_eq] at h1
      omega
  have hcard := Finset.card_le_card_of_injOn F hF_maps hF_inj
  rwa [Finset.card_powersetCard, Finset.card_range] at hcard

/-- **Formal `q`-Adic Tao Singularity Density Theorem (`∀ q ≥ 5` Odd)**:
for EVERY odd `q ≥ 5` and EVERY `ε > 0` with `2 + ε < Real.log q / Real.log 2`, setting
`ρ_q := (2 : ℝ) ^ (2 + ε) / (q : ℝ)`:
1. `0 < ρ_q < 1`,
2. For all `r`, `((qTaoReachableSet q r ⌊(2 + ε) * r⌋₊).card : ℝ) / (q : ℝ) ^ r ≤ ρ_q ^ r`,
3. `Filter.Tendsto (fun r => ((qTaoReachableSet q r ⌊(2 + ε) * r⌋₊).card : ℝ) / (q : ℝ) ^ r) Filter.atTop (nhds 0)`! -/
theorem q_adic_tao_singularity_density_zero {q : ℕ} (hq5 : 5 ≤ q) {ε : ℝ}
    (hε : 0 < ε) (h2ε : 2 + ε < Real.log (q : ℝ) / Real.log 2) :
    let ρ_q : ℝ := (2 : ℝ) ^ (2 + ε) / (q : ℝ)
    0 < ρ_q ∧ ρ_q < 1 ∧
    (∀ r : ℕ, ((qTaoReachableSet q r ⌊(2 + ε) * (r : ℝ)⌋₊).card : ℝ) / ((q : ℝ) ^ r) ≤ ρ_q ^ r) ∧
    Filter.Tendsto
      (fun r : ℕ => ((qTaoReachableSet q r ⌊(2 + ε) * (r : ℝ)⌋₊).card : ℝ) / ((q : ℝ) ^ r))
      Filter.atTop (nhds 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set ρ_q : ℝ := (2 : ℝ) ^ (2 + ε) / (q : ℝ)
  have hρ_pos : 0 < ρ_q := by positivity
  have hρ_lt1 : ρ_q < 1 := by
    dsimp only [ρ_q]
    rw [div_lt_one hq_pos, ← Real.log_lt_log_iff (by positivity) hq_pos,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact (lt_div_iff₀ hlog2_pos).mp h2ε
  have hbound : ∀ r : ℕ,
      ((qTaoReachableSet q r ⌊(2 + ε) * (r : ℝ)⌋₊).card : ℝ) / ((q : ℝ) ^ r) ≤ ρ_q ^ r := by
    intro r
    set M := ⌊(2 + ε) * (r : ℝ)⌋₊
    have hch_le : (qTaoReachableSet q r M).card ≤ 2 ^ M := by
      refine le_trans (card_qTaoReachableSet_le_choose q r M) ?_
      have hsum := Nat.sum_range_choose M
      by_cases hrM : r ≤ M
      · rw [← hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    have hM_le : (M : ℝ) ≤ (2 + ε) * (r : ℝ) := Nat.floor_le (by positivity)
    have h2M_le : ((2 : ℝ) ^ M) ≤ ((2 : ℝ) ^ (2 + ε)) ^ r := by
      rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_natCast ((2 : ℝ) ^ (2 + ε)) r,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
    calc ((qTaoReachableSet q r M).card : ℝ) / ((q : ℝ) ^ r)
        ≤ ((2 : ℝ) ^ M) / ((q : ℝ) ^ r) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hch_le) (by positivity)
      _ ≤ ((2 : ℝ) ^ (2 + ε)) ^ r / ((q : ℝ) ^ r) :=
          div_le_div_of_nonneg_right h2M_le (by positivity)
      _ = ρ_q ^ r := by dsimp only [ρ_q]; rw [div_pow]
  refine ⟨hρ_pos, hρ_lt1, hbound, ?_⟩
  exact squeeze_zero (fun r => by positivity) hbound (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1)

/-- Concrete `5n + 1` Tao singularity at `ε = 1 / 10` (`2.1 < log_2 5 ≈ 2.3219`),
with explicit exponential density decay `≤ (86 / 100) ^ r`! -/
theorem five_adic_tao_singularity_explicit (r : ℕ) :
    ((qTaoReachableSet 5 r ⌊((21 : ℝ) / 10) * (r : ℝ)⌋₊).card : ℝ) / ((5 : ℝ) ^ r) ≤
      ((86 : ℝ) / 100) ^ r := by
  have h21 : (2 : ℝ) + 1 / 10 = 21 / 10 := by norm_num
  have hlt : (2 : ℝ) + 1 / 10 < Real.log (5 : ℝ) / Real.log 2 := by
    rw [h21, lt_div_iff₀ (Real.log_pos (by norm_num))]
    have hpow : (2 : ℝ) ^ 21 < (5 : ℝ) ^ 10 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hbase := (q_adic_tao_singularity_density_zero (q := 5) (by decide) (by norm_num) hlt).2.2.1 r
  rw [h21] at hbase
  have hρ86 : (2 : ℝ) ^ ((21 : ℝ) / 10) / 5 ≤ 86 / 100 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have h10 : ((2 : ℝ) ^ ((21 : ℝ) / 10)) ^ 10 ≤ ((86 / 100 : ℝ) * 5) ^ 10 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
        show ((21 : ℝ) / 10) * 10 = (21 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 10 ≠ 0)
    linarith
  exact le_trans hbase (pow_le_pow_left₀ (by positivity) hρ86 r)

/-- Exact `2`-adic counting lemma: for EVERY odd `q` and EVERY `M : ℕ`, the odd residues
`a ∈ Finset.range (2^(M+1))` map bijectively onto `Fin (2^M)` under `a ↦ (qCompStep q a) % 2^M`,
so `#{a < 2^(M+1) | a % 2 = 1 ∧ qCompOddCount q (M+1) a ≤ r} = #{x : Fin (2^M) | qCompOddCount q M x.1 + 1 ≤ r}`! -/
private theorem card_odd_res_qCompOddCount_le {q : ℕ} (hq : Odd q) (M r : ℕ) :
    ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ qCompOddCount q (M + 1) a ≤ r)).card =
      (Finset.univ.filter (fun x : Fin (2 ^ M) => qCompOddCount q M x.1 + 1 ≤ r)).card := by
  have h2M : 0 < 2 ^ M := Nat.two_pow_pos M
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
  let f : ℕ → Fin (2 ^ M) := fun a => ⟨qCompStep q a % 2 ^ M, Nat.mod_lt _ h2M⟩
  have hodd_step : ∀ a, a % 2 = 1 →
      qCompOddCount q (M + 1) a = qCompOddCount q M (qCompStep q a % 2 ^ M) + 1 := by
    intro a ha
    rw [qCompOddCount]; simp only [show a % 2 ≠ 0 by omega, ↓reduceIte]
    have hmod : qCompOddCount q M (qCompStep q a) = qCompOddCount q M (qCompStep q a % 2 ^ M) := by
      conv_lhs => rw [← Nat.mod_add_div (qCompStep q a) (2 ^ M)]
      exact (qCompIter_add_pow_two hq M _ _).2
    rw [hmod]; omega
  -- First prove `f` is injective on ALL odd numbers `< 2^(M+1)` (and since both sides have card `2^M`, it's bijective!).
  let oddSet : Finset ℕ := (Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1)
  have hodd_card : oddSet.card = 2 ^ M := by
    have hbij : oddSet = (Finset.range (2 ^ M)).image (fun k => 2 * k + 1) := by
      ext a
      simp only [oddSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hlt, ha⟩
        refine ⟨a / 2, ?_, by omega⟩
        rw [pow_succ'] at hlt; omega
      · rintro ⟨k, hk, rfl⟩
        rw [pow_succ']; omega
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  have hf_inj_all : Set.InjOn f oddSet := by
    intro a ha b hb heq
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have ha_lt : a < 2 ^ (M + 1) := Finset.mem_range.mp ha'.1
    have hb_lt : b < 2 ^ (M + 1) := Finset.mem_range.mp hb'.1
    have hval : qCompStep q a % 2 ^ M = qCompStep q b % 2 ^ M := congrArg Fin.val heq
    rw [qCompStep_odd ha'.2, qCompStep_odd hb'.2] at hval
    have hqa_ev : (q * a + 1) % 2 = 0 := by
      have h1 : (q * a) % 2 = 1 := by rw [Nat.mul_mod, hq1, ha'.2]
      omega
    have hqb_ev : (q * b + 1) % 2 = 0 := by
      have h1 : (q * b) % 2 = 1 := by rw [Nat.mul_mod, hq1, hb'.2]
      omega
    have hcong : (q * a + 1) % 2 ^ (M + 1) = (q * b + 1) % 2 ^ (M + 1) := by
      have h1 : 2 * ((q * a + 1) / 2 % 2 ^ M) = (q * a + 1) % (2 * 2 ^ M) := by
        rw [← Nat.mul_mod_mul_left, show 2 * ((q * a + 1) / 2) = q * a + 1 by omega]
      have h2 : 2 * ((q * b + 1) / 2 % 2 ^ M) = (q * b + 1) % (2 * 2 ^ M) := by
        rw [← Nat.mul_mod_mul_left, show 2 * ((q * b + 1) / 2) = q * b + 1 by omega]
      rw [pow_succ', ← h1, ← h2, hval]
    have hcop : Nat.Coprime q (2 ^ (M + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right (M + 1)
    have hZ : ((q : ZMod (2 ^ (M + 1))) * (a : ZMod (2 ^ (M + 1)))) =
        ((q : ZMod (2 ^ (M + 1))) * (b : ZMod (2 ^ (M + 1)))) := by
      have h1 : ((q * a + 1 : ℕ) : ZMod (2 ^ (M + 1))) = ((q * b + 1 : ℕ) : ZMod (2 ^ (M + 1))) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hcong
      push_cast at h1; exact add_right_cancel h1
    have hu : IsUnit (q : ZMod (2 ^ (M + 1))) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have habZ : (a : ZMod (2 ^ (M + 1))) = (b : ZMod (2 ^ (M + 1))) :=
      hu.mul_left_cancel hZ
    have habm := (ZMod.natCast_eq_natCast_iff' a b (2 ^ (M + 1))).mp habZ
    rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at habm
  have hf_surj_all : ∀ x : Fin (2 ^ M), ∃ a ∈ oddSet, f a = x := by
    have himg : oddSet.image f = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hf_inj_all, hodd_card, Fintype.card_fin]
    intro x
    have hx : x ∈ oddSet.image f := by rw [himg]; exact Finset.mem_univ x
    exact Finset.mem_image.mp hx
  refine Finset.card_bij (fun a _ => f a)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ha ⊢
      rw [hodd_step a ha.2.1] at ha; exact ha.2.2)
    (fun a₁ ha₁ a₂ ha₂ heq => hf_inj_all
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₁).1, (Finset.mem_filter.mp ha₁).2.1⟩)
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₂).1, (Finset.mem_filter.mp ha₂).2.1⟩) heq)
    (fun x hx => by
      rcases hf_surj_all x with ⟨a, ha, rfl⟩
      simp only [oddSet, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ha hx
      refine ⟨a, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ha.1, ha.2, ?_⟩
      rw [hodd_step a ha.2]; exact hx)

/-- **Crown-Jewel `q`-Adic Tao Asymptotic Singularity Theorem (TV Distance `→ 1` for EVERY Odd `q ≥ 5`)**:
for EVERY odd `q ≥ 5` and EVERY `ε > 0` with `2 + ε < Real.log q / Real.log 2`, there exist
`0 < ρ_q < 1`, `0 < θ_ε < 1`, and `C > 0` such that for ALL `r ≥ 1`, letting
`M := ⌊(2 + ε) * r⌋₊` and `E := qTaoReachableSet q r M ⊆ ZMod (q^r)`:
1. **Exponentially vanishing `q`-adic uniform measure**: `(E.card : ℝ) / (q : ℝ)^r ≤ ρ_q ^ r`,
2. **Exponentially overwhelming `2`-adic pushforward capture** (over all `2^M` odd residues mod `2^(M+1)`):
   `#{a < 2^(M+1) | a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q^r)) ∉ E} / 2^M ≤ C * θ_ε ^ r`,
3. **Total Variation distance `→ 1` from uniform on `ZMod (q^r)`**:
   `1 - C * θ_ε ^ r - ρ_q ^ r ≤ #{a < 2^(M+1) | a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q^r)) ∈ E} / 2^M - (E.card : ℝ) / (q : ℝ)^r`! -/
theorem q_adic_tao_pushforward_asymptotically_singular {q : ℕ} (hq5 : 5 ≤ q) (hq : Odd q)
    {ε : ℝ} (hε : 0 < ε) (h2ε : 2 + ε < Real.log (q : ℝ) / Real.log 2) :
    ∃ ρ_q θ_ε C : ℝ, 0 < ρ_q ∧ ρ_q < 1 ∧ 0 < θ_ε ∧ θ_ε < 1 ∧ 0 < C ∧
      ∀ r : ℕ, 1 ≤ r →
        let M : ℕ := ⌊(2 + ε) * (r : ℝ)⌋₊
        let E : Finset (ZMod (q ^ r)) := qTaoReachableSet q r M
        ((E.card : ℝ) / ((q : ℝ) ^ r) ≤ ρ_q ^ r) ∧
        ((((Finset.range (2 ^ (M + 1))).filter
            (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card : ℝ) / ((2 : ℝ) ^ M) ≤
          C * θ_ε ^ r) ∧
        (1 - C * θ_ε ^ r - ρ_q ^ r ≤
          (((Finset.range (2 ^ (M + 1))).filter
            (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∈ E)).card : ℝ) / ((2 : ℝ) ^ M) -
          (E.card : ℝ) / ((q : ℝ) ^ r)) := by
  rcases q_adic_tao_singularity_density_zero hq5 hε h2ε with ⟨hρ_pos, hρ_lt1, hρ_bnd, _⟩
  set ρ_q : ℝ := (2 : ℝ) ^ (2 + ε) / (q : ℝ)
  -- For `M = ⌊(2 + ε) * r⌋₊`, once `r ≥ r₀ := ⌈2 / ε⌉₊ + 1`, we have `r ≤ β * M` with `β := 1 / (2 + ε / 2) < 1 / 2`!
  set β : ℝ := 1 / (2 + ε / 2)
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβhalf : β < 1 / 2 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set u : ℝ := β / (1 - β)
  rcases chernoff_rho_lt_one hβ0 hβhalf with ⟨hu0, hu1, hρc_pos, hρc_lt1⟩
  set ρ_c : ℝ := ((1 + u) / 2) / u ^ β
  set θ_ε : ℝ := ρ_c ^ 2
  have hθ_pos : 0 < θ_ε := pow_pos hρc_pos 2
  have hθ_lt1 : θ_ε < 1 := by dsimp only [θ_ε]; nlinarith
  set r₀ : ℕ := ⌈2 / ε⌉₊ + 1
  set C : ℝ := max 1 ((θ_ε ^ r₀)⁻¹)
  refine ⟨ρ_q, θ_ε, C, hρ_pos, hρ_lt1, hθ_pos, hθ_lt1, by positivity, fun r hr => ?_⟩
  set M : ℕ := ⌊(2 + ε) * (r : ℝ)⌋₊
  set E : Finset (ZMod (q ^ r)) := qTaoReachableSet q r M
  have h1 : (E.card : ℝ) / ((q : ℝ) ^ r) ≤ ρ_q ^ r := hρ_bnd r
  -- Prove the `2`-adic escape bound `miss / 2^M ≤ C * θ_ε ^ r`:
  have hodd_card : ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1)).card = 2 ^ M := by
    have hbij : (Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1) =
        (Finset.range (2 ^ M)).image (fun k => 2 * k + 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hlt, ha⟩; refine ⟨a / 2, ?_, by omega⟩; rw [pow_succ'] at hlt; omega
      · rintro ⟨k, hk, rfl⟩; rw [pow_succ']; omega
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  have h2 : (((Finset.range (2 ^ (M + 1))).filter
      (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card : ℝ) / ((2 : ℝ) ^ M) ≤
      C * θ_ε ^ r := by
    by_cases hr_sm : r ≤ r₀
    · have hcard_le : ((Finset.range (2 ^ (M + 1))).filter
          (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card ≤ 2 ^ M := by
        rw [← hodd_card]
        exact Finset.card_le_card fun a ha => by
          simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
      have hdiv1 : (((Finset.range (2 ^ (M + 1))).filter
            (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card : ℝ) / ((2 : ℝ) ^ M) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hcard_le
      have hCθ : 1 ≤ C * θ_ε ^ r := by
        have hθ_ge : θ_ε ^ r₀ ≤ θ_ε ^ r := pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le hr_sm
        calc (1 : ℝ) = (θ_ε ^ r₀)⁻¹ * θ_ε ^ r₀ := (inv_mul_cancel₀ (by positivity)).symm
          _ ≤ C * θ_ε ^ r := mul_le_mul (le_max_right _ _) hθ_ge (by positivity) (by positivity)
      linarith
    · push Not at hr_sm
      -- `r > r₀ ≥ 2 / ε + 1`, so `(2 + ε / 2) * r ≤ (2 + ε) * r - 1 < M`, hence `(r : ℝ) ≤ β * M` and `2 * r ≤ M`!
      have hM_ge_r : (2 + ε / 2) * (r : ℝ) ≤ (M : ℝ) := by
        have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hr_ge : 2 / ε + 1 ≤ (r : ℝ) := by
          have : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_of_lt hr_sm
          dsimp only [r₀] at this; push_cast at this; linarith
        have hεr : 2 ≤ ε * (r : ℝ) := by
          have h1 : 2 / ε ≤ (r : ℝ) := by linarith
          rwa [div_le_iff₀ hε, mul_comm] at h1
        have hfl : (2 + ε) * (r : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
        linarith
      have hr_le_βM : (r : ℝ) ≤ β * (M : ℝ) := by
        dsimp only [β]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      have h2r_le_M : 2 * r ≤ M := by
        have hR : (2 : ℝ) * (r : ℝ) ≤ (M : ℝ) := by nlinarith
        exact_mod_cast hR
      -- Every odd `a` with `qSyrIter q r a ∉ E` must have `qSyrExpSum q r a > M`, i.e., `qCompOddCount q (M + 1) a ≤ r`!
      have hsub : (Finset.range (2 ^ (M + 1))).filter
            (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E) ⊆
          (Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ qCompOddCount q (M + 1) a ≤ r) := by
        intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        refine ⟨ha.1, ha.2.1, ?_⟩
        by_contra hgt; push Not at hgt
        have hle_S : qSyrExpSum q r a ≤ M :=
          (qSyrExpSum_le_iff_qCompOddCount hq (Nat.odd_iff.mpr ha.2.1) r M).mpr hgt
        exact ha.2.2 (qSyrIter_mem_qTaoReachableSet hq (Nat.odd_iff.mpr ha.2.1) hle_S)
      have hcard_le1 : ((Finset.range (2 ^ (M + 1))).filter
            (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card ≤
          (Finset.univ.filter (fun x : Fin (2 ^ M) => (qCompOddCount q M x.1 : ℝ) ≤ β * (M : ℝ))).card := by
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [card_odd_res_qCompOddCount_le hq M r]
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hxR : (qCompOddCount q M x.1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show qCompOddCount q M x.1 ≤ r by omega)
        linarith
      have hchern := chernoff_qCompOddCount_lower_tail hq M hu0 hu1.le (M_r := β * (M : ℝ))
      have hbad_div : ((Finset.univ.filter (fun x : Fin (2 ^ M) =>
          (qCompOddCount q M x.1 : ℝ) ≤ β * (M : ℝ))).card : ℝ) / ((2 : ℝ) ^ M) ≤ ρ_c ^ M := by
        have h1 : u ^ (β * (M : ℝ)) = (u ^ β) ^ M := by rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
        rw [h1] at hchern
        rw [div_le_iff₀ (by positivity)]
        have hrew : ρ_c ^ M * (2 : ℝ) ^ M = (1 + u) ^ M / (u ^ β) ^ M := by
          dsimp only [ρ_c]; rw [div_pow, div_pow, div_mul_eq_mul_div]; field_simp
        rw [hrew, le_div_iff₀ (by positivity)]
        exact hchern
      have hρM_le : ρ_c ^ M ≤ θ_ε ^ r := by
        calc ρ_c ^ M ≤ ρ_c ^ (2 * r) := pow_le_pow_of_le_one hρc_pos.le hρc_lt1.le h2r_le_M
          _ = (ρ_c ^ 2) ^ r := by rw [pow_mul]
      calc (((Finset.range (2 ^ (M + 1))).filter
              (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card : ℝ) / ((2 : ℝ) ^ M)
          ≤ ((Finset.univ.filter (fun x : Fin (2 ^ M) =>
              (qCompOddCount q M x.1 : ℝ) ≤ β * (M : ℝ))).card : ℝ) / ((2 : ℝ) ^ M) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le1) (by positivity)
        _ ≤ ρ_c ^ M := hbad_div
        _ ≤ θ_ε ^ r := hρM_le
        _ ≤ C * θ_ε ^ r := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  -- Deduce TV distance `≥ 1 - C * θ_ε ^ r - ρ_q ^ r` via exact partition of odd residues!
  have hpart :
      ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∈ E)).card +
      ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card =
      2 ^ M := by
    have hdisj : Disjoint
        ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∈ E))
        ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (Finset.mem_filter.mp ha2).2.2 (Finset.mem_filter.mp ha1).2.2
    have hunion :
        ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∈ E)) ∪
        ((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)) =
        (Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hodd_card]
  have hpartR :
      (((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∈ E)).card : ℝ) /
        ((2 : ℝ) ^ M) +
      (((Finset.range (2 ^ (M + 1))).filter (fun a => a % 2 = 1 ∧ (qSyrIter q r a : ZMod (q ^ r)) ∉ E)).card : ℝ) /
        ((2 : ℝ) ^ M) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  refine ⟨h1, h2, by linarith⟩

/-- **Unique Non-Singularity Threshold of `q = 3` Among All Odd Integers `q ≥ 3`**:
1. For any odd `q ≥ 3`, `q < 4 ↔ q = 3`.
2. At `q = 3`, the central valuation-word cardinality satisfies
   `(4 / 3 : ℝ) ^ r / (2 * r + 1) ≤ (Nat.choose (2 * r) r : ℝ) / (3 : ℝ) ^ r` (diverging to `+∞`!),
   whereas for EVERY odd `q ≥ 5`,
   `(Nat.choose (2 * r) r : ℝ) / (q : ℝ) ^ r ≤ (4 / (q : ℝ)) ^ r ≤ (4 / 5 : ℝ) ^ r → 0`! -/
theorem three_unique_odd_nonsingular_tao_threshold :
    (∀ q : ℕ, 3 ≤ q → Odd q → (q < 4 ↔ q = 3)) ∧
    (∀ r : ℕ, ((4 : ℝ) / 3) ^ r / (2 * (r : ℝ) + 1) ≤ (Nat.choose (2 * r) r : ℝ) / (3 : ℝ) ^ r) ∧
    (∀ q : ℕ, 5 ≤ q → ∀ r : ℕ,
      (Nat.choose (2 * r) r : ℝ) / (q : ℝ) ^ r ≤ ((4 : ℝ) / 5) ^ r) := by
  refine ⟨fun q hq3 hodd => by rcases hodd with ⟨k, rfl⟩; omega, ?_, ?_⟩
  · intro r
    -- `4^r = (1 + 1)^(2r) = ∑_{j ≤ 2r} choose (2r) j ≤ (2r + 1) * choose (2r) r`!
    have hmax : ∀ j ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) j ≤ Nat.choose (2 * r) r := by
      intro j _
      simpa [Nat.mul_div_cancel_left r (by decide : 0 < 2)] using Nat.choose_le_middle j (2 * r)
    have h4 : 4 ^ r ≤ (2 * r + 1) * Nat.choose (2 * r) r := by
      calc 4 ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
        _ = ∑ j ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) j := (Nat.sum_range_choose (2 * r)).symm
        _ ≤ ∑ _ ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) r := Finset.sum_le_sum hmax
        _ = (2 * r + 1) * Nat.choose (2 * r) r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h4R : (4 : ℝ) ^ r ≤ (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by exact_mod_cast h4
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) r]
  · intro q hq5 r
    have hle : Nat.choose (2 * r) r ≤ 4 ^ r := by
      calc Nat.choose (2 * r) r
          ≤ ∑ j ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (2 * r) := Nat.sum_range_choose (2 * r)
        _ = 4 ^ r := by rw [pow_mul]; norm_num
    have hq5R : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    calc (Nat.choose (2 * r) r : ℝ) / (q : ℝ) ^ r
        ≤ (4 : ℝ) ^ r / (q : ℝ) ^ r := div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      _ ≤ (4 : ℝ) ^ r / (5 : ℝ) ^ r := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hq5R r)
      _ = ((4 : ℝ) / 5) ^ r := (div_pow 4 5 r).symm

end QAdicTaoSingularityBarrier

end

