module

public import Collatz.SturmianCycles
public import Collatz.NearSturmianCycles
public import Collatz.DeepCycleBound
public import Collatz.Log23CF
public import Collatz.LinearFormLog

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact Factor-of-2 Cycle Amplitude Theorem, 3-Adic Symbolic-Complexity Elimination, and CF Subshift Renormalization

This file formalizes three families of arbitrary-wave-count Collatz cycle obstructions in Lean 4
using strictly standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) and default
compiler limits:

1. **Exact Factor-of-2 Universal Amplitude Theorem (`nontrivial_cycle_amplitude_gt_two`)**:
   - **100% unconditional, ZERO Baker, ZERO Tao, ZERO orbit verification**: every nontrivial
     positive odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`) satisfies
     `2 * n_min + 1 ≤ n_max` (i.e. `n_max / n_min > 2`), sharply separating `3n + 1` from
     `3n - 1` (whose `{5, 7}` cycle has `7 / 5 = 1.4 < 2`).
   - Proved in four self-contained steps: local `{1, 2}` no-`(1, 1)` alphabet lock, pure-`ℕ`
     3-adic Fibonacci Cantor bound `k ^ 2 < 2 * n_min`, exact amplitude-discrepancy lock
     `span(Δ̃) ≤ k'`, and exhaustion via `SturmianCycles.no_nontrivial_sturmian_cycle` (`≤ k' - 1`)
     plus the exact block-contraction identity `2 ^ s * y_{m+1} = 3 ^ k' * y_m + W* + b_m * 3 ^ (k' - 1)`
     (`= k'`, all `d = gcd S k ≥ 2`).

2. **Unconditional 3-Adic Symbolic-Complexity Cycle Elimination (`m = Θ(k)`, Arbitrary Alphabet)**:
   - Universal 3-adic complexity-period inequality `syracuse_cycle_period_le_factorCount`:
     `n_max - n_min < 2 * 3 ^ r → k ≤ syrCycleValFactorCount n₀ k r`.
   - Exact ascent-step amplitude bound `syracuse_cycle_max_le_ascent_pow`.
   - Unconditional effective finiteness (`syracuse_cycle_linear_complexity_finite`) for every
     cycle with linear factor complexity `p_C(r) ≤ α * r + C`, `α < Real.log 3 / Real.log (3 / 2)`.
   - **100% unconditional complete non-existence (`False`)** via `DeepCycleBound` +
     `LinearFormLog.linear_form_log2_log3_unconditional` for:
     * all cycles with `p_C(r) ≤ 2 * r + 500` (`no_nontrivial_cycle_complexity_two_add_500`),
     * all cycles with `5 * p_C(r) ≤ 12 * r + 5` (`no_nontrivial_cycle_complexity_twelve_fifths`),
     * all cycles with `2 * p_C(r) ≤ 5 * r + 2` (`no_nontrivial_cycle_complexity_five_halves`),
     * all `{1, 2}`-cycles with `p_C(r) ≤ 5 * r + 100` (`no_nontrivial_one_two_cycle_complexity_five`),
     * all `{1, 2, 3}`-cycles with `p_C(r) ≤ 3 * r + 100` (`no_nontrivial_one_two_three_cycle_complexity_three`).

3. **3-Adic Endpoint Entropy & Continued-Fraction Subshift Renormalization (`C ↓ 2⁺`)**:
   - Universal bounded-amplitude law (`syracuse_cycle_endpoint_entropy_bound`): for EVERY `C > 1`,
     any primitive cycle with `n_max ≤ C * n_min` satisfies
     `k ≤ 10 * C ^ (26 / 10) * n_min ^ (949961 / 1000000)` via a finite generating-function
     Chernoff bound at `x = 10 / 27`.
   - Level-2 (`10 * n_max ≤ 21 * n_min`, 7-state `{22121, 2212121}` automaton, `ρ = 9 / 8`) and
     Level-3 (`50 * n_max ≤ 101 * n_min`, 22-state `{BA, BAA, BAAA}` automaton, `ρ = 107 / 100`)
     unconditional sublinear period laws (`k ≤ 12 * n_min ^ (log_3 (9/8))`,
     `k ≤ 70 * n_min ^ (log_3 (107/100))`), plus conditional effective finiteness above `2`
     under explicit `RhinLogBoundNat` (`syracuse_cycle_level3_finite_of_rhin`).
-/

@[expose] public section

/-!
## 0. Core Primitive Cycle Definitions, Periodicity, and 3-Adic Word Memory
-/

section CycleUtilities

open scoped Classical

/-- Length-`r` valuation subword starting at step `j` of the Syracuse orbit of `n₀`. -/
def syrValWord (n₀ r j : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin r => syracuseVal (syracuseIter (j + i.1) n₀))

/-- Valuation factor complexity `p_C(r)`: number of distinct contiguous length-`r` valuation
subwords appearing among the `k` starting positions `0, ..., k - 1`. -/
def syrCycleValFactorCount (n₀ k r : ℕ) : ℕ :=
  ((Finset.range k).image (fun j => syrValWord n₀ r j)).card

/-- Minimum element on the `k`-step Syracuse cycle `{syracuseIter j n₀ | j < k}` (`0` if `k = 0`). -/
def syrCycleMin (n₀ k : ℕ) : ℕ :=
  if hk : 0 < k then
    ((Finset.range k).image (fun j => syracuseIter j n₀)).min'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hk⟩)
  else 0

/-- Maximum element on the `k`-step Syracuse cycle `{syracuseIter j n₀ | j < k}` (`0` if `k = 0`). -/
def syrCycleMax (n₀ k : ℕ) : ℕ :=
  if hk : 0 < k then
    ((Finset.range k).image (fun j => syracuseIter j n₀)).max'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hk⟩)
  else 0

theorem syrCycleMin_le {n₀ k j : ℕ} (hj : j < k) :
    syrCycleMin n₀ k ≤ syracuseIter j n₀ := by
  have hk : 0 < k := by omega
  rw [syrCycleMin, dite_eq_left hk]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun j => syracuseIter j n₀) (Finset.mem_range.mpr hj))

theorem exists_syrCycleMin {n₀ k : ℕ} (hk : 0 < k) :
    ∃ j < k, syracuseIter j n₀ = syrCycleMin n₀ k := by
  rw [syrCycleMin, dite_eq_left hk]
  have hmem := Finset.min'_mem ((Finset.range k).image (fun j => syracuseIter j n₀))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hk⟩)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
  exact ⟨j, Finset.mem_range.mp hj, heq⟩

theorem le_syrCycleMax {n₀ k j : ℕ} (hj : j < k) :
    syracuseIter j n₀ ≤ syrCycleMax n₀ k := by
  have hk : 0 < k := by omega
  rw [syrCycleMax, dite_eq_left hk]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j => syracuseIter j n₀) (Finset.mem_range.mpr hj))

theorem exists_syrCycleMax {n₀ k : ℕ} (hk : 0 < k) :
    ∃ j < k, syracuseIter j n₀ = syrCycleMax n₀ k := by
  rw [syrCycleMax, dite_eq_left hk]
  have hmem := Finset.max'_mem ((Finset.range k).image (fun j => syracuseIter j n₀))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hk⟩)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
  exact ⟨j, Finset.mem_range.mp hj, heq⟩

theorem syracuseIter_add_period {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseIter (j + k) n₀ = syracuseIter j n₀ := by
  rw [syracuseIter_add, hcyc]

private theorem syracuseIter_mod_period_cac {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseIter (j % k) n₀ = syracuseIter j n₀ := by
  have hmul : ∀ q r : ℕ, syracuseIter (r + q * k) n₀ = syracuseIter r n₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * k = (r + q * k) + k by ring, syracuseIter_add_period hcyc, ih]
  conv_rhs => rw [← Nat.mod_add_div j k, mul_comm]
  exact (hmul (j / k) (j % k)).symm

private theorem syracuseIter_one_eq_one (t : ℕ) : syracuseIter t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [syracuseIter_succ', ih]
    decide

theorem syracuseIter_gt_one_of_cycle {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    1 < syracuseIter j n₀ := by
  have hodd_j : Odd (syracuseIter j n₀) := syracuseIter_odd hodd j
  have hpos_j : 0 < syracuseIter j n₀ := by rcases hodd_j with ⟨m, hm⟩; omega
  by_contra hle
  have heq1 : syracuseIter j n₀ = 1 := by omega
  have hmod_lt : j % k < k := Nat.mod_lt j hk
  have hback : syracuseIter (k - j % k) (syracuseIter (j % k) n₀) = n₀ := by
    rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hmod_lt), hcyc]
  rw [syracuseIter_mod_period_cac hcyc j, heq1, syracuseIter_one_eq_one] at hback
  omega

theorem syracuseIter_ge_three_of_cycle {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    3 ≤ syracuseIter j n₀ := by
  have hgt := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
  have hodd_j : Odd (syracuseIter j n₀) := syracuseIter_odd hodd j
  rcases hodd_j with ⟨m, hm⟩
  omega

private theorem syracuseVal_pos_of_odd {n : ℕ} (hodd : Odd n) : 1 ≤ syracuseVal n :=
  syracuseVal_pos (Nat.odd_iff.mp hodd)

private theorem syrCycleMin_ge_three {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) : 3 ≤ syrCycleMin n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
  rw [← hj]; exact syracuseIter_ge_three_of_cycle hn hodd hk hcyc j

private theorem syrCycleMax_ge_three {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) : 3 ≤ syrCycleMax n₀ k := by
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j, _, hj⟩
  rw [← hj]; exact syracuseIter_ge_three_of_cycle hn hodd hk hcyc j

private theorem syrCycleMin_le_max {n₀ k : ℕ} (hk : 0 < k) :
    syrCycleMin n₀ k ≤ syrCycleMax n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, hj, hjeq⟩
  rw [← hjeq]; exact le_syrCycleMax hj

/-- Every periodic Syracuse point has a minimal positive period `k₀ ≤ k` on which all
iterates `syracuseIter j n₀` (`j < k₀`) are pairwise distinct and have the exact same orbit set. -/
theorem exists_primitive_period {n₀ k : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ k₀ ≤ k ∧ syracuseIter k₀ n₀ = n₀ ∧
      (∀ i < k₀, ∀ j < k₀, syracuseIter i n₀ = syracuseIter j n₀ → i = j) ∧
      (∀ j, ∃ i < k₀, syracuseIter i n₀ = syracuseIter j n₀) := by
  have hex : ∃ m : ℕ, 0 < m ∧ syracuseIter m n₀ = n₀ := ⟨k, hk, hcyc⟩
  set k₀ := Nat.find hex
  have hk₀_spec : 0 < k₀ ∧ syracuseIter k₀ n₀ = n₀ := Nat.find_spec hex
  have hk₀_le : k₀ ≤ k := Nat.find_min' hex ⟨hk, hcyc⟩
  refine ⟨k₀, hk₀_spec.1, hk₀_le, hk₀_spec.2, ?_, ?_⟩
  · intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    have hshift : syracuseIter (k₀ - i) (syracuseIter i n₀) =
        syracuseIter (k₀ - i) (syracuseIter j n₀) := congrArg (syracuseIter (k₀ - i)) heq
    rw [← syracuseIter_add, ← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hi),
        hk₀_spec.2] at hshift
    have hrew : k₀ - i + j = (j - i) + k₀ := by omega
    rw [hrew, syracuseIter_add_period hk₀_spec.2] at hshift
    have hnot := Nat.find_min hex (show j - i < k₀ by omega)
    exact hnot ⟨by omega, hshift.symm⟩
  · intro j
    exact ⟨j % k₀, Nat.mod_lt j hk₀_spec.1, syracuseIter_mod_period_cac hk₀_spec.2 j⟩

private theorem syracuseExpSum_eq_of_valWord_eq {n₀ r i j : ℕ}
    (hw : syrValWord n₀ r i = syrValWord n₀ r j) :
    ∀ t ≤ r, syracuseExpSum t (syracuseIter i n₀) = syracuseExpSum t (syracuseIter j n₀) ∧
      syracuseNum t (syracuseIter i n₀) = syracuseNum t (syracuseIter j n₀) := by
  have hval : ∀ u < r, syracuseVal (syracuseIter (i + u) n₀) =
      syracuseVal (syracuseIter (j + u) n₀) := by
    intro u hu
    have hlen : (syrValWord n₀ r i).length = r := by simp [syrValWord]
    have hget := congrArg (fun l => l[u]?) hw
    simp only [syrValWord, List.getElem?_ofFn, hu, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  intro t ht
  induction t with
  | zero => simp [syracuseExpSum, syracuseNum]
  | succ t ih =>
    rcases ih (by omega) with ⟨hexp, hnum⟩
    have hvt := hval t (by omega)
    rw [show i + t = t + i by omega, show j + t = t + j by omega,
        syracuseIter_add, syracuseIter_add] at hvt
    refine ⟨?_, ?_⟩
    · rw [syracuseExpSum, syracuseExpSum, hexp, hvt]
    · rw [syracuseNum, syracuseNum, hnum, hexp]

/-- **3-Adic Memory Congruence**: two positions `i, j` sharing the same length-`r` valuation word
produce endpoints `syracuseIter (i + r) n₀` and `syracuseIter (j + r) n₀` congruent modulo
`2 * 3 ^ r`. -/
theorem syracuse_mod_two_mul_three_pow_of_valWord_eq {n₀ r i j : ℕ} (hodd : Odd n₀)
    (hw : syrValWord n₀ r i = syrValWord n₀ r j) :
    ((2 * 3 ^ r : ℕ) : ℤ) ∣
      ((syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ)) := by
  rcases syracuseExpSum_eq_of_valWord_eq hw r le_rfl with ⟨hexp, hnum⟩
  have haff_i := syracuse_affine r (syracuseIter i n₀)
  have haff_j := syracuse_affine r (syracuseIter j n₀)
  rw [← syracuseIter_add, show r + i = i + r by omega] at haff_i
  rw [← syracuseIter_add, show r + j = j + r by omega, ← hexp, ← hnum] at haff_j
  set A := syracuseExpSum r (syracuseIter i n₀)
  have hdiff : ((2 ^ A : ℕ) : ℤ) * ((syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ)) =
      ((3 ^ r : ℕ) : ℤ) * ((syracuseIter i n₀ : ℤ) - (syracuseIter j n₀ : ℤ)) := by
    have hiZ : ((2 ^ A : ℕ) : ℤ) * (syracuseIter (i + r) n₀ : ℤ) =
        ((3 ^ r : ℕ) : ℤ) * (syracuseIter i n₀ : ℤ) + (syracuseNum r (syracuseIter i n₀) : ℤ) := by
      exact_mod_cast haff_i
    have hjZ : ((2 ^ A : ℕ) : ℤ) * (syracuseIter (j + r) n₀ : ℤ) =
        ((3 ^ r : ℕ) : ℤ) * (syracuseIter j n₀ : ℤ) + (syracuseNum r (syracuseIter i n₀) : ℤ) := by
      exact_mod_cast haff_j
    linarith
  have hdvd3_mul : ((3 ^ r : ℕ) : ℤ) ∣
      ((2 ^ A : ℕ) : ℤ) * ((syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ)) :=
    ⟨(syracuseIter i n₀ : ℤ) - (syracuseIter j n₀ : ℤ), hdiff⟩
  have hcop32 : IsCoprime ((3 ^ r : ℕ) : ℤ) ((2 ^ A : ℕ) : ℤ) := by
    have hnat : Nat.Coprime (3 ^ r) (2 ^ A) :=
      ((by decide : Nat.Coprime 3 2).pow_left r).pow_right A
    exact_mod_cast hnat.isCoprime
  have hdvd3 : ((3 ^ r : ℕ) : ℤ) ∣
      ((syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ)) :=
    hcop32.dvd_of_dvd_mul_left hdvd3_mul
  have hdvd2 : (2 : ℤ) ∣ ((syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ)) := by
    rcases syracuseIter_odd hodd (i + r) with ⟨a, ha⟩
    rcases syracuseIter_odd hodd (j + r) with ⟨b, hb⟩
    refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
    have haZ : (syracuseIter (i + r) n₀ : ℤ) = 2 * (a : ℤ) + 1 := by exact_mod_cast ha
    have hbZ : (syracuseIter (j + r) n₀ : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hb
    linarith
  have hcop23 : IsCoprime (2 : ℤ) ((3 ^ r : ℕ) : ℤ) := by
    have hnat : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
    exact_mod_cast hnat.isCoprime
  have hdvd_prod := hcop23.mul_dvd hdvd2 hdvd3
  simpa [Nat.cast_mul] using hdvd_prod

/-- **Universal 3-Adic Complexity-Period Inequality (Theorem 2.1(1))**:
for ANY primitive Syracuse `k`-cycle lying in `[nmin, nmax]` and ANY `r : ℕ` with
`nmax - nmin < 2 * 3 ^ r`, the period `k` is bounded by the valuation factor complexity
`syrCycleValFactorCount n₀ k r`. -/
theorem syracuse_cycle_period_le_factorCount {n₀ k nmin nmax r : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hspan : nmax - nmin < 2 * 3 ^ r) :
    k ≤ syrCycleValFactorCount n₀ k r := by
  unfold syrCycleValFactorCount
  have hinj : Set.InjOn (fun j => syrValWord n₀ r j) (Finset.range k : Set ℕ) := by
    intro i hi j hj hw
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hdvd := syracuse_mod_two_mul_three_pow_of_valWord_eq hodd hw
    have hmin_i : nmin ≤ syracuseIter (i + r) n₀ := by
      rw [← syracuseIter_mod_period_cac hcyc (i + r)]
      exact hmin _ (Nat.mod_lt _ hk)
    have hmax_i : syracuseIter (i + r) n₀ ≤ nmax := by
      rw [← syracuseIter_mod_period_cac hcyc (i + r)]
      exact hmax _ (Nat.mod_lt _ hk)
    have hmin_j : nmin ≤ syracuseIter (j + r) n₀ := by
      rw [← syracuseIter_mod_period_cac hcyc (j + r)]
      exact hmin _ (Nat.mod_lt _ hk)
    have hmax_j : syracuseIter (j + r) n₀ ≤ nmax := by
      rw [← syracuseIter_mod_period_cac hcyc (j + r)]
      exact hmax _ (Nat.mod_lt _ hk)
    have hdiff_eq : (syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ) = 0 := by
      rcases hdvd with ⟨q, hq⟩
      have hbd : |((syracuseIter (i + r) n₀ : ℤ) - (syracuseIter (j + r) n₀ : ℤ))| <
          ((2 * 3 ^ r : ℕ) : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      have hq0 : q = 0 := by
        by_contra hqne
        have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
        have hmul : ((2 * 3 ^ r : ℕ) : ℤ) * 1 ≤ ((2 * 3 ^ r : ℕ) : ℤ) * |q| :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
        rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * 3 ^ r : ℕ) : ℤ))] at hbd
        linarith
      rw [hq, hq0, mul_zero]
    have hiter_eq : syracuseIter (i + r) n₀ = syracuseIter (j + r) n₀ := by omega
    have hmod_eq : (i + r) % k = (j + r) % k := by
      apply hprim _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk)
      rw [syracuseIter_mod_period_cac hcyc, syracuseIter_mod_period_cac hcyc, hiter_eq]
    have hme : Nat.ModEq k (i + r) (j + r) := hmod_eq
    have hcancel := Nat.ModEq.add_right_cancel' r hme
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hcancel
    exact hcancel
  have hcard := Finset.card_image_of_injOn hinj
  rw [hcard, Finset.card_range]

private theorem syracuseExpSum_add_period {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseExpSum (j + k) n₀ = syracuseExpSum j n₀ + syracuseExpSum k n₀ := by
  induction j with
  | zero => simp [syracuseExpSum]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, syracuseExpSum, syracuseExpSum, ih,
        syracuseIter_add_period hcyc]
    omega

private theorem syracuseExpSum_shift {n₀ : ℕ} (i j : ℕ) :
    syracuseExpSum j (syracuseIter i n₀) + syracuseExpSum i n₀ = syracuseExpSum (i + j) n₀ := by
  induction j with
  | zero => simp [syracuseExpSum]
  | succ j ih =>
    rw [syracuseExpSum, show i + (j + 1) = (i + j) + 1 by omega, syracuseExpSum,
        ← syracuseIter_add, show j + i = i + j by omega]
    omega

private theorem syracuseExpSum_mul_period {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (q : ℕ) :
    syracuseExpSum (q * k) n₀ = q * syracuseExpSum k n₀ := by
  induction q with
  | zero => simp [syracuseExpSum]
  | succ q ih =>
    rw [Nat.succ_mul, syracuseExpSum_add_period hcyc, ih]
    ring

private theorem syracuse_segment_prod_cac {n₀ : ℕ} (r : ℕ) :
    2 ^ syracuseExpSum r n₀ * syracuseIter r n₀ * (∏ t ∈ Finset.range r, syracuseIter t n₀) =
      n₀ * ∏ t ∈ Finset.range r, (3 * syracuseIter t n₀ + 1) := by
  induction r with
  | zero => simp [syracuseExpSum]
  | succ r ih =>
    rw [syracuseExpSum, pow_add, Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      2 ^ syracuseExpSum r n₀ * 2 ^ syracuseVal (syracuseIter r n₀) * syracuseIter (r + 1) n₀ *
          ((∏ t ∈ Finset.range r, syracuseIter t n₀) * syracuseIter r n₀)
          = (2 ^ syracuseExpSum r n₀ * syracuseIter r n₀ *
              ∏ t ∈ Finset.range r, syracuseIter t n₀) *
              (2 ^ syracuseVal (syracuseIter r n₀) * syracuseIter (r + 1) n₀) := by ring
      _ = (n₀ * ∏ t ∈ Finset.range r, (3 * syracuseIter t n₀ + 1)) *
            (3 * syracuseIter r n₀ + 1) := by
          rw [ih, syracuseIter_succ', syracuseVal_mul_syracuseStep]
      _ = n₀ * ((∏ t ∈ Finset.range r, (3 * syracuseIter t n₀ + 1)) *
            (3 * syracuseIter r n₀ + 1)) := by ring

end CycleUtilities

/-!
## 1. Exact Factor-of-2 Universal Amplitude Theorem (`2 * nmin + 1 ≤ nmax`, 100% Unconditional)
-/

section FactorTwoAmplitudeTheorem

/-- Recursive `Finset` of all length-`r` words over `{1, 2}` containing no adjacent `(1, 1)`. -/
private def fibWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[1], [2]}
  | r + 2 => (fibWords (r + 1)).image (fun w => 2 :: w) ∪
      (fibWords r).image (fun w => 1 :: 2 :: w)

private theorem fibWords_card_le (r : ℕ) : (fibWords r).card ≤ Nat.fib (r + 2) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      unfold fibWords
      calc
        ((fibWords (r + 1)).image (fun w => 2 :: w) ∪
            (fibWords r).image (fun w => 1 :: 2 :: w)).card
            ≤ ((fibWords (r + 1)).image (fun w => 2 :: w)).card +
                ((fibWords r).image (fun w => 1 :: 2 :: w)).card := Finset.card_union_le _ _
        _ ≤ (fibWords (r + 1)).card + (fibWords r).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ Nat.fib (r + 3) + Nat.fib (r + 2) :=
            Nat.add_le_add (ih (r + 1) (by omega)) (ih r (by omega))
        _ = Nat.fib (r + 4) := by
            conv_rhs => rw [show r + 4 = (r + 2) + 2 by omega, Nat.fib_add_two]
            ring

private theorem mem_fibWords_of_valid : ∀ (r : ℕ) (w : List ℕ),
    w.length = r →
    (∀ x ∈ w, x = 1 ∨ x = 2) →
    (∀ i, i + 1 < w.length → ¬ (w[i]? = some 1 ∧ w[i + 1]? = some 1)) →
    w ∈ fibWords r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro w hlen hvals hno11
    match r, w with
    | 0, [] => simp [fibWords]
    | 0, _ :: _ => simp at hlen
    | 1, [a] =>
      rcases hvals a (by simp) with rfl | rfl <;> simp [fibWords]
    | 1, [] => simp at hlen
    | 1, _ :: _ :: _ => simp at hlen
    | r + 2, [] => simp at hlen
    | r + 2, [_] => simp at hlen
    | r + 2, a :: b :: t =>
      simp only [List.length_cons] at hlen
      rcases hvals a (by simp) with rfl | rfl
      · rcases hvals b (by simp) with rfl | rfl
        · exfalso
          exact hno11 0 (by simp) ⟨rfl, rfl⟩
        · unfold fibWords
          apply Finset.mem_union_right
          apply Finset.mem_image_of_mem
          apply ih r (by omega) t (by omega)
          · intro x hx; exact hvals x (by simp [hx])
          · intro i hi
            have h := hno11 (i + 2) (by simp; omega)
            simpa using h
      · unfold fibWords
        apply Finset.mem_union_left
        apply Finset.mem_image_of_mem
        apply ih (r + 1) (by omega) (b :: t) (by simp; omega)
        · intro x hx; exact hvals x (by simp [hx])
        · intro i hi
          have h := hno11 (i + 1) (by simp at hi ⊢; omega)
          simpa using h

/-- Pure-`ℕ` rational Fibonacci bound: `3 ^ (r - 1) * Nat.fib (r + 2) ≤ 2 * 5 ^ (r - 1)` for `r ≥ 1`. -/
private theorem three_pow_mul_fib_le_two_mul_five_pow :
    ∀ r : ℕ, 1 ≤ r → 3 ^ (r - 1) * Nat.fib (r + 2) ≤ 2 * 5 ^ (r - 1) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1
    match r with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | r + 3 =>
      have h1 := ih (r + 2) (by omega) (by omega)
      have h2 := ih (r + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      have hfib : Nat.fib (r + 5) = Nat.fib (r + 4) + Nat.fib (r + 3) := by
        rw [Nat.fib_add_two, add_comm]
      rw [hfib, mul_add]
      have hA : 3 ^ (r + 2) * Nat.fib (r + 4) ≤ 3 * (2 * 5 ^ (r + 1)) := by
        rw [show 3 ^ (r + 2) * Nat.fib (r + 4) = 3 * (3 ^ (r + 1) * Nat.fib (r + 4)) by
          rw [pow_succ]; ring]
        exact Nat.mul_le_mul_left 3 h1
      have hB : 3 ^ (r + 2) * Nat.fib (r + 3) ≤ 9 * (2 * 5 ^ r) := by
        rw [show 3 ^ (r + 2) * Nat.fib (r + 3) = 9 * (3 ^ r * Nat.fib (r + 3)) by
          rw [pow_succ, pow_succ]; ring]
        exact Nat.mul_le_mul_left 9 h2
      have h5 : 3 * (2 * 5 ^ (r + 1)) + 9 * (2 * 5 ^ r) ≤ 2 * 5 ^ (r + 2) := by
        rw [show 5 ^ (r + 2) = 25 * 5 ^ r by rw [pow_succ, pow_succ]; ring,
            show 5 ^ (r + 1) = 5 * 5 ^ r by rw [pow_succ]; ring]
        omega
      exact le_trans (Nat.add_le_add hA hB) h5

private theorem fib_sq_le_four_mul_three_pow {r : ℕ} (hr : 1 ≤ r) :
    Nat.fib (r + 2) ^ 2 ≤ 4 * 3 ^ (r - 1) := by
  have h1 := three_pow_mul_fib_le_two_mul_five_pow r hr
  have hsq : (3 ^ (r - 1) * Nat.fib (r + 2)) ^ 2 ≤ (2 * 5 ^ (r - 1)) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hlhs : (3 ^ (r - 1) * Nat.fib (r + 2)) ^ 2 = (3 ^ (r - 1)) ^ 2 * Nat.fib (r + 2) ^ 2 := by
    ring
  have hrhs : (2 * 5 ^ (r - 1)) ^ 2 ≤ (3 ^ (r - 1)) ^ 2 * (4 * 3 ^ (r - 1)) := by
    have h25 : 25 ^ (r - 1) ≤ 27 ^ (r - 1) := Nat.pow_le_pow_left (by decide) _
    have hL : (2 * 5 ^ (r - 1)) ^ 2 = 4 * 25 ^ (r - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (r - 1) 2, pow_mul]; norm_num
    have hR : (3 ^ (r - 1)) ^ 2 * (4 * 3 ^ (r - 1)) = 4 * 27 ^ (r - 1) := by
      have : (3 ^ (r - 1)) ^ 2 * 3 ^ (r - 1) = (3 ^ 3) ^ (r - 1) := by
        rw [← pow_mul, ← pow_add, show (r - 1) * 2 + (r - 1) = 3 * (r - 1) by omega, pow_mul]
      calc
        (3 ^ (r - 1)) ^ 2 * (4 * 3 ^ (r - 1)) = 4 * ((3 ^ (r - 1)) ^ 2 * 3 ^ (r - 1)) := by ring
        _ = 4 * 27 ^ (r - 1) := by rw [this]; norm_num
    rw [hL, hR]
    exact Nat.mul_le_mul_left 4 h25
  rw [hlhs] at hsq
  have hpos : 0 < (3 ^ (r - 1)) ^ 2 := by positivity
  exact Nat.le_of_mul_le_mul_left (le_trans hsq hrhs) hpos

/-- For `N ≥ 1` and `m < 2 * N`, `(3 * N + 1) ^ m ≤ 2 * (3 * N) ^ m`. -/
private theorem three_mul_add_one_pow_le_two_mul {N m : ℕ} (hN : 1 ≤ N) (hm : m < 2 * N) :
    (3 * N + 1) ^ m ≤ 2 * (3 * N) ^ m := by
  have h3N : (0 : ℝ) < (3 * (N : ℝ)) := by positivity
  have hlog : ((m : ℝ)) * Real.log (1 + 1 / (3 * (N : ℝ))) < Real.log 2 := by
    have h1 : Real.log (1 + 1 / (3 * (N : ℝ))) ≤ 1 / (3 * (N : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (N : ℝ)))
      linarith
    have hm_le : (m : ℝ) * Real.log (1 + 1 / (3 * (N : ℝ))) ≤ (m : ℝ) / (3 * (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
      rwa [mul_one_div] at this
    have hm_lt : (m : ℝ) / (3 * (N : ℝ)) < 2 / 3 := by
      rw [div_lt_div_iff₀ h3N (by norm_num : (0 : ℝ) < 3)]
      have hmR : (m : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hm
      linarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have hgt := log2_gt_lo
      have hnum : (2 / 3 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by norm_num [log2NumLo]
      linarith
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have hrew : (1 + 1 / (3 * (N : ℝ))) ^ m = ((3 * (N : ℝ) + 1) / (3 * (N : ℝ))) ^ m := by
    congr 1; field_simp [ne_of_gt h3N]
  rw [hrew, div_pow, div_lt_iff₀ (pow_pos h3N m)] at hexp
  have hR : (((3 * N + 1) ^ m : ℕ) : ℝ) < ((2 * (3 * N) ^ m : ℕ) : ℝ) := by
    push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hR)

/-- Exact block-contraction numerator identity (Step 4b of Theorem 1.1):
if `m₀` and `x` share the same valuation steps at indices `1, ..., k' - 2`, while
`a(m₀) = 2` and `a(x) = 2 - b` (`b ∈ {0, 1}`), then
`2 ^ b * syracuseNum k' x = syracuseNum k' m₀ + b * 3 ^ (k' - 1)`. -/
private theorem block_contraction_num_eq {m₀ x k' b : ℕ} (hk' : 2 ≤ k')
    (hb : b = 0 ∨ b = 1)
    (ha0 : syracuseVal m₀ = 2)
    (hax0 : syracuseVal x = 2 - b)
    (hamid : ∀ t, 1 ≤ t → t < k' - 1 →
      syracuseVal (syracuseIter t x) = syracuseVal (syracuseIter t m₀)) :
    2 ^ b * syracuseNum k' x = syracuseNum k' m₀ + b * 3 ^ (k' - 1) := by
  have hexp_t : ∀ t, 1 ≤ t → t ≤ k' - 1 →
      syracuseExpSum t x + b = syracuseExpSum t m₀ := by
    intro t ht1 ht_le
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        simp only [syracuseExpSum, zero_add, syracuseIter_zero, ha0, hax0]
        omega
      · rw [syracuseExpSum, syracuseExpSum, hamid t (by omega) (by omega)]
        have := ih (by omega) (by omega)
        omega
  rw [syracuseNum_eq_sum, syracuseNum_eq_sum]
  have hk'_split : k' = (k' - 1) + 1 := by omega
  rw [hk'_split, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, mul_add]
  rw [show syracuseExpSum 0 x = 0 from rfl, show syracuseExpSum 0 m₀ = 0 from rfl,
      pow_zero, mul_one]
  have htail : 2 ^ b * (∑ t ∈ Finset.range (k' - 1),
        3 ^ (k' - 1 + 1 - 1 - (t + 1)) * 2 ^ syracuseExpSum (t + 1) x) =
      ∑ t ∈ Finset.range (k' - 1),
        3 ^ (k' - 1 + 1 - 1 - (t + 1)) * 2 ^ syracuseExpSum (t + 1) m₀ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht_lt : t < k' - 1 := Finset.mem_range.mp ht
    have hex := hexp_t (t + 1) (by omega) (by omega)
    rw [← hex, pow_add]
    ring
  rw [htail]
  rcases hb with rfl | rfl
  · simp
  · simp; ring

/-- Any cyclic binary sequence `b : ℕ → ℕ` (`b m ∈ {0, 1}`) of period `d ≥ 1` attaining both
`0` and `1` must have both a `1 → 0` transition and a `0 → 1` transition. -/
private theorem exists_transitions_of_binary_cycle {d : ℕ} (hd : 0 < d) (b : ℕ → ℕ)
    (h01 : ∀ m < d, b m = 0 ∨ b m = 1)
    (hhas0 : ∃ m < d, b m = 0) (hhas1 : ∃ m < d, b m = 1) :
    (∃ u < d, b u = 1 ∧ b ((u + 1) % d) = 0) ∧
    (∃ v < d, b v = 0 ∧ b ((v + 1) % d) = 1) := by
  constructor
  · by_contra hno
    push Not at hno
    rcases hhas1 with ⟨m₁, hm₁, hb₁⟩
    have hall : ∀ t : ℕ, b ((m₁ + t) % d) = 1 := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hm₁] using hb₁
      | succ t ih =>
        have hlt : (m₁ + t) % d < d := Nat.mod_lt _ hd
        have hne0 := hno ((m₁ + t) % d) hlt ih
        have hstep : (((m₁ + t) % d) + 1) % d = (m₁ + (t + 1)) % d := by
          rw [show m₁ + (t + 1) = (m₁ + t) + 1 by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hstep] at hne0
        rcases h01 ((m₁ + (t + 1)) % d) (Nat.mod_lt _ hd) with h0 | h1
        · exact False.elim (hne0 h0)
        · exact h1
    rcases hhas0 with ⟨m₀, hm₀, hb₀⟩
    have hreach := hall ((m₀ + d - m₁) % d)
    have heq : (m₁ + (m₀ + d - m₁) % d) % d = m₀ := by
      have : (m₁ + (m₀ + d - m₁)) % d = m₀ := by
        rw [show m₁ + (m₀ + d - m₁) = m₀ + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm₀]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this]
    rw [heq] at hreach
    omega
  · by_contra hno
    push Not at hno
    rcases hhas0 with ⟨m₀, hm₀, hb₀⟩
    have hall : ∀ t : ℕ, b ((m₀ + t) % d) = 0 := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hm₀] using hb₀
      | succ t ih =>
        have hlt : (m₀ + t) % d < d := Nat.mod_lt _ hd
        have hne1 := hno ((m₀ + t) % d) hlt ih
        have hstep : (((m₀ + t) % d) + 1) % d = (m₀ + (t + 1)) % d := by
          rw [show m₀ + (t + 1) = (m₀ + t) + 1 by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hstep] at hne1
        rcases h01 ((m₀ + (t + 1)) % d) (Nat.mod_lt _ hd) with h0 | h1
        · exact h0
        · exact False.elim (hne1 h1)
    rcases hhas1 with ⟨m₁, hm₁, hb₁⟩
    have hreach := hall ((m₁ + d - m₀) % d)
    have heq : (m₀ + (m₁ + d - m₀) % d) % d = m₁ := by
      have : (m₀ + (m₁ + d - m₀)) % d = m₁ := by
        rw [show m₀ + (m₁ + d - m₀) = m₁ + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm₁]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this]
    rw [heq] at hreach
    omega

/-- Step 4b of Theorem 1.1: if `Δ j = k' * A_j - j * s` attains `k'` at some `r₀ < k₀`
while staying in `[0, k']`, the exact block-contraction recurrence forces a contradiction. -/
private theorem amplitude_case_4b {m₀ k₀ S d s k' nmin r₀ : ℕ}
    (hk₀_pos : 0 < k₀) (hd_pos : 0 < d) (hk'_pos : 0 < k')
    (hS_eq : S = d * s) (hk₀_eq : k₀ = d * k')
    (hcop : Nat.Coprime s k') (hpow_sk' : 3 ^ k' < 2 ^ s)
    (hm₀_cyc : syracuseIter k₀ m₀ = m₀) (hm₀_expS : syracuseExpSum k₀ m₀ = S)
    (hm₀_min_all : ∀ j, nmin ≤ syracuseIter j m₀)
    (hm₀_lt_two : ∀ j, syracuseIter j m₀ < 2 * nmin)
    (hm₀_val12 : ∀ j, syracuseVal (syracuseIter j m₀) = 1 ∨ syracuseVal (syracuseIter j m₀) = 2)
    (hΔ_nonneg : ∀ j, 0 ≤ cycleDelta k' s (fun t => syracuseExpSum t m₀) j)
    (hΔ_le_k' : ∀ r < k₀, cycleDelta k' s (fun t => syracuseExpSum t m₀) r ≤ (k' : ℤ))
    (hr₀_lt : r₀ < k₀)
    (hr₀_eq : cycleDelta k' s (fun t => syracuseExpSum t m₀) r₀ = (k' : ℤ)) : False := by
  let Δ : ℕ → ℤ := fun j => cycleDelta k' s (fun t => syracuseExpSum t m₀) j
  have hΔ_zero : Δ 0 = 0 := by simp [Δ, cycleDelta, syracuseExpSum]
  have hΔ_per : ∀ j, Δ (j + k₀) = Δ j := by
    intro j
    simp only [Δ, cycleDelta, syracuseExpSum_add_period hm₀_cyc, hm₀_expS]
    have hmul : k' * S = k₀ * s := by rw [hS_eq, hk₀_eq]; ring
    have hmulZ : (k' : ℤ) * (S : ℤ) = (k₀ : ℤ) * (s : ℤ) := by exact_mod_cast hmul
    push_cast; linarith
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    rw [hr0] at hr₀_eq
    have : Δ 0 = (k' : ℤ) := hr₀_eq
    omega
  have hk'_dvd_r₀ : k' ∣ r₀ := by
    have hdvd_s : (k' : ℤ) ∣ (r₀ : ℤ) * (s : ℤ) := by
      refine ⟨(syracuseExpSum r₀ m₀ : ℤ) - 1, ?_⟩
      dsimp only [cycleDelta] at hr₀_eq; linarith
    have hnat : k' ∣ r₀ * s := Int.ofNat_dvd.mp (by exact_mod_cast hdvd_s)
    exact hcop.symm.dvd_of_dvd_mul_right hnat
  have hd_ge2 : 2 ≤ d := by
    rcases hk'_dvd_r₀ with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hlt_d : q < d := by
      have : k' * q < k' * d := by rw [← hq, mul_comm k' d, ← hk₀_eq]; exact hr₀_lt
      exact Nat.lt_of_mul_lt_mul_left this
    omega
  have hk'_ge2 : 2 ≤ k' := by
    by_contra hlt2
    have hk'1 : k' = 1 := by omega
    have hS_le : S ≤ 2 * k₀ := by
      rw [← hm₀_expS, syracuseExpSum_eq_sum]
      calc
        ∑ j ∈ Finset.range k₀, syracuseVal (syracuseIter j m₀)
            ≤ ∑ _ ∈ Finset.range k₀, 2 := by
              apply Finset.sum_le_sum; intro j _
              rcases hm₀_val12 j with h | h <;> omega
        _ = 2 * k₀ := by simp [mul_comm]
    have hs_eq2 : s = 2 := by
      rw [hk'1, pow_one] at hpow_sk'
      have hs_ge2 : 2 ≤ s := by
        by_contra hs_lt
        have : s = 0 ∨ s = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hs_le2 : s ≤ 2 := by
        rw [hS_eq, hk₀_eq, hk'1, mul_one] at hS_le
        exact Nat.le_of_mul_le_mul_left (by linarith) hd_pos
      omega
    have hall2 : ∀ j < k₀, syracuseVal (syracuseIter j m₀) = 2 := by
      by_contra hne
      push Not at hne
      rcases hne with ⟨j₀, hj₀, hne2⟩
      have hj1 : syracuseVal (syracuseIter j₀ m₀) = 1 := by
        rcases hm₀_val12 j₀ with h | h
        · exact h
        · exact False.elim (hne2 h)
      have hsum_lt : S < 2 * k₀ := by
        rw [← hm₀_expS, syracuseExpSum_eq_sum]
        have hsplit := Finset.add_sum_erase (Finset.range k₀)
          (fun j => syracuseVal (syracuseIter j m₀)) (Finset.mem_range.mpr hj₀)
        have hrest : ∑ j ∈ (Finset.range k₀).erase j₀, syracuseVal (syracuseIter j m₀) ≤
            2 * (k₀ - 1) := by
          calc
            ∑ j ∈ (Finset.range k₀).erase j₀, syracuseVal (syracuseIter j m₀)
                ≤ ∑ _ ∈ (Finset.range k₀).erase j₀, 2 := by
                  apply Finset.sum_le_sum; intro j _
                  rcases hm₀_val12 j with h | h <;> omega
            _ = 2 * ((Finset.range k₀).erase j₀).card := by simp [mul_comm]
            _ = 2 * (k₀ - 1) := by
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj₀), Finset.card_range]
        omega
      rw [hS_eq, hs_eq2, hk₀_eq, hk'1] at hsum_lt
      omega
    have hAr₀ : syracuseExpSum r₀ m₀ = 2 * r₀ := by
      rw [syracuseExpSum_eq_sum]
      have : ∀ j ∈ Finset.range r₀, syracuseVal (syracuseIter j m₀) = 2 :=
        fun j hj => hall2 j (lt_trans (Finset.mem_range.mp hj) hr₀_lt)
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    dsimp only [cycleDelta] at hr₀_eq
    rw [hk'1, hs_eq2, hAr₀] at hr₀_eq
    push_cast at hr₀_eq
    omega
  have hΔ_le_all : ∀ j : ℕ, Δ j ≤ (k' : ℤ) := by
    intro j
    have hmod_Δ : Δ (j % k₀) = Δ j := by
      have hmul : ∀ q t, Δ (t + q * k₀) = Δ t := by
        intro q
        induction q with
        | zero => intro t; simp
        | succ q ih =>
          intro t; rw [show t + (q + 1) * k₀ = (t + q * k₀) + k₀ by ring, hΔ_per, ih]
      conv_rhs => rw [← Nat.mod_add_div j k₀, mul_comm]
      exact (hmul (j / k₀) (j % k₀)).symm
    rw [← hmod_Δ]
    exact hΔ_le_k' (j % k₀) (Nat.mod_lt j hk₀_pos)
  have hΔ_mod : ∀ m t : ℕ, (k' : ℤ) ∣ (Δ (m * k' + t) - Δ t) := by
    intro m t
    refine ⟨(syracuseExpSum (m * k' + t) m₀ : ℤ) - (syracuseExpSum t m₀ : ℤ) -
        (m : ℤ) * (s : ℤ), ?_⟩
    dsimp only [Δ, cycleDelta]
    push_cast; ring
  have hΔ_mid_eq : ∀ m t : ℕ, 1 ≤ t → t < k' → Δ (m * k' + t) = Δ t := by
    intro m t ht1 htk'
    have hnot_dvd : ¬ ((k' : ℤ) ∣ Δ t) := by
      intro ⟨q, hq⟩
      have hdvd_ts : (k' : ℤ) ∣ (t : ℤ) * (s : ℤ) := by
        refine ⟨(syracuseExpSum t m₀ : ℤ) - q, ?_⟩
        dsimp only [Δ, cycleDelta] at hq; linarith
      have hnat : k' ∣ t * s := Int.ofNat_dvd.mp (by exact_mod_cast hdvd_ts)
      have hkt : k' ∣ t := hcop.symm.dvd_of_dvd_mul_right hnat
      have := Nat.le_of_dvd (by omega) hkt
      omega
    have h1 : 1 ≤ Δ t := by
      have hnn : 0 ≤ Δ t := hΔ_nonneg t
      by_contra hlt
      have h0 : Δ t = 0 := by omega
      exact hnot_dvd ⟨0, by omega⟩
    have h2 : Δ t ≤ (k' : ℤ) - 1 := by
      have hle := hΔ_le_all t
      by_contra hgt
      have hk : Δ t = (k' : ℤ) := by omega
      exact hnot_dvd ⟨1, by omega⟩
    rcases hΔ_mod m t with ⟨q, hq⟩
    have hnn_m := hΔ_nonneg (m * k' + t)
    have hle_m := hΔ_le_all (m * k' + t)
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hΔ_anchor : ∀ m : ℕ, Δ (m * k') = 0 ∨ Δ (m * k') = (k' : ℤ) := by
    intro m
    rcases hΔ_mod m 0 with ⟨q, hq⟩
    rw [add_zero, hΔ_zero, sub_zero] at hq
    have hnn := hΔ_nonneg (m * k')
    have hle := hΔ_le_all (m * k')
    have hq01 : q = 0 ∨ q = 1 := by
      have h0 : 0 ≤ q := by nlinarith
      have h1 : q ≤ 1 := by nlinarith
      omega
    rcases hq01 with rfl | rfl
    · left; linarith
    · right; linarith
  let b : ℕ → ℕ := fun m => if Δ (m * k') = 0 then 0 else 1
  have hb_eq : ∀ m : ℕ, Δ (m * k') = (k' : ℤ) * (b m : ℤ) := by
    intro m
    rcases hΔ_anchor m with h0 | hk1
    · simp [b, h0]
    · simp [b, hk1]
  have hb_01 : ∀ m, b m = 0 ∨ b m = 1 := by
    intro m; dsimp only [b]; split <;> omega
  have hb_per : ∀ m, b (m % d) = b m := by
    intro m
    have hΔ_eq : Δ ((m % d) * k') = Δ (m * k') := by
      have hmul : ∀ q t, Δ (t + q * k₀) = Δ t := by
        intro q
        induction q with
        | zero => intro t; simp
        | succ q ih =>
          intro t; rw [show t + (q + 1) * k₀ = (t + q * k₀) + k₀ by ring, hΔ_per, ih]
      have hrew : m * k' = (m % d) * k' + (m / d) * k₀ := by
        have hdm := Nat.mod_add_div m d
        rw [hk₀_eq]
        calc
          m * k' = (m % d + d * (m / d)) * k' := by rw [hdm]
          _ = (m % d) * k' + (m / d) * (d * k') := by ring
      rw [hrew, hmul]
    simp only [b, hΔ_eq]
  have hb_zero : b 0 = 0 := by simp [b, hΔ_zero]
  have hb_has0 : ∃ m < d, b m = 0 := ⟨0, hd_pos, hb_zero⟩
  have hb_has1 : ∃ m < d, b m = 1 := by
    rcases hk'_dvd_r₀ with ⟨q, hq⟩
    have hq_lt : q < d := by
      have : k' * q < k' * d := by rw [← hq, mul_comm k' d, ← hk₀_eq]; exact hr₀_lt
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨q, hq_lt, ?_⟩
    have hΔq : Δ (q * k') = (k' : ℤ) := by rw [mul_comm, ← hq]; exact hr₀_eq
    have hne : Δ (q * k') ≠ 0 := by omega
    simp [b, hne]
  have hΔ_step : ∀ j : ℕ,
      (k' : ℤ) * (syracuseVal (syracuseIter j m₀) : ℤ) - (s : ℤ) = Δ (j + 1) - Δ j := by
    intro j
    simp only [Δ, cycleDelta, syracuseExpSum]
    push_cast; ring
  have ha0_eq : syracuseVal m₀ = 2 := by
    rcases hb_has1 with ⟨m₁, _, hm₁⟩
    have hs0 := hΔ_step 0
    have hsm := hΔ_step (m₁ * k')
    have hmid := hΔ_mid_eq m₁ 1 (by omega) hk'_ge2
    rw [hΔ_zero, zero_add] at hs0
    rw [hb_eq m₁, hm₁, Nat.cast_one, mul_one, hmid] at hsm
    have hdiff : (k' : ℤ) * ((syracuseVal m₀ : ℤ) -
        (syracuseVal (syracuseIter (m₁ * k') m₀) : ℤ)) = (k' : ℤ) := by
      simp only [syracuseIter_zero] at hs0; linarith
    have ha_diff : (syracuseVal m₀ : ℤ) - (syracuseVal (syracuseIter (m₁ * k') m₀) : ℤ) = 1 :=
      mul_left_cancel₀ (by positivity : (k' : ℤ) ≠ 0) (by linarith)
    rcases hm₀_val12 0 with h0 | h0 <;> rcases hm₀_val12 (m₁ * k') with h1 | h1 <;>
      simp only [syracuseIter_zero] at h0 <;> omega
  have ha_first : ∀ m : ℕ, syracuseVal (syracuseIter (m * k') m₀) = 2 - b m := by
    intro m
    have hs0 := hΔ_step 0
    have hsm := hΔ_step (m * k')
    have hmid := hΔ_mid_eq m 1 (by omega) hk'_ge2
    rw [hΔ_zero, zero_add, syracuseIter_zero, ha0_eq] at hs0
    rw [hb_eq m, hmid] at hsm
    have hdiff : (k' : ℤ) * (syracuseVal (syracuseIter (m * k') m₀) : ℤ) =
        (k' : ℤ) * (2 - (b m : ℤ)) := by
      rw [mul_sub]
      push_cast at hs0
      linarith
    have heqZ : (syracuseVal (syracuseIter (m * k') m₀) : ℤ) = 2 - (b m : ℤ) :=
      mul_left_cancel₀ (by positivity : (k' : ℤ) ≠ 0) hdiff
    rcases hb_01 m with h | h <;> rw [h] at heqZ ⊢ <;> omega
  have ha_mid : ∀ m t : ℕ, 1 ≤ t → t < k' - 1 →
      syracuseVal (syracuseIter t (syracuseIter (m * k') m₀)) =
        syracuseVal (syracuseIter t m₀) := by
    intro m t ht1 htk
    have h1 := hΔ_step t
    have h2 := hΔ_step (m * k' + t)
    have hm1 := hΔ_mid_eq m t ht1 (by omega)
    have hm2 := hΔ_mid_eq m (t + 1) (by omega) (by omega)
    rw [show m * k' + t + 1 = m * k' + (t + 1) by omega, hm1, hm2] at h2
    have heqZ : (k' : ℤ) * (syracuseVal (syracuseIter (m * k' + t) m₀) : ℤ) =
        (k' : ℤ) * (syracuseVal (syracuseIter t m₀) : ℤ) := by linarith
    have hvalZ := mul_left_cancel₀ (by positivity : (k' : ℤ) ≠ 0) heqZ
    rw [← syracuseIter_add, show t + m * k' = m * k' + t by omega]
    exact_mod_cast hvalZ
  have hSm_eq : ∀ m : ℕ, syracuseExpSum k' (syracuseIter (m * k') m₀) + b m = s + b (m + 1) := by
    intro m
    have hsh := syracuseExpSum_shift (n₀ := m₀) (m * k') k'
    have hshZ : (syracuseExpSum k' (syracuseIter (m * k') m₀) : ℤ) =
        (syracuseExpSum ((m + 1) * k') m₀ : ℤ) - (syracuseExpSum (m * k') m₀ : ℤ) := by
      rw [show m * k' + k' = (m + 1) * k' by ring] at hsh
      omega
    have h1 := hb_eq m
    have h2 := hb_eq (m + 1)
    dsimp only [Δ, cycleDelta] at h1 h2
    have hmul : (k' : ℤ) * ((syracuseExpSum k' (syracuseIter (m * k') m₀) : ℤ) + (b m : ℤ)) =
        (k' : ℤ) * ((s : ℤ) + (b (m + 1) : ℤ)) := by
      rw [hshZ]; push_cast at h1 h2 ⊢; linarith
    have heqZ := mul_left_cancel₀ (by positivity : (k' : ℤ) ≠ 0) hmul
    omega
  let y : ℕ → ℕ := fun m => 2 ^ b m * syracuseIter (m * k') m₀
  set Wstar := syracuseNum k' m₀
  have hy_per : ∀ m, y (m % d) = y m := by
    intro m
    dsimp only [y]
    rw [hb_per m]
    congr 1
    have hrew : m * k' = (m % d) * k' + (m / d) * k₀ := by
      have hdm := Nat.mod_add_div m d
      rw [hk₀_eq]
      calc
        m * k' = (m % d + d * (m / d)) * k' := by rw [hdm]
        _ = (m % d) * k' + (m / d) * (d * k') := by ring
    have hmul_it : ∀ q t, syracuseIter (t + q * k₀) m₀ = syracuseIter t m₀ := by
      intro q
      induction q with
      | zero => intro t; simp
      | succ q ih =>
        intro t; rw [show t + (q + 1) * k₀ = (t + q * k₀) + k₀ by ring,
          syracuseIter_add_period hm₀_cyc, ih]
    rw [hrew, hmul_it]
  have hy_rec : ∀ m : ℕ, 2 ^ s * y (m + 1) = 3 ^ k' * y m + Wstar + b m * 3 ^ (k' - 1) := by
    intro m
    dsimp only [y]
    have haff := syracuse_affine k' (syracuseIter (m * k') m₀)
    rw [← syracuseIter_add, show k' + m * k' = (m + 1) * k' by ring] at haff
    have hW := block_contraction_num_eq hk'_ge2 (hb_01 m) ha0_eq (ha_first m) (ha_mid m)
    have hSm := hSm_eq m
    calc
      2 ^ s * (2 ^ b (m + 1) * syracuseIter ((m + 1) * k') m₀)
          = 2 ^ (s + b (m + 1)) * syracuseIter ((m + 1) * k') m₀ := by rw [pow_add]; ring
      _ = 2 ^ (syracuseExpSum k' (syracuseIter (m * k') m₀) + b m) *
            syracuseIter ((m + 1) * k') m₀ := by rw [hSm]
      _ = 2 ^ b m * (2 ^ syracuseExpSum k' (syracuseIter (m * k') m₀) *
            syracuseIter ((m + 1) * k') m₀) := by rw [pow_add]; ring
      _ = 2 ^ b m * (3 ^ k' * syracuseIter (m * k') m₀ +
            syracuseNum k' (syracuseIter (m * k') m₀)) := by rw [haff]
      _ = 3 ^ k' * (2 ^ b m * syracuseIter (m * k') m₀) +
            2 ^ b m * syracuseNum k' (syracuseIter (m * k') m₀) := by ring
      _ = 3 ^ k' * (2 ^ b m * syracuseIter (m * k') m₀) + Wstar + b m * 3 ^ (k' - 1) := by
            rw [hW]; ring
  let S0 := (Finset.range d).filter (fun m => b m = 0)
  let S1 := (Finset.range d).filter (fun m => b m = 1)
  have hS0_ne : S0.Nonempty := by
    rcases hb_has0 with ⟨m, hm, hbm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hbm⟩⟩
  have hS1_ne : S1.Nonempty := by
    rcases hb_has1 with ⟨m, hm, hbm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hbm⟩⟩
  obtain ⟨m0_max, hm0_mem, hm0_ge⟩ := Finset.exists_max_image S0 y hS0_ne
  obtain ⟨m1_min, hm1_mem, hm1_le⟩ := Finset.exists_min_image S1 y hS1_ne
  set M0 := y m0_max
  set m1' := y m1_min
  have hM0_lt_m1' : M0 < m1' := by
    have hb0 := (Finset.mem_filter.mp hm0_mem).2
    have hb1 := (Finset.mem_filter.mp hm1_mem).2
    have hM0_eq : M0 = syracuseIter (m0_max * k') m₀ := by simp [M0, y, hb0]
    have hm1_eq : m1' = 2 * syracuseIter (m1_min * k') m₀ := by simp [m1', y, hb1]
    rw [hM0_eq, hm1_eq]
    have h1 := hm₀_lt_two (m0_max * k')
    have h2 := hm₀_min_all (m1_min * k')
    omega
  rcases exists_transitions_of_binary_cycle hd_pos b (fun m _ => hb_01 m) hb_has0 hb_has1 with
    ⟨⟨u, hu_lt, hbu, hbu1⟩, ⟨v, hv_lt, hbv, hbv1⟩⟩
  have hyu_ge : m1' ≤ y u :=
    hm1_le u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hbu⟩)
  have hyu1_le : y (u + 1) ≤ M0 := by
    rw [← hy_per (u + 1)]
    exact hm0_ge ((u + 1) % d) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), hbu1⟩)
  have hyv_le : y v ≤ M0 :=
    hm0_ge v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hbv⟩)
  have hyv1_ge : m1' ≤ y (v + 1) := by
    rw [← hy_per (v + 1)]
    exact hm1_le ((v + 1) % d) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), hbv1⟩)
  have hrec_u := hy_rec u
  rw [hbu, one_mul] at hrec_u
  have hrec_v := hy_rec v
  rw [hbv, zero_mul, add_zero] at hrec_v
  have hI1 : 3 ^ k' * m1' + Wstar + 3 ^ (k' - 1) ≤ 2 ^ s * M0 := by
    have h1 := Nat.mul_le_mul_left (3 ^ k') hyu_ge
    have h2 := Nat.mul_le_mul_left (2 ^ s) hyu1_le
    omega
  have hI2 : 2 ^ s * m1' ≤ 3 ^ k' * M0 + Wstar := by
    have h1 := Nat.mul_le_mul_left (3 ^ k') hyv_le
    have h2 := Nat.mul_le_mul_left (2 ^ s) hyv1_ge
    omega
  have h3pos : 0 < 3 ^ (k' - 1) := by positivity
  have hsum_le : (2 ^ s + 3 ^ k') * m1' + 3 ^ (k' - 1) ≤ (2 ^ s + 3 ^ k') * M0 := by
    have hadd := Nat.add_le_add hI1 hI2
    have hL : (3 ^ k' * m1' + Wstar + 3 ^ (k' - 1)) + 2 ^ s * m1' =
        (2 ^ s + 3 ^ k') * m1' + 3 ^ (k' - 1) + Wstar := by ring
    have hR : 2 ^ s * M0 + (3 ^ k' * M0 + Wstar) = (2 ^ s + 3 ^ k') * M0 + Wstar := by ring
    rw [hL, hR] at hadd
    omega
  have hlt_mul : (2 ^ s + 3 ^ k') * M0 < (2 ^ s + 3 ^ k') * m1' :=
    Nat.mul_lt_mul_of_pos_left hM0_lt_m1' (by positivity)
  omega

/-- **Exact Factor-of-2 Universal Amplitude Theorem (Theorem 1.1 — 100% Unconditional)**:
for EVERY nontrivial positive odd Syracuse cycle (`1 < n₀`, `Odd n₀`, `0 < k`, `syracuseIter k n₀ = n₀`)
of arbitrary period `k` and arbitrary wave count `m` (ZERO Baker, ZERO Tao, ZERO orbit checks),
if all orbit elements lie in `[nmin, nmax]` with `nmin` attained on the orbit, then
`2 * nmin + 1 ≤ nmax`. -/
theorem nontrivial_cycle_amplitude_gt_two {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_mem : ∃ j < k, syracuseIter j n₀ = nmin)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax) :
    2 * nmin + 1 ≤ nmax := by
  -- Reduce to minimal positive period `k₀` (same orbit values, pairwise distinct).
  rcases exists_primitive_period hk hcyc with ⟨k₀, hk₀_pos, hk₀_le, hcyc₀, hprim₀, horb₀⟩
  have hmin_all : ∀ j, nmin ≤ syracuseIter j n₀ := by
    intro j
    rw [← syracuseIter_mod_period_cac hcyc j]
    exact hmin _ (Nat.mod_lt j hk)
  have hmax_all : ∀ j, syracuseIter j n₀ ≤ nmax := by
    intro j
    rw [← syracuseIter_mod_period_cac hcyc j]
    exact hmax _ (Nat.mod_lt j hk)
  have hnmin_ge3 : 3 ≤ nmin := by
    rcases hmin_mem with ⟨j, _, rfl⟩
    exact syracuseIter_ge_three_of_cycle hn hodd hk hcyc j
  -- Assume for contradiction that `nmax ≤ 2 * nmin`.
  by_contra hlt_amp
  push Not at hlt_amp
  -- Every orbit element is odd, so every orbit element is strictly `< 2 * nmin`.
  have hlt_two_nmin : ∀ j, syracuseIter j n₀ < 2 * nmin := by
    intro j
    have hle := hmax_all j
    have hodd_j : Odd (syracuseIter j n₀) := syracuseIter_odd hodd j
    rcases hodd_j with ⟨m, hm⟩
    omega
  -- Let `nmax_real = syrCycleMax n₀ k₀ ≤ 2 * nmin - 1`.
  set nmax' := syrCycleMax n₀ k₀
  have hnmax'_lt : nmax' < 2 * nmin := by
    rcases exists_syrCycleMax hk₀_pos (n₀ := n₀) with ⟨j, _, hj⟩
    dsimp only [nmax']; rw [← hj]; exact hlt_two_nmin j
  -- Step 1: Local alphabet lock: every valuation is `1` or `2`, and no adjacent `(1, 1)`.
  have hval12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
    intro j
    have hv1 : 1 ≤ syracuseVal (syracuseIter j n₀) :=
      syracuseVal_pos_of_odd (syracuseIter_odd hodd j)
    by_contra hnot
    have hv3 : 3 ≤ syracuseVal (syracuseIter j n₀) := by omega
    have hpow8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
    have hstep := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hstep
    have hlo : 8 * nmin ≤ 2 ^ syracuseVal (syracuseIter j n₀) * syracuseIter (j + 1) n₀ :=
      Nat.mul_le_mul hpow8 (hmin_all (j + 1))
    have hhi := hlt_two_nmin j
    omega
  have hno11 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 1) := by
    intro j ⟨h1, h2⟩
    have hs1 := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ', h1, pow_one] at hs1
    have hs2 := syracuseVal_mul_syracuseStep (syracuseIter (j + 1) n₀)
    rw [← syracuseIter_succ', h2, pow_one] at hs2
    change 2 * syracuseIter (j + 2) n₀ = 3 * syracuseIter (j + 1) n₀ + 1 at hs2
    have hmin_j := hmin_all j
    have hlt_j2 := hlt_two_nmin (j + 2)
    omega
  -- Step 2: 3-adic Fibonacci Cantor bound `k₀ ^ 2 < 2 * nmin`.
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ nmin ≤ 2 * 3 ^ r := by
    refine ⟨nmin, by omega, ?_⟩
    have hle : nmin ≤ 3 ^ nmin := by
      have := Nat.lt_pow_self (a := 3) (n := nmin) (by decide)
      omega
    omega
  set r := Nat.find hex_r
  have hr_spec : 1 ≤ r ∧ nmin ≤ 2 * 3 ^ r := Nat.find_spec hex_r
  have hr_min : 2 * 3 ^ (r - 1) < nmin := by
    by_cases hr1 : r = 1
    · rw [hr1]; simp; omega
    · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
      push Not at hnot
      exact hnot (by omega)
  have hk₀_le_fib : k₀ ≤ Nat.fib (r + 2) := by
    have hper_le := syracuse_cycle_period_le_factorCount (r := r) (nmin := nmin) (nmax := nmax')
      hodd hk₀_pos hcyc₀ hprim₀ (fun j _ => hmin_all j) (fun j hj => le_syrCycleMax hj)
      (by omega)
    have hsub : (Finset.range k₀).image (fun j => syrValWord n₀ r j) ⊆ fibWords r := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      apply mem_fibWords_of_valid r _ (by simp [syrValWord])
      · intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hval12 (j + i.1)
      · intro u hu
        simp only [syrValWord, List.length_ofFn] at hu
        simp only [syrValWord, List.getElem?_ofFn, show u < r by omega, hu, ↓reduceDIte,
          Option.some.injEq]
        rw [show j + (u + 1) = (j + u) + 1 by omega]
        exact hno11 (j + u)
    exact le_trans hper_le (le_trans (Finset.card_le_card hsub) (fibWords_card_le r))
  have hk₀_sq_lt : k₀ ^ 2 < 2 * nmin := by
    have hsq1 : k₀ ^ 2 ≤ Nat.fib (r + 2) ^ 2 := Nat.pow_le_pow_left hk₀_le_fib 2
    have hsq2 : Nat.fib (r + 2) ^ 2 ≤ 4 * 3 ^ (r - 1) := fib_sq_le_four_mul_three_pow hr_spec.1
    omega
  -- Step 3: Rotate to `m₀` minimizing reduced deviation `Δ̃_j = k' * A_j - j * s`,
  -- and prove `Δ̃_j ≤ k'` for all `j < k₀`.
  set S := syracuseExpSum k₀ n₀
  set d := Nat.gcd S k₀
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S hk₀_pos
  set s := S / d
  set k' := k₀ / d
  have hS_eq : S = d * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k₀)).symm
  have hk₀_eq : k₀ = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k₀)).symm
  have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left (hk₀_eq ▸ hk₀_pos)
  have hcop : Nat.Coprime s k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hpow_S : 3 ^ k₀ < 2 ^ S := syracuse_cycle_pow_lt hk₀_pos hcyc₀
  have hpow_sk' : 3 ^ k' < 2 ^ s := by
    by_contra hle
    push Not at hle
    have hpd : (2 ^ s) ^ d ≤ (3 ^ k') ^ d := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm s d, mul_comm k' d, ← hS_eq, ← hk₀_eq] at hpd
    omega
  -- Pick `i₀ < k₀` minimizing `cycleDelta k' s (fun j => syracuseExpSum j n₀) i`.
  have hne_range : (Finset.range k₀).Nonempty := ⟨0, Finset.mem_range.mpr hk₀_pos⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.range k₀)
      (fun i => cycleDelta k' s (fun j => syracuseExpSum j n₀) i) hne_range
  set m₀ := syracuseIter i₀ n₀
  have hm₀_gt1 : 1 < m₀ := syracuseIter_gt_one_of_cycle hn hodd hk hcyc i₀
  have hm₀_odd : Odd m₀ := syracuseIter_odd hodd i₀
  have hm₀_cyc : syracuseIter k₀ m₀ = m₀ := syracuse_cycle_rot_period hcyc₀ i₀
  have hm₀_expS : syracuseExpSum k₀ m₀ = S := syracuse_cycle_rot_expSum hcyc₀ i₀
  have hm₀_min_all : ∀ j, nmin ≤ syracuseIter j m₀ := by
    intro j; rw [← syracuseIter_add]; exact hmin_all (j + i₀)
  have hm₀_lt_two : ∀ j, syracuseIter j m₀ < 2 * nmin := by
    intro j; rw [← syracuseIter_add]; exact hlt_two_nmin (j + i₀)
  have hm₀_val12 : ∀ j, syracuseVal (syracuseIter j m₀) = 1 ∨
      syracuseVal (syracuseIter j m₀) = 2 := by
    intro j; rw [← syracuseIter_add]; exact hval12 (j + i₀)
  -- `Δ j := cycleDelta k' s (fun t => syracuseExpSum t m₀) j` is `≥ 0`!
  let Δ : ℕ → ℤ := fun j => cycleDelta k' s (fun t => syracuseExpSum t m₀) j
  have hΔ_nonneg : ∀ j, 0 ≤ Δ j := by
    intro j
    have hshift : (k' : ℤ) * (syracuseExpSum j m₀ : ℤ) - (j : ℤ) * (s : ℤ) =
        cycleDelta k' s (fun t => syracuseExpSum t n₀) (i₀ + j) -
        cycleDelta k' s (fun t => syracuseExpSum t n₀) i₀ := by
      have hs := syracuseExpSum_shift (n₀ := n₀) i₀ j
      have hsZ : (syracuseExpSum j m₀ : ℤ) + (syracuseExpSum i₀ n₀ : ℤ) =
          (syracuseExpSum (i₀ + j) n₀ : ℤ) := by exact_mod_cast hs
      have hk's : (k' : ℤ) * (syracuseExpSum (i₀ + j) n₀ : ℤ) =
          (k' : ℤ) * (syracuseExpSum j m₀ : ℤ) + (k' : ℤ) * (syracuseExpSum i₀ n₀ : ℤ) := by
        rw [← hsZ]; ring
      unfold cycleDelta
      push_cast
      linarith
    have hmod_Δ : ∀ u : ℕ, cycleDelta k' s (fun t => syracuseExpSum t n₀) (u % k₀) =
        cycleDelta k' s (fun t => syracuseExpSum t n₀) u := by
      intro u
      have hmul : ∀ q t : ℕ,
          cycleDelta k' s (fun x => syracuseExpSum x n₀) (t + q * k₀) =
            cycleDelta k' s (fun x => syracuseExpSum x n₀) t := by
        intro q
        induction q with
        | zero => intro t; simp
        | succ q ih =>
          intro t
          rw [show t + (q + 1) * k₀ = (t + q * k₀) + k₀ by ring]
          have hstep : cycleDelta k' s (fun x => syracuseExpSum x n₀) ((t + q * k₀) + k₀) =
              cycleDelta k' s (fun x => syracuseExpSum x n₀) (t + q * k₀) := by
            simp only [cycleDelta, syracuseExpSum_add_period hcyc₀]
            have hmZ : (k' : ℤ) * (S : ℤ) = (k₀ : ℤ) * (s : ℤ) := by
              exact_mod_cast (show k' * S = k₀ * s by rw [hS_eq, hk₀_eq]; ring)
            push_cast; linarith
          rw [hstep, ih]
      conv_rhs => rw [← Nat.mod_add_div u k₀, mul_comm]
      exact (hmul (u / k₀) (u % k₀)).symm
    have hle := hi₀_min ((i₀ + j) % k₀) (Finset.mem_range.mpr (Nat.mod_lt _ hk₀_pos))
    rw [hmod_Δ (i₀ + j)] at hle
    change 0 ≤ (k' : ℤ) * (syracuseExpSum j m₀ : ℤ) - (j : ℤ) * (s : ℤ)
    linarith
  -- Step 3 core: prove `Δ r₀ ≤ k'` for EVERY `r₀ < k₀` via pure-`ℕ` product bound!
  have hΔ_le_k' : ∀ r₀ < k₀, Δ r₀ ≤ (k' : ℤ) := by
    intro r₀ hr₀
    by_contra hgt
    push Not at hgt
    have hk'A : r₀ * s + k' + 1 ≤ k' * syracuseExpSum r₀ m₀ := by
      have h1 : (r₀ : ℤ) * (s : ℤ) + (k' : ℤ) + 1 ≤
          (k' : ℤ) * (syracuseExpSum r₀ m₀ : ℤ) := by
        dsimp only [Δ, cycleDelta] at hgt; linarith
      exact_mod_cast h1
    have hkA : r₀ * S + k₀ + 1 ≤ k₀ * syracuseExpSum r₀ m₀ := by
      have hmul := Nat.mul_le_mul_left d hk'A
      have hL : d * (r₀ * s + k' + 1) = r₀ * S + k₀ + d := by rw [hS_eq, hk₀_eq]; ring
      have hR : d * (k' * syracuseExpSum r₀ m₀) = k₀ * syracuseExpSum r₀ m₀ := by
        rw [hk₀_eq]; ring
      rw [hL, hR] at hmul
      omega
    have hseg := syracuse_segment_prod_cac (n₀ := m₀) r₀
    have hprod_le : nmin ^ r₀ * (∏ t ∈ Finset.range r₀, (3 * syracuseIter t m₀ + 1)) ≤
        (3 * nmin + 1) ^ r₀ * (∏ t ∈ Finset.range r₀, syracuseIter t m₀) := by
      have hp : (∏ t ∈ Finset.range r₀, (nmin * (3 * syracuseIter t m₀ + 1))) ≤
          ∏ t ∈ Finset.range r₀, ((3 * nmin + 1) * syracuseIter t m₀) := by
        apply Finset.prod_le_prod
        intro t _
        have := hm₀_min_all t
        nlinarith
      simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using hp
    have hP_pos : 0 < ∏ t ∈ Finset.range r₀, syracuseIter t m₀ := by
      apply Finset.prod_pos
      intro t _
      have := hm₀_min_all t; omega
    have hmul_seg : 2 ^ syracuseExpSum r₀ m₀ * nmin ^ r₀ *
          (syracuseIter r₀ m₀ * ∏ t ∈ Finset.range r₀, syracuseIter t m₀) <
        2 * (3 * nmin + 1) ^ r₀ *
          (syracuseIter r₀ m₀ * ∏ t ∈ Finset.range r₀, syracuseIter t m₀) := by
      have hm₀_lt : m₀ < 2 * syracuseIter r₀ m₀ := by
        have h1 := hm₀_lt_two 0
        have h2 := hm₀_min_all r₀
        simp only [syracuseIter_zero] at h1
        omega
      calc
        2 ^ syracuseExpSum r₀ m₀ * nmin ^ r₀ *
            (syracuseIter r₀ m₀ * ∏ t ∈ Finset.range r₀, syracuseIter t m₀)
            = nmin ^ r₀ * (2 ^ syracuseExpSum r₀ m₀ * syracuseIter r₀ m₀ *
                ∏ t ∈ Finset.range r₀, syracuseIter t m₀) := by ring
        _ = m₀ * (nmin ^ r₀ * ∏ t ∈ Finset.range r₀, (3 * syracuseIter t m₀ + 1)) := by
            rw [hseg]; ring
        _ ≤ m₀ * ((3 * nmin + 1) ^ r₀ * ∏ t ∈ Finset.range r₀, syracuseIter t m₀) :=
            Nat.mul_le_mul_left m₀ hprod_le
        _ < (2 * syracuseIter r₀ m₀) *
              ((3 * nmin + 1) ^ r₀ * ∏ t ∈ Finset.range r₀, syracuseIter t m₀) :=
            Nat.mul_lt_mul_of_pos_right hm₀_lt (Nat.mul_pos (by positivity) hP_pos)
        _ = 2 * (3 * nmin + 1) ^ r₀ *
              (syracuseIter r₀ m₀ * ∏ t ∈ Finset.range r₀, syracuseIter t m₀) := by ring
    have hseg_lt : 2 ^ syracuseExpSum r₀ m₀ * nmin ^ r₀ < 2 * (3 * nmin + 1) ^ r₀ :=
      Nat.lt_of_mul_lt_mul_right hmul_seg
    have hpow_lt : (2 ^ syracuseExpSum r₀ m₀ * nmin ^ r₀) ^ k₀ <
        (2 * (3 * nmin + 1) ^ r₀) ^ k₀ :=
      Nat.pow_lt_pow_left hseg_lt (by omega)
    have h2_ge : 2 ^ (k₀ + 1) * 3 ^ (k₀ * r₀) ≤ 2 ^ (k₀ * syracuseExpSum r₀ m₀) := by
      have h3le2 : 3 ^ (k₀ * r₀) ≤ 2 ^ (r₀ * S) := by
        rw [pow_mul, mul_comm r₀ S, pow_mul]
        exact Nat.pow_le_pow_left (le_of_lt hpow_S) r₀
      calc
        2 ^ (k₀ + 1) * 3 ^ (k₀ * r₀) ≤ 2 ^ (k₀ + 1) * 2 ^ (r₀ * S) :=
          Nat.mul_le_mul_left _ h3le2
        _ = 2 ^ (r₀ * S + k₀ + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (k₀ * syracuseExpSum r₀ m₀) := Nat.pow_le_pow_right (by decide) hkA
    have hcontr : 2 ^ k₀ * (2 * (3 * nmin) ^ (k₀ * r₀)) <
        2 ^ k₀ * (3 * nmin + 1) ^ (k₀ * r₀) := by
      calc
        2 ^ k₀ * (2 * (3 * nmin) ^ (k₀ * r₀))
            = (2 ^ (k₀ + 1) * 3 ^ (k₀ * r₀)) * nmin ^ (k₀ * r₀) := by
              rw [mul_pow, pow_succ]; ring
        _ ≤ 2 ^ (k₀ * syracuseExpSum r₀ m₀) * nmin ^ (k₀ * r₀) :=
              Nat.mul_le_mul_right _ h2_ge
        _ = (2 ^ syracuseExpSum r₀ m₀ * nmin ^ r₀) ^ k₀ := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r₀ k₀, mul_comm (syracuseExpSum r₀ m₀) k₀]
        _ < (2 * (3 * nmin + 1) ^ r₀) ^ k₀ := hpow_lt
        _ = 2 ^ k₀ * (3 * nmin + 1) ^ (k₀ * r₀) := by
              rw [mul_pow, ← pow_mul, mul_comm r₀ k₀]
    have hcontr' : 2 * (3 * nmin) ^ (k₀ * r₀) < (3 * nmin + 1) ^ (k₀ * r₀) :=
      Nat.lt_of_mul_lt_mul_left hcontr
    have hkr_lt : k₀ * r₀ < 2 * nmin := by
      have : k₀ * r₀ < k₀ ^ 2 := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left hr₀ hk₀_pos
      omega
    have hle := three_mul_add_one_pow_le_two_mul (by omega : 1 ≤ nmin) hkr_lt
    omega
  -- Step 4: Dichotomy between `∀ j < k₀, Δ j ≤ k' - 1` (Sturmian) and `∃ r₀ < k₀, Δ r₀ = k'`.
  by_cases hbal : ∀ j < k₀, Δ j ≤ (k' : ℤ) - 1
  · -- Case 4a: Exact Sturmian cycle → eliminated unconditionally by `no_nontrivial_sturmian_cycle`!
    have hm₀_eq1 : m₀ = 1 := by
      apply no_nontrivial_sturmian_cycle (by omega) hm₀_odd hk₀_pos hm₀_cyc
      intro i hi j hj
      have hscale : ∀ t, cycleDelta k₀ (syracuseExpSum k₀ m₀)
            (fun u => syracuseExpSum u m₀) t = (d : ℤ) * Δ t := by
        intro t
        simp only [Δ, cycleDelta, hm₀_expS]
        rw [hS_eq, hk₀_eq]
        push_cast; ring
      rw [hscale i, hscale j]
      have hsub : Δ i - Δ j ≤ (k' : ℤ) - 1 := by linarith [hbal i hi, hΔ_nonneg j]
      have hmul := mul_le_mul_of_nonneg_left hsub (show (0 : ℤ) ≤ (d : ℤ) by positivity)
      have hk0Z : (k₀ : ℤ) = (d : ℤ) * (k' : ℤ) := by exact_mod_cast hk₀_eq
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
      linarith
    omega
  · -- Case 4b: `∃ r₀ < k₀, Δ r₀ = k'` → Exact block-contraction refutation!
    push Not at hbal
    rcases hbal with ⟨r₀, hr₀_lt, hr₀_gt⟩
    have hr₀_eq : Δ r₀ = (k' : ℤ) := le_antisymm (hΔ_le_k' r₀ hr₀_lt) (by omega)
    exact amplitude_case_4b hk₀_pos hd_pos hk'_pos hS_eq hk₀_eq hcop hpow_sk'
      hm₀_cyc hm₀_expS hm₀_min_all hm₀_lt_two hm₀_val12 hΔ_nonneg hΔ_le_k' hr₀_lt hr₀_eq

/-- Wrapper form of Theorem 1.1 using `syrCycleMin` and `syrCycleMax`. -/
theorem syrCycleMax_ge_two_mul_syrCycleMin_add_one {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    2 * syrCycleMin n₀ k + 1 ≤ syrCycleMax n₀ k :=
  nontrivial_cycle_amplitude_gt_two hn hodd hk hcyc
    (exists_syrCycleMin hk) (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj)

end FactorTwoAmplitudeTheorem

/-!
## 2. Unconditional 3-Adic Symbolic-Complexity Cycle Elimination (`m = Θ(k)`, Arbitrary Alphabet)
-/

section SymbolicComplexityElimination

open scoped Classical

/-- Number of ascending steps (`syracuseVal = 1`) along a `k`-step Syracuse cycle. -/
def syrCycleAscentCount (n₀ k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)).card

theorem syrCycleAscentCount_le (n₀ k : ℕ) : syrCycleAscentCount n₀ k ≤ k := by
  unfold syrCycleAscentCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- **Exact Ascent-Step Amplitude Bound (Theorem 2.1(2))**:
for any nontrivial Syracuse `k`-cycle with minimum `nmin` and maximum `nmax`,
`(nmax : ℝ) ≤ (3 / 2 + 1 / (2 * nmin)) ^ syrCycleAscentCount n₀ k * nmin`. -/
theorem syracuse_cycle_max_le_ascent_pow {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (syrCycleMax n₀ k : ℝ) ≤
      ((3 : ℝ) / 2 + 1 / (2 * (syrCycleMin n₀ k : ℝ))) ^ syrCycleAscentCount n₀ k *
        (syrCycleMin n₀ k : ℝ) := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, himin_lt, himin_eq⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨imax, himax_lt, himax_eq⟩
  have hnmin_ge3 : 3 ≤ nmin := syrCycleMin_ge_three hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  set t := (imax + k - imin) % k
  have ht_lt : t < k := Nat.mod_lt _ hk
  have hit_eq : syracuseIter (imin + t) n₀ = nmax := by
    have hmod : (imin + t) % k = imax := by
      have : (imin + (imax + k - imin)) % k = imax := by
        rw [show imin + (imax + k - imin) = imax + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt himax_lt]
      dsimp only [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this]
    rw [← syracuseIter_mod_period_cac hcyc (imin + t), hmod, himax_eq]
  set base : ℝ := (3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))
  have hbase_ge1 : (1 : ℝ) ≤ base := by
    dsimp only [base]
    have : (0 : ℝ) ≤ 1 / (2 * (nmin : ℝ)) := by positivity
    linarith
  -- Induct along the `t`-step arc from `imin` to `imin + t`.
  have harc : ∀ u ≤ t, (syracuseIter (imin + u) n₀ : ℝ) ≤
      base ^ ((Finset.range u).filter
        (fun j => syracuseVal (syracuseIter (imin + j) n₀) = 1)).card * (nmin : ℝ) := by
    intro u
    induction u with
    | zero =>
      intro _
      simp [himin_eq, nmin]
    | succ u ih =>
      intro hu
      have hih := ih (by omega)
      set cur := syracuseIter (imin + u) n₀
      have hcur_ge : nmin ≤ cur := by
        dsimp only [nmin, cur]
        rw [← syracuseIter_mod_period_cac hcyc (imin + u)]
        exact syrCycleMin_le (Nat.mod_lt _ hk)
      have hcur_gt1 : 1 < cur := syracuseIter_gt_one_of_cycle hn hodd hk hcyc (imin + u)
      have hstep := syracuseVal_mul_syracuseStep cur
      rw [show syracuseStep cur = syracuseIter (imin + (u + 1)) n₀ by
        rw [show imin + (u + 1) = (imin + u) + 1 by omega, syracuseIter_succ']] at hstep
      have hval_pos : 1 ≤ syracuseVal cur := syracuseVal_pos_of_odd (syracuseIter_odd hodd (imin + u))
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hv1 : syracuseVal (syracuseIter (imin + u) n₀) = 1
      · have hnotmem : u ∉ (Finset.range u).filter
            (fun j => syracuseVal (syracuseIter (imin + j) n₀) = 1) := by
          simp
        simp only [hv1, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
        have hnext_le : (syracuseIter (imin + (u + 1)) n₀ : ℝ) ≤ base * (cur : ℝ) := by
          have hv1' : syracuseVal cur = 1 := hv1
          rw [hv1', pow_one] at hstep
          have hstepR : 2 * (syracuseIter (imin + (u + 1)) n₀ : ℝ) = 3 * (cur : ℝ) + 1 := by
            exact_mod_cast hstep
          have hcurR : (nmin : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur_ge
          have hinv : 1 ≤ (cur : ℝ) / (nmin : ℝ) := (one_le_div hnmin_pos).mpr hcurR
          have hbase_mul : base * (cur : ℝ) = (3 * (cur : ℝ) + (cur : ℝ) / (nmin : ℝ)) / 2 := by
            dsimp only [base]; field_simp [ne_of_gt hnmin_pos]
          linarith
        calc
          (syracuseIter (imin + (u + 1)) n₀ : ℝ) ≤ base * (cur : ℝ) := hnext_le
          _ ≤ base * (base ^ ((Finset.range u).filter _).card * (nmin : ℝ)) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = base ^ (((Finset.range u).filter _).card + 1) * (nmin : ℝ) := by
              rw [pow_succ]; ring
      · simp only [hv1, ↓reduceIte]
        have hv1' : syracuseVal cur ≠ 1 := hv1
        have hv2 : 2 ≤ syracuseVal cur := by omega
        have hpow4 : 4 ≤ 2 ^ syracuseVal cur :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv2)
        have hnext_lt : syracuseIter (imin + (u + 1)) n₀ ≤ cur := by
          have : 4 * syracuseIter (imin + (u + 1)) n₀ ≤ 3 * cur + 1 := by
            have := Nat.mul_le_mul_right (syracuseIter (imin + (u + 1)) n₀) hpow4
            omega
          omega
        exact le_trans (by exact_mod_cast hnext_lt) hih
  have hcard_le : ((Finset.range t).filter
      (fun j => syracuseVal (syracuseIter (imin + j) n₀) = 1)).card ≤
      syrCycleAscentCount n₀ k := by
    unfold syrCycleAscentCount
    have hinj : Set.InjOn (fun j => (imin + j) % k)
        (((Finset.range t).filter
          (fun j => syracuseVal (syracuseIter (imin + j) n₀) = 1)) : Set ℕ) := by
      intro a ha b hb heq
      have ha_lt : a < t := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb_lt : b < t := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hme : Nat.ModEq k (imin + a) (imin + b) := heq
      have hcancel := Nat.ModEq.add_left_cancel' imin hme
      rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_trans ha_lt ht_lt),
          Nat.mod_eq_of_lt (lt_trans hb_lt ht_lt)] at hcancel
      exact hcancel
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hjv := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
    rwa [syracuseIter_mod_period_cac hcyc]
  have h1 := harc t le_rfl
  rw [hit_eq] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase_ge1 hcard_le) (by positivity))

/-- Upper bound on the number of ascending steps `k₁` when every halving is bounded by `B ≥ 2`:
`(B - 1) * k₁ < B * k - S`. -/
theorem syrCycleAscentCount_mul_lt_of_val_le {n₀ k B : ℕ}
    (_hk : 0 < k) (_hcyc : syracuseIter k n₀ = n₀)
    (hB : 2 ≤ B) (hval : ∀ j < k, syracuseVal (syracuseIter j n₀) ≤ B) :
    (B - 1) * syrCycleAscentCount n₀ k + syracuseExpSum k n₀ ≤ B * k := by
  rw [syracuseExpSum_eq_sum]
  set P := fun j => syracuseVal (syracuseIter j n₀) = 1
  have hsum_split :
      (∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀)) +
        (∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀)) =
      ∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n₀) :=
    Finset.sum_filter_add_sum_filter_not (Finset.range k) P _
  have h1 : ∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀) =
      syrCycleAscentCount n₀ k := by
    unfold syrCycleAscentCount
    have hcongr : ∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀) =
        ∑ _ ∈ (Finset.range k).filter P, 1 := by
      apply Finset.sum_congr rfl; intro j hj; exact (Finset.mem_filter.mp hj).2
    rw [hcongr]; simp [P]
  have h2 : ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀) ≤
      B * ((Finset.range k).filter (fun j => ¬ P j)).card := by
    calc
      ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀)
          ≤ ∑ _ ∈ (Finset.range k).filter (fun j => ¬ P j), B := by
            apply Finset.sum_le_sum; intro j hj
            exact hval j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      _ = B * ((Finset.range k).filter (fun j => ¬ P j)).card := by simp [mul_comm]
  have hcard_add : syrCycleAscentCount n₀ k +
      ((Finset.range k).filter (fun j => ¬ P j)).card = k := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.range k) P (fun _ => (1 : ℕ))
    simpa [syrCycleAscentCount, P] using this
  have hB1 : B * syrCycleAscentCount n₀ k =
      (B - 1) * syrCycleAscentCount n₀ k + syrCycleAscentCount n₀ k := by
    cases B with
    | zero => omega
    | succ B => simp [Nat.succ_mul]
  have hBk : B * k = B * syrCycleAscentCount n₀ k +
      B * ((Finset.range k).filter (fun j => ¬ P j)).card := by
    rw [← mul_add, hcard_add]
  omega

/-- Exact logarithmic lower bound on `syrCycleMin` derived from any linear factor-complexity
upper bound `p_C(r) ≤ α * r + C` and any upper bound `k₁ ≤ k_cap` on ascending steps. -/
theorem syracuse_cycle_log_min_ge_of_linear_complexity {n₀ k : ℕ} {α C k_cap : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hα : 0 < α) (hk1_le : (syrCycleAscentCount n₀ k : ℝ) ≤ k_cap)
    (hcomp : ∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ α * (r : ℝ) + C) :
    ((k : ℝ) - α - C) * Real.log 3 -
        α * k_cap * Real.log ((3 : ℝ) / 2 + 1 / (2 * (syrCycleMin n₀ k : ℝ))) ≤
      α * Real.log (syrCycleMin n₀ k : ℝ) := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  have hnmin_ge3 : 3 ≤ nmin := syrCycleMin_ge_three hn hodd hk hcyc
  have hnmax_ge3 : 3 ≤ nmax := syrCycleMax_ge_three hn hodd hk hcyc
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  -- Choose `r := ⌊log_3 nmax⌋₊ + 1 ≥ 1` so `nmax < 3 ^ r < 2 * 3 ^ r`.
  set r : ℕ := ⌊Real.log (nmax : ℝ) / Real.log 3⌋₊ + 1
  have hr1 : 1 ≤ r := by omega
  have hr_le : (r : ℝ) ≤ Real.log (nmax : ℝ) / Real.log 3 + 1 := by
    have hnn : 0 ≤ Real.log (nmax : ℝ) / Real.log 3 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ nmax))) (le_of_lt hlog3_pos)
    have hfl := Nat.floor_le hnn
    dsimp only [r]; push_cast; linarith
  have hnmax_lt_3r : nmax < 3 ^ r := by
    have hlt_fl : Real.log (nmax : ℝ) / Real.log 3 < (r : ℝ) := by
      dsimp only [r]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log (nmax : ℝ) < (r : ℝ) * Real.log 3 :=
      (div_lt_iff₀ hlog3_pos).mp hlt_fl
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity), Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
    exact_mod_cast hexp
  have hk_le_p : k ≤ syrCycleValFactorCount n₀ k r :=
    syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) (by omega)
  have hk_le_r : (k : ℝ) ≤ α * (Real.log (nmax : ℝ) / Real.log 3 + 1) + C := by
    have h1 : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by exact_mod_cast hk_le_p
    have h2 := hcomp r hr1
    have h3 : α * (r : ℝ) ≤ α * (Real.log (nmax : ℝ) / Real.log 3 + 1) :=
      mul_le_mul_of_nonneg_left hr_le (le_of_lt hα)
    linarith
  -- Bound `Real.log nmax` via `syracuse_cycle_max_le_ascent_pow`.
  have hmax_le := syracuse_cycle_max_le_ascent_pow hn hodd hk hcyc
  have hlog_max : Real.log (nmax : ℝ) ≤
      (syrCycleAscentCount n₀ k : ℝ) * Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) +
        Real.log (nmin : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hmax_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    exact h1
  have hbase_gt1 : (1 : ℝ) < (3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ)) := by
    have : (0 : ℝ) < 1 / (2 * (nmin : ℝ)) := by positivity
    linarith
  have hlog_max_cap : Real.log (nmax : ℝ) ≤
      k_cap * Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) + Real.log (nmin : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hk1_le (le_of_lt (Real.log_pos hbase_gt1))
    linarith
  have hk_mul : ((k : ℝ) - α - C) * Real.log 3 ≤ α * Real.log (nmax : ℝ) := by
    have h1 : (k : ℝ) - α - C ≤ α * (Real.log (nmax : ℝ) / Real.log 3) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog3_pos)
    have hrew : α * (Real.log (nmax : ℝ) / Real.log 3) * Real.log 3 = α * Real.log (nmax : ℝ) := by
      field_simp [ne_of_gt hlog3_pos]
    rwa [hrew] at h2
  have h3 := mul_le_mul_of_nonneg_left hlog_max_cap (le_of_lt hα)
  linarith

/-- Exact Syracuse cycle logarithmic gap bound: `S * log 2 - k * log 3 < k / (3 * nmin)`. -/
theorem syracuse_cycle_log_gap_lt_k_div_three_min {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 <
      (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := by
  set nmin := syrCycleMin n₀ k
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, _, himin_eq⟩
  have hnmin_gt1 : 1 < nmin := by
    dsimp only [nmin]; rw [← himin_eq]; exact syracuseIter_gt_one_of_cycle hn hodd hk hcyc imin
  have hnmin_odd : Odd nmin := by
    dsimp only [nmin]; rw [← himin_eq]; exact syracuseIter_odd hodd imin
  have hnmin_cyc : syracuseIter k nmin = nmin := by
    dsimp only [nmin]; rw [← himin_eq]; exact syracuse_cycle_rot_period hcyc imin
  have hnmin_exp : syracuseExpSum k nmin = syracuseExpSum k n₀ := by
    dsimp only [nmin]; rw [← himin_eq]; exact syracuse_cycle_rot_expSum hcyc imin
  have hmin_le : ∀ j, nmin ≤ syracuseIter j nmin := by
    intro j
    dsimp only [nmin]
    conv_rhs => rw [← himin_eq]
    rw [← syracuseIter_add, ← syracuseIter_mod_period_cac hcyc (j + imin)]
    exact syrCycleMin_le (Nat.mod_lt _ hk)
  have hce := syracuse_cycle_min_lt hnmin_gt1 hnmin_odd hk hnmin_cyc hmin_le
  rw [hnmin_exp] at hce
  have hceR : (2 : ℝ) ^ syracuseExpSum k n₀ * (nmin : ℝ) ^ k < (3 * (nmin : ℝ) + 1) ^ k := by
    exact_mod_cast hce
  have h3m_pos : (0 : ℝ) < 3 * (nmin : ℝ) := by positivity
  have hdiv : (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k < (1 + 1 / (3 * (nmin : ℝ))) ^ k := by
    have hrew : (1 + 1 / (3 * (nmin : ℝ))) ^ k =
        (3 * (nmin : ℝ) + 1) ^ k / ((3 : ℝ) ^ k * (nmin : ℝ) ^ k) := by
      rw [← mul_pow, ← div_pow]
      congr 1; field_simp [ne_of_gt h3m_pos]
    rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by positivity : (0 : ℝ) < 3) k]
  have hlog := Real.log_lt_log (by positivity) hdiv
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hle1 : Real.log (1 + 1 / (3 * (nmin : ℝ))) ≤ 1 / (3 * (nmin : ℝ)) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (nmin : ℝ)))
    linarith
  have hmul : (k : ℝ) * Real.log (1 + 1 / (3 * (nmin : ℝ))) ≤ (k : ℝ) / (3 * (nmin : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg k)
    rwa [mul_one_div] at this
  linarith

/-- **Unconditional Baker–Schneider Period Lower Bound (Theorem 4.3)**:
every nontrivial positive odd Syracuse cycle satisfies
`Real.log (syrCycleMin n₀ k) < Real.log k + 60000 * (Nat.log2 k + 1) ^ 4`. -/
theorem syracuse_cycle_log_min_lt_baker {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    Real.log (syrCycleMin n₀ k : ℝ) <
      Real.log (k : ℝ) + 60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 := by
  set nmin := syrCycleMin n₀ k
  have hnmin_ge3 : 3 ≤ nmin := syrCycleMin_ge_three hn hodd hk hcyc
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hbaker := linear_form_log2_log3_baker_unconditional (by omega : 1 ≤ k) hpow
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlt : Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) <
      (k : ℝ) / (nmin : ℝ) := by
    have h3 : (k : ℝ) / (3 * (nmin : ℝ)) ≤ (k : ℝ) / (nmin : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
      linarith [show (0 : ℝ) < (nmin : ℝ) by positivity]
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity)] at hlog
  linarith

/-- **Master `C = 30` Exponential-Minimum Refutation**:
combining `DeepCycleBound.no_nontrivial_syracuse_cycle_lt_2966` with
`LinearFormLog.linear_form_log2_log3_unconditional` (`k ≥ 971`), ANY nontrivial Syracuse cycle
whose minimum exceeds `k * exp(k * log 2 / 30)` is immediately impossible! -/
theorem no_nontrivial_cycle_of_log_min_gt_div30 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_big : (k : ℝ) * (Real.log 2 / 30) + Real.log (k : ℝ) ≤
      Real.log (syrCycleMin n₀ k : ℝ)) : False := by
  have hk2966 : 2966 ≤ k := by
    by_contra hlt
    have h1 := no_nontrivial_syracuse_cycle_lt_2966 (by omega) hodd hk (by omega) hcyc
    omega
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hdiv30 := linear_form_log2_log3_unconditional (by omega : 971 ≤ k) hpow
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  set nmin := syrCycleMin n₀ k
  have hnmin_ge3 : 3 ≤ nmin := syrCycleMin_ge_three hn hodd hk hcyc
  have hlt : (2 : ℝ) ^ (-(k : ℝ) / 30) < (k : ℝ) / (nmin : ℝ) := by
    have h3 : (k : ℝ) / (3 * (nmin : ℝ)) ≤ (k : ℝ) / (nmin : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
      linarith [show (0 : ℝ) < (nmin : ℝ) by positivity]
    linarith
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_div (by positivity) (by positivity)] at hlog
  have hrew : (-(k : ℝ) / 30) * Real.log 2 = -((k : ℝ) * (Real.log 2 / 30)) := by ring
  rw [hrew] at hlog
  linarith

private theorem log2_gt_693147 : (693147 / 1000000 : ℝ) < Real.log 2 := by
  have h := log2_gt_lo
  have hnum : (693147 / 1000000 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by
    norm_num [log2NumLo]
  linarith

private theorem log2_lt_693148 : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := log2_lt_hi
  have hnum : (log2NumHi : ℝ) / (10 : ℝ) ^ 50 < (693148 / 1000000 : ℝ) := by
    norm_num [log2NumHi]
  linarith

private theorem log3_gt_1098612 : (1098612 / 1000000 : ℝ) < Real.log 3 := by
  have h := log3_gt_lo
  have hnum : (1098612 / 1000000 : ℝ) < (log3NumLo : ℝ) / (10 : ℝ) ^ 50 := by
    norm_num [log3NumLo]
  linarith

private theorem log3_lt_1098613 : Real.log 3 < (1098613 / 1000000 : ℝ) := by
  have h := log3_lt_hi
  have hnum : (log3NumHi : ℝ) / (10 : ℝ) ^ 50 < (1098613 / 1000000 : ℝ) := by
    norm_num [log3NumHi]
  linarith

private theorem nat_log2_add_one_pow4_lt_mul_self (c : ℝ) (hc : 0 < c) :
    ∃ K : ℕ, ∀ k : ℕ, K < k →
      Real.log (k : ℝ) + 60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 < c * (k : ℝ) := by
  have hpow_dom : ∀ n : ℕ, 23 ≤ n → n ^ 5 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hstep : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
        have h1 : n ^ 2 ≥ 23 * n := by nlinarith
        have h2 : n ^ 3 ≥ 23 * n ^ 2 := by nlinarith
        have h3 : n ^ 4 ≥ 23 * n ^ 3 := by nlinarith
        have h4 : n ^ 5 ≥ 23 * n ^ 4 := by nlinarith
        nlinarith
      calc
        (n + 1) ^ 5 ≤ 2 * n ^ 5 := hstep
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  set T : ℕ := max 24 (⌈32 * 60001 / c⌉₊ + 1)
  refine ⟨2 ^ T, fun k hk => ?_⟩
  have h2T_pos : 0 < 2 ^ T := by positivity
  have hk_pos : 0 < k := lt_trans h2T_pos hk
  set t : ℕ := Nat.log2 k + 1
  have ht_ge : T + 1 ≤ t := by
    have hlt2 : 2 ^ T < 2 ^ t := lt_trans hk Nat.lt_log2_self
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  have hk_ge : 2 ^ (t - 1) ≤ k := by
    simpa [t] using Nat.log2_self_le (by omega : k ≠ 0)
  have ht1_ge23 : 23 ≤ t - 1 := by omega
  have hdom : (t - 1) ^ 5 ≤ k := le_trans (hpow_dom (t - 1) ht1_ge23) hk_ge
  have ht_le_two : t ≤ 2 * (t - 1) := by omega
  have hlogk_lt : Real.log (k : ℝ) < (t : ℝ) := by
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_log2_self (n := k))
    have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (k : ℝ)) hk_lt
    rw [Real.log_pow] at h1
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [log2_lt_693148]
    nlinarith
  have ht5_le : (t : ℝ) ^ 5 ≤ 32 * (k : ℝ) := by
    have h1 : (t : ℝ) ^ 5 ≤ (2 * ((t - 1 : ℕ) : ℝ)) ^ 5 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast ht_le_two
    have h2 : ((t - 1 : ℕ) : ℝ) ^ 5 ≤ (k : ℝ) := by exact_mod_cast hdom
    have h3 : (2 * ((t - 1 : ℕ) : ℝ)) ^ 5 = 32 * ((t - 1 : ℕ) : ℝ) ^ 5 := by ring
    linarith
  have ht_gt : 32 * 60001 / c < (t : ℝ) := by
    have h1 : 32 * 60001 / c ≤ (⌈32 * 60001 / c⌉₊ : ℝ) := Nat.le_ceil _
    have hleT : ⌈32 * 60001 / c⌉₊ + 1 ≤ T := le_max_right 24 _
    have h2 : (⌈32 * 60001 / c⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hleT
    have h3 : (T : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht_ge
    linarith
  have hct_gt : 32 * 60001 < c * (t : ℝ) := by
    have := (div_lt_iff₀ hc).mp ht_gt
    linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have ht_le_t4 : (t : ℝ) ≤ (t : ℝ) ^ 4 := by
    have h2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have h3 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hmul_t4 : 32 * (60001 * (t : ℝ) ^ 4) < c * (t : ℝ) ^ 5 := by
    have h := mul_lt_mul_of_pos_right hct_gt (by positivity : (0 : ℝ) < (t : ℝ) ^ 4)
    have hL : 32 * 60001 * (t : ℝ) ^ 4 = 32 * (60001 * (t : ℝ) ^ 4) := by ring
    have hR : c * (t : ℝ) * (t : ℝ) ^ 4 = c * (t : ℝ) ^ 5 := by ring
    linarith
  have hck : c * (t : ℝ) ^ 5 ≤ 32 * (c * (k : ℝ)) := by
    have := mul_le_mul_of_nonneg_left ht5_le (le_of_lt hc)
    linarith
  linarith

/-- **Unconditional Effective Finiteness for ALL Linear-Complexity Cycles Below Critical Slope
`α* = Real.log 3 / Real.log (3 / 2) ≈ 2.70951` (Theorem 2.2)**:
for EVERY `α > 0` with `α * Real.log (3 / 2) < Real.log 3` and EVERY `C : ℝ`, there is an
explicit upper bound `K` such that every primitive nontrivial odd Syracuse cycle with
`∀ r ≥ 1, syrCycleValFactorCount n₀ k r ≤ α * r + C` satisfies `k ≤ K` (arbitrary wave count `m`
and arbitrary halving alphabet!). -/
theorem syracuse_cycle_linear_complexity_finite {α C : ℝ} (hα : 0 < α)
    (hslope : α * Real.log ((3 : ℝ) / 2) < Real.log 3) :
    ∃ K : ℕ, ∀ n₀ k : ℕ, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ α * (r : ℝ) + C) →
      k ≤ K := by
  have hgap_pos : 0 < Real.log 3 - α * Real.log ((3 : ℝ) / 2) := by linarith
  set δ := (Real.log 3 - α * Real.log ((3 : ℝ) / 2)) / (2 * α)
  have hδ_pos : 0 < δ := by positivity
  set M₀ : ℕ := max 3 (⌈1 / (3 * δ)⌉₊ + 1)
  have hM₀_ge3 : 3 ≤ M₀ := le_max_left 3 _
  have hM₀_log : ∀ nmin : ℕ, M₀ ≤ nmin →
      α * Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) ≤
        (Real.log 3 + α * Real.log ((3 : ℝ) / 2)) / 2 := by
    intro nmin hnmin
    have hnmin_pos_nat : 0 < nmin := by omega
    have hMpos : (0 : ℝ) < (nmin : ℝ) := by positivity
    have hdiff : Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) - Real.log ((3 : ℝ) / 2) ≤
        1 / (3 * (nmin : ℝ)) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      have hrew : ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) / ((3 : ℝ) / 2) =
          1 + 1 / (3 * (nmin : ℝ)) := by field_simp [ne_of_gt hMpos]
      rw [hrew]
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (nmin : ℝ)))
      linarith
    have hinv_le : 1 / (3 * (nmin : ℝ)) ≤ δ := by
      have hceil : 1 / (3 * δ) < (nmin : ℝ) := by
        have h1 : 1 / (3 * δ) ≤ (⌈1 / (3 * δ)⌉₊ : ℝ) := Nat.le_ceil _
        have hleM : ⌈1 / (3 * δ)⌉₊ + 1 ≤ M₀ := le_max_right 3 _
        have h2 : (⌈1 / (3 * δ)⌉₊ : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast hleM
        have h3 : (M₀ : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hnmin
        linarith
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * δ)).mp hceil
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hdiff hinv_le) (le_of_lt hα)
    have hαδ : α * δ = (Real.log 3 - α * Real.log ((3 : ℝ) / 2)) / 2 := by
      dsimp only [δ]; field_simp [ne_of_gt hα]
    linarith
  set slope : ℝ := (Real.log 3 - α * Real.log ((3 : ℝ) / 2)) / (2 * α)
  have hslope_pos : 0 < slope := by positivity
  obtain ⟨K₁, hK₁⟩ := nat_log2_add_one_pow4_lt_mul_self (slope / 2) (by positivity)
  set off : ℝ := (|α + C| * Real.log 3) / α + Real.log (M₀ : ℝ) + 1
  set K₂ : ℕ := ⌈2 * off / slope⌉₊ + 1
  let periodOf : ℕ → ℕ := fun m =>
    if h : ∃ p : ℕ, 0 < p ∧ syracuseIter p m = m then Nat.find h else 0
  set K₃ : ℕ := ((Finset.range M₀).image periodOf).sup id
  refine ⟨max (max K₁ K₂) K₃, fun n₀ k hn hodd hk hcyc hprim hcomp => ?_⟩
  set nmin := syrCycleMin n₀ k
  by_cases hsmall : nmin < M₀
  · -- If `nmin < M₀`, then `k = periodOf nmin ≤ K₃` by primitivity!
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, himin_lt, himin_eq⟩
    have hnmin_cyc : syracuseIter k nmin = nmin := by
      dsimp only [nmin]; rw [← himin_eq]; exact syracuse_cycle_rot_period hcyc imin
    have hnmin_prim : ∀ j, 0 < j → j < k → syracuseIter j nmin ≠ nmin := by
      intro j hj0 hjk heq
      dsimp only [nmin] at heq
      rw [← himin_eq, ← syracuseIter_add] at heq
      have hmod := hprim ((j + imin) % k) (Nat.mod_lt _ hk) imin himin_lt
        (by rw [syracuseIter_mod_period_cac hcyc, heq])
      have hme : Nat.ModEq k (j + imin) (0 + imin) := by
        rw [Nat.ModEq, hmod, zero_add, Nat.mod_eq_of_lt himin_lt]
      have hcancel := Nat.ModEq.add_right_cancel' imin hme
      rw [Nat.ModEq, Nat.mod_eq_of_lt hjk, Nat.mod_eq_of_lt hk] at hcancel
      omega
    have hex : ∃ p : ℕ, 0 < p ∧ syracuseIter p nmin = nmin := ⟨k, hk, hnmin_cyc⟩
    have hper_eq : periodOf nmin = k := by
      dsimp only [periodOf]
      rw [dite_eq_left hex]
      apply le_antisymm (Nat.find_min' hex ⟨hk, hnmin_cyc⟩)
      by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec hex
      exact hnmin_prim (Nat.find hex) hspec.1 hlt hspec.2
    have hle_K₃ : k ≤ K₃ := by
      rw [← hper_eq]
      exact Finset.le_sup (f := id)
        (Finset.mem_image_of_mem periodOf (Finset.mem_range.mpr hsmall))
    exact le_trans hle_K₃ (le_max_right _ _)
  · -- Otherwise `M₀ ≤ nmin`, so `slope * k - off ≤ Real.log nmin` vs Baker `< (slope / 2) * k`!
    push Not at hsmall
    by_contra hgt
    push Not at hgt
    have hk_gt1 : K₁ < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hgt
    have hk_gt2 : K₂ < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hgt
    have hlog_ge := syracuse_cycle_log_min_ge_of_linear_complexity hn hodd hk hcyc hprim hα
      (k_cap := (k : ℝ)) (by exact_mod_cast syrCycleAscentCount_le n₀ k) hcomp
    have hM := hM₀_log nmin hsmall
    have hmul_k := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg k)
    have hlog_lb : slope * (k : ℝ) - (α + C) * Real.log 3 / α ≤ Real.log (nmin : ℝ) := by
      have h1 : ((k : ℝ) - α - C) * Real.log 3 -
          (k : ℝ) * ((Real.log 3 + α * Real.log ((3 : ℝ) / 2)) / 2) ≤
          α * Real.log (nmin : ℝ) := by
        have hrew : α * (k : ℝ) * Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) =
            (k : ℝ) * (α * Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ)))) := by ring
        linarith
      have h2 : α * (slope * (k : ℝ) - (α + C) * Real.log 3 / α) =
          ((k : ℝ) - α - C) * Real.log 3 -
            (k : ℝ) * ((Real.log 3 + α * Real.log ((3 : ℝ) / 2)) / 2) := by
        dsimp only [slope]; field_simp [ne_of_gt hα]; ring
      rw [← h2] at h1
      exact le_of_mul_le_mul_left h1 hα
    have hbaker := syracuse_cycle_log_min_lt_baker hn hodd hk hcyc
    have hbk_lt := hK₁ k hk_gt1
    have hoff_lt : (α + C) * Real.log 3 / α < (slope / 2) * (k : ℝ) := by
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h1 : (α + C) * Real.log 3 / α ≤ |α + C| * Real.log 3 / α := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hα)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hlog3_nn
      have h2 : |α + C| * Real.log 3 / α < off := by
        dsimp only [off]
        have : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M₀ by omega))
        linarith
      have h3 : 2 * off / slope < (k : ℝ) := by
        have hc : 2 * off / slope ≤ (⌈2 * off / slope⌉₊ : ℝ) := Nat.le_ceil _
        have hkR : ((⌈2 * off / slope⌉₊ + 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt2
        push_cast at hkR; linarith
      have h4 : off < (slope / 2) * (k : ℝ) := by
        have := (div_lt_iff₀ hslope_pos).mp h3
        linarith
      linarith
    linarith

/-! ### Complete Unconditional Non-Existence Theorems (`False`) -/

private theorem log_three_halves_lt : Real.log ((3 : ℝ) / 2) < (405466 / 1000000 : ℝ) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log3_lt_1098613, log2_gt_693147]

private theorem syrCycleMin_ge_917505 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    917505 ≤ syrCycleMin n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, _, himin_eq⟩
  by_contra hlt
  have hle : syrCycleMin n₀ k ≤ 917504 := by omega
  have hodd_m : Odd (syrCycleMin n₀ k) := by rw [← himin_eq]; exact syracuseIter_odd hodd imin
  have hgt1_m : 1 < syrCycleMin n₀ k := by
    rw [← himin_eq]; exact syracuseIter_gt_one_of_cycle hn hodd hk hcyc imin
  have hper_m : SyracusePeriodic (syrCycleMin n₀ k) :=
    ⟨k, hk, by rw [← himin_eq]; exact syracuse_cycle_rot_period hcyc imin⟩
  have heq1 := syracuse_no_nontrivial_cycle_le_917504 hodd_m hle hper_m
  omega

private theorem log_base_lt_405467 {nmin : ℕ} (h917 : 917505 ≤ nmin) :
    Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) < (405467 / 1000000 : ℝ) := by
  have hpos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have hdiff : Real.log ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) - Real.log ((3 : ℝ) / 2) ≤
      1 / (3 * (nmin : ℝ)) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    have hrew : ((3 : ℝ) / 2 + 1 / (2 * (nmin : ℝ))) / ((3 : ℝ) / 2) =
        1 + 1 / (3 * (nmin : ℝ)) := by field_simp [ne_of_gt hpos]
    rw [hrew]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (nmin : ℝ)))
    linarith
  have hsmall : 1 / (3 * (nmin : ℝ)) < (1 / 1000000 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hR : (917505 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast h917
    linarith
  linarith [log_three_halves_lt]

private theorem log_k_le_linear_2966 {k : ℕ} (hk : 2966 ≤ k) :
    Real.log (k : ℝ) ≤ 8 + (k : ℝ) / 2966 := by
  have h1 : Real.log ((k : ℝ) / 2966) ≤ (k : ℝ) / 2966 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have hlog2966 : Real.log (2966 : ℝ) < 8 + 1 := by
    have hlt : (2966 : ℝ) < (2 : ℝ) ^ 12 := by norm_num
    have h := Real.log_lt_log (by norm_num) hlt
    rw [Real.log_pow] at h
    push_cast at h
    linarith [log2_lt_693148]
  linarith

/-- Helper: given a primitive cycle with `k_cap = c_k * k` and `p_C(r) ≤ α * r + C`, if
`slope > log 2 / 30 + 1 / 2966` with margin at `k = 2966`, then `False`. -/
private theorem no_nontrivial_cycle_of_complexity_params {n₀ k : ℕ} {α C c_k : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hα : 0 < α) (hc_k : 0 ≤ c_k)
    (hk1_le : (syrCycleAscentCount n₀ k : ℝ) ≤ c_k * (k : ℝ))
    (hcomp : ∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ α * (r : ℝ) + C)
    (hmargin : 2966 * (α * (693148 / 30000000 + 1 / 2966) +
        α * c_k * (405467 / 1000000) - 1098612 / 1000000) +
        8 * α + (α + max 0 C) * (1098613 / 1000000) ≤ 0)
    (hslope_neg : α * (693148 / 30000000 + 1 / 2966) +
        α * c_k * (405467 / 1000000) - 1098612 / 1000000 ≤ 0) : False := by
  have hk2966 : 2966 ≤ k := by
    by_contra hlt
    have h1 := no_nontrivial_syracuse_cycle_lt_2966 (by omega) hodd hk (by omega) hcyc
    omega
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505 hn hodd hk hcyc
  have hlog_ge := syracuse_cycle_log_min_ge_of_linear_complexity hn hodd hk hcyc hprim hα hk1_le hcomp
  have hbase := log_base_lt_405467 hnmin917
  have hlogk := log_k_le_linear_2966 hk2966
  have hlog3_lo := log3_gt_1098612
  have hlog3_hi := log3_lt_1098613
  have hlog2_hi := log2_lt_693148
  refine no_nontrivial_cycle_of_log_min_gt_div30 hn hodd hk hcyc ?_
  have hkR : (2966 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2966
  have h1 : α * ((k : ℝ) * (Real.log 2 / 30) + Real.log (k : ℝ)) ≤
      α * ((k : ℝ) * (693148 / 30000000 + 1 / 2966) + 8) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hα)
    have h2 : (k : ℝ) * (Real.log 2 / 30) ≤ (k : ℝ) * (693148 / 30000000) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
      linarith
    linarith
  have h2 : α * (c_k * (k : ℝ)) * Real.log ((3 : ℝ) / 2 + 1 / (2 * (syrCycleMin n₀ k : ℝ))) ≤
      α * (c_k * (k : ℝ)) * (405467 / 1000000) :=
    mul_le_mul_of_nonneg_left (le_of_lt hbase) (by positivity)
  have h3 : (k : ℝ) * (1098612 / 1000000) ≤ (k : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_left (le_of_lt hlog3_lo) (Nat.cast_nonneg k)
  have h4 : (α + C) * Real.log 3 ≤ (α + max 0 C) * (1098613 / 1000000) := by
    have hleC : α + C ≤ α + max 0 C := by linarith [le_max_right (0 : ℝ) C]
    have hnn : 0 ≤ α + max 0 C := by linarith [le_max_left (0 : ℝ) C]
    calc
      (α + C) * Real.log 3 ≤ (α + max 0 C) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hleC (by positivity)
      _ ≤ (α + max 0 C) * (1098613 / 1000000) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog3_hi) hnn
  have h5 : (k : ℝ) * (α * (693148 / 30000000 + 1 / 2966) +
        α * c_k * (405467 / 1000000) - 1098612 / 1000000) ≤
      2966 * (α * (693148 / 30000000 + 1 / 2966) +
        α * c_k * (405467 / 1000000) - 1098612 / 1000000) :=
    mul_le_mul_of_nonpos_right hkR hslope_neg
  have hgoal_mul : α * ((k : ℝ) * (Real.log 2 / 30) + Real.log (k : ℝ)) ≤
      α * Real.log (syrCycleMin n₀ k : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left hgoal_mul hα

/-- **Unconditional Complete Elimination of Linear-Complexity Cycles (`p_C(r) ≤ 2 * r + 500`, Theorem 2.3a)**:
NO nontrivial positive odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`,
arbitrary halving alphabet) can have valuation factor complexity `p_C(r) ≤ 2 * r + 500`
(eliminating all Arnoux–Rauzy, 3-IET, Rote, quasi-Sturmian, and `m`-spaced Sturmian cycles). -/
theorem no_nontrivial_cycle_complexity_two_add_500 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ 2 * r + 500) : False :=
  no_nontrivial_cycle_of_complexity_params (α := 2) (C := 500) (c_k := 1)
    hn hodd hk hcyc hprim (by norm_num) (by norm_num)
    (by simpa using (Nat.cast_le (α := ℝ).mpr (syrCycleAscentCount_le n₀ k)))
    (fun r hr => by exact_mod_cast hcomp r hr)
    (by norm_num) (by norm_num)

/-- **Unconditional Complete Elimination of Linear-Complexity Cycles (`5 * p_C(r) ≤ 12 * r + 5`, Theorem 2.3b)**:
NO nontrivial positive odd Syracuse cycle satisfies `p_C(r) ≤ (12 / 5) * r + 1`. -/
theorem no_nontrivial_cycle_complexity_twelve_fifths {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hcomp : ∀ r : ℕ, 1 ≤ r → 5 * syrCycleValFactorCount n₀ k r ≤ 12 * r + 5) : False :=
  no_nontrivial_cycle_of_complexity_params (α := 12 / 5) (C := 1) (c_k := 1)
    hn hodd hk hcyc hprim (by norm_num) (by norm_num)
    (by simpa using (Nat.cast_le (α := ℝ).mpr (syrCycleAscentCount_le n₀ k)))
    (fun r hr => by
      have h : (5 : ℝ) * (syrCycleValFactorCount n₀ k r : ℝ) ≤ 12 * (r : ℝ) + 5 := by
        exact_mod_cast hcomp r hr
      linarith)
    (by norm_num) (by norm_num)

/-- **Unconditional Complete Elimination of Linear-Complexity Cycles (`2 * p_C(r) ≤ 5 * r + 2`, Theorem 2.3c)**:
NO nontrivial positive odd Syracuse cycle satisfies `p_C(r) ≤ (5 / 2) * r + 1` (slope `2.5`!). -/
theorem no_nontrivial_cycle_complexity_five_halves {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hcomp : ∀ r : ℕ, 1 ≤ r → 2 * syrCycleValFactorCount n₀ k r ≤ 5 * r + 2) : False :=
  no_nontrivial_cycle_of_complexity_params (α := 5 / 2) (C := 1) (c_k := 1)
    hn hodd hk hcyc hprim (by norm_num) (by norm_num)
    (by simpa using (Nat.cast_le (α := ℝ).mpr (syrCycleAscentCount_le n₀ k)))
    (fun r hr => by
      have h : (2 : ℝ) * (syrCycleValFactorCount n₀ k r : ℝ) ≤ 5 * (r : ℝ) + 2 := by
        exact_mod_cast hcomp r hr
      linarith)
    (by norm_num) (by norm_num)

private theorem syrCycleAscentCount_le_of_val_le {n₀ k B : ℕ}
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hB : 2 ≤ B) (hval : ∀ j < k, syracuseVal (syracuseIter j n₀) ≤ B) :
    (syrCycleAscentCount n₀ k : ℝ) ≤
      (((B : ℝ) - 1098612 / 693148) / ((B : ℝ) - 1)) * (k : ℝ) := by
  have h1 := syrCycleAscentCount_mul_lt_of_val_le hk hcyc hB hval
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hS_gt : (k : ℝ) * Real.log 3 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) (by exact_mod_cast hpow : (3 : ℝ) ^ k < (2 : ℝ) ^ syracuseExpSum k n₀)
    rwa [Real.log_pow, Real.log_pow] at hlog
  have hS_lb : (1098612 / 693148 : ℝ) * (k : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := by
    have h2 : (k : ℝ) * (1098612 / 1000000) < (syracuseExpSum k n₀ : ℝ) * (693148 / 1000000) := by
      have ha : (k : ℝ) * (1098612 / 1000000) < (k : ℝ) * Real.log 3 :=
        mul_lt_mul_of_pos_left log3_gt_1098612 (Nat.cast_pos.mpr hk)
      have hb : (syracuseExpSum k n₀ : ℝ) * Real.log 2 ≤
          (syracuseExpSum k n₀ : ℝ) * (693148 / 1000000) :=
        mul_le_mul_of_nonneg_left (le_of_lt log2_lt_693148) (Nat.cast_nonneg _)
      linarith
    linarith
  have h1R : ((B : ℝ) - 1) * (syrCycleAscentCount n₀ k : ℝ) + (syracuseExpSum k n₀ : ℝ) ≤
      (B : ℝ) * (k : ℝ) := by
    have : (((B - 1) * syrCycleAscentCount n₀ k + syracuseExpSum k n₀ : ℕ) : ℝ) ≤
        ((B * k : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ B)] at this
    exact this
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hB1_pos]
  nlinarith

/-- **Unconditional Elimination of `{1, 2}`-Cycles with `p_C(r) ≤ 5 * r + 100` (Theorem 2.4a)**:
NO nontrivial positive odd Syracuse cycle whose halvings lie in `{1, 2}` can satisfy
`syrCycleValFactorCount n₀ k r ≤ 5 * r + 100`. -/
theorem no_nontrivial_one_two_cycle_complexity_five {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hval2 : ∀ j < k, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ 5 * r + 100) : False :=
  no_nontrivial_cycle_of_complexity_params (α := 5) (C := 100)
    (c_k := ((2 : ℝ) - 1098612 / 693148) / ((2 : ℝ) - 1))
    hn hodd hk hcyc hprim (by norm_num) (by norm_num)
    (syrCycleAscentCount_le_of_val_le hk hcyc (by decide) hval2)
    (fun r hr => by exact_mod_cast hcomp r hr)
    (by norm_num) (by norm_num)

/-- **Unconditional Elimination of `{1, 2, 3}`-Cycles with `p_C(r) ≤ 3 * r + 100` (Theorem 2.4b)**:
NO nontrivial positive odd Syracuse cycle whose halvings lie in `{1, 2, 3}` can satisfy
`syrCycleValFactorCount n₀ k r ≤ 3 * r + 100`. -/
theorem no_nontrivial_one_two_three_cycle_complexity_three {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hval3 : ∀ j < k, syracuseVal (syracuseIter j n₀) ≤ 3)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ 3 * r + 100) : False :=
  no_nontrivial_cycle_of_complexity_params (α := 3) (C := 100)
    (c_k := ((3 : ℝ) - 1098612 / 693148) / ((3 : ℝ) - 1))
    hn hodd hk hcyc hprim (by norm_num) (by norm_num)
    (syrCycleAscentCount_le_of_val_le hk hcyc (by decide) hval3)
    (fun r hr => by exact_mod_cast hcomp r hr)
    (by norm_num) (by norm_num)

end SymbolicComplexityElimination

/-!
## 3. 3-Adic Endpoint Entropy & Continued-Fraction Subshift Renormalization (`C ↓ 2⁺`)
-/

section EndpointEntropyAndCFSubshifts

open scoped Classical

/-! ### 3.1 Universal 3-Adic Endpoint Entropy Bound (Theorem 3.1, All Amplitudes `C > 1`) -/

/-- Exact finite generating-function Chernoff bound: for any `x ∈ (0, 1)` and any finite set `F`
of length-`r` lists of positive integers (`≥ 1`), `∑ w ∈ F, x ^ w.sum ≤ (x / (1 - x)) ^ r`. -/
private theorem sum_pow_list_sum_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ (r : ℕ) (F : Finset (List ℕ)),
      (∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, 1 ≤ a) →
      ∑ w ∈ F, x ^ w.sum ≤ (x / (1 - x)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro F hF
    have hsub : F ⊆ {[]} := by
      intro w hw
      have hlen := (hF w hw).1
      rw [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero hlen
    calc
      ∑ w ∈ F, x ^ w.sum ≤ ∑ w ∈ ({[]} : Finset (List ℕ)), x ^ w.sum :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = (x / (1 - x)) ^ 0 := by simp
  | succ r ih =>
    intro F hF
    let heads : Finset ℕ := F.image (fun w => w.headD 0)
    have hpart : ∑ w ∈ F, x ^ w.sum =
        ∑ a ∈ heads, ∑ w ∈ F.filter (fun w => w.headD 0 = a), x ^ w.sum := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro w hw
      exact Finset.mem_image_of_mem _ hw
    rw [hpart]
    have hfiber : ∀ a ∈ heads,
        ∑ w ∈ F.filter (fun w => w.headD 0 = a), x ^ w.sum ≤ x ^ a * (x / (1 - x)) ^ r := by
      intro a _
      let Fa := F.filter (fun w => w.headD 0 = a)
      let Ta := Fa.image List.tail
      have hTa_valid : ∀ t ∈ Ta, t.length = r ∧ ∀ u ∈ t, 1 ≤ u := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨hwF, _⟩
        rcases hF w hwF with ⟨hlen, hpos⟩
        cases w with
        | nil => simp at hlen
        | cons hd tl =>
          simp only [List.tail_cons, List.length_cons] at hlen ⊢
          exact ⟨by omega, fun u hu => hpos u (by simp [hu])⟩
      have hinj : Set.InjOn List.tail (Fa : Set (List ℕ)) := by
        intro w₁ hw₁ w₂ hw₂ htl
        rcases Finset.mem_filter.mp hw₁ with ⟨h1F, h1a⟩
        rcases Finset.mem_filter.mp hw₂ with ⟨h2F, h2a⟩
        have hlen1 := (hF w₁ h1F).1
        have hlen2 := (hF w₂ h2F).1
        cases w₁ with
        | nil => simp at hlen1
        | cons hd₁ tl₁ =>
          cases w₂ with
          | nil => simp at hlen2
          | cons hd₂ tl₂ =>
            simp only [List.headD_cons] at h1a h2a
            simp only [List.tail_cons] at htl
            rw [h1a, h2a, htl]
      have hsum_eq : ∑ w ∈ Fa, x ^ w.sum = x ^ a * ∑ t ∈ Ta, x ^ t.sum := by
        rw [Finset.mul_sum, Finset.sum_image (fun w₁ hw₁ w₂ hw₂ h => hinj hw₁ hw₂ h)]
        apply Finset.sum_congr rfl
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwF, hwa⟩
        have hlen := (hF w hwF).1
        cases w with
        | nil => simp at hlen
        | cons hd tl =>
          simp only [List.headD_cons] at hwa
          simp only [List.sum_cons, List.tail_cons, hwa, pow_add]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (ih Ta hTa_valid) (by positivity)
    have hheads_pos : ∀ a ∈ heads, 1 ≤ a := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
      rcases hF w hw with ⟨hlen, hpos⟩
      cases w with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD_cons]
        exact hpos hd (by simp)
    set M := heads.sup id + 1
    have hsub_M : heads ⊆ (Finset.Icc 1 M) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨hheads_pos a ha,
        le_trans (Finset.le_sup (f := id) ha) (Nat.le_succ _)⟩
    have hgeom : ∑ a ∈ Finset.Icc 1 M, x ^ a ≤ x / (1 - x) := by
      have h1x : 0 < 1 - x := by linarith
      have hsum_id : (1 - x) * ∑ a ∈ Finset.Icc 1 M, x ^ a = x - x ^ (M + 1) := by
        clear * -
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), mul_add, ih, pow_succ]
          ring
      have hpow_nn : 0 ≤ x ^ (M + 1) := by positivity
      rw [le_div_iff₀ h1x, mul_comm]
      linarith
    calc
      ∑ a ∈ heads, ∑ w ∈ F.filter (fun w => w.headD 0 = a), x ^ w.sum
          ≤ ∑ a ∈ heads, x ^ a * (x / (1 - x)) ^ r := Finset.sum_le_sum hfiber
      _ = (∑ a ∈ heads, x ^ a) * (x / (1 - x)) ^ r := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ a ∈ Finset.Icc 1 M, x ^ a) * (x / (1 - x)) ^ r :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_M (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (x / (1 - x)) * (x / (1 - x)) ^ r :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = (x / (1 - x)) ^ (r + 1) := by rw [pow_succ']

/-- Elementary distinct-coprime-to-6 amplitude bound on the cycle harmonic sum:
`∑_{j < k} 1 / n_j ≤ (1 / 3) * log (nmax / nmin) + 2 / nmin`. -/
private theorem sum_inv_distinct_coprime_six_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) ≤
      (1 / 3 : ℝ) * Real.log ((syrCycleMax n₀ k : ℝ) / (syrCycleMin n₀ k : ℝ)) +
        2 / (syrCycleMin n₀ k : ℝ) := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  have hnmin_ge3 : 3 ≤ nmin := syrCycleMin_ge_three hn hodd hk hcyc
  have hnmin_le_max : nmin ≤ nmax := syrCycleMin_le_max hk
  set M := (nmax - nmin) / 6 + 1
  -- Partition the distinct image set `S = {syracuseIter j n₀ | j < k}` into blocks
  -- `B_m = [nmin + 6*m, nmin + 6*m + 5]` (`m = 0, ..., M - 1`). Each block contains at most
  -- `2` integers coprime to `6`.
  let Img := (Finset.range k).image (fun j => syracuseIter j n₀)
  have hsum_img : ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) =
      ∑ x ∈ Img, (1 : ℝ) / (x : ℝ) := by
    symm
    exact Finset.sum_image (fun i hi j hj heq => hprim i (Finset.mem_range.mp hi)
      j (Finset.mem_range.mp hj) heq)
  rw [hsum_img]
  let block : ℕ → Finset ℕ := fun m => Img.filter (fun x => (x - nmin) / 6 = m)
  have hpart : ∑ x ∈ Img, (1 : ℝ) / (x : ℝ) = ∑ m ∈ Finset.range M, ∑ x ∈ block m, (1 : ℝ) / (x : ℝ) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hle := le_syrCycleMax (n₀ := n₀) (Finset.mem_range.mp hj)
    have hdiv : (syracuseIter j n₀ - nmin) / 6 ≤ (nmax - nmin) / 6 :=
      Nat.div_le_div_right (by omega)
    exact Finset.mem_range.mpr (by omega)
  rw [hpart]
  have hblock_card : ∀ m, (block m).card ≤ 2 := by
    intro m
    let cand : Finset ℕ := (Finset.range 6).filter (fun r => (nmin + 6 * m + r) % 6 = 1 ∨
      (nmin + 6 * m + r) % 6 = 5)
    have hsub : block m ⊆ cand.image (fun r => nmin + 6 * m + r) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, hxm⟩
      rcases Finset.mem_image.mp hxI with ⟨j, hj, rfl⟩
      have hge := syrCycleMin_le (n₀ := n₀) (Finset.mem_range.mp hj)
      have hmod6 : syracuseIter j n₀ % 6 = 1 ∨ syracuseIter j n₀ % 6 = 5 :=
        syracuse_cycle_mod_six hodd hk hcyc j
      set r := (syracuseIter j n₀ - nmin) % 6
      have hr_lt : r < 6 := Nat.mod_lt _ (by decide)
      have hx_eq : nmin + 6 * m + r = syracuseIter j n₀ := by
        have hdm := Nat.div_add_mod (syracuseIter j n₀ - nmin) 6
        rw [hxm] at hdm
        omega
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩, hx_eq⟩
      rwa [hx_eq]
    have hcand_card : cand.card ≤ 2 := by
      have h6 : (nmin + 6 * m) % 6 = nmin % 6 := by omega
      have hfilt : cand = (Finset.range 6).filter
          (fun r => (nmin % 6 + r) % 6 = 1 ∨ (nmin % 6 + r) % 6 = 5) := by
        ext r; simp only [cand, Finset.mem_filter, Finset.mem_range]
        constructor <;> rintro ⟨hr, h⟩ <;> refine ⟨hr, ?_⟩ <;> omega
      rw [hfilt]
      have hmod : nmin % 6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases (nmin % 6) <;> decide
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hcand_card)
  have hblock_sum : ∀ m, ∑ x ∈ block m, (1 : ℝ) / (x : ℝ) ≤ 2 / ((nmin + 6 * m : ℕ) : ℝ) := by
    intro m
    calc
      ∑ x ∈ block m, (1 : ℝ) / (x : ℝ)
          ≤ ∑ _ ∈ block m, (1 : ℝ) / ((nmin + 6 * m : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxI, hxm⟩
            rcases Finset.mem_image.mp hxI with ⟨j, hj, rfl⟩
            have hge := syrCycleMin_le (n₀ := n₀) (Finset.mem_range.mp hj)
            have hle_x : nmin + 6 * m ≤ syracuseIter j n₀ := by
              have := Nat.div_add_mod (syracuseIter j n₀ - nmin) 6
              rw [hxm] at this; omega
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle_x)
      _ = ((block m).card : ℝ) * (1 / ((nmin + 6 * m : ℕ) : ℝ)) := by simp
      _ ≤ 2 * (1 / ((nmin + 6 * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hblock_card m) (by positivity)
      _ = 2 / ((nmin + 6 * m : ℕ) : ℝ) := by ring
  -- Split `m = 0` (`≤ 2 / nmin`) and `1 ≤ m < M`, telescoping `2 / (nmin + 6*m) ≤ (1/3) * log ((nmin + 6*m) / (nmin + 6*(m-1)))`!
  have hM_pos : 1 ≤ M := by omega
  rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
  have h0 : ∑ x ∈ block 0, (1 : ℝ) / (x : ℝ) ≤ 2 / (nmin : ℝ) := by
    simpa using hblock_sum 0
  have htail : ∑ m ∈ Finset.range (M - 1), ∑ x ∈ block (m + 1), (1 : ℝ) / (x : ℝ) ≤
      (1 / 3 : ℝ) * Real.log ((nmax : ℝ) / (nmin : ℝ)) := by
    have hstep : ∀ m, 2 / ((nmin + 6 * (m + 1) : ℕ) : ℝ) ≤
        (1 / 3 : ℝ) * (Real.log ((nmin + 6 * (m + 1) : ℕ) : ℝ) -
          Real.log ((nmin + 6 * m : ℕ) : ℝ)) := by
      intro m
      set a : ℝ := ((nmin + 6 * m : ℕ) : ℝ)
      set b : ℝ := ((nmin + 6 * (m + 1) : ℕ) : ℝ)
      have ha_pos : 0 < a := by positivity
      have hb_pos : 0 < b := by positivity
      have hb_eq : b = a + 6 := by dsimp only [a, b]; push_cast; ring
      have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos)] at hlog
      have hsub : 1 - a / b = 6 / b := by field_simp [ne_of_gt hb_pos]; linarith
      have h6b : 6 / b ≤ Real.log b - Real.log a := by linarith
      have h26 : (2 : ℝ) / b = (1 / 3 : ℝ) * (6 / b) := by ring
      linarith
    have htele : ∑ m ∈ Finset.range (M - 1),
        (Real.log ((nmin + 6 * (m + 1) : ℕ) : ℝ) - Real.log ((nmin + 6 * m : ℕ) : ℝ)) =
        Real.log ((nmin + 6 * (M - 1) : ℕ) : ℝ) - Real.log (nmin : ℝ) := by
      have := Finset.sum_range_sub (fun m : ℕ => Real.log ((nmin + 6 * m : ℕ) : ℝ)) (M - 1)
      simpa using this
    have hnmax_pos : (0 : ℝ) < (nmax : ℝ) := by exact_mod_cast (show 0 < nmax by omega)
    calc
      ∑ m ∈ Finset.range (M - 1), ∑ x ∈ block (m + 1), (1 : ℝ) / (x : ℝ)
          ≤ ∑ m ∈ Finset.range (M - 1), 2 / ((nmin + 6 * (m + 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun m _ => hblock_sum (m + 1))
      _ ≤ ∑ m ∈ Finset.range (M - 1),
            (1 / 3 : ℝ) * (Real.log ((nmin + 6 * (m + 1) : ℕ) : ℝ) -
              Real.log ((nmin + 6 * m : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun m _ => hstep m)
      _ = (1 / 3 : ℝ) * (Real.log ((nmin + 6 * (M - 1) : ℕ) : ℝ) - Real.log (nmin : ℝ)) := by
            rw [← Finset.mul_sum, htele]
      _ ≤ (1 / 3 : ℝ) * (Real.log (nmax : ℝ) - Real.log (nmin : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hle_max : nmin + 6 * (M - 1) ≤ nmax := by
              dsimp only [M]
              have := Nat.div_add_mod (nmax - nmin) 6
              omega
            linarith [Real.log_le_log (by positivity) (by exact_mod_cast hle_max :
              ((nmin + 6 * (M - 1) : ℕ) : ℝ) ≤ (nmax : ℝ))]
      _ = (1 / 3 : ℝ) * Real.log ((nmax : ℝ) / (nmin : ℝ)) := by
            rw [Real.log_div (ne_of_gt hnmax_pos) (by positivity)]
  linarith

/-- Exact product bound on `2 ^ S / 3 ^ k` in terms of `nmax / nmin`:
`S * log 2 - k * log 3 ≤ (1 / 9) * log (nmax / nmin) + 2 / (3 * nmin)`. -/
private theorem syracuse_cycle_log_gap_le_amp {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤
      (1 / 9 : ℝ) * Real.log ((syrCycleMax n₀ k : ℝ) / (syrCycleMin n₀ k : ℝ)) +
        2 / (3 * (syrCycleMin n₀ k : ℝ)) := by
  have hprod := syracuse_cycle_prod hcyc
  have hprod_pos : ∀ j ∈ Finset.range k, (0 : ℝ) < (syracuseIter j n₀ : ℝ) := by
    intro j _
    have := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    positivity
  have hdiv : (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k =
      ∏ j ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) := by
    have hP_pos : (0 : ℝ) < ∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ) :=
      Finset.prod_pos hprod_pos
    have hP_ne : (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≠ 0 := ne_of_gt hP_pos
    have hprodR : (2 : ℝ) ^ syracuseExpSum k n₀ * ∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ) =
        ∏ j ∈ Finset.range k, (3 * (syracuseIter j n₀ : ℝ) + 1) := by
      exact_mod_cast hprod
    have hrew : (3 : ℝ) ^ k * (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) *
          (∏ j ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))) =
        ∏ j ∈ Finset.range k, (3 * (syracuseIter j n₀ : ℝ) + 1) := by
      have h3k : (3 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (3 : ℝ) := by simp
      rw [h3k, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hj_pos := hprod_pos j hj
      field_simp [ne_of_gt hj_pos]
    rw [div_eq_iff (by positivity : (3 : ℝ) ^ k ≠ 0)]
    apply mul_right_cancel₀ hP_ne
    linarith
  have hlog : (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) := by
    have h1 := congrArg Real.log hdiv
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_prod (fun j hj => by have := hprod_pos j hj; positivity)] at h1
    exact h1
  rw [hlog]
  have hsum_le : ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) ≤
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj_pos := hprod_pos j hj
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))
    have h2 : (1 / 3 : ℝ) * (1 / (syracuseIter j n₀ : ℝ)) = 1 / (3 * (syracuseIter j n₀ : ℝ)) := by ring
    linarith
  have hharm := sum_inv_distinct_coprime_six_le hn hodd hk hcyc hprim
  have hdiv_eq : (1 / 3 : ℝ) * (2 / (syrCycleMin n₀ k : ℝ)) = 2 / (3 * (syrCycleMin n₀ k : ℝ)) := by ring
  linarith

private theorem real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem log_ratio_ge_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + 2 * t ^ 3 / 3 ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := (fun x : ℝ => Real.log (1 + x)) - (fun x : ℝ => Real.log (1 - x)) -
    (fun x : ℝ => 2 * x + 2 * x ^ 3 / 3)
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (1 / (1 + u) + 1 / (1 - u) - (2 + 2 * u ^ 2)) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have hne : 1 + id u ≠ 0 := by change 1 + u ≠ 0; linarith [hu.1]
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log hne
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - u))) u := by
      have hne : 1 - id u ≠ 0 := by change 1 - u ≠ 0; linarith [hu.2]
      simpa [neg_div] using ((hasDerivAt_id u).const_sub (1 : ℝ)).log hne
    have h3 : HasDerivAt (fun x : ℝ => 2 * x + 2 * x ^ 3 / 3) (2 + 2 * u ^ 2) u := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3) (2 * u ^ 2) u := by
        have := ((hasDerivAt_pow 3 u).const_mul (2 : ℝ)).div_const (3 : ℝ)
        convert this using 1; ring
      exact ha.add hb
    have hsub := (h1.sub h2).sub h3
    convert hsub using 1
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hu' := interior_subset hu
      have h1p : 0 < 1 + u := by linarith [hu'.1]
      have h1m : 0 < 1 - u := by linarith [hu'.2]
      have hrew : 1 / (1 + u) + 1 / (1 - u) - (2 + 2 * u ^ 2) =
          2 * u ^ 4 / ((1 + u) * (1 - u)) := by
        field_simp [ne_of_gt h1p, ne_of_gt h1m]; ring
      rw [hrew]; positivity
  have h0le : g 0 ≤ g t := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0le
  have hgt : g t = Real.log ((1 + t) / (1 - t)) - (2 * t + 2 * t ^ 3 / 3) := by
    simp only [g, Pi.sub_apply]
    rw [Real.log_div (by linarith) (by linarith)]
  linarith

private theorem log_ratio_le_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 7 * t ^ 3 / 10 := by
  let g : ℝ → ℝ := (fun x : ℝ => 2 * x + 7 * x ^ 3 / 10) -
    ((fun x : ℝ => Real.log (1 + x)) - (fun x : ℝ => Real.log (1 - x)))
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g ((2 + 21 * u ^ 2 / 10) - (1 / (1 + u) + 1 / (1 - u))) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have hne : 1 + id u ≠ 0 := by change 1 + u ≠ 0; linarith [hu.1]
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log hne
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - u))) u := by
      have hne : 1 - id u ≠ 0 := by change 1 - u ≠ 0; linarith [hu.2]
      simpa [neg_div] using ((hasDerivAt_id u).const_sub (1 : ℝ)).log hne
    have h3 : HasDerivAt (fun x : ℝ => 2 * x + 7 * x ^ 3 / 10) (2 + 21 * u ^ 2 / 10) u := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => 7 * x ^ 3 / 10) (21 * u ^ 2 / 10) u := by
        have := ((hasDerivAt_pow 3 u).const_mul (7 : ℝ)).div_const (10 : ℝ)
        convert this using 1; ring
      exact ha.add hb
    have hsub := h3.sub (h1.sub h2)
    convert hsub using 1
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hu' := interior_subset hu
      have h1p : 0 < 1 + u := by linarith [hu'.1]
      have h1m : 0 < 1 - u := by linarith [hu'.2]
      have hrew : (2 + 21 * u ^ 2 / 10) - (1 / (1 + u) + 1 / (1 - u)) =
          u ^ 2 * (1 - 21 * u ^ 2) / (10 * (1 + u) * (1 - u)) := by
        field_simp [ne_of_gt h1p, ne_of_gt h1m]; ring
      rw [hrew]
      have hu2 : 21 * u ^ 2 ≤ 1 := by nlinarith [hu'.1, hu'.2]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by positivity)
  have h0le : g 0 ≤ g t := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0le
  have hgt : g t = (2 * t + 7 * t ^ 3 / 10) - Real.log ((1 + t) / (1 - t)) := by
    simp only [g, Pi.sub_apply]
    rw [Real.log_div (by linarith) (by linarith)]
  linarith

private theorem entropy_log_constants :
    Real.log ((27 : ℝ) / 10) / Real.log 2 < (143296 / 100000 : ℝ) ∧
    Real.log ((10 : ℝ) / 17) + (Real.log 3 / Real.log 2) * Real.log ((27 : ℝ) / 10) ≤
      ((949961 : ℝ) / 1000000) * Real.log 3 ∧
    (2 : ℝ) < Real.log (10 : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo8 : (69314718 / 100000000 : ℝ) < Real.log 2 := by
    have h := log2_gt_lo
    have hnum : (69314718 / 100000000 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by
      norm_num [log2NumLo]
    linarith
  have hlog2_hi8 : Real.log 2 < (69314719 / 100000000 : ℝ) := by
    have h := log2_lt_hi
    have hnum : (log2NumHi : ℝ) / (10 : ℝ) ^ 50 < (69314719 / 100000000 : ℝ) := by
      norm_num [log2NumHi]
    linarith
  have hlog3_lo8 : (109861228 / 100000000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo
    have hnum : (109861228 / 100000000 : ℝ) < (log3NumLo : ℝ) / (10 : ℝ) ^ 50 := by
      norm_num [log3NumLo]
    linarith
  have hlog3_hi8 : Real.log 3 < (109861229 / 100000000 : ℝ) := by
    have h := log3_lt_hi
    have hnum : (log3NumHi : ℝ) / (10 : ℝ) ^ 50 < (109861229 / 100000000 : ℝ) := by
      norm_num [log3NumHi]
    linarith
  have hlog128_lo : 2 * (3 / 253 : ℝ) + 2 * (3 / 253 : ℝ) ^ 3 / 3 ≤ Real.log ((128 : ℝ) / 125) := by
    have h := log_ratio_ge_cubic (t := 3 / 253) (by norm_num) (by norm_num)
    have hrew : (1 + (3 / 253 : ℝ)) / (1 - 3 / 253) = 128 / 125 := by norm_num
    rwa [hrew] at h
  have hlog128_hi : Real.log ((128 : ℝ) / 125) ≤ 2 * (3 / 253 : ℝ) + 7 * (3 / 253 : ℝ) ^ 3 / 10 := by
    have h := log_ratio_le_cubic (t := 3 / 253) (by norm_num) (by norm_num)
    have hrew : (1 + (3 / 253 : ℝ)) / (1 - 3 / 253) = 128 / 125 := by norm_num
    rwa [hrew] at h
  have hlog17_16 : 2 * (1 / 33 : ℝ) + 2 * (1 / 33 : ℝ) ^ 3 / 3 ≤ Real.log ((17 : ℝ) / 16) := by
    have h := log_ratio_ge_cubic (t := 1 / 33) (by norm_num) (by norm_num)
    have hrew : (1 + (1 / 33 : ℝ)) / (1 - 1 / 33) = 17 / 16 := by norm_num
    rwa [hrew] at h
  have h3eq54 : 3 * Real.log ((5 : ℝ) / 4) = Real.log 2 - Real.log ((128 : ℝ) / 125) := by
    have h3 : (3 : ℝ) * Real.log ((5 : ℝ) / 4) = Real.log (((5 : ℝ) / 4) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; push_cast; rfl
    rw [h3, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlog54_hi : Real.log ((5 : ℝ) / 4) < (22314356 / 100000000 : ℝ) := by linarith
  have hlog54_lo : (22314353 / 100000000 : ℝ) < Real.log ((5 : ℝ) / 4) := by linarith
  have hlog_1017 : Real.log ((10 : ℝ) / 17) < -(5306282 / 10000000 : ℝ) := by
    have hsplit : Real.log ((10 : ℝ) / 17) =
        Real.log ((5 : ℝ) / 4) - Real.log 2 - Real.log ((17 : ℝ) / 16) := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog_2710 : Real.log ((27 : ℝ) / 10) < (9932518 / 10000000 : ℝ) := by
    have hsplit : Real.log ((27 : ℝ) / 10) =
        3 * Real.log 3 - 3 * Real.log 2 - Real.log ((5 : ℝ) / 4) := by
      have h1 : (3 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; push_cast; rfl
      have h2 : (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; push_cast; rfl
      rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog_2710_pos : (0 : ℝ) < Real.log ((27 : ℝ) / 10) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hlog2_pos]; linarith
  · have h32 : Real.log 3 / Real.log 2 < (109861229 / 69314718 : ℝ) := by
      rw [div_lt_iff₀ hlog2_pos]; linarith
    have hprod : (Real.log 3 / Real.log 2) * Real.log ((27 : ℝ) / 10) <
        (109861229 / 69314718 : ℝ) * (9932518 / 10000000 : ℝ) :=
      mul_lt_mul'' h32 hlog_2710 (by positivity) (le_of_lt hlog_2710_pos)
    linarith
  · have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log ((5 : ℝ) / 4) + 2 * Real.log 2 := by
      have h2 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.log_pow]; push_cast; rfl
      rw [h2, ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith

/-- **Universal 3-Adic Endpoint Entropy Bound (Theorem 3.1 — 100% Unconditional, All Amplitudes `C > 1`)**:
for EVERY primitive nontrivial odd Syracuse cycle whose amplitude satisfies
`(syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ)` (`1 ≤ C`),
`(k : ℝ) ≤ 10 * C ^ (26 / 10 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ (949961 / 1000000 : ℝ)`. -/
theorem syracuse_cycle_endpoint_entropy_bound {n₀ k : ℕ} {C : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hC1 : 1 ≤ C)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ)) :
    (k : ℝ) ≤ 10 * C ^ ((26 : ℝ) / 10) * (syrCycleMin n₀ k : ℝ) ^ ((949961 : ℝ) / 1000000) := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  have hnmin_ge3 : 3 ≤ nmin := syrCycleMin_ge_three hn hodd hk hcyc
  have hnmax_ge3 : 3 ≤ nmax := syrCycleMax_ge_three hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have hnmax_pos : (0 : ℝ) < (nmax : ℝ) := by positivity
  have hC_pos : (0 : ℝ) < C := by linarith
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ nmax ≤ 2 * 3 ^ r := by
    refine ⟨nmax, by omega, ?_⟩
    have := Nat.lt_pow_self (a := 3) (n := nmax) (by decide)
    omega
  set r := Nat.find hex_r
  have hr_spec : 1 ≤ r ∧ nmax ≤ 2 * 3 ^ r := Nat.find_spec hex_r
  have h3r_le : (3 : ℝ) ^ r ≤ (3 / 2 : ℝ) * C * (nmin : ℝ) := by
    by_cases hr1 : r = 1
    · rw [hr1, pow_one]
      have h3 : (3 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hnmin_ge3
      nlinarith
    · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
      push Not at hnot
      have hlt : 2 * 3 ^ (r - 1) < nmax := hnot (by omega)
      have hltR : 2 * (3 : ℝ) ^ (r - 1) < (nmax : ℝ) := by exact_mod_cast hlt
      have hpow : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      nlinarith
  by_cases hkr : k ≤ r
  · have hr_le_rpow : (r : ℝ) ≤ ((3 : ℝ) ^ r) ^ ((949961 : ℝ) / 1000000) := by
      have hbase : (2 : ℝ) ≤ (3 : ℝ) ^ ((949961 : ℝ) / 1000000) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hlt : Real.log 2 < Real.log 3 * ((949961 : ℝ) / 1000000) := by
          linarith [log2_lt_693148, log3_gt_1098612]
        have := Real.exp_lt_exp.mpr hlt
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
        exact le_of_lt this
      have h2r : (r : ℝ) ≤ (2 : ℝ) ^ r := by
        exact_mod_cast le_of_lt (Nat.lt_pow_self (a := 2) (n := r) (by decide))
      calc
        (r : ℝ) ≤ (2 : ℝ) ^ r := h2r
        _ ≤ ((3 : ℝ) ^ ((949961 : ℝ) / 1000000)) ^ r := pow_le_pow_left₀ (by norm_num) hbase r
        _ = ((3 : ℝ) ^ r) ^ ((949961 : ℝ) / 1000000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
                Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h3r_rpow : ((3 : ℝ) ^ r) ^ ((949961 : ℝ) / 1000000) ≤
        ((3 / 2 : ℝ) * C * (nmin : ℝ)) ^ ((949961 : ℝ) / 1000000) :=
      Real.rpow_le_rpow (by positivity) h3r_le (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)] at h3r_rpow
    have h32 : ((3 / 2 : ℝ)) ^ ((949961 : ℝ) / 1000000) ≤ 10 := by
      calc
        ((3 / 2 : ℝ)) ^ ((949961 : ℝ) / 1000000) ≤ ((3 / 2 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 10 := by norm_num
    have hC_rpow : C ^ ((949961 : ℝ) / 1000000) ≤ C ^ ((26 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
    calc
      (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      _ ≤ ((3 / 2 : ℝ)) ^ ((949961 : ℝ) / 1000000) * C ^ ((949961 : ℝ) / 1000000) *
            (nmin : ℝ) ^ ((949961 : ℝ) / 1000000) := le_trans hr_le_rpow h3r_rpow
      _ ≤ 10 * C ^ ((26 : ℝ) / 10) * (nmin : ℝ) ^ ((949961 : ℝ) / 1000000) := by
            have hmul := mul_le_mul h32 hC_rpow (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right hmul (by positivity)
  · push Not at hkr
    let F := (Finset.range k).image (fun j => syrValWord n₀ r j)
    have hk_le_F : k ≤ F.card :=
      syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
        (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj)
        (show nmax - nmin < 2 * 3 ^ r by omega)
    have hF_valid : ∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, 1 ≤ a := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      refine ⟨by simp [syrValWord], fun a ha => ?_⟩
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      exact syracuseVal_pos_of_odd (syracuseIter_odd hodd _)
    have hgap := syracuse_cycle_log_gap_le_amp hn hodd hk hcyc hprim
    have hgap_C : (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤
        (1 / 9 : ℝ) * Real.log C + 2 / 9 := by
      have h1 : (nmax : ℝ) / (nmin : ℝ) ≤ C := (div_le_iff₀ hnmin_pos).mpr hamp
      have h2 : Real.log ((nmax : ℝ) / (nmin : ℝ)) ≤ Real.log C :=
        Real.log_le_log (div_pos hnmax_pos hnmin_pos) h1
      have h3 : 2 / (3 * (nmin : ℝ)) ≤ 2 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (3 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hnmin_ge3
        linarith
      linarith
    have hsum_ub : ∀ w ∈ F, (w.sum : ℝ) * Real.log 2 ≤
        (r : ℝ) * Real.log 3 + (10 / 9 : ℝ) * Real.log C + 2 / 9 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      have hw_sum : (syrValWord n₀ r j).sum = syracuseExpSum r (syracuseIter j n₀) := by
        rw [syrValWord, List.sum_ofFn, syracuseExpSum_eq_sum,
            Fin.sum_univ_eq_sum_range (fun t => syracuseVal (syracuseIter (j + t) n₀)) r]
        apply Finset.sum_congr rfl
        intro i _
        rw [← syracuseIter_add, add_comm]
      rw [hw_sum]
      have hseg := syracuse_segment_prod_cac (n₀ := syracuseIter j n₀) r
      have hP_pos : (0 : ℝ) < ∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ) := by
        apply Finset.prod_pos; intro t _
        rw [← syracuseIter_add]
        have := syracuseIter_gt_one_of_cycle hn hodd hk hcyc (t + j)
        positivity
      have hratio_eq : (2 : ℝ) ^ syracuseExpSum r (syracuseIter j n₀) / (3 : ℝ) ^ r =
          ((syracuseIter j n₀ : ℝ) / (syracuseIter r (syracuseIter j n₀) : ℝ)) *
            ∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))) := by
        have hsegR : (2 : ℝ) ^ syracuseExpSum r (syracuseIter j n₀) *
              (syracuseIter r (syracuseIter j n₀) : ℝ) *
              (∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ)) =
            (syracuseIter j n₀ : ℝ) *
              ∏ t ∈ Finset.range r, (3 * (syracuseIter t (syracuseIter j n₀) : ℝ) + 1) := by
          exact_mod_cast hseg
        have hrew : (3 : ℝ) ^ r * (∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ)) *
              (∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ)))) =
            ∏ t ∈ Finset.range r, (3 * (syracuseIter t (syracuseIter j n₀) : ℝ) + 1) := by
          have h3r : (3 : ℝ) ^ r = ∏ _t ∈ Finset.range r, (3 : ℝ) := by simp
          rw [h3r, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro t _
          rw [← syracuseIter_add]
          have ht_pos : (0 : ℝ) < (syracuseIter (t + j) n₀ : ℝ) := by
            have := syracuseIter_gt_one_of_cycle hn hodd hk hcyc (t + j); positivity
          field_simp [ne_of_gt ht_pos]
        have hxr_pos : (0 : ℝ) < (syracuseIter r (syracuseIter j n₀) : ℝ) := by
          rw [← syracuseIter_add]
          have := syracuseIter_gt_one_of_cycle hn hodd hk hcyc (r + j); positivity
        rw [div_eq_iff (by positivity : (3 : ℝ) ^ r ≠ 0)]
        apply mul_right_cancel₀ (ne_of_gt hP_pos)
        apply mul_right_cancel₀ (ne_of_gt hxr_pos)
        have hmul_div : ((syracuseIter j n₀ : ℝ) / (syracuseIter r (syracuseIter j n₀) : ℝ)) *
              (∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ)))) *
              (3 : ℝ) ^ r * (∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ)) *
              (syracuseIter r (syracuseIter j n₀) : ℝ) =
            (syracuseIter j n₀ : ℝ) *
              ((3 : ℝ) ^ r * (∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ)) *
                (∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))))) := by
          have hne := ne_of_gt hxr_pos
          calc
            ((syracuseIter j n₀ : ℝ) / (syracuseIter r (syracuseIter j n₀) : ℝ)) *
                (∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ)))) *
                (3 : ℝ) ^ r * (∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ)) *
                (syracuseIter r (syracuseIter j n₀) : ℝ)
                = ((syracuseIter j n₀ : ℝ) / (syracuseIter r (syracuseIter j n₀) : ℝ) *
                    (syracuseIter r (syracuseIter j n₀) : ℝ)) *
                  ((3 : ℝ) ^ r * (∏ t ∈ Finset.range r, (syracuseIter t (syracuseIter j n₀) : ℝ)) *
                    (∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))))) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hne]
        rw [hmul_div, hrew, ← hsegR]
        ring
      have hx_ratio : (syracuseIter j n₀ : ℝ) / (syracuseIter r (syracuseIter j n₀) : ℝ) ≤ C := by
        have hnum : (syracuseIter j n₀ : ℝ) ≤ (nmax : ℝ) := by
          rw [← syracuseIter_mod_period_cac hcyc j]; exact_mod_cast le_syrCycleMax (Nat.mod_lt j hk)
        have hden : (nmin : ℝ) ≤ (syracuseIter r (syracuseIter j n₀) : ℝ) := by
          rw [← syracuseIter_add, ← syracuseIter_mod_period_cac hcyc (r + j)]
          exact_mod_cast syrCycleMin_le (Nat.mod_lt _ hk)
        rw [div_le_iff₀ (by linarith)]
        calc
          (syracuseIter j n₀ : ℝ) ≤ (nmax : ℝ) := hnum
          _ ≤ C * (nmin : ℝ) := hamp
          _ ≤ C * (syracuseIter r (syracuseIter j n₀) : ℝ) := mul_le_mul_of_nonneg_left hden (by linarith)
      have hprod_le_cyc : ∏ t ∈ Finset.range r, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))) ≤
          (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k := by
        have hfull : (2 : ℝ) ^ syracuseExpSum k (syracuseIter j n₀) / (3 : ℝ) ^ k =
            ∏ t ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))) := by
          have hp := syracuse_cycle_prod (syracuse_cycle_rot_period hcyc j)
          have hP' : (0 : ℝ) < ∏ t ∈ Finset.range k, (syracuseIter t (syracuseIter j n₀) : ℝ) := by
            apply Finset.prod_pos; intro t _
            rw [← syracuseIter_add]
            have := syracuseIter_gt_one_of_cycle hn hodd hk hcyc (t + j); positivity
          have hpR : (2 : ℝ) ^ syracuseExpSum k (syracuseIter j n₀) *
                ∏ t ∈ Finset.range k, (syracuseIter t (syracuseIter j n₀) : ℝ) =
              ∏ t ∈ Finset.range k, (3 * (syracuseIter t (syracuseIter j n₀) : ℝ) + 1) := by
            exact_mod_cast hp
          have hrew : (3 : ℝ) ^ k * (∏ t ∈ Finset.range k, (syracuseIter t (syracuseIter j n₀) : ℝ)) *
                (∏ t ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ)))) =
              ∏ t ∈ Finset.range k, (3 * (syracuseIter t (syracuseIter j n₀) : ℝ) + 1) := by
            have h3k : (3 : ℝ) ^ k = ∏ _t ∈ Finset.range k, (3 : ℝ) := by simp
            rw [h3k, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro t _
            rw [← syracuseIter_add]
            have ht_pos : (0 : ℝ) < (syracuseIter (t + j) n₀ : ℝ) := by
              have := syracuseIter_gt_one_of_cycle hn hodd hk hcyc (t + j); positivity
            field_simp [ne_of_gt ht_pos]
          rw [div_eq_iff (by positivity : (3 : ℝ) ^ k ≠ 0)]
          apply mul_right_cancel₀ (ne_of_gt hP')
          linarith
        rw [← syracuse_cycle_rot_expSum hcyc j, hfull]
        have hsub_rk : Finset.range r ⊆ Finset.range k := Finset.range_mono (le_of_lt hkr)
        rw [← Finset.prod_sdiff hsub_rk]
        have hge1 : 1 ≤ ∏ t ∈ Finset.range k \ Finset.range r,
            (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))) := by
          apply real_one_le_prod
          intro t _
          have : (0 : ℝ) ≤ 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ)) := by positivity
          linarith
        have hpos_r : 0 ≤ ∏ t ∈ Finset.range r,
            (1 + 1 / (3 * (syracuseIter t (syracuseIter j n₀) : ℝ))) :=
          Finset.prod_nonneg (fun _ _ => by positivity)
        nlinarith
      have hcomb : (2 : ℝ) ^ syracuseExpSum r (syracuseIter j n₀) / (3 : ℝ) ^ r ≤
          C * ((2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k) := by
        rw [hratio_eq]
        exact mul_le_mul hx_ratio hprod_le_cyc (Finset.prod_nonneg (fun _ _ => by positivity)) (by linarith)
      have hlog := Real.log_le_log (by positivity) hcomb
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_mul (ne_of_gt hC_pos) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
      linarith
    set Areal : ℝ := ((r : ℝ) * Real.log 3 + (10 / 9 : ℝ) * Real.log C + 2 / 9) / Real.log 2
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hterm_ge : ∀ w ∈ F, ((10 : ℝ) / 27) ^ Areal ≤ ((10 : ℝ) / 27) ^ w.sum := by
      intro w hw
      have hw_le : (w.sum : ℝ) ≤ Areal := (le_div_iff₀ hlog2_pos).mpr (hsum_ub w hw)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hw_le
    have hchernoff := sum_pow_list_sum_le (x := 10 / 27) (by norm_num) (by norm_num) r F hF_valid
    have hF_card_le : (F.card : ℝ) * ((10 : ℝ) / 27) ^ Areal ≤ ((10 : ℝ) / 17) ^ r := by
      have h1017 : ((10 : ℝ) / 27) / (1 - (10 : ℝ) / 27) = 10 / 17 := by norm_num
      rw [h1017] at hchernoff
      calc
        (F.card : ℝ) * ((10 : ℝ) / 27) ^ Areal
            = ∑ _w ∈ F, ((10 : ℝ) / 27) ^ Areal := by simp
        _ ≤ ∑ w ∈ F, ((10 : ℝ) / 27) ^ w.sum := Finset.sum_le_sum hterm_ge
        _ ≤ ((10 : ℝ) / 17) ^ r := hchernoff
    have hlog_k : Real.log (k : ℝ) ≤
        (r : ℝ) * Real.log (10 / 17 : ℝ) + Areal * Real.log (27 / 10 : ℝ) := by
      have h1 : (k : ℝ) * ((10 : ℝ) / 27) ^ Areal ≤ ((10 : ℝ) / 17) ^ r := by
        have hkR : (k : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hk_le_F
        exact le_trans (mul_le_mul_of_nonneg_right hkR (by positivity)) hF_card_le
      have hl := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
          Real.log_pow] at hl
      have hinv : Real.log ((10 : ℝ) / 27) = -Real.log ((27 : ℝ) / 10) := by
        rw [← Real.log_inv]; norm_num
      rw [hinv] at hl
      linarith
    rcases entropy_log_constants with ⟨hratio27, hr_coeff_le, hlog10⟩
    have hlog_3r : (r : ℝ) * Real.log 3 ≤ Real.log (3 / 2 : ℝ) + Real.log C + Real.log (nmin : ℝ) := by
      have h := Real.log_le_log (by positivity) h3r_le
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (ne_of_gt hC_pos)] at h
      exact h
    have hlog_target : Real.log (k : ℝ) ≤
        Real.log (10 * C ^ ((26 : ℝ) / 10) * (nmin : ℝ) ^ ((949961 : ℝ) / 1000000)) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow hC_pos, Real.log_rpow hnmin_pos]
      have hA_split : Areal * Real.log ((27 : ℝ) / 10) =
          (r : ℝ) * ((Real.log 3 / Real.log 2) * Real.log ((27 : ℝ) / 10)) +
          ((10 / 9 : ℝ) * (Real.log ((27 : ℝ) / 10) / Real.log 2)) * Real.log C +
          (2 / 9 : ℝ) * (Real.log ((27 : ℝ) / 10) / Real.log 2) := by
        dsimp only [Areal]; ring
      rw [hA_split] at hlog_k
      have h1 : (r : ℝ) * Real.log ((10 : ℝ) / 17) +
            (r : ℝ) * ((Real.log 3 / Real.log 2) * Real.log ((27 : ℝ) / 10)) ≤
          ((949961 : ℝ) / 1000000) * ((r : ℝ) * Real.log 3) := by
        have := mul_le_mul_of_nonneg_left hr_coeff_le (Nat.cast_nonneg r)
        linarith
      have h2 : ((949961 : ℝ) / 1000000) * ((r : ℝ) * Real.log 3) ≤
          ((949961 : ℝ) / 1000000) * (Real.log (3 / 2 : ℝ) + Real.log C + Real.log (nmin : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_3r (by norm_num)
      have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC1
      have hC_term : ((10 / 9 : ℝ) * (Real.log ((27 : ℝ) / 10) / Real.log 2) +
            (949961 : ℝ) / 1000000) * Real.log C ≤ ((26 : ℝ) / 10) * Real.log C := by
        apply mul_le_mul_of_nonneg_right _ hlogC_nn
        linarith
      have hconst_term : (2 / 9 : ℝ) * (Real.log ((27 : ℝ) / 10) / Real.log 2) +
            ((949961 : ℝ) / 1000000) * Real.log (3 / 2 : ℝ) ≤ Real.log (10 : ℝ) := by
        linarith [log_three_halves_lt]
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_target

/-! ### 3.2 Generic Finite-State Automaton Engine & Level-2 / Level-3 CF Subshift Renormalization -/

/-- Set of length-`r` words emitted by paths starting at state `s` in a finite automaton `(adj, sym)`. -/
private def autoWords {N : ℕ} (adj : Fin N → Finset (Fin N)) (sym : Fin N → ℕ) :
    Fin N → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | s, r + 1 => (adj s).biUnion (fun t => (autoWords adj sym t r).image (fun w => sym s :: w))

private theorem autoWords_card_le {N : ℕ} (adj : Fin N → Finset (Fin N)) (sym : Fin N → ℕ)
    (v : Fin N → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hv1 : ∀ s : Fin N, 1 ≤ v s)
    (hstep : ∀ s : Fin N, ∑ t ∈ adj s, v t ≤ ρ * v s) :
    ∀ (r : ℕ) (s : Fin N), ((autoWords adj sym s r).card : ℝ) ≤ v s * ρ ^ r := by
  intro r
  induction r with
  | zero =>
    intro s
    simp only [autoWords, Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
    exact hv1 s
  | succ r ih =>
    intro s
    unfold autoWords
    have hcard : (((adj s).biUnion (fun t => (autoWords adj sym t r).image (fun w => sym s :: w))).card : ℝ) ≤
        ∑ t ∈ adj s, ((autoWords adj sym t r).card : ℝ) := by
      have h1 : ((adj s).biUnion (fun t => (autoWords adj sym t r).image (fun w => sym s :: w))).card ≤
          ∑ t ∈ adj s, ((autoWords adj sym t r).image (fun w => sym s :: w)).card :=
        Finset.card_biUnion_le
      have h2 : ∑ t ∈ adj s, ((autoWords adj sym t r).image (fun w => sym s :: w)).card ≤
          ∑ t ∈ adj s, (autoWords adj sym t r).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      exact_mod_cast le_trans h1 h2
    calc
      (((adj s).biUnion (fun t => (autoWords adj sym t r).image (fun w => sym s :: w))).card : ℝ)
          ≤ ∑ t ∈ adj s, ((autoWords adj sym t r).card : ℝ) := hcard
      _ ≤ ∑ t ∈ adj s, v t * ρ ^ r := Finset.sum_le_sum (fun t _ => ih t)
      _ = (∑ t ∈ adj s, v t) * ρ ^ r := (Finset.sum_mul _ _ _).symm
      _ ≤ (ρ * v s) * ρ ^ r := mul_le_mul_of_nonneg_right (hstep s) (by positivity)
      _ = v s * ρ ^ (r + 1) := by rw [pow_succ']; ring

private theorem mem_autoWords_of_path {N : ℕ} (adj : Fin N → Finset (Fin N)) (sym : Fin N → ℕ)
    (a : ℕ → ℕ) (path : ℕ → Fin N)
    (hpath : ∀ j, path (j + 1) ∈ adj (path j))
    (hsym : ∀ j, sym (path j) = a j) :
    ∀ (r j : ℕ), List.ofFn (fun i : Fin r => a (j + i.1)) ∈ autoWords adj sym (path j) r := by
  intro r
  induction r with
  | zero =>
    intro j
    simp [autoWords]
  | succ r ih =>
    intro j
    unfold autoWords
    rw [Finset.mem_biUnion]
    refine ⟨path (j + 1), hpath j, Finset.mem_image.mpr ⟨_, ih (j + 1), ?_⟩⟩
    rw [List.ofFn_succ, hsym j, Fin.val_zero, add_zero]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, Fin.val_succ]
    congr 1; omega

private theorem syrCycleValFactorCount_le_of_automaton {N n₀ k r : ℕ}
    (adj : Fin N → Finset (Fin N)) (sym : Fin N → ℕ)
    (v : Fin N → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hv1 : ∀ s : Fin N, 1 ≤ v s)
    (hstep : ∀ s : Fin N, ∑ t ∈ adj s, v t ≤ ρ * v s)
    (path : ℕ → Fin N)
    (hpath : ∀ j, path (j + 1) ∈ adj (path j))
    (hsym : ∀ j, sym (path j) = syracuseVal (syracuseIter j n₀)) :
    (syrCycleValFactorCount n₀ k r : ℝ) ≤ (∑ s : Fin N, v s) * ρ ^ r := by
  unfold syrCycleValFactorCount
  have hsub : (Finset.range k).image (fun j => syrValWord n₀ r j) ⊆
      (Finset.univ : Finset (Fin N)).biUnion (fun s => autoWords adj sym s r) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨path j, Finset.mem_univ _,
      mem_autoWords_of_path adj sym _ path hpath hsym r j⟩
  have hcard : (((Finset.range k).image (fun j => syrValWord n₀ r j)).card : ℝ) ≤
      ∑ s : Fin N, ((autoWords adj sym s r).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc
    (((Finset.range k).image (fun j => syrValWord n₀ r j)).card : ℝ)
        ≤ ∑ s : Fin N, ((autoWords adj sym s r).card : ℝ) := hcard
    _ ≤ ∑ s : Fin N, v s * ρ ^ r := Finset.sum_le_sum (fun s _ => autoWords_card_le adj sym v ρ hρ hv1 hstep r s)
    _ = (∑ s : Fin N, v s) * ρ ^ r := (Finset.sum_mul _ _ _).symm

/-- Exact Syracuse affine numerator of a concrete valuation word `w : List ℕ` (with initial prefix sum `acc`). -/
private def syrWordNum : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: rest, acc => 3 ^ rest.length * 2 ^ acc + syrWordNum rest (acc + a)

private theorem syracuseExpSum_and_num_of_word :
    ∀ (w : List ℕ) (x : ℕ),
      (∀ i (hi : i < w.length), syracuseVal (syracuseIter i x) = w[i]) →
      syracuseExpSum w.length x = w.sum ∧
        ∀ acc, 2 ^ acc * syracuseNum w.length x = syrWordNum w acc := by
  intro w
  induction w with
  | nil =>
    intro x _
    exact ⟨rfl, fun acc => by simp [syracuseNum, syrWordNum]⟩
  | cons a rest ih =>
    intro x hw
    have ha : syracuseVal x = a := by
      have := hw 0 (by simp)
      simpa [syracuseIter_zero] using this
    have hrest : ∀ i (hi : i < rest.length),
        syracuseVal (syracuseIter i (syracuseStep x)) = rest[i] := by
      intro i hi
      have := hw (i + 1) (by simp; omega)
      simpa [syracuseIter_succ] using this
    rcases ih (syracuseStep x) hrest with ⟨hexp_r, hnum_r⟩
    have hexp_eq : ∀ t, syracuseExpSum (t + 1) x = a + syracuseExpSum t (syracuseStep x) := by
      intro t
      induction t with
      | zero => simp [syracuseExpSum, ha]
      | succ t iht =>
        conv_lhs => rw [syracuseExpSum]
        rw [iht, syracuseExpSum, syracuseIter_succ]
        omega
    have hnum_eq : ∀ t, syracuseNum (t + 1) x =
        3 ^ t + 2 ^ a * syracuseNum t (syracuseStep x) := by
      intro t
      induction t with
      | zero => simp [syracuseNum, syracuseExpSum]
      | succ t iht =>
        conv_lhs => rw [syracuseNum]
        rw [iht, hexp_eq t, syracuseNum, pow_add, pow_succ]
        ring
    refine ⟨?_, fun acc => ?_⟩
    · simp only [List.length_cons, List.sum_cons, hexp_eq, hexp_r]
    · simp only [List.length_cons, syrWordNum, hnum_eq, mul_add]
      rw [← hnum_r (acc + a), pow_add]
      ring

private theorem forbidden_asc_word {n₀ nmin nmax : ℕ}
    (hmin : ∀ j, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ nmax)
    (w : List ℕ) (hw_ne : 0 < w.length)
    (hcontra : 2 ^ w.sum * nmax ≤ 3 ^ w.length * nmin)
    (j : ℕ) (hmatch : ∀ i (hi : i < w.length), syracuseVal (syracuseIter (j + i) n₀) = w[i]) :
    False := by
  have hw' : ∀ i (hi : i < w.length), syracuseVal (syracuseIter i (syracuseIter j n₀)) = w[i] := by
    intro i hi; rw [← syracuseIter_add, add_comm]; exact hmatch i hi
  rcases syracuseExpSum_and_num_of_word w (syracuseIter j n₀) hw' with ⟨hexp, _⟩
  have haff := syracuse_affine w.length (syracuseIter j n₀)
  rw [hexp, ← syracuseIter_add] at haff
  have hnum_pos : 0 < syracuseNum w.length (syracuseIter j n₀) := syracuseNum_pos hw_ne
  have h1 : 3 ^ w.length * nmin < 2 ^ w.sum * syracuseIter (w.length + j) n₀ := by
    have := Nat.mul_le_mul_left (3 ^ w.length) (hmin j)
    omega
  have h2 : 2 ^ w.sum * syracuseIter (w.length + j) n₀ ≤ 2 ^ w.sum * nmax :=
    Nat.mul_le_mul_left _ (hmax (w.length + j))
  omega

private theorem forbidden_desc_word {n₀ nmin nmax : ℕ}
    (hmin : ∀ j, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ nmax)
    (w : List ℕ)
    (hcontra : 3 ^ w.length * nmax + syrWordNum w 0 < 2 ^ w.sum * nmin)
    (j : ℕ) (hmatch : ∀ i (hi : i < w.length), syracuseVal (syracuseIter (j + i) n₀) = w[i]) :
    False := by
  have hw' : ∀ i (hi : i < w.length), syracuseVal (syracuseIter i (syracuseIter j n₀)) = w[i] := by
    intro i hi; rw [← syracuseIter_add, add_comm]; exact hmatch i hi
  rcases syracuseExpSum_and_num_of_word w (syracuseIter j n₀) hw' with ⟨hexp, hnum⟩
  have hW : syracuseNum w.length (syracuseIter j n₀) = syrWordNum w 0 := by
    simpa using hnum 0
  have haff := syracuse_affine w.length (syracuseIter j n₀)
  rw [hexp, hW, ← syracuseIter_add] at haff
  have h1 : 2 ^ w.sum * nmin ≤ 2 ^ w.sum * syracuseIter (w.length + j) n₀ :=
    Nat.mul_le_mul_left _ (hmin (w.length + j))
  have h2 : 3 ^ w.length * syracuseIter j n₀ ≤ 3 ^ w.length * nmax :=
    Nat.mul_le_mul_left _ (hmax j)
  omega

/-- Helper: in any `{1, 2}`-cycle without `(1, 1)`, `(2, 2)` must occur at least once
(otherwise the word alternates `1, 2, 1, 2, ...`, giving `2 * S ≤ 3 * k`, contradicting `3 ^ k < 2 ^ S`). -/
private theorem exists_consec_twos_of_no_consec_ones {n₀ k : ℕ}
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2)
    (hno11 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 1)) :
    ∃ j < k, syracuseVal (syracuseIter j n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 := by
  by_contra hno22
  push Not at hno22
  have hno22_all : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2) := by
    intro j ⟨h1, h2⟩
    have hlt := Nat.mod_lt j hk
    have h1' : syracuseVal (syracuseIter (j % k) n₀) = 2 := by
      rwa [syracuseIter_mod_period_cac hcyc]
    have h2' : syracuseVal (syracuseIter (j % k + 1) n₀) = 2 := by
      have hm : (j % k + 1) % k = (j + 1) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← syracuseIter_mod_period_cac hcyc (j % k + 1), hm, syracuseIter_mod_period_cac hcyc]
      exact h2
    exact hno22 (j % k) hlt h1' h2'
  have hsum3 : ∀ j, syracuseVal (syracuseIter j n₀) + syracuseVal (syracuseIter (j + 1) n₀) = 3 := by
    intro j
    rcases h12 j with h1 | h1 <;> rcases h12 (j + 1) with h2 | h2
    · exact False.elim (hno11 j ⟨h1, h2⟩)
    · omega
    · omega
    · exact False.elim (hno22_all j ⟨h1, h2⟩)
  have h2S : 2 * syracuseExpSum k n₀ = 3 * k := by
    have hshift : ∑ j ∈ Finset.range k, syracuseVal (syracuseIter (j + 1) n₀) =
        syracuseExpSum k n₀ := by
      rw [← syracuse_cycle_rot_expSum hcyc 1, syracuseExpSum_eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← syracuseIter_add]
    have hadd : syracuseExpSum k n₀ + ∑ j ∈ Finset.range k, syracuseVal (syracuseIter (j + 1) n₀) =
        3 * k := by
      rw [syracuseExpSum_eq_sum, ← Finset.sum_add_distrib]
      have : ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) +
            syracuseVal (syracuseIter (j + 1) n₀)) = ∑ _j ∈ Finset.range k, 3 :=
        Finset.sum_congr rfl (fun j _ => hsum3 j)
      rw [this]; simp [mul_comm]
    omega
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hsq : (3 ^ k) ^ 2 < (2 ^ syracuseExpSum k n₀) ^ 2 := Nat.pow_lt_pow_left hpow (by decide)
  rw [← pow_mul, ← pow_mul, mul_comm (syracuseExpSum k n₀) 2, h2S,
      mul_comm k 2, pow_mul, pow_mul] at hsq
  have h98 : (2 ^ 3) ^ k < (3 ^ 2) ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

/-- Level-2 7-state automaton encoding `{A = [2,2,1,2,1], B = [2,2,1,2,1,2,1]}*`. -/
private def adjL2 : Fin 7 → Finset (Fin 7)
  | ⟨0, _⟩ => {⟨1, by decide⟩}
  | ⟨1, _⟩ => {⟨2, by decide⟩}
  | ⟨2, _⟩ => {⟨3, by decide⟩}
  | ⟨3, _⟩ => {⟨4, by decide⟩}
  | ⟨4, _⟩ => {⟨0, by decide⟩, ⟨5, by decide⟩}
  | ⟨5, _⟩ => {⟨6, by decide⟩}
  | ⟨6, _⟩ => {⟨0, by decide⟩}

private def symL2 : Fin 7 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 1

private noncomputable def vecL2 : Fin 7 → ℝ
  | ⟨0, _⟩ => (9 / 8 : ℝ) ^ 2
  | ⟨1, _⟩ => (9 / 8 : ℝ) ^ 3
  | ⟨2, _⟩ => (9 / 8 : ℝ) ^ 4
  | ⟨3, _⟩ => (9 / 8 : ℝ) ^ 5
  | ⟨4, _⟩ => (9 / 8 : ℝ) ^ 6
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => (9 / 8 : ℝ)

private theorem vecL2_ge_one (s : Fin 7) : 1 ≤ vecL2 s := by
  fin_cases s <;> norm_num [vecL2]

private theorem vecL2_step (s : Fin 7) :
    ∑ t ∈ adjL2 s, vecL2 t ≤ (9 / 8 : ℝ) * vecL2 s := by
  fin_cases s <;> simp [adjL2, vecL2] <;> norm_num

private theorem vecL2_sum_le : ∑ s : Fin 7, vecL2 s ≤ 11 := by
  rw [Fin.sum_univ_seven]
  norm_num [vecL2]

/-- **Level-2 Continued-Fraction Subshift Period Law (Theorem 3.2(1) — 100% Unconditional)**:
for EVERY primitive nontrivial odd Syracuse cycle with `10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k`,
`(k : ℝ) ≤ 12 * (syrCycleMin n₀ k : ℝ) ^ (Real.log (9 / 8) / Real.log 3)`
(exponent `log_3 (9 / 8) ≈ 0.107211 < 1 / 8.616`!). -/
theorem syracuse_cycle_level2_subshift_period_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k) :
    (k : ℝ) ≤ 12 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3) := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  have hnmin917 : 917505 ≤ nmin := syrCycleMin_ge_917505 hn hodd hk hcyc
  have hnmax_ge3 : 3 ≤ nmax := syrCycleMax_ge_three hn hodd hk hcyc
  have hmin_all : ∀ j, nmin ≤ syracuseIter j n₀ := fun j => by
    rw [← syracuseIter_mod_period_cac hcyc j]; exact syrCycleMin_le (Nat.mod_lt j hk)
  have hmax_all : ∀ j, syracuseIter j n₀ ≤ nmax := fun j => by
    rw [← syracuseIter_mod_period_cac hcyc j]; exact le_syrCycleMax (Nat.mod_lt j hk)
  -- Check the 5 forbidden local factors under `10 * nmax ≤ 21 * nmin` and `917505 ≤ nmin`!
  have h12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
    intro j
    have hv1 : 1 ≤ syracuseVal (syracuseIter j n₀) := syracuseVal_pos_of_odd (syracuseIter_odd hodd j)
    by_contra hnot
    have hv3 : 3 ≤ syracuseVal (syracuseIter j n₀) := by omega
    have hpow8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
    have hstep := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hstep
    have hlo := Nat.mul_le_mul hpow8 (hmin_all (j + 1))
    have hhi := hmax_all j
    omega
  have hno11 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 1) := by
    intro j ⟨h1, h2⟩
    exact forbidden_asc_word hmin_all hmax_all [1, 1] (by decide) (by norm_num; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2)
  have hno222 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 2) n₀) = 2) := by
    intro j ⟨h1, h2, h3⟩
    exact forbidden_desc_word hmin_all hmax_all [2, 2, 2]
      (by simp [syrWordNum]; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2
        · simpa using h3)
  have hno22122 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 2) n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 3) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 4) n₀) = 2) := by
    intro j ⟨h1, h2, h3, h4, h5⟩
    exact forbidden_desc_word hmin_all hmax_all [2, 2, 1, 2, 2]
      (by simp [syrWordNum]; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2
        · simpa using h3
        · simpa using h4
        · simpa using h5)
  have hno1212121 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 2) n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 3) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 4) n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 5) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 6) n₀) = 1) := by
    intro j ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact forbidden_asc_word hmin_all hmax_all [1, 2, 1, 2, 1, 2, 1] (by decide)
      (by norm_num; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2
        · simpa using h3
        · simpa using h4
        · simpa using h5
        · simpa using h6
        · simpa using h7)
  -- Rotate to an index `j₀` where `(a j₀, a (j₀ + 1)) = (2, 2)`.
  rcases exists_consec_twos_of_no_consec_ones hk hcyc h12 hno11 with ⟨j₀, hj₀, h2a, h2b⟩
  set m₀ := syracuseIter j₀ n₀
  have hm₀_odd : Odd m₀ := syracuseIter_odd hodd j₀
  have hm₀_cyc : syracuseIter k m₀ = m₀ := syracuse_cycle_rot_period hcyc j₀
  have hm₀_prim : ∀ i < k, ∀ j < k, syracuseIter i m₀ = syracuseIter j m₀ → i = j := by
    intro i hi j hj heq
    rw [← syracuseIter_add, ← syracuseIter_add] at heq
    have hmod := hprim ((i + j₀) % k) (Nat.mod_lt _ hk) ((j + j₀) % k) (Nat.mod_lt _ hk)
      (by rw [syracuseIter_mod_period_cac hcyc, syracuseIter_mod_period_cac hcyc, heq])
    have hcancel := Nat.ModEq.add_right_cancel' j₀ (hmod : Nat.ModEq k (i + j₀) (j + j₀))
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hcancel
    exact hcancel
  have hm₀_min : ∀ j < k, nmin ≤ syracuseIter j m₀ := fun j _ => by
    rw [← syracuseIter_add]; exact hmin_all (j + j₀)
  have hm₀_max : ∀ j < k, syracuseIter j m₀ ≤ nmax := fun j _ => by
    rw [← syracuseIter_add]; exact hmax_all (j + j₀)
  let a : ℕ → ℕ := fun j => syracuseVal (syracuseIter j m₀)
  have ha12 : ∀ j, a j = 1 ∨ a j = 2 := fun j => by
    dsimp only [a]; rw [← syracuseIter_add]; exact h12 (j + j₀)
  have hano11 : ∀ j, ¬ (a j = 1 ∧ a (j + 1) = 1) := fun j => by
    dsimp only [a]; rw [← syracuseIter_add, ← syracuseIter_add, show j + 1 + j₀ = (j + j₀) + 1 by omega]
    exact hno11 (j + j₀)
  have hano222 : ∀ j, ¬ (a j = 2 ∧ a (j + 1) = 2 ∧ a (j + 2) = 2) := fun j => by
    dsimp only [a]
    rw [← syracuseIter_add, ← syracuseIter_add, ← syracuseIter_add,
        show j + 1 + j₀ = (j + j₀) + 1 by omega, show j + 2 + j₀ = (j + j₀) + 2 by omega]
    exact hno222 (j + j₀)
  have hano22122 : ∀ j, ¬ (a j = 2 ∧ a (j + 1) = 2 ∧ a (j + 2) = 1 ∧
      a (j + 3) = 2 ∧ a (j + 4) = 2) := fun j => by
    dsimp only [a]
    rw [← syracuseIter_add, ← syracuseIter_add, ← syracuseIter_add,
        ← syracuseIter_add, ← syracuseIter_add,
        show j + 1 + j₀ = (j + j₀) + 1 by omega, show j + 2 + j₀ = (j + j₀) + 2 by omega,
        show j + 3 + j₀ = (j + j₀) + 3 by omega, show j + 4 + j₀ = (j + j₀) + 4 by omega]
    exact hno22122 (j + j₀)
  have hano1212121 : ∀ j, ¬ (a j = 1 ∧ a (j + 1) = 2 ∧ a (j + 2) = 1 ∧
      a (j + 3) = 2 ∧ a (j + 4) = 1 ∧ a (j + 5) = 2 ∧ a (j + 6) = 1) := fun j => by
    dsimp only [a]
    rw [← syracuseIter_add, ← syracuseIter_add, ← syracuseIter_add, ← syracuseIter_add,
        ← syracuseIter_add, ← syracuseIter_add, ← syracuseIter_add,
        show j + 1 + j₀ = (j + j₀) + 1 by omega, show j + 2 + j₀ = (j + j₀) + 2 by omega,
        show j + 3 + j₀ = (j + j₀) + 3 by omega, show j + 4 + j₀ = (j + j₀) + 4 by omega,
        show j + 5 + j₀ = (j + j₀) + 5 by omega, show j + 6 + j₀ = (j + j₀) + 6 by omega]
    exact hno1212121 (j + j₀)
  have hblock : ∀ j, a j = 2 → a (j + 1) = 2 →
      a (j + 2) = 1 ∧ a (j + 3) = 2 ∧ a (j + 4) = 1 ∧ a (j + 5) = 2 ∧
        (a (j + 6) = 2 ∨ (a (j + 6) = 1 ∧ a (j + 7) = 2 ∧ a (j + 8) = 2)) := by
    intro j hj0 hj1
    have hj2 : a (j + 2) = 1 := by
      rcases ha12 (j + 2) with h | h
      · exact h
      · exact False.elim (hano222 j ⟨hj0, hj1, h⟩)
    have hj3 : a (j + 3) = 2 := by
      rcases ha12 (j + 3) with h | h
      · exact False.elim (hano11 (j + 2) ⟨hj2, h⟩)
      · exact h
    have hj4 : a (j + 4) = 1 := by
      rcases ha12 (j + 4) with h | h
      · exact h
      · exact False.elim (hano22122 j ⟨hj0, hj1, hj2, hj3, h⟩)
    have hj5 : a (j + 5) = 2 := by
      rcases ha12 (j + 5) with h | h
      · exact False.elim (hano11 (j + 4) ⟨hj4, h⟩)
      · exact h
    refine ⟨hj2, hj3, hj4, hj5, ?_⟩
    rcases ha12 (j + 6) with hj6 | hj6
    · right
      have hj7 : a (j + 7) = 2 := by
        rcases ha12 (j + 7) with h | h
        · exact False.elim (hano11 (j + 6) ⟨hj6, h⟩)
        · exact h
      have hj8 : a (j + 8) = 2 := by
        rcases ha12 (j + 8) with h | h
        · exact False.elim (hano1212121 (j + 2) ⟨hj2, hj3, hj4, hj5, hj6, hj7, h⟩)
        · exact h
      exact ⟨hj6, hj7, hj8⟩
    · left; exact hj6
  let stepL2 : ℕ → Fin 7 → Fin 7 := fun j st =>
    match st with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => if a (j + 2) = 2 then ⟨0, by decide⟩ else ⟨5, by decide⟩
    | ⟨5, _⟩ => ⟨6, by decide⟩
    | ⟨6, _⟩ => ⟨0, by decide⟩
  let path : ℕ → Fin 7 := Nat.rec ⟨0, by decide⟩ stepL2
  let inv : ℕ → Fin 7 → Prop := fun j s =>
    match s with
    | ⟨0, _⟩ => a j = 2 ∧ a (j + 1) = 2
    | ⟨1, _⟩ => a j = 2 ∧ a (j + 1) = 1 ∧ a (j + 2) = 2 ∧ a (j + 3) = 1 ∧ a (j + 4) = 2 ∧
        (a (j + 5) = 2 ∨ (a (j + 5) = 1 ∧ a (j + 6) = 2 ∧ a (j + 7) = 2))
    | ⟨2, _⟩ => a j = 1 ∧ a (j + 1) = 2 ∧ a (j + 2) = 1 ∧ a (j + 3) = 2 ∧
        (a (j + 4) = 2 ∨ (a (j + 4) = 1 ∧ a (j + 5) = 2 ∧ a (j + 6) = 2))
    | ⟨3, _⟩ => a j = 2 ∧ a (j + 1) = 1 ∧ a (j + 2) = 2 ∧
        (a (j + 3) = 2 ∨ (a (j + 3) = 1 ∧ a (j + 4) = 2 ∧ a (j + 5) = 2))
    | ⟨4, _⟩ => a j = 1 ∧ a (j + 1) = 2 ∧
        (a (j + 2) = 2 ∨ (a (j + 2) = 1 ∧ a (j + 3) = 2 ∧ a (j + 4) = 2))
    | ⟨5, _⟩ => a j = 2 ∧ a (j + 1) = 1 ∧ a (j + 2) = 2 ∧ a (j + 3) = 2
    | ⟨6, _⟩ => a j = 1 ∧ a (j + 1) = 2 ∧ a (j + 2) = 2
  have hinv : ∀ j, inv j (path j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa [a, syracuseIter_zero] using h2a
      · simpa [a, syracuseIter_succ', show 1 + j₀ = j₀ + 1 by omega] using h2b
    | succ j ih =>
      have hnext : path (j + 1) = stepL2 j (path j) := rfl
      rw [hnext]
      rcases hst : path j with ⟨s, hs⟩
      rw [hst] at ih
      interval_cases s
      · rcases ih with ⟨h0, h1⟩
        rcases hblock j h0 h1 with ⟨h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      · exact ih.2
      · exact ih.2
      · exact ih.2
      · dsimp only [stepL2]
        rcases ih with ⟨_, h1, h2 | ⟨h2, h3, h4⟩⟩
        · simp only [h2, ↓reduceIte]; exact ⟨h1, h2⟩
        · have hne : a (j + 2) ≠ 2 := by omega
          simp only [hne, ↓reduceIte]; exact ⟨h1, h2, h3, h4⟩
      · exact ih.2
      · exact ih.2
  have hpath_adj : ∀ j, path (j + 1) ∈ adjL2 (path j) := by
    intro j
    have hnext : path (j + 1) = stepL2 j (path j) := rfl
    rw [hnext]
    rcases hst : path j with ⟨s, hs⟩
    interval_cases s <;> simp [stepL2, adjL2]
    exact em _
  have hpath_sym : ∀ j, symL2 (path j) = syracuseVal (syracuseIter j m₀) := by
    intro j
    have hi := hinv j
    rcases hst : path j with ⟨s, hs⟩
    rw [hst] at hi
    interval_cases s <;> simp [symL2] at hi ⊢ <;> exact hi.1.symm
  -- Choose `r ≥ 1` minimal with `nmax - nmin < 2 * 3 ^ r`, so `3 ^ r ≤ (3 / 2) * (nmax - nmin) ≤ (33 / 20) * nmin < 2 * nmin`.
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ nmax - nmin < 2 * 3 ^ r := by
    refine ⟨nmax, by omega, ?_⟩
    have := Nat.lt_pow_self (a := 3) (n := nmax) (by decide)
    omega
  set r := Nat.find hex_r
  have hr_spec : 1 ≤ r ∧ nmax - nmin < 2 * 3 ^ r := Nat.find_spec hex_r
  have h3r_le : (3 : ℝ) ^ r ≤ 2 * (nmin : ℝ) := by
    by_cases hr1 : r = 1
    · rw [hr1, pow_one]; exact_mod_cast (show 3 ≤ 2 * nmin by omega)
    · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
      push Not at hnot
      have hge : 2 * 3 ^ (r - 1) ≤ nmax - nmin := hnot (by omega)
      have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hnat : 3 ^ r ≤ 2 * nmin := by omega
      exact_mod_cast hnat
  have hk_le_fc := syracuse_cycle_period_le_factorCount (r := r) hm₀_odd hk hm₀_cyc hm₀_prim
    hm₀_min hm₀_max hr_spec.2
  have hfc_le := syrCycleValFactorCount_le_of_automaton (n₀ := m₀) (k := k) (r := r)
    adjL2 symL2 vecL2 (9 / 8) (by norm_num) vecL2_ge_one vecL2_step path hpath_adj hpath_sym
  have h98_eq : ((9 / 8 : ℝ) ^ r) = ((3 : ℝ) ^ r) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 8),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r), Real.log_pow]
    congr 1; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  have hpow_le : ((9 / 8 : ℝ) ^ r) ≤ (2 * (nmin : ℝ)) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3) := by
    rw [h98_eq]
    exact Real.rpow_le_rpow (by positivity) h3r_le (by
      exact div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt (Real.log_pos (by norm_num))))
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow_le
  have h2exp : (2 : ℝ) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3) ≤ 12 / 11 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog1211 : (1 / 12 : ℝ) ≤ Real.log ((12 : ℝ) / 11) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 12)
      rw [show Real.log ((11 : ℝ) / 12) = -Real.log ((12 : ℝ) / 11) by rw [← Real.log_inv]; norm_num] at h
      linarith
    have hlt : Real.log 2 * (Real.log ((9 : ℝ) / 8) / Real.log 3) ≤ Real.log ((12 : ℝ) / 11) := by
      have h1 : Real.log ((9 : ℝ) / 8) ≤ 1 / 8 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8); linarith
      have h2 : Real.log 2 * Real.log ((9 : ℝ) / 8) ≤ (693148 / 1000000 : ℝ) * (1 / 8) :=
        mul_le_mul (le_of_lt log2_lt_693148) h1 (Real.log_nonneg (by norm_num)) (by norm_num)
      have h3 : Real.log 2 * (Real.log ((9 : ℝ) / 8) / Real.log 3) ≤ (1 / 12 : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
        linarith [log3_gt_1098612]
      linarith
    have := Real.exp_le_exp.mpr hlt
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 12 / 11)] at this
  have hfinal_mul : (∑ s : Fin 7, vecL2 s) * (9 / 8 : ℝ) ^ r ≤
      11 * ((12 / 11 : ℝ) * (nmin : ℝ) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3)) := by
    have h1 := mul_le_mul_of_nonneg_right h2exp
      (Real.rpow_nonneg (Nat.cast_nonneg nmin) (Real.log ((9 : ℝ) / 8) / Real.log 3))
    exact mul_le_mul vecL2_sum_le (le_trans hpow_le h1) (by positivity) (by norm_num)
  calc
    (k : ℝ) ≤ (syrCycleValFactorCount m₀ k r : ℝ) := by exact_mod_cast hk_le_fc
    _ ≤ (∑ s : Fin 7, vecL2 s) * (9 / 8 : ℝ) ^ r := hfc_le
    _ ≤ 11 * ((12 / 11 : ℝ) * (nmin : ℝ) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3)) := hfinal_mul
    _ = 12 * (nmin : ℝ) ^ (Real.log ((9 : ℝ) / 8) / Real.log 3) := by ring

/-- Level-3 22-state automaton encoding `{BA (12), BAA (17), BAAA (22)}*`
(`B = [2,2,1,2,1,2,1]`, `A = [2,2,1,2,1]`). -/
private def adjL3 (s : Fin 22) : Finset (Fin 22) :=
  if s.1 = 11 then {⟨0, by decide⟩, ⟨12, by decide⟩}
  else if s.1 = 16 then {⟨0, by decide⟩, ⟨17, by decide⟩}
  else if s.1 = 21 then {⟨0, by decide⟩}
  else {⟨(s.1 + 1) % 22, Nat.mod_lt _ (by decide)⟩}

private def symL3 (s : Fin 22) : ℕ :=
  if s.1 = 2 ∨ s.1 = 4 ∨ s.1 = 6 ∨ s.1 = 9 ∨ s.1 = 11 ∨
     s.1 = 14 ∨ s.1 = 16 ∨ s.1 = 19 ∨ s.1 = 21 then 1 else 2

private noncomputable def vecL3 : Fin 22 → ℝ := fun s =>
  let ρ : ℝ := 107 / 100
  let v0 : ℝ := ρ ^ 12
  if s.1 = 0 then v0
  else if s.1 ≤ 11 then v0 * (ρ ^ (s.1 - 12 : ℤ) + ρ ^ (s.1 - 17 : ℤ) + ρ ^ (s.1 - 22 : ℤ))
  else if s.1 ≤ 16 then v0 * (ρ ^ (s.1 - 17 : ℤ) + ρ ^ (s.1 - 22 : ℤ))
  else v0 * ρ ^ (s.1 - 22 : ℤ)

private theorem vecL3_ge_one (s : Fin 22) : 1 ≤ vecL3 s := by
  fin_cases s <;> simp [vecL3] <;> norm_num

private theorem vecL3_step (s : Fin 22) :
    ∑ t ∈ adjL3 s, vecL3 t ≤ (107 / 100 : ℝ) * vecL3 s := by
  fin_cases s <;> simp [adjL3, vecL3] <;> norm_num

private theorem vecL3_sum_le : ∑ s : Fin 22, vecL3 s ≤ 66 := by
  rw [Fin.sum_univ_def]
  simp [List.finRange, vecL3]
  norm_num

private def isBlockA (a : ℕ → ℕ) (j : ℕ) : Prop :=
  a j = 2 ∧ a (j + 1) = 2 ∧ a (j + 2) = 1 ∧ a (j + 3) = 2 ∧
  a (j + 4) = 1 ∧ a (j + 5) = 2 ∧ a (j + 6) = 2

private def isBlockB (a : ℕ → ℕ) (j : ℕ) : Prop :=
  a j = 2 ∧ a (j + 1) = 2 ∧ a (j + 2) = 1 ∧ a (j + 3) = 2 ∧
  a (j + 4) = 1 ∧ a (j + 5) = 2 ∧ a (j + 6) = 1 ∧ a (j + 7) = 2 ∧ a (j + 8) = 2

/-- Level-3 automaton path constructor: given a sequence `a : ℕ → ℕ` starting with block `B`
whose `(2, 2)` positions satisfy the `{BA, BAA, BAAA}` transition rules, returns a valid
`adjL3` path emitting `a`. -/
private theorem level3_automaton_path (a : ℕ → ℕ)
    (hB0 : isBlockB a 0)
    (h22_dich : ∀ j, a j = 2 → a (j + 1) = 2 → isBlockA a j ∨ isBlockB a j)
    (hB_next_A : ∀ j, isBlockB a j → isBlockA a (j + 7))
    (hAAA_next_B : ∀ j, isBlockA a j → isBlockA a (j + 5) → isBlockA a (j + 10) →
      isBlockB a (j + 15)) :
    ∃ path : ℕ → Fin 22, (∀ j, path (j + 1) ∈ adjL3 (path j)) ∧ (∀ j, symL3 (path j) = a j) := by
  let stepL3 : ℕ → Fin 22 → Fin 22 := fun j st =>
    if st.1 = 11 then (if a (j + 7) = 1 then ⟨0, by decide⟩ else ⟨12, by decide⟩)
    else if st.1 = 16 then (if a (j + 7) = 1 then ⟨0, by decide⟩ else ⟨17, by decide⟩)
    else if st.1 = 21 then ⟨0, by decide⟩
    else ⟨(st.1 + 1) % 22, Nat.mod_lt _ (by decide)⟩
  let path : ℕ → Fin 22 := Nat.rec ⟨0, by decide⟩ stepL3
  let inv3 : ℕ → Fin 22 → Prop := fun j s =>
    s.1 ≤ j ∧ isBlockB a (j - s.1) ∧
    (12 ≤ s.1 → isBlockA a (j - s.1 + 12)) ∧
    (17 ≤ s.1 → isBlockA a (j - s.1 + 17))
  have hinv3 : ∀ j, inv3 j (path j) := by
    intro j
    induction j with
    | zero =>
      have hp0 : path 0 = ⟨0, by decide⟩ := rfl
      rw [hp0]
      dsimp only [inv3]
      refine ⟨le_rfl, by simpa using hB0, fun h => by omega, fun h => by omega⟩
    | succ j ih =>
      have hnext : path (j + 1) = stepL3 j (path j) := rfl
      rw [hnext]
      rcases hst : path j with ⟨s, hs⟩
      rw [hst] at ih
      dsimp only [inv3] at ih
      rcases ih with ⟨hs_le, hB_anc, hA12, hA17⟩
      by_cases h11 : s = 11
      · subst h11
        have hA7 := hB_next_A (j - 11) hB_anc
        have h22_12 : a (j + 1) = 2 ∧ a (j + 1 + 1) = 2 := by
          have h1 : j - 11 + 7 + 5 = j + 1 := by omega
          have h2 : j - 11 + 7 + 6 = j + 1 + 1 := by omega
          exact ⟨h1 ▸ hA7.2.2.2.2.2.1, h2 ▸ hA7.2.2.2.2.2.2⟩
        dsimp only [stepL3]
        simp only [↓reduceIte]
        rcases h22_dich (j + 1) h22_12.1 h22_12.2 with hAnext | hBnext
        · have hne1 : a (j + 7) ≠ 1 := by
            rw [show j + 7 = j + 1 + 6 by omega, hAnext.2.2.2.2.2.2]; omega
          simp only [hne1, ↓reduceIte, inv3]
          refine ⟨by omega, ?_, ?_, fun h => by omega⟩
          · rwa [show j + 1 - 12 = j - 11 by omega]
          · intro _; rwa [show j + 1 - 12 + 12 = j + 1 by omega]
        · have heq1 : a (j + 7) = 1 := by
            rw [show j + 7 = j + 1 + 6 by omega]; exact hBnext.2.2.2.2.2.2.1
          simp only [heq1, ↓reduceIte, inv3]
          exact ⟨by omega, by simpa using hBnext, fun h => by omega, fun h => by omega⟩
      · by_cases h16 : s = 16
        · subst h16
          have hA12' := hA12 (by omega)
          have h22_17 : a (j + 1) = 2 ∧ a (j + 1 + 1) = 2 := by
            have h1 : j - 16 + 12 + 5 = j + 1 := by omega
            have h2 : j - 16 + 12 + 6 = j + 1 + 1 := by omega
            exact ⟨h1 ▸ hA12'.2.2.2.2.2.1, h2 ▸ hA12'.2.2.2.2.2.2⟩
          dsimp only [stepL3]
          simp only [show (16 : ℕ) ≠ 11 by decide, ↓reduceIte]
          rcases h22_dich (j + 1) h22_17.1 h22_17.2 with hAnext | hBnext
          · have hne1 : a (j + 7) ≠ 1 := by
              rw [show j + 7 = j + 1 + 6 by omega, hAnext.2.2.2.2.2.2]; omega
            simp only [hne1, ↓reduceIte, inv3]
            refine ⟨by omega, ?_, ?_, ?_⟩
            · rwa [show j + 1 - 17 = j - 16 by omega]
            · intro _; rwa [show j + 1 - 17 = j - 16 by omega]
            · intro _; rwa [show j + 1 - 17 + 17 = j + 1 by omega]
          · have heq1 : a (j + 7) = 1 := by
              rw [show j + 7 = j + 1 + 6 by omega]; exact hBnext.2.2.2.2.2.2.1
            simp only [heq1, ↓reduceIte, inv3]
            exact ⟨by omega, by simpa using hBnext, fun h => by omega, fun h => by omega⟩
        · by_cases h21 : s = 21
          · subst h21
            have hA7 := hB_next_A (j - 21) hB_anc
            have hA12' := hA12 (by omega)
            have hA17' := hA17 (by omega)
            have hBnext := hAAA_next_B (j - 21 + 7) hA7
              (by rwa [show j - 21 + 7 + 5 = j - 21 + 12 by omega])
              (by rwa [show j - 21 + 7 + 10 = j - 21 + 17 by omega])
            rw [show j - 21 + 7 + 15 = j + 1 by omega] at hBnext
            dsimp only [stepL3]
            simp only [show (21 : ℕ) ≠ 11 by decide, show (21 : ℕ) ≠ 16 by decide, ↓reduceIte, inv3]
            exact ⟨by omega, by simpa using hBnext, fun h => by omega, fun h => by omega⟩
          · have hstep_eq : stepL3 j ⟨s, hs⟩ = ⟨s + 1, by omega⟩ := by
              dsimp only [stepL3]
              simp only [h11, h16, h21, ↓reduceIte, Fin.mk.injEq]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hstep_eq]
            dsimp only [inv3]
            refine ⟨by omega, ?_, ?_, ?_⟩
            · rwa [show j + 1 - (s + 1) = j - s by omega]
            · intro h12'
              have h12s : 12 ≤ s := by omega
              rw [show j + 1 - (s + 1) = j - s by omega]; exact hA12 h12s
            · intro h17'
              have h17s : 17 ≤ s := by omega
              rw [show j + 1 - (s + 1) = j - s by omega]; exact hA17 h17s
  refine ⟨path, ?_, ?_⟩
  · intro j
    have hnext : path (j + 1) = stepL3 j (path j) := rfl
    rw [hnext]
    rcases hst : path j with ⟨s, hs⟩
    by_cases h11 : s = 11
    · subst h11; simp only [stepL3, adjL3, ↓reduceIte]; by_cases ha7 : a (j + 7) = 1 <;> simp [ha7]
    · by_cases h16 : s = 16
      · subst h16; simp only [stepL3, adjL3, show (16 : ℕ) ≠ 11 by decide, ↓reduceIte]
        by_cases ha7 : a (j + 7) = 1 <;> simp [ha7]
      · by_cases h21 : s = 21
        · subst h21; simp [stepL3, adjL3]
        · simp [stepL3, adjL3, h11, h16, h21]
  · intro j
    rcases hinv3 j with ⟨hs_le, hB_anc, hA12, hA17⟩
    rcases hst : path j with ⟨s, hs⟩
    rw [hst] at hs_le hB_anc hA12 hA17
    dsimp only at hs_le hB_anc hA12 hA17
    have hA7 := hB_next_A (j - s) hB_anc
    interval_cases s
    · rw [show j = j - 0 by omega]; exact hB_anc.1.symm
    · rw [show j = j - 1 + 1 by omega]; exact hB_anc.2.1.symm
    · rw [show j = j - 2 + 2 by omega]; exact hB_anc.2.2.1.symm
    · rw [show j = j - 3 + 3 by omega]; exact hB_anc.2.2.2.1.symm
    · rw [show j = j - 4 + 4 by omega]; exact hB_anc.2.2.2.2.1.symm
    · rw [show j = j - 5 + 5 by omega]; exact hB_anc.2.2.2.2.2.1.symm
    · rw [show j = j - 6 + 6 by omega]; exact hB_anc.2.2.2.2.2.2.1.symm
    · rw [show j = j - 7 + 7 by omega]; exact hA7.1.symm
    · rw [show j = j - 8 + 7 + 1 by omega]; exact hA7.2.1.symm
    · rw [show j = j - 9 + 7 + 2 by omega]; exact hA7.2.2.1.symm
    · rw [show j = j - 10 + 7 + 3 by omega]; exact hA7.2.2.2.1.symm
    · rw [show j = j - 11 + 7 + 4 by omega]; exact hA7.2.2.2.2.1.symm
    · rw [show j = j - 12 + 12 by omega]; exact (hA12 (by omega)).1.symm
    · rw [show j = j - 13 + 12 + 1 by omega]; exact (hA12 (by omega)).2.1.symm
    · rw [show j = j - 14 + 12 + 2 by omega]; exact (hA12 (by omega)).2.2.1.symm
    · rw [show j = j - 15 + 12 + 3 by omega]; exact (hA12 (by omega)).2.2.2.1.symm
    · rw [show j = j - 16 + 12 + 4 by omega]; exact (hA12 (by omega)).2.2.2.2.1.symm
    · rw [show j = j - 17 + 17 by omega]; exact (hA17 (by omega)).1.symm
    · rw [show j = j - 18 + 17 + 1 by omega]; exact (hA17 (by omega)).2.1.symm
    · rw [show j = j - 19 + 17 + 2 by omega]; exact (hA17 (by omega)).2.2.1.symm
    · rw [show j = j - 20 + 17 + 3 by omega]; exact (hA17 (by omega)).2.2.2.1.symm
    · rw [show j = j - 21 + 17 + 4 by omega]; exact (hA17 (by omega)).2.2.2.2.1.symm

/-- **Level-3 Continued-Fraction Subshift Period Law (Theorem 3.2(2) — 100% Unconditional)**:
for EVERY primitive nontrivial odd Syracuse cycle with `50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k`
(`n_max ≤ 2.02 * n_min`),
`(k : ℝ) ≤ 70 * (syrCycleMin n₀ k : ℝ) ^ (Real.log (107 / 100) / Real.log 3)`
(exponent `log_3 (107 / 100) ≈ 0.061586 < 1 / 15 = 0.066667`!). -/
theorem syracuse_cycle_level3_subshift_period_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k) :
    (k : ℝ) ≤ 70 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  have hnmin917 : 917505 ≤ nmin := syrCycleMin_ge_917505 hn hodd hk hcyc
  have hnmax_ge3 : 3 ≤ nmax := syrCycleMax_ge_three hn hodd hk hcyc
  have hmin_all : ∀ j, nmin ≤ syracuseIter j n₀ := fun j => by
    rw [← syracuseIter_mod_period_cac hcyc j]; exact syrCycleMin_le (Nat.mod_lt j hk)
  have hmax_all : ∀ j, syracuseIter j n₀ ≤ nmax := fun j => by
    rw [← syracuseIter_mod_period_cac hcyc j]; exact le_syrCycleMax (Nat.mod_lt j hk)
  have hamp21 : 10 * nmax ≤ 21 * nmin := by omega
  -- Level-2 forbidden words (`a ≥ 3`, `11`, `222`, `22122`, `1212121`):
  have h12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
    intro j
    have hv1 : 1 ≤ syracuseVal (syracuseIter j n₀) := syracuseVal_pos_of_odd (syracuseIter_odd hodd j)
    by_contra hnot
    have hv3 : 3 ≤ syracuseVal (syracuseIter j n₀) := by omega
    have hpow8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
    have hstep := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hstep
    have hlo := Nat.mul_le_mul hpow8 (hmin_all (j + 1))
    have hhi := hmax_all j
    omega
  have hno11 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 1) := by
    intro j ⟨h1, h2⟩
    exact forbidden_asc_word hmin_all hmax_all [1, 1] (by decide) (by norm_num; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2)
  have hno222 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 2) n₀) = 2) := by
    intro j ⟨h1, h2, h3⟩
    exact forbidden_desc_word hmin_all hmax_all [2, 2, 2]
      (by simp [syrWordNum]; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2
        · simpa using h3)
  have hno22122 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 2) n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 3) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 4) n₀) = 2) := by
    intro j ⟨h1, h2, h3, h4, h5⟩
    exact forbidden_desc_word hmin_all hmax_all [2, 2, 1, 2, 2]
      (by simp [syrWordNum]; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2
        · simpa using h3
        · simpa using h4
        · simpa using h5)
  have hno1212121 : ∀ j, ¬ (syracuseVal (syracuseIter j n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 2) n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 3) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 4) n₀) = 1 ∧
      syracuseVal (syracuseIter (j + 5) n₀) = 2 ∧
      syracuseVal (syracuseIter (j + 6) n₀) = 1) := by
    intro j ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact forbidden_asc_word hmin_all hmax_all [1, 2, 1, 2, 1, 2, 1] (by decide)
      (by norm_num; omega) j
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using h1
        · simpa using h2
        · simpa using h3
        · simpa using h4
        · simpa using h5
        · simpa using h6
        · simpa using h7)
  have hnoBB : ∀ j,
      (∀ i (hi : i < 12), syracuseVal (syracuseIter (j + i) n₀) =
        ([1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1] : List ℕ)[i]) → False := by
    intro j hm
    exact forbidden_asc_word hmin_all hmax_all
      [1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1] (by decide) (by norm_num; omega) j hm
  have hnoAAAA : ∀ j,
      (∀ i (hi : i < 17), syracuseVal (syracuseIter (j + i) n₀) =
        ([2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2] : List ℕ)[i]) → False := by
    intro j hm
    have hW : syrWordNum [2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 0 = 1053833821 := rfl
    exact forbidden_desc_word hmin_all hmax_all
      [2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
      (by rw [hW]; norm_num; omega) j hm
  let a0 : ℕ → ℕ := fun j => syracuseVal (syracuseIter j n₀)
  have h22_dich0 : ∀ j, a0 j = 2 → a0 (j + 1) = 2 → isBlockA a0 j ∨ isBlockB a0 j := by
    intro j h0 h1
    have h2 : a0 (j + 2) = 1 := by
      rcases h12 (j + 2) with h | h
      · exact h
      · exact False.elim (hno222 j ⟨h0, h1, h⟩)
    have h3 : a0 (j + 3) = 2 := by
      rcases h12 (j + 3) with h | h
      · exact False.elim (hno11 (j + 2) ⟨h2, h⟩)
      · exact h
    have h4 : a0 (j + 4) = 1 := by
      rcases h12 (j + 4) with h | h
      · exact h
      · exact False.elim (hno22122 j ⟨h0, h1, h2, h3, h⟩)
    have h5 : a0 (j + 5) = 2 := by
      rcases h12 (j + 5) with h | h
      · exact False.elim (hno11 (j + 4) ⟨h4, h⟩)
      · exact h
    rcases h12 (j + 6) with h6 | h6
    · right
      have h7 : a0 (j + 7) = 2 := by
        rcases h12 (j + 7) with h | h
        · exact False.elim (hno11 (j + 6) ⟨h6, h⟩)
        · exact h
      have h8 : a0 (j + 8) = 2 := by
        rcases h12 (j + 8) with h | h
        · exact False.elim (hno1212121 (j + 2) ⟨h2, h3, h4, h5, h6, h7, h⟩)
        · exact h
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · left; exact ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hB_next_A0 : ∀ j, isBlockB a0 j → isBlockA a0 (j + 7) := by
    intro j ⟨_, _, h2, h3, h4, h5, h6, h7, h8⟩
    rcases h22_dich0 (j + 7) h7 h8 with hA | hB
    · exact hA
    · exfalso
      rcases hB with ⟨b0, b1, b2, b3, b4, b5, b6, _, _⟩
      apply hnoBB (j + 2)
      intro i hi
      interval_cases i
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact b0
      · exact b1
      · exact b2
      · exact b3
      · exact b4
      · exact b5
      · exact b6
  have hAAA_next_B0 : ∀ j, isBlockA a0 j → isBlockA a0 (j + 5) → isBlockA a0 (j + 10) →
      isBlockB a0 (j + 15) := by
    intro j hA1 hA2 hA3
    rcases hA1 with ⟨a_0, a_1, a_2, a_3, a_4, _, _⟩
    rcases hA2 with ⟨b0, b1, b2, b3, b4, _, _⟩
    rcases hA3 with ⟨c0, c1, c2, c3, c4, c5, c6⟩
    rcases h22_dich0 (j + 15) c5 c6 with _hA4 | hB4
    · exfalso
      apply hnoAAAA j
      intro i hi
      interval_cases i
      · exact a_0
      · exact a_1
      · exact a_2
      · exact a_3
      · exact a_4
      · exact b0
      · exact b1
      · exact b2
      · exact b3
      · exact b4
      · exact c0
      · exact c1
      · exact c2
      · exact c3
      · exact c4
      · exact c5
      · exact c6
    · exact hB4
  have hex_B : ∃ jB : ℕ, isBlockB a0 jB := by
    rcases exists_consec_twos_of_no_consec_ones hk hcyc h12 hno11 with ⟨j₀, _, h0, h1⟩
    rcases h22_dich0 j₀ h0 h1 with hA0 | hB0
    · rcases h22_dich0 (j₀ + 5) hA0.2.2.2.2.2.1 hA0.2.2.2.2.2.2 with hA1 | hB1
      · rcases h22_dich0 (j₀ + 10) hA1.2.2.2.2.2.1 hA1.2.2.2.2.2.2 with hA2 | hB2
        · exact ⟨j₀ + 15, hAAA_next_B0 j₀ hA0 hA1 hA2⟩
        · exact ⟨j₀ + 10, hB2⟩
      · exact ⟨j₀ + 5, hB1⟩
    · exact ⟨j₀, hB0⟩
  rcases hex_B with ⟨jB, hjB⟩
  set m₀ := syracuseIter jB n₀
  have hm₀_odd : Odd m₀ := syracuseIter_odd hodd jB
  have hm₀_cyc : syracuseIter k m₀ = m₀ := syracuse_cycle_rot_period hcyc jB
  have hm₀_prim : ∀ i < k, ∀ j < k, syracuseIter i m₀ = syracuseIter j m₀ → i = j := by
    intro i hi j hj heq
    rw [← syracuseIter_add, ← syracuseIter_add] at heq
    have hmod := hprim ((i + jB) % k) (Nat.mod_lt _ hk) ((j + jB) % k) (Nat.mod_lt _ hk)
      (by rw [syracuseIter_mod_period_cac hcyc, syracuseIter_mod_period_cac hcyc, heq])
    have hcancel := Nat.ModEq.add_right_cancel' jB (hmod : Nat.ModEq k (i + jB) (j + jB))
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hcancel
    exact hcancel
  have hm₀_min : ∀ j < k, nmin ≤ syracuseIter j m₀ := fun j _ => by
    rw [← syracuseIter_add]; exact hmin_all (j + jB)
  have hm₀_max : ∀ j < k, syracuseIter j m₀ ≤ nmax := fun j _ => by
    rw [← syracuseIter_add]; exact hmax_all (j + jB)
  let a : ℕ → ℕ := fun j => syracuseVal (syracuseIter j m₀)
  have ha_eq : ∀ j, a j = a0 (jB + j) := fun j => by
    dsimp only [a, a0]; rw [← syracuseIter_add, add_comm]
  have hA_shift : ∀ j, isBlockA a j ↔ isBlockA a0 (jB + j) := by
    intro j; simp [isBlockA, ha_eq, Nat.add_assoc]
  have hB_shift : ∀ j, isBlockB a j ↔ isBlockB a0 (jB + j) := by
    intro j; simp [isBlockB, ha_eq, Nat.add_assoc]
  obtain ⟨path, hpath_adj, hpath_sym⟩ := level3_automaton_path a
    ((hB_shift 0).mpr (by simpa using hjB))
    (fun j h0 h1 => by
      rw [hA_shift, hB_shift]
      apply h22_dich0 (jB + j) (ha_eq j ▸ h0)
      rw [Nat.add_assoc]; exact ha_eq (j + 1) ▸ h1)
    (fun j hB => by
      rw [hA_shift, ← Nat.add_assoc]
      exact hB_next_A0 (jB + j) ((hB_shift j).mp hB))
    (fun j h1 h2 h3 => by
      rw [hB_shift, ← Nat.add_assoc]
      exact hAAA_next_B0 (jB + j) ((hA_shift j).mp h1)
        (by rw [Nat.add_assoc]; exact (hA_shift (j + 5)).mp h2)
        (by rw [Nat.add_assoc]; exact (hA_shift (j + 10)).mp h3))
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ nmax - nmin < 2 * 3 ^ r := by
    refine ⟨nmax, by omega, ?_⟩
    have := Nat.lt_pow_self (a := 3) (n := nmax) (by decide)
    omega
  set r := Nat.find hex_r
  have hr_spec : 1 ≤ r ∧ nmax - nmin < 2 * 3 ^ r := Nat.find_spec hex_r
  have h3r_le : (3 : ℝ) ^ r ≤ 2 * (nmin : ℝ) := by
    by_cases hr1 : r = 1
    · rw [hr1, pow_one]; exact_mod_cast (show 3 ≤ 2 * nmin by omega)
    · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
      push Not at hnot
      have hge : 2 * 3 ^ (r - 1) ≤ nmax - nmin := hnot (by omega)
      have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hnat : 3 ^ r ≤ 2 * nmin := by omega
      exact_mod_cast hnat
  have hk_le_fc := syracuse_cycle_period_le_factorCount (r := r) hm₀_odd hk hm₀_cyc hm₀_prim
    hm₀_min hm₀_max hr_spec.2
  have hfc_le := syrCycleValFactorCount_le_of_automaton (n₀ := m₀) (k := k) (r := r)
    adjL3 symL3 vecL3 (107 / 100) (by norm_num) vecL3_ge_one vecL3_step path hpath_adj hpath_sym
  have h107_eq : ((107 / 100 : ℝ) ^ r) = ((3 : ℝ) ^ r) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 107 / 100),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r), Real.log_pow]
    congr 1; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  have hpow_le : ((107 / 100 : ℝ) ^ r) ≤ (2 * (nmin : ℝ)) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by
    rw [h107_eq]
    exact Real.rpow_le_rpow (by positivity) h3r_le (by
      exact div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt (Real.log_pos (by norm_num))))
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow_le
  have h2exp : (2 : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) ≤ 70 / 66 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog7066 : (4 / 70 : ℝ) ≤ Real.log ((70 : ℝ) / 66) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 66 / 70)
      rw [show Real.log ((66 : ℝ) / 70) = -Real.log ((70 : ℝ) / 66) by rw [← Real.log_inv]; norm_num] at h
      linarith
    have hlt : Real.log 2 * (Real.log ((107 : ℝ) / 100) / Real.log 3) ≤ Real.log ((70 : ℝ) / 66) := by
      have h1 : Real.log ((107 : ℝ) / 100) ≤ 7 / 100 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 107 / 100); linarith
      have h2 : Real.log 2 * Real.log ((107 : ℝ) / 100) ≤ (693148 / 1000000 : ℝ) * (7 / 100) :=
        mul_le_mul (le_of_lt log2_lt_693148) h1 (Real.log_nonneg (by norm_num)) (by norm_num)
      have h3 : Real.log 2 * (Real.log ((107 : ℝ) / 100) / Real.log 3) ≤ (4 / 70 : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
        linarith [log3_gt_1098612]
      linarith
    have := Real.exp_le_exp.mpr hlt
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 70 / 66)] at this
  have hfinal_mul : (∑ s : Fin 22, vecL3 s) * (107 / 100 : ℝ) ^ r ≤
      66 * ((70 / 66 : ℝ) * (nmin : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3)) := by
    have h1 := mul_le_mul_of_nonneg_right h2exp
      (Real.rpow_nonneg (Nat.cast_nonneg nmin) (Real.log ((107 : ℝ) / 100) / Real.log 3))
    exact mul_le_mul vecL3_sum_le (le_trans hpow_le h1) (by positivity) (by norm_num)
  calc
    (k : ℝ) ≤ (syrCycleValFactorCount m₀ k r : ℝ) := by exact_mod_cast hk_le_fc
    _ ≤ (∑ s : Fin 22, vecL3 s) * (107 / 100 : ℝ) ^ r := hfc_le
    _ ≤ 66 * ((70 / 66 : ℝ) * (nmin : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3)) := hfinal_mul
    _ = 70 * (nmin : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by ring

/-- **Conditional Effective Finiteness Above Amplitude `2` (`n_max ≤ 2.02 * n_min`) Under `RhinLogBoundNat` (Theorem 3.2(2))**:
assuming explicit parameter `hRhin : RhinLogBoundNat`, there is an explicit upper bound `K`
on the period `k` (and on `syrCycleMin`) of EVERY primitive nontrivial odd Syracuse cycle
of arbitrary wave count `m` with `50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k`! -/
theorem syracuse_cycle_level3_finite_of_rhin (hRhin : RhinLogBoundNat) :
    ∃ K : ℕ, ∀ n₀ k : ℕ, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k → k ≤ K := by
  -- From `hRhin` (`3^k < 500 * k^14 * (2^S - 3^k)`) and `syracuse_cycle_min_lt`:
  -- `(nmin : ℝ) ≤ 500 * k ^ 15`, while Level-3 gives `(k : ℝ) ≤ 70 * nmin ^ η` with `15 * η < 0.96 < 1`!
  -- Hence `nmin ^ (1 / 25) ≤ 500 * 70 ^ 15`, bounding `nmin` and therefore `k`!
  set η : ℝ := Real.log ((107 : ℝ) / 100) / Real.log 3
  have hη_pos : 0 < η := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have h15η_lt : 15 * η < (24 / 25 : ℝ) := by
    dsimp only [η]
    have hlog107 : Real.log ((107 : ℝ) / 100) ≤ 7 / 100 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 107 / 100); linarith
    rw [mul_div_assoc', div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
    linarith [log3_gt_1098612]
  set M_cap : ℝ := (500 * (70 : ℝ) ^ 15) ^ (25 : ℕ)
  set K_cap : ℕ := ⌈70 * M_cap ^ η⌉₊ + 1
  refine ⟨K_cap, fun n₀ k hn hodd hk hcyc hprim hamp => ?_⟩
  set nmin := syrCycleMin n₀ k
  have hnmin917 : 917505 ≤ nmin := syrCycleMin_ge_917505 hn hodd hk hcyc
  have hk2966 : 2966 ≤ k := by
    by_contra hlt
    have := no_nontrivial_syracuse_cycle_lt_2966 (by omega) hodd hk (by omega) hcyc
    omega
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  -- From `hRhin k S`: `3 ^ k < 500 * k ^ 14 * (2 ^ S - 3 ^ k)`.
  have hr := hRhin k (syracuseExpSum k n₀) (by omega) hpow
  -- From `syracuse_cycle_log_gap_lt_k_div_three_min`: `2 ^ S / 3 ^ k - 1 < ...`
  -- Easier: use `2^S - 3^k / 3^k = exp(Λ) - 1 ≤ 2 * Λ < k / nmin` (for `Λ < 1/2`, which holds since `k / (3 * nmin) < 1/2` via Level 3!).
  have hL3 := syracuse_cycle_level3_subshift_period_le hn hodd hk hcyc hprim hamp
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  -- Wait: since `nmin ≥ 917505`, check `k ≤ 70 * nmin^η < nmin` directly!
  have hnmin_gt1 : (1 : ℝ) < (nmin : ℝ) := by exact_mod_cast (show 1 < nmin by omega)
  have hη_lt1 : η < 1 := by linarith
  -- Actually `k / (3 * nmin) < 1 / 2`: `70 * nmin^η < (3 / 2) * nmin` since `η < 1/10` and `nmin ≥ 917505 > 70^2`!
  have hk_lt_nmin : (k : ℝ) < (nmin : ℝ) := by
    have hη_lt_half : η ≤ 1 / 2 := by linarith
    have hsqrt : (nmin : ℝ) ^ η ≤ (nmin : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hnmin_gt1) hη_lt_half
    have h70 : 70 * (nmin : ℝ) ^ (1 / 2 : ℝ) < (nmin : ℝ) := by
      have hsq : (70 * (nmin : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (nmin : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by positivity)]
        norm_num
        have h917R : (917505 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hnmin917
        nlinarith
      nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (nmin : ℝ)) (1 / 2 : ℝ)]
    linarith
  have hΛ_lt_half : (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < 1 / 2 := by
    have : (k : ℝ) / (3 * (nmin : ℝ)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  -- For `0 < u < 1/2`, `exp u - 1 ≤ 2 * u` (since `exp u ≤ 1 / (1 - u) = 1 + u / (1 - u) ≤ 1 + 2 * u`!).
  have hexp_sub : (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k - 1 < (k : ℝ) / (nmin : ℝ) := by
    set u := (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
    have hu_pos : 0 < u := real_log_sub_pos_of_pow_lt hpow
    have hexp_eq : Real.exp u = (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k := by
      dsimp only [u]
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have h1mu : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u); linarith
    have hexp_le : Real.exp u ≤ 1 / (1 - u) := by
      rw [le_div_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left h1mu (le_of_lt (Real.exp_pos u))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      exact hmul
    have h2u : 1 / (1 - u) - 1 ≤ 2 * u := by
      have hrew : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [ne_of_gt (by linarith : 0 < 1 - u)]; ring
      rw [hrew, div_le_iff₀ (by linarith)]
      nlinarith
    rw [← hexp_eq]
    have h3 : 2 * ((k : ℝ) / (3 * (nmin : ℝ))) < (k : ℝ) / (nmin : ℝ) := by
      have hkn_pos : (0 : ℝ) < (k : ℝ) / (nmin : ℝ) := by positivity
      have : 2 * ((k : ℝ) / (3 * (nmin : ℝ))) = (2 / 3 : ℝ) * ((k : ℝ) / (nmin : ℝ)) := by ring
      linarith
    linarith
  -- Combine with `hRhin`: `1 / (500 * k ^ 14) < (2^S - 3^k) / 3^k < k / nmin`, so `nmin < 500 * k ^ 15`!
  have hnmin_le_500k15 : (nmin : ℝ) ≤ 500 * (k : ℝ) ^ 15 := by
    have hrR : (3 : ℝ) ^ k < 500 * (k : ℝ) ^ 14 * ((2 : ℝ) ^ syracuseExpSum k n₀ - (3 : ℝ) ^ k) := by
      have hsub : ((2 ^ syracuseExpSum k n₀ - 3 ^ k : ℕ) : ℝ) =
          (2 : ℝ) ^ syracuseExpSum k n₀ - (3 : ℝ) ^ k := by
        rw [Nat.cast_sub (le_of_lt hpow)]; push_cast; rfl
      rw [← hsub]
      exact_mod_cast hr
    have hdiv_gt : 1 / (500 * (k : ℝ) ^ 14) < (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k - 1 := by
      have hrew : (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k - 1 =
          ((2 : ℝ) ^ syracuseExpSum k n₀ - (3 : ℝ) ^ k) / (3 : ℝ) ^ k := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (3 : ℝ) ^ k)]
      rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlt : 1 / (500 * (k : ℝ) ^ 14) < (k : ℝ) / (nmin : ℝ) := lt_trans hdiv_gt hexp_sub
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    have : (k : ℝ) * (500 * (k : ℝ) ^ 14) = 500 * (k : ℝ) ^ 15 := by ring
    linarith
  -- Plug `k ≤ 70 * nmin^η` into `nmin ≤ 500 * k^15`: `nmin ≤ (500 * 70^15) * nmin^(24/25)` → `nmin ≤ M_cap`!
  have hnmin_le_M : (nmin : ℝ) ≤ M_cap := by
    have hk15 : (k : ℝ) ^ 15 ≤ (70 : ℝ) ^ 15 * (nmin : ℝ) ^ (15 * η) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hL3 15
      rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ η) 15, ← Real.rpow_mul (by positivity)] at h1
      simpa [mul_comm] using h1
    have h24 : (nmin : ℝ) ^ (15 * η) ≤ (nmin : ℝ) ^ ((24 : ℝ) / 25) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hnmin_gt1) (le_of_lt h15η_lt)
    have hcomb : (nmin : ℝ) ≤ (500 * (70 : ℝ) ^ 15) * (nmin : ℝ) ^ ((24 : ℝ) / 25) := by
      have h1 : 500 * (k : ℝ) ^ 15 ≤ 500 * ((70 : ℝ) ^ 15 * (nmin : ℝ) ^ (15 * η)) :=
        mul_le_mul_of_nonneg_left hk15 (by norm_num)
      have h2 : 500 * ((70 : ℝ) ^ 15 * (nmin : ℝ) ^ (15 * η)) ≤
          (500 * (70 : ℝ) ^ 15) * (nmin : ℝ) ^ ((24 : ℝ) / 25) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left h24 (by positivity)
      linarith
    have h125 : (nmin : ℝ) ^ ((1 : ℝ) / 25) ≤ 500 * (70 : ℝ) ^ 15 := by
      have hmul_eq : (nmin : ℝ) ^ ((1 : ℝ) / 25) * (nmin : ℝ) ^ ((24 : ℝ) / 25) = (nmin : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      have hpos24 : (0 : ℝ) < (nmin : ℝ) ^ ((24 : ℝ) / 25) := by positivity
      exact le_of_mul_le_mul_right (hmul_eq.symm ▸ hcomb) hpos24
    have hpow25 := pow_le_pow_left₀ (by positivity) h125 25
    rw [← Real.rpow_natCast ((nmin : ℝ) ^ ((1 : ℝ) / 25)) 25, ← Real.rpow_mul (by positivity)] at hpow25
    have hexp1 : ((1 : ℝ) / 25) * (25 : ℕ) = 1 := by norm_num
    rw [hexp1, Real.rpow_one] at hpow25
    exact hpow25
  have hk_le_M : (k : ℝ) ≤ 70 * M_cap ^ η := by
    have h1 := Real.rpow_le_rpow (by positivity) hnmin_le_M (le_of_lt hη_pos)
    linarith
  have hk_lt_K : (k : ℝ) < (K_cap : ℝ) := by
    have h1 : 70 * M_cap ^ η ≤ (⌈70 * M_cap ^ η⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt_K)

end EndpointEntropyAndCFSubshifts

end

