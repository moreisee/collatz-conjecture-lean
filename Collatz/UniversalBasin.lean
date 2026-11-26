module

public import Collatz.KrasikovCert
public import Collatz.TaoDivergence
public import Collatz.Terras

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Cycle-Free Basin Bounds, Terras–Chernoff Power Saving, and New Obstructions

This module formalizes four unconditional Phase 7 descent and reachability theorems directly on
top of our existing library (`Collatz.KrasikovCert`, `Collatz.TaoDivergence`, `Collatz.Terras`):

1. **Universal Cycle-Free Basin Theorem & Four Zero-One Power-Law Dichotomies (`γ = 213/250 = 0.852`)**:
   - Generalizing Engine B (`Collatz.KrasikovLagarias` §7) from `ReachesOne` to `CycleFree a`
     (`∀ j ≥ 1, compIter j a ≠ a`) reuses `cert12` with zero extra certificates to prove that
     EVERY cycle-free seed `a ≥ 5` with `a % 3 = 2` has backward tree count
     `≥ (4000 / (4 * 582404)) * (X / a)^(213/250)` for all `X ≥ a`.
   - Seed extraction (`4^t * a > max C` for cycles) yields four unconditional zero-one laws:
     each failure predicate `P ∈ {¬ ReachesOne, DivergentOrbit, ReachesNontrivialCycle,
     OscillatingUnboundedOrbit}` is either empty on positive integers or has count `≥ c * X^(213/250)`
     for all sufficiently large `X`.

2. **Quantitative Terras–Chernoff Power-Saving Bound on Minimal Orbit Seeds (`≤ 5 * X^(19/20)`)**:
   - Sharp affine constant bound `compConst k n ≤ 2^(k - compOddCount k n) * 3^(compOddCount k n)`.
   - Pure-algebraic `θ = 1/2` binomial Chernoff bound and exact integer check `(4 + 2√3)^10 < 2^29`.
   - Proves `∀ X ≥ 1, card {n ∈ [1, X] | IsMinimalOnOrbit n} ≤ 5 * X^(19/20)`, upgrading
     `hasNatDensityZero_isDivergentMin` (`o(X)`) to an explicit `0.05` power saving simultaneously
     for minimal divergent seeds, cycle minima, and minimal counterexamples.

3. **Prime-Modulus Jensen Invariance (`γ(m · 3^k) = γ(3^k)` for `Nat.Coprime m 6`)**:
   - Any feasible solution to the product system on `Fin (3^(k-1)) × α` (for arbitrary bijections on
     a finite type `α`, specialized to `Fin m` with `Nat.Coprime m 6`) projects via summation
     `c̄(i) = ∑ a, c(i, a)` and `∑_a min_j ≤ min_j ∑_a` to a feasible `mod 3^k` solution at the exact
     same `λ`.

4. **Generalized Adelic & Unbounded-`twoVal (n + 1)` Lyapunov Obstructions**:
   - `no_bounded_adelic_lyapunov`: for any bounded `Φ₂, Φ₃ : ℕ → ℝ` and any `M > 0`, there is `L₀ ≥ 1`
     such that for all `L ≥ L₀` and any congruence level `m`, there is an odd `n > 1` with `3^m ∣ n`,
     `2^m ∣ n + 1`, and `H (syracuseIter L n) - H n > M`.
   - `unbounded_v2_lyapunov_counterexample` and `no_trailing_ones_lyapunov`: refutes
     `Ψ n = log₂ n + c * twoVal (n + 1)` for every `c : ℝ` (in 1 Syracuse step when `c > 0` via
     `n_r = (2^(r+2) - 5) / 3 ↦ 2^r - 1`, and along `2^r - 1 ↦ 3^r - 1` when `c ≤ 0`).
-/

@[expose] public section

private theorem two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m => simp [pow_succ']

/-!
## 1. Universal Cycle-Free Basin Theorem and Zero-One Power-Law Dichotomies (`γ = 213/250`)
-/

/-- `a` is cycle-free under the compressed Collatz map: no positive iterate returns to `a`. -/
def CycleFree (a : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → compIter j a ≠ a

/-- Cycle-free roots `a ≥ 5` in residue class `3 * i + 2 (mod 3^k)`. -/
def cycleFreeClass (k i : ℕ) : Set ℕ :=
  {a : ℕ | 5 ≤ a ∧ a % 3 ^ k = 3 * i + 2 ∧ CycleFree a}

/-- Natural-number infimum `φ_k^{cf}(i, y) = inf { piStar a (2^y · a) : a ∈ cycleFreeClass k i }`. -/
noncomputable def phiKCycleFree (k i : ℕ) (y : ℝ) : ℕ :=
  sInf ((fun a : ℕ => piStar a ((2 : ℝ) ^ y * (a : ℝ))) '' cycleFreeClass k i)

section UniversalCycleFreeBasin

open scoped Classical

/-- **Unconditional Backward Closure of `CycleFree`**: if `compIter s b = a` and `a` is
cycle-free, then `b` is cycle-free. -/
theorem cycleFree_of_compIter {a b s : ℕ} (hstep : compIter s b = a) (hcf : CycleFree a) :
    CycleFree b := by
  intro j hj hcyc
  apply hcf j hj
  calc
    compIter j a = compIter j (compIter s b) := by rw [hstep]
    _ = compIter (j + s) b := by rw [← compIter_add]
    _ = compIter (s + j) b := by rw [Nat.add_comm]
    _ = compIter s (compIter j b) := by rw [compIter_add]
    _ = compIter s b := by rw [hcyc]
    _ = a := hstep

theorem cycleFree_of_reachesOne {a : ℕ} (ha : 3 ≤ a) (hreach : ReachesOne a) :
    CycleFree a :=
  fun _ hj => compIter_ne_self_of_reachesOne ha hreach hj

theorem cycleFreeClass_nonempty {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (cycleFreeClass k i).Nonempty := by
  rcases convergentClass_nonempty hk hi with ⟨a, ha5, hamod, hareach⟩
  exact ⟨a, ha5, hamod, cycleFree_of_reachesOne (by omega) hareach⟩

theorem phiKCycleFree_attained {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (y : ℝ) :
    ∃ a ∈ cycleFreeClass k i, piStar a ((2 : ℝ) ^ y * (a : ℝ)) = phiKCycleFree k i y := by
  have hne : ((fun a : ℕ => piStar a ((2 : ℝ) ^ y * (a : ℝ))) '' cycleFreeClass k i).Nonempty :=
    (cycleFreeClass_nonempty hk hi).image _
  rcases Nat.sInf_mem hne with ⟨a, ha, haeq⟩
  exact ⟨a, ha, haeq⟩

theorem phiKCycleFree_le_piStar {k i a : ℕ} (ha : a ∈ cycleFreeClass k i) (y : ℝ) :
    phiKCycleFree k i y ≤ piStar a ((2 : ℝ) ^ y * (a : ℝ)) :=
  Nat.sInf_le ⟨a, ha, rfl⟩

theorem phiKCycleFree_pos {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ phiKCycleFree k i y := by
  rcases phiKCycleFree_attained hk hi y with ⟨a, ⟨ha5, _, _⟩, haeq⟩
  rw [← haeq]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have hle : (a : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ y * (a : ℝ) := mul_le_mul_of_nonneg_right h2ge1 (Nat.cast_nonneg a)
  exact piStar_pos_of_le (by omega) hle

private theorem ub_piStarSet_subset_of_compIter {a b s : ℕ} {x' x : ℝ}
    (hstep : compIter s b = a) (hxx : x' ≤ x)
    (hprefix : ∀ t ≤ s, (compIter t b : ℝ) ≤ x) :
    piStarSet b x' ⊆ piStarSet a x := by
  intro n hn
  unfold piStarSet at hn ⊢
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨h1, hfl⟩, j, hj, hle⟩
  refine ⟨⟨h1, le_trans hfl (Nat.floor_mono hxx)⟩, s + j, by rw [compIter_add, hj, hstep], fun u hu => ?_⟩
  by_cases huj : u ≤ j
  · exact le_trans (hle u huj) hxx
  · have hsub : u - j + j = u := by omega
    rw [← hsub, compIter_add, hj]
    exact hprefix (u - j) (by omega)

theorem phiKCycleFree_diff_ineq_D2 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    {y : ℝ} (hy : 2 ≤ y) :
    phiKCycleFree k (next4 k i) (y - 2) ≤ phiKCycleFree k i y := by
  rcases phiKCycleFree_attained hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  let b0 : ℕ := 4 * a
  have hcomp2 : compIter 2 b0 = a := by
    have h4e : (4 * a) % 2 = 0 := by omega
    have h2e : (2 * a) % 2 = 0 := by omega
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero, compStep_even h4e,
      show 4 * a / 2 = 2 * a by omega, compStep_even h2e]
    omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one (by omega)
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp2 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two (by omega)]
  have h2eq : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have hsub : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ub_piStarSet_subset_of_compIter hcomp2 (le_of_eq h2eq)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp2]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  exact le_trans (phiKCycleFree_le_piStar hb0_mem (y - 2)) (Finset.card_le_card hsub)

theorem phiKCycleFree_diff_ineq_D1 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi3 : i % 3 = 0)
    {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiKCycleFree k (next4 k i) (y - 2) +
        phiKCycleFree k (r1 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 2) ≤
        phiKCycleFree k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  rcases phiKCycleFree_attained hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 2 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  have ha11 : 11 ≤ a := by omega
  let b0 : ℕ := 4 * a
  let b1 : ℕ := (4 * a - 2) / 3
  have hb1_eq : 3 * b1 = 4 * a - 2 := by dsimp only [b1]; omega
  have hb1_ge5 : 5 ≤ b1 := by omega
  have hb1_even : b1 % 2 = 0 := by omega
  have hb1_half_odd : (b1 / 2) % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    have h4e : (4 * a) % 2 = 0 := by omega
    have h2e : (2 * a) % 2 = 0 := by omega
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero, compStep_even h4e,
      show 4 * a / 2 = 2 * a by omega, compStep_even h2e]
    omega
  have hcomp_b1 : compIter 2 b1 = a := by
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even hb1_even, compStep_odd hb1_half_odd]
    omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp_b0 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb1_mod_prev : b1 % 3 ^ (k - 1) = 3 * r1 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi := by omega
    have hb1_form : b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h4a : 4 * a = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by
        calc 4 * a = 4 * (3 ^ k * qa + (3 * (3 * qi) + 2)) := by rw [ha_div, hi_eq]
          _ = 4 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by ring
      omega
    let q4 := (4 * qi) / 3 ^ (k - 2)
    have h4div : 4 * qi = 3 ^ (k - 2) * q4 + r1 k i := by
      simpa [r1, qi, q4] using (Nat.div_add_mod (4 * qi) (3 ^ (k - 2))).symm
    have hb1_full : b1 = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by
      calc b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (3 ^ (k - 2) * q4 + r1 k i) + 2) := by
                rw [hb1_form, h4div]
        _ = 3 ^ (k - 1) * (4 * qa) + (3 * 3 ^ (k - 2)) * q4 + (3 * r1 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (4 * qa) + 3 ^ (k - 1) * q4 + (3 * r1 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by ring
    have hlt_r : 3 * r1 k i + 2 < 3 ^ (k - 1) := by have := r1_lt k i; omega
    rw [hb1_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b1 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b1 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb1_mod_k : b1 % 3 ^ k = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b1 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b1 hdvd, hb1_mod_prev] at hdm
    calc b1 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r1 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r1 k i + 2) := by rw [hpow2]
      _ = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb1_mem : b1 ∈ cycleFreeClass k (r1 k i + j * 3 ^ (k - 2)) :=
    ⟨hb1_ge5, hb1_mod_k, cycleFree_of_compIter hcomp_b1 hcf⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le1 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) = (2 : ℝ) ^ y * (3 / 4) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb1R : (3 : ℝ) * (b1 : ℝ) = 4 * (a : ℝ) - 2 := by
      have : 3 * b1 + 2 = 4 * a := by omega
      have hR : ((3 * b1 + 2 : ℕ) : ℝ) = ((4 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ub_piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub1 : piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ub_piStarSet_subset_of_compIter hcomp_b1 h2le1
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero]
      have : (b1 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even hb1_even]
      have : ((b1 / 2 : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 / 2 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b1]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn1
    unfold piStarSet at hn0 hn1
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn1).2 with ⟨j1, hj1, _⟩
    rcases lt_trichotomy j0 j1 with hlt | rfl | hgt
    · have hd : j1 - j0 = 1 ∨ 2 ≤ j1 - j0 := by omega
      have hstep : compIter (j1 - j0) b0 = b1 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj1]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j1 - j0 = (j1 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j1 - j0) a = a := by
          rw [show j1 - j0 = 2 + (j1 - j0 - 2) by omega, compIter_add, hstep, hcomp_b1]
        exact hcf (j1 - j0) (by omega) hcyc
    · rw [hj0] at hj1; dsimp only [b0] at hj1; omega
    · have hd : j0 - j1 = 1 ∨ 2 ≤ j0 - j1 := by omega
      have hstep : compIter (j0 - j1) b1 = b0 := by
        rw [← hj1, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even hb1_even] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j0 - j1 = (j0 - j1 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b1] at hstep
        have hcyc : compIter (j0 - j1) a = a := by
          rw [show j0 - j1 = 2 + (j0 - j1 - 2) by omega, compIter_add, hstep, hcomp_b0]
        exact hcf (j0 - j1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStar b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStar b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ≤
      piStar a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStar
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub0 hsub1)
  have h1 := phiKCycleFree_le_piStar hb0_mem (y - 2)
  have h2 := phiKCycleFree_le_piStar hb1_mem (y + Real.log 3 / Real.log 2 - 2)
  omega

theorem phiKCycleFree_diff_ineq_D3 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi3 : i % 3 = 2)
    {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiKCycleFree k (next4 k i) (y - 2) +
        phiKCycleFree k (r3 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 1) ≤
        phiKCycleFree k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  rcases phiKCycleFree_attained hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 8 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  have ha8 : 8 ≤ a := by omega
  let b0 : ℕ := 4 * a
  let b3 : ℕ := (2 * a - 1) / 3
  have hb3_eq : 3 * b3 = 2 * a - 1 := by dsimp only [b3]; omega
  have hb3_ge5 : 5 ≤ b3 := by omega
  have hb3_odd : b3 % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    have h4e : (4 * a) % 2 = 0 := by omega
    have h2e : (2 * a) % 2 = 0 := by omega
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero, compStep_even h4e,
      show 4 * a / 2 = 2 * a by omega, compStep_even h2e]
    omega
  have hcomp_b3 : compIter 1 b3 = a := by
    rw [compIter_succ, compIter_zero, compStep_odd hb3_odd]; omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp_b0 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb3_mod_prev : b3 % 3 ^ (k - 1) = 3 * r3 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi + 2 := by omega
    have hb3_form : b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h2a : 2 * a = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by
        calc 2 * a = 2 * (3 ^ k * qa + (3 * (3 * qi + 2) + 2)) := by rw [ha_div, hi_eq]
          _ = 2 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi + 2) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by ring
      omega
    let q2 := (2 * qi + 1) / 3 ^ (k - 2)
    have h2div : 2 * qi + 1 = 3 ^ (k - 2) * q2 + r3 k i := by
      simpa [r3, qi, q2] using (Nat.div_add_mod (2 * qi + 1) (3 ^ (k - 2))).symm
    have hb3_full : b3 = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by
      calc b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (3 ^ (k - 2) * q2 + r3 k i) + 2) := by
                rw [hb3_form, h2div]
        _ = 3 ^ (k - 1) * (2 * qa) + (3 * 3 ^ (k - 2)) * q2 + (3 * r3 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (2 * qa) + 3 ^ (k - 1) * q2 + (3 * r3 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by ring
    have hlt_r : 3 * r3 k i + 2 < 3 ^ (k - 1) := by have := r3_lt k i; omega
    rw [hb3_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b3 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b3 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb3_mod_k : b3 % 3 ^ k = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b3 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b3 hdvd, hb3_mod_prev] at hdm
    calc b3 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r3 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r3 k i + 2) := by rw [hpow2]
      _ = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb3_mem : b3 ∈ cycleFreeClass k (r3 k i + j * 3 ^ (k - 2)) :=
    ⟨hb3_ge5, hb3_mod_k, cycleFree_of_compIter hcomp_b3 hcf⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le3 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) = (2 : ℝ) ^ y * (3 / 2) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb3R : (3 : ℝ) * (b3 : ℝ) = 2 * (a : ℝ) - 1 := by
      have : 3 * b3 + 1 = 2 * a := by omega
      have hR : ((3 * b3 + 1 : ℕ) : ℝ) = ((2 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ub_piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub3 : piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ub_piStarSet_subset_of_compIter hcomp_b3 h2le3
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · dsimp only [compIter_zero]
      have : (b3 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b3 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b3]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn3
    unfold piStarSet at hn0 hn3
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn3).2 with ⟨j3, hj3, _⟩
    rcases lt_trichotomy j0 j3 with hlt | rfl | hgt
    · have hd : j3 - j0 = 1 ∨ 2 ≤ j3 - j0 := by omega
      have hstep : compIter (j3 - j0) b0 = b3 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj3]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j3 - j0 = (j3 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j3 - j0 - 1) a = a := by
          rw [show j3 - j0 - 1 = 1 + (j3 - j0 - 2) by omega, compIter_add, hstep, hcomp_b3]
        exact hcf (j3 - j0 - 1) (by omega) hcyc
    · rw [hj0] at hj3; dsimp only [b0] at hj3; omega
    · have hstep : compIter (j0 - j3) b3 = b0 := by
        rw [← hj3, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      have hsplit : j0 - j3 = (j0 - j3 - 1) + 1 := by omega
      rw [hsplit, compIter_add, hcomp_b3] at hstep
      have hcyc : compIter (j0 - j3 + 1) a = a := by
        rw [show j0 - j3 + 1 = 2 + (j0 - j3 - 1) by omega, compIter_add, hstep, hcomp_b0]
      exact hcf (j0 - j3 + 1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStar b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStar b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ≤
      piStar a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStar
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub0 hsub3)
  have h1 := phiKCycleFree_le_piStar hb0_mem (y - 2)
  have h2 := phiKCycleFree_le_piStar hb3_mem (y + Real.log 3 / Real.log 2 - 1)
  omega

/-- **Universal Cycle-Free Krasikov–Lagarias Theorem 2.1 (Direct `Nat.strongRecOn` Proof)**:
holds for `phiKCycleFree` (all cycle-free roots `a ≥ 5`, `3 ∤ a`, whether convergent, divergent,
oscillating, or entering a nontrivial cycle). -/
theorem krasikov_lagarias_cycleFree_thm21 {k : ℕ} (hk : 2 ≤ k)
    {lam C_max : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      (1 / (4 * C_max)) * c i * lam ^ y ≤ (phiKCycleFree k i.val y : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  let Δ : ℝ := 1 / (4 * C_max)
  have hΔ_pos : 0 < Δ := by positivity
  have hobs : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
      (phiKCycleFree k i'.val y' : ℝ) < Δ * c i' * lam ^ y' → 2 < y' := by
    intro i' y' hy' hlt
    by_contra hle2
    push Not at hle2
    have hlam_y : lam ^ y' ≤ 4 := by
      calc lam ^ y' ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1 hle2
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hlam_pos.le hlam2 (by norm_num)
        _ = 4 := by norm_num
    have hbound : Δ * c i' * lam ^ y' ≤ 1 := by
      have h1 : Δ * c i' ≤ 1 / 4 := by
        dsimp only [Δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hc_le i']
      have hlam_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le y'
      calc Δ * c i' * lam ^ y' ≤ (1 / 4) * lam ^ y' := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ ≤ (1 / 4) * 4 := by linarith
        _ = 1 := by norm_num
    have hphi1 : (1 : ℝ) ≤ (phiKCycleFree k i'.val y' : ℝ) := by
      exact_mod_cast phiKCycleFree_pos hk i'.isLt hy'
    linarith
  have hα_gt1 : (1 : ℝ) < Real.log 3 / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  suffices hstrong : ∀ N : ℕ, ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      phiKCycleFree k i.val y = N → Δ * c i * lam ^ y ≤ (phiKCycleFree k i.val y : ℝ) by
    intro i y hy
    exact hstrong (phiKCycleFree k i.val y) i y hy rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hno_branch : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
        phiKCycleFree k i'.val y' ≤ N → (i'.val % 3 = 0 ∨ i'.val % 3 = 2) →
        ¬ ((phiKCycleFree k i'.val y' : ℝ) < Δ * c i' * lam ^ y') := by
      intro i' y' hy' hleN hmod hlt
      have hy2 : 2 < y' := hobs i' y' hy' hlt
      rcases hmod with hm0 | hm2
      · rcases phiKCycleFree_diff_ineq_D1 hk i'.isLt hm0 hy2.le with ⟨j, hj, hD1⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i1 : Fin (3 ^ (k - 1)) := ⟨r1 k i'.val + j * 3 ^ (k - 2), by have := r1_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiKCycleFree k i0.val (y' - 2) := phiKCycleFree_pos hk i0.isLt (by linarith)
        have hpos1 : 1 ≤ phiKCycleFree k i1.val (y' + Real.log 3 / Real.log 2 - 2) :=
          phiKCycleFree_pos hk i1.isLt (by linarith)
        have hD1' : phiKCycleFree k i0.val (y' - 2) +
            phiKCycleFree k i1.val (y' + Real.log 3 / Real.log 2 - 2) ≤ phiKCycleFree k i'.val y' := hD1
        have hih0 := ih (phiKCycleFree k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih1 := ih (phiKCycleFree k i1.val (y' + Real.log 3 / Real.log 2 - 2)) (by omega)
          i1 (y' + Real.log 3 / Real.log 2 - 2) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ≤ c i1 :=
          liftMin3_le hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ⟨j, hj⟩
        have hD1R : (phiKCycleFree k i0.val (y' - 2) : ℝ) +
            (phiKCycleFree k i1.val (y' + Real.log 3 / Real.log 2 - 2) : ℝ) ≤
            (phiKCycleFree k i'.val y' : ℝ) := by exact_mod_cast hD1
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a2 : lam ^ (y' + Real.log 3 / Real.log 2 - 2) =
            lam ^ (Real.log 3 / Real.log 2 - 2) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i1 * lam ^ (y' + Real.log 3 / Real.log 2 - 2) := by
          rw [hpow_m2, hpow_a2]
          have hlam_a2_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 2) * c i1) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a2_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
      · rcases phiKCycleFree_diff_ineq_D3 hk i'.isLt hm2 hy2.le with ⟨j, hj, hD3⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i3 : Fin (3 ^ (k - 1)) := ⟨r3 k i'.val + j * 3 ^ (k - 2), by have := r3_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiKCycleFree k i0.val (y' - 2) := phiKCycleFree_pos hk i0.isLt (by linarith)
        have hpos3 : 1 ≤ phiKCycleFree k i3.val (y' + Real.log 3 / Real.log 2 - 1) :=
          phiKCycleFree_pos hk i3.isLt (by linarith)
        have hD3' : phiKCycleFree k i0.val (y' - 2) +
            phiKCycleFree k i3.val (y' + Real.log 3 / Real.log 2 - 1) ≤ phiKCycleFree k i'.val y' := hD3
        have hih0 := ih (phiKCycleFree k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih3 := ih (phiKCycleFree k i3.val (y' + Real.log 3 / Real.log 2 - 1)) (by omega)
          i3 (y' + Real.log 3 / Real.log 2 - 1) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ≤ c i3 :=
          liftMin3_le hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ⟨j, hj⟩
        have hD3R : (phiKCycleFree k i0.val (y' - 2) : ℝ) +
            (phiKCycleFree k i3.val (y' + Real.log 3 / Real.log 2 - 1) : ℝ) ≤
            (phiKCycleFree k i'.val y' : ℝ) := by exact_mod_cast hD3
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a1 : lam ^ (y' + Real.log 3 / Real.log 2 - 1) =
            lam ^ (Real.log 3 / Real.log 2 - 1) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i3 * lam ^ (y' + Real.log 3 / Real.log 2 - 1) := by
          rw [hpow_m2, hpow_a1]
          have hlam_a1_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 1) * c i3) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a1_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
    intro i y hy hN
    by_contra hlt
    push Not at hlt
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · exact hno_branch i y hy (le_of_eq hN) (Or.inl hm0) hlt
    · have hy2 : 2 < y := hobs i y hy hlt
      let i1 : Fin (3 ^ (k - 1)) := ⟨next4 k i.val, next4_lt k i.val⟩
      have hD2 : phiKCycleFree k i1.val (y - 2) ≤ phiKCycleFree k i.val y :=
        phiKCycleFree_diff_ineq_D2 hk i.isLt hy2.le
      have hD2R : (phiKCycleFree k i1.val (y - 2) : ℝ) ≤ (phiKCycleFree k i.val y : ℝ) := by
        exact_mod_cast hD2
      have hi_ineq := hineq i
      simp only [hm1, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero] at hi_ineq
      have hpow_m2 : lam ^ (y - 2) = lam ^ (-2 : ℝ) * lam ^ y := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      have hlam_y_nn : 0 ≤ lam ^ y := Real.rpow_nonneg hlam_pos.le y
      have hstep : Δ * c i * lam ^ y ≤ Δ * c i1 * lam ^ (y - 2) := by
        rw [hpow_m2]
        have h1 := mul_le_mul_of_nonneg_left hi_ineq hΔ_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hlam_y_nn
        linarith
      have hi1_mod : i1.val % 3 = 0 := next4_mod_three_of_mod_three_eq_one hk hm1
      exact hno_branch i1 (y - 2) (by linarith) (by omega) (Or.inl hi1_mod)
        (lt_of_le_of_lt hD2R (lt_of_lt_of_le hlt hstep))
    · exact hno_branch i y hy (le_of_eq hN) (Or.inr hm2) hlt

private theorem ub_cert_param_rpow_bounds (cert : KrasikovCert)
    (hparams : cert.checkParams = true) :
    2 ≤ cert.k ∧ 0 < cert.q_lam ∧ cert.q_lam < cert.p_lam ∧ cert.p_lam ≤ 2 * cert.q_lam ∧
    0 < cert.q_a ∧ cert.q_a < cert.p_a ∧ cert.p_a < 2 * cert.q_a ∧ 2 ^ cert.p_a ≤ 3 ^ cert.q_a ∧
    0 < cert.g_den ∧ 0 < cert.W_lhs ∧ 1 ≤ cert.c_min ∧ cert.c_min ≤ cert.c_max ∧
    (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (cert.p_lam : ℝ) / (cert.q_lam : ℝ) ∧
    (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-2 : ℝ) ∧
    (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ∧
    (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
  unfold KrasikovCert.checkParams at hparams
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hparams
  rcases hparams with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hq_lam⟩, hlam_gt⟩, hlam_le2⟩, hq_a⟩, hqp_a⟩, hp2q_a⟩, h23⟩,
      hg_den⟩, hW_lhs⟩, hc_min⟩, hc_minmax⟩, hγ_pow⟩, hW4_pow⟩, hW34_pow⟩, hW32_pow⟩
  have hql_pos : (0 : ℝ) < (cert.q_lam : ℝ) := Nat.cast_pos.mpr hq_lam
  have hpl_pos : (0 : ℝ) < (cert.p_lam : ℝ) := Nat.cast_pos.mpr (lt_trans hq_lam hlam_gt)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  have hgd_pos : (0 : ℝ) < (cert.g_den : ℝ) := Nat.cast_pos.mpr hg_den
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam_pos : 0 < lam := div_pos hpl_pos hql_pos
  have hγ_bound : (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam := by
    have hpow : ((2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ))) ^ cert.g_den ≤ lam ^ cert.g_den := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (ne_of_gt hgd_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, le_div_iff₀ (pow_pos hql_pos _)]
      exact_mod_cast hγ_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.g_den : ℝ))
    rw [← Real.rpow_natCast _ cert.g_den, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one,
      ← Real.rpow_natCast lam cert.g_den, ← Real.rpow_mul hlam_pos.le,
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one] at hle
    exact hle
  have hW4_bound : (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hlam_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [lam]
    rw [div_pow, inv_div, div_le_div_iff₀ hWl_pos (pow_pos hpl_pos 2), mul_comm ((cert.q_lam : ℝ) ^ 2)]
    exact_mod_cast hW4_pow
  have hW34_bound : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) := by
    have hpow : ((cert.W_34 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        show -(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)) * (cert.q_a : ℝ) =
          -((2 * cert.q_a - cert.p_a : ℕ) : ℝ) by field_simp [ne_of_gt hqa_pos],
        Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, inv_div, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hpl_pos _)]
      rw [mul_comm ((cert.q_lam : ℝ) ^ _)]
      exact_mod_cast hW34_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  have hW32_bound : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
    have hpow : ((cert.W_32 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        div_mul_cancel₀ _ (ne_of_gt hqa_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hql_pos _)]
      rw [mul_comm ((cert.p_lam : ℝ) ^ _)]
      exact_mod_cast hW32_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  exact ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
    hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩

private theorem ub_cert_checkIdx_extract (cert : KrasikovCert)
    (hk : 2 ≤ cert.k) (hc_min : 1 ≤ cert.c_min)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    (∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2) ∧
    (∀ i : Fin (3 ^ (cert.k - 1)),
      cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val ∧
      TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max ∧
      TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 ≤
        TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
        (if i.val % 3 = 0 then
          TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
        else 0) +
        (if i.val % 3 = 2 then
          TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
        else 0)) := by
  have h3k1_pos : 0 < 3 ^ (cert.k - 1) := Nat.pow_pos (by decide)
  have hnode : ∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2 := by
    have h0 := hidx 0 h3k1_pos
    dsimp only [checkIdx] at h0
    cases htree : cert.cTree with
    | leaf v =>
      have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
      rw [htree, hd_eq, TriTree.get_succ_leaf] at h0
      have hble : Nat.ble cert.c_min 0 = false := by
        cases hb : Nat.ble cert.c_min 0 with
        | true => have := Nat.ble_eq.mp hb; omega
        | false => rfl
      rw [hble] at h0; cases h0
    | node t0 t1 t2 => exact ⟨t0, t1, t2, rfl⟩
  refine ⟨hnode, fun i => ?_⟩
  have hi := hidx i.val i.isLt
  dsimp only [checkIdx] at hi
  cases hlo : Nat.ble cert.c_min (TriTree.get (cert.k - 1) cert.cTree i.val) with
  | false => rw [hlo] at hi; cases hi
  | true =>
    cases hhi : Nat.ble (TriTree.get (cert.k - 1) cert.cTree i.val) cert.c_max with
    | false => rw [hlo, hhi] at hi; cases hi
    | true =>
      rw [hlo, hhi] at hi
      have hc1 : cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val := Nat.ble_eq.mp hlo
      have hc2 : TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max := Nat.ble_eq.mp hhi
      have hlt : TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs <
          (match i.val % 3 with
          | 0 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
          | 2 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
          | _ => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4) :=
        Nat.blt_eq.mp hi
      refine ⟨hc1, hc2, ?_⟩
      have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt

/-- **Universal Cycle-Free Certificate Soundness (forall form)**: any verified `KrasikovCert`
proves a uniform lower bound on `piStar a X` for EVERY cycle-free `a ≥ 5` with `a % 3^k = 3*i + 2`
and EVERY `X ≥ a`, with lower bound `c_min / (4 * c_max) * (X / a)^(g_num / g_den)`. -/
theorem piStar_lower_bound_cycleFree_of_cert_forall (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStar a X : ℝ) := by
  rcases ub_cert_param_rpow_bounds cert hparams with
    ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
      hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩
  rcases ub_cert_checkIdx_extract cert hk hc_min hidx with ⟨⟨t0, t1, t2, htree⟩, hall⟩
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  have hC_pos : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam1 : (1 : ℝ) < lam := by
    dsimp only [lam]; rw [one_lt_div (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_gt
  have hlam2 : lam ≤ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_le2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpa_le_α : (cert.p_a : ℝ) / (cert.q_a : ℝ) ≤ Real.log 3 / Real.log 2 := by
    have h23R : (2 : ℝ) ^ cert.p_a ≤ (3 : ℝ) ^ cert.q_a := by exact_mod_cast h23
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ cert.p_a) h23R
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_le_div_iff₀ hqa_pos hlog2_pos]
    linarith
  have hW34_α : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := by
    refine le_trans hW34_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((2 * cert.q_a - cert.p_a : ℕ) : ℝ) = 2 * (cert.q_a : ℝ) - (cert.p_a : ℝ) := by
      rw [Nat.cast_sub hp2q_a.le]; push_cast; ring
    rw [hsub, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hqa_pos)]
    linarith
  have hW32_α : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := by
    refine le_trans hW32_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((cert.p_a - cert.q_a : ℕ) : ℝ) = (cert.p_a : ℝ) - (cert.q_a : ℝ) := by
      rw [Nat.cast_sub hqp_a.le]
    rw [hsub, sub_div, div_self (ne_of_gt hqa_pos)]
    linarith
  let cR (i : Fin (3 ^ (cert.k - 1))) : ℝ := (TriTree.get (cert.k - 1) cert.cTree i.val : ℝ)
  have hmin3_eq : ∀ r : Fin (3 ^ (cert.k - 2)),
      (TriTree.min3 (cert.k - 1) cert.cTree r.val : ℝ) = liftMin3 hk cR r := by
    intro r
    have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
    have hnat : TriTree.min3 (cert.k - 1) cert.cTree r.val =
        min (TriTree.get (cert.k - 1) cert.cTree r.val)
          (min (TriTree.get (cert.k - 1) cert.cTree (r.val + 3 ^ (cert.k - 2)))
               (TriTree.get (cert.k - 1) cert.cTree (r.val + 2 * 3 ^ (cert.k - 2)))) := by
      rw [htree, hd_eq]
      exact TriTree.min3_eq_min_get (cert.k - 2) t0 t1 t2 r.isLt
    rw [hnat]; unfold liftMin3; dsimp only [cR]; simp only [Nat.cast_min]
  have hineq : ∀ i : Fin (3 ^ (cert.k - 1)),
      cR i ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
        else 0) := by
    intro i
    have hnat := (hall i).2.2
    have hR0 : ((TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 : ℕ) : ℝ) ≤
        ((TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
          (if i.val % 3 = 0 then TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34 else 0) +
          (if i.val % 3 = 2 then TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32 else 0) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR0
    have h1 := hmin3_eq ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
    have h3 := hmin3_eq ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
    have hR : cR i * (cert.W_lhs : ℝ) ≤
        cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) +
        (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) +
        (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) := by
      dsimp only [cR]
      split_ifs at hR0 ⊢
      · omega
      · rw [← h1]; linarith
      · rw [← h3]; linarith
      · linarith
    have hdiv := div_le_div_of_nonneg_right hR hWl_pos.le
    rw [mul_div_cancel_right₀ _ (ne_of_gt hWl_pos), add_div, add_div] at hdiv
    have ht1 : cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ := by
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hW4_bound (Nat.cast_nonneg _)
    have ht2 : (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW34_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    have ht3 : (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW32_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    linarith
  have hthm21 := krasikov_lagarias_cycleFree_thm21 hk hlam1.le hlam2 hC_pos cR
    (fun i => Nat.cast_le.mpr (hall i).2.1) hineq
  intro i hi a ha5 hamod hcf X haX
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge1 : (1 : ℝ) ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr haX
  let y : ℝ := Real.log (X / (a : ℝ)) / Real.log 2
  have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have h2y : (2 : ℝ) ^ y * (a : ℝ) = X := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1),
      div_mul_cancel₀ _ (ne_of_gt ha_pos)]
  have hγ_le_lam : (cert.g_num : ℝ) / (cert.g_den : ℝ) ≤ Real.log lam / Real.log 2 := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hγ_bound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hpow_le : (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam ^ y := by
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
    have hXa_pos : 0 < X / (a : ℝ) := lt_of_lt_of_le zero_lt_one hratio_ge1
    have hlam_y_eq : lam ^ y = (X / (a : ℝ)) ^ (Real.log lam / Real.log 2) := by
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos hXa_pos]
      dsimp only [y]; congr 1; ring
    rw [hlam_y_eq]
    exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hγ_le_lam
  have hphi_le : (phiKCycleFree cert.k i y : ℝ) ≤ (piStar a X : ℝ) := by
    have hnat := phiKCycleFree_le_piStar (k := cert.k) (i := i) ⟨ha5, hamod, hcf⟩ y
    rw [h2y] at hnat
    exact_mod_cast hnat
  have hphi_lb := hthm21 ⟨i, hi⟩ y hy_nn
  have hc_ge : (cert.c_min : ℝ) ≤ cR ⟨i, hi⟩ := Nat.cast_le.mpr (hall ⟨i, hi⟩).1
  have hfac_le : (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) ≤
      (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩ := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hc_ge (by positivity)
  have hrpow_nn : 0 ≤ (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hfac_le hrpow_nn
  have h2 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩)
  exact le_trans h1 (le_trans h2 (le_trans hphi_lb hphi_le))

/-- **Universal Cycle-Free Certificate Soundness (High-Speed `wTree` form)**. -/
theorem piStar_lower_bound_cycleFree_of_cert_wtree (cert : KrasikovCert)
    (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hparams : cert.checkParams = true)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStar a X : ℝ) := by
  have hk : 2 ≤ cert.k := (ub_cert_param_rpow_bounds cert hparams).1
  exact piStar_lower_bound_cycleFree_of_cert_forall cert hparams
    (checkIdx_forall_of_checkSubW cert hk t0 t1 t2 cTree wTree hcTree htree hzip hsub)

/-- **Universal Cycle-Free Basin Theorem (`γ = 213/250 = 0.852`)**: reusing `cert12` with zero new
certificates, EVERY cycle-free natural number `a ≥ 5` with `a % 3 = 2` satisfies
`(4000 / (4 * 582404)) * (X / a)^(213/250) ≤ piStar a X` for all `X ≥ a`. -/
theorem piStar_lower_bound_cycleFree_0852 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (4000 : ℝ) / (4 * 582404) * (X / (a : ℝ)) ^ ((213 : ℝ) / 250) ≤ (piStar a X : ℝ) := by
  have hcert := piStar_lower_bound_cycleFree_of_cert_wtree cert12 t12_0 t12_1 t12_2 cTree12 wTree12
    rfl rfl cert12_checkParams cert12_checkZip cert12_checkSubW
  intro a ha5 ha3 hcf X haX
  let i : ℕ := (a % 531441) / 3
  have hi_lt : i < 177147 := by
    have hlt : a % 531441 < 531441 := Nat.mod_lt a (by decide)
    dsimp only [i]; omega
  have ha_mod3 : (a % 531441) % 3 = 2 := by
    have hdvd : 3 ∣ 531441 := by decide
    rw [Nat.mod_mod_of_dvd a hdvd]; exact ha3
  have hamod : a % 531441 = 3 * i + 2 := by dsimp only [i]; omega
  simpa [cert12] using hcert i hi_lt a ha5 hamod hcf X haX

theorem piStar_le_backwardTree_card (a X : ℕ) :
    piStar a (X : ℝ) ≤ ((Finset.Icc 1 X).filter (BackwardTree a)).card := by
  unfold piStar
  apply Finset.card_le_card
  intro n hn
  unfold piStarSet at hn
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast] at hn
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases hn with ⟨⟨h1, hX⟩, j, hj, _⟩
  exact ⟨⟨h1, hX⟩, j + compOddCount j n, by rw [collatzIter_compIter, hj]⟩

/-- **Universal Backward-Tree Growth Theorem (`γ = 213/250 = 0.852`)**: for EVERY cycle-free
`a ≥ 5` with `a % 3 = 2` and EVERY `X ≥ a`, the backward Collatz tree of `a` up to `X` has size
at least `(4000 / (4 * 582404)) * (X / a)^(213/250)`. -/
theorem backwardTree_card_lower_bound_cycleFree_0852 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∀ X : ℕ, a ≤ X →
        (4000 : ℝ) / (4 * 582404) * ((X : ℝ) / (a : ℝ)) ^ ((213 : ℝ) / 250) ≤
          (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  intro a ha5 ha3 hcf X haX
  have h1 := piStar_lower_bound_cycleFree_0852 a ha5 ha3 hcf (X : ℝ) (by exact_mod_cast haX)
  have h2 : (piStar a (X : ℝ) : ℝ) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) :=
    Nat.cast_le.mpr (piStar_le_backwardTree_card a X)
  exact le_trans h1 h2

/-!
### Lemma 1.3: Cycle-Free Seed Extraction and Four Unconditional Zero-One Dichotomies
-/

private theorem exists_odd_of_collatz_invariant {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases heven : n % 2 = 0
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      have hstep : collatzIter 1 n = n / 2 := by
        rw [collatzIter_succ, collatzIter_zero, collatzStep_even heven]
      have hP' : P (n / 2) := by
        rw [← hstep]
        exact (hinv 1 n).mpr hP
      exact ih (n / 2) hhalf_lt hhalf_pos hP'
    · exact ⟨n, hn, by omega, hP⟩

/-- **Cycle-Free Seed Extraction (Lemma 1.3)**: any nonempty `collatzIter`-invariant predicate `P`
with `¬ P 1` contains a cycle-free witness `b ≥ 5` with `b % 3 = 2` (using `b = 4^t * a > max C`
when `a` lies on a finite cycle `C`). -/
theorem exists_cycleFree_seed_of_collatz_invariant {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hnot1 : ¬ P 1)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ b : ℕ, 5 ≤ b ∧ b % 3 = 2 ∧ CycleFree b ∧ P b := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz_invariant hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  have hu3 : 3 ≤ u := by
    by_contra hlt
    have hu1 : u = 1 := by omega
    subst hu1; exact hnot1 hPu
  let a : ℕ := compStep u
  have ha_eq : a = (3 * u + 1) / 2 := compStep_odd hu_odd
  have ha5 : 5 ≤ a := by omega
  have ha3 : a % 3 = 2 := by omega
  have hPa : P a := by
    have h2 : collatzIter 2 u = a := (compStep_eq_collatzIter_two_of_odd hu_odd).symm
    rw [← h2]; exact (hinv 2 u).mpr hPu
  by_cases hcf : CycleFree a
  · exact ⟨a, ha5, ha3, hcf, hPa⟩
  · unfold CycleFree at hcf
    push Not at hcf
    rcases hcf with ⟨p, hp, hcyc⟩
    let M : ℕ := (Finset.range p).sup (fun r => compIter r a)
    have hcomp_bound : ∀ r : ℕ, compIter r a ≤ M := by
      intro r
      have hmul : ∀ q : ℕ, compIter (q * p) a = a := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Nat.add_comm, compIter_add, ih, hcyc]
      have hdiv : r = r % p + (r / p) * p := by
        have := Nat.div_add_mod r p; rw [Nat.mul_comm] at this; omega
      have heq : compIter r a = compIter (r % p) a := by
        conv_lhs => rw [hdiv, compIter_add, hmul]
      rw [heq]
      exact Finset.le_sup (f := fun r => compIter r a) (Finset.mem_range.mpr (Nat.mod_lt r hp))
    -- Pick `t ≥ 1` with `4^t * a > M`
    let t : ℕ := M + 1
    have h4pow_gt : M < 4 ^ t := by
      have hlin : ∀ m : ℕ, m < 4 ^ m := by
        intro m
        induction m with
        | zero => decide
        | succ m ih => rw [pow_succ]; omega
      calc M < t := by omega
        _ < 4 ^ t := hlin t
    let b : ℕ := 4 ^ t * a
    have hb5 : 5 ≤ b := by
      have h4pos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
      dsimp only [b]; nlinarith
    have hb3 : b % 3 = 2 := by
      have h4mod : 4 ^ t % 3 = 1 := by
        induction t with
        | zero => decide
        | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
      dsimp only [b]; rw [Nat.mul_mod, h4mod, ha3]
    have hcomp_two_pow : ∀ (m x : ℕ), compIter m (2 ^ m * x) = x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [compIter_succ, pow_succ', mul_assoc, compStep_even (by omega),
          Nat.mul_div_cancel_left _ (by decide)]
        exact ih x
    have hb_eq2 : b = 2 ^ (2 * t) * a := by
      dsimp only [b]; rw [pow_mul]; norm_num
    have hcomp_b : compIter (2 * t) b = a := by
      rw [hb_eq2]; exact hcomp_two_pow (2 * t) a
    have hPb : P b := by
      have hstep : collatzIter (2 * t + compOddCount (2 * t) b) b = a := by
        rw [collatzIter_compIter, hcomp_b]
      rw [← hinv (2 * t + compOddCount (2 * t) b) b, hstep]
      exact hPa
    have hcf_b : CycleFree b := by
      intro j hj hjeq
      by_cases hlt : j < 2 * t
      · have hsplit : 2 * t = j + (2 * t - j) := by omega
        have hb_split : b = 2 ^ j * (2 ^ (2 * t - j) * a) := by
          calc b = 2 ^ (2 * t) * a := hb_eq2
            _ = 2 ^ (j + (2 * t - j)) * a := by rw [← hsplit]
            _ = 2 ^ j * (2 ^ (2 * t - j) * a) := by rw [pow_add, mul_assoc]
        have hval : compIter j b = 2 ^ (2 * t - j) * a := by
          rw [hb_split]; exact hcomp_two_pow j (2 ^ (2 * t - j) * a)
        have hlt_pow : 2 ^ (2 * t - j) < 2 ^ (2 * t) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have hlt_b : compIter j b < b := by
          rw [hval, hb_eq2]; exact Nat.mul_lt_mul_of_pos_right hlt_pow (by omega)
        omega
      · have hge : 2 * t ≤ j := by omega
        have hval : compIter j b = compIter (j - 2 * t) a := by
          rw [← hcomp_b, ← compIter_add, Nat.sub_add_cancel hge]
        have hleM : compIter j b ≤ M := hval ▸ hcomp_bound (j - 2 * t)
        have hMlt : M < b := by dsimp only [b]; nlinarith
        omega
    exact ⟨b, hb5, hb3, hcf_b, hPb⟩

/-- **Master Zero-One Power-Law Dichotomy (`γ = 213/250 = 0.852`)**:
for any `collatzIter`-invariant predicate `P` with `¬ P 1`, if `P` holds for even ONE positive
integer then `|{n ∈ [1, X] | P n}| ≥ c * X^(213/250)` for all `X ≥ X₀`. -/
theorem orbit_invariant_zero_one_0852 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hnot1 : ¬ P 1)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases exists_cycleFree_seed_of_collatz_invariant hinv hnot1 hex with ⟨b, hb5, hb3, hcf, hPb⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (4000 : ℝ) / (4 * 582404) / (b : ℝ) ^ ((213 : ℝ) / 250)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, b, fun X hbX => ?_⟩
  have h1 := backwardTree_card_lower_bound_cycleFree_0852 b hb5 hb3 hcf X hbX
  have hrew : c * (X : ℝ) ^ ((213 : ℝ) / 250) =
      (4000 : ℝ) / (4 * 582404) * ((X : ℝ) / (b : ℝ)) ^ ((213 : ℝ) / 250) := by
    dsimp only [c]
    rw [Real.div_rpow (Nat.cast_nonneg X) hb_pos.le]
    ring
  rw [hrew]
  have hsub : ((Finset.Icc 1 X).filter (BackwardTree b)).card ≤ ((Finset.Icc 1 X).filter P).card := by
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rcases hn.2 with ⟨k, hk⟩
    exact (hinv k n).mp (hk.symm ▸ hPb)
  exact le_trans h1 (Nat.cast_le.mpr hsub)

/-- **Zero-One Law #1 (`¬ ReachesOne`)**: if `CollatzConjecture` fails, then at least `c * X^(213/250)`
integers up to `X` fail to reach `1`. -/
theorem not_reachesOne_zero_one_0852 (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) := by
  have hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne n₀ := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_zero_one_0852 (P := fun n => ¬ ReachesOne n)
    (fun k n => not_congr (reachesOne_collatzIter_iff k n))
    (not_not.mpr reachesOne_one) hex with ⟨c, hc, X₀, hlb⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  convert hlb X hX using 2
  congr 1; ext x; simp

/-- **Contrapositive Reduction of `CollatzConjecture`**: proving `liminf |{n ≤ X | ¬ ReachesOne n}| / X^(213/250) = 0`
proves the full `CollatzConjecture`! -/
theorem collatzConjecture_of_little_o_0852
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) < c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_zero_one_0852 hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #2 (`DivergentOrbit`)**: if even ONE divergent orbit exists, at least
`c * X^(213/250)` integers up to `X` diverge to `+∞`. -/
theorem divergentOrbit_zero_one_0852 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0852 divergentOrbit_collatzIter_iff
    (fun h => divergentOrbit_not_reachesOne h reachesOne_one) hex

/-- **Contrapositive Reduction of `NoDivergentOrbits`**. -/
theorem no_divergentOrbit_of_little_o_0852
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) < c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ n : ℕ, 0 < n → ¬ DivergentOrbit n := by
  intro n hn hdiv
  rcases divergentOrbit_zero_one_0852 ⟨n, hn, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

private theorem reachesNontrivialCycle_collatzIter_iff (k n : ℕ) :
    ReachesNontrivialCycle (collatzIter k n) ↔ ReachesNontrivialCycle n := by
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]

/-- **Zero-One Law #3 (`ReachesNontrivialCycle`)**: if even ONE nontrivial positive cycle exists,
its basin has size `≥ c * X^(213/250)`. -/
theorem reachesNontrivialCycle_zero_one_0852 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) :=
  orbit_invariant_zero_one_0852 reachesNontrivialCycle_collatzIter_iff
    (fun h => (reachesNontrivialCycle_iff_bounded_and_not_reachesOne.mp h).2 reachesOne_one) hex

/-- **Contrapositive Reduction of `NoNontrivialCycles`**. -/
theorem no_nontrivialCycle_of_little_o_0852
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) < c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ n : ℕ, 0 < n → IsPeriodic n → ReachesOne n := by
  intro n hn hper
  by_contra hnr
  have hrc : ReachesNontrivialCycle n := ⟨0, by simpa using hper, by simpa using hnr⟩
  rcases reachesNontrivialCycle_zero_one_0852 ⟨n, hn, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #4 (`OscillatingUnboundedOrbit`)**: if even ONE oscillating unbounded orbit
exists, at least `c * X^(213/250)` integers up to `X` have oscillating unbounded orbits. -/
theorem oscillatingUnboundedOrbit_zero_one_0852
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0852 oscillatingUnboundedOrbit_collatzIter_iff
    (fun h => h.1 (isBoundedOrbit_of_reachesOne reachesOne_one)) hex

/-- **Contrapositive Reduction of `NoOscillatingUnboundedOrbits`**. -/
theorem no_oscillatingUnboundedOrbit_of_little_o_0852
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) < c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ n : ℕ, 0 < n → ¬ OscillatingUnboundedOrbit n := by
  intro n hn hosc
  rcases oscillatingUnboundedOrbit_zero_one_0852 ⟨n, hn, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

end UniversalCycleFreeBasin

/-!
## 2. Quantitative Terras–Chernoff Power-Saving Bound (`≤ 5 * X^(19/20)`) on Minimal Orbit Seeds
-/

section TerrasChernoff

open scoped Classical

/-- **Lemma 2.1 (Sharp Affine-Constant Bound)**: `compConst k n ≤ 2^(k - compOddCount k n) * 3^(compOddCount k n)`,
tightening the naive `2^k * 3^m` bound by a factor of `2^m`. -/
theorem compConst_le_pow_two_mul_pow_three (k n : ℕ) :
    compConst k n ≤ 2 ^ (k - compOddCount k n) * 3 ^ compOddCount k n := by
  induction k generalizing n with
  | zero => simp [compConst, compOddCount]
  | succ k ih =>
    simp only [compConst, compOddCount]
    have hle : compOddCount k (compStep n) ≤ k := compOddCount_le k (compStep n)
    have hih := ih (compStep n)
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte, zero_add]
      have hsub : k + 1 - compOddCount k (compStep n) = (k - compOddCount k (compStep n)) + 1 := by omega
      rw [hsub, pow_succ']
      calc 2 * compConst k (compStep n)
          ≤ 2 * (2 ^ (k - compOddCount k (compStep n)) * 3 ^ compOddCount k (compStep n)) :=
            Nat.mul_le_mul_left 2 hih
        _ = 2 * 2 ^ (k - compOddCount k (compStep n)) * 3 ^ compOddCount k (compStep n) := by ring
    · simp only [heven, ↓reduceIte]
      have hsub : k + 1 - (1 + compOddCount k (compStep n)) = k - compOddCount k (compStep n) := by omega
      have hpow1 : 1 ≤ 2 ^ (k - compOddCount k (compStep n)) := Nat.one_le_pow _ 2 (by decide)
      rw [hsub, show 1 + compOddCount k (compStep n) = compOddCount k (compStep n) + 1 by omega, pow_succ']
      calc 3 ^ compOddCount k (compStep n) + 2 * compConst k (compStep n)
          ≤ 1 * 3 ^ compOddCount k (compStep n) +
              2 * (2 ^ (k - compOddCount k (compStep n)) * 3 ^ compOddCount k (compStep n)) := by
            nlinarith
        _ ≤ 2 ^ (k - compOddCount k (compStep n)) * 3 ^ compOddCount k (compStep n) +
              2 * (2 ^ (k - compOddCount k (compStep n)) * 3 ^ compOddCount k (compStep n)) := by
            have := Nat.mul_le_mul_right (3 ^ compOddCount k (compStep n)) hpow1
            omega
        _ = 2 ^ (k - compOddCount k (compStep n)) * (3 * 3 ^ compOddCount k (compStep n)) := by ring

/-- **Lemma 2.2(1) (Exact `θ = 1/2` Binomial Chernoff Bound)**:
`∑_{m ≤ K, 2^(K-1) < 3^m} choose K m ≤ √2 * ((1 + √3) / √2)^K`. -/
theorem sum_choose_three_pow_gt_le_chernoff (K : ℕ) :
    (∑ m ∈ (Finset.range (K + 1)).filter (fun m => 2 ^ (K - 1) < 3 ^ m), (Nat.choose K m : ℝ)) ≤
      Real.sqrt 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ K := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hterm : ∀ m ∈ (Finset.range (K + 1)).filter (fun m => 2 ^ (K - 1) < 3 ^ m),
      (Nat.choose K m : ℝ) ≤
        Real.sqrt 2 * (Real.sqrt 2)⁻¹ ^ K * ((Nat.choose K m : ℝ) * (Real.sqrt 3) ^ m) := by
    intro m hm
    have hgt : 2 ^ (K - 1) < 3 ^ m := (Finset.mem_filter.mp hm).2
    have h2K : (2 : ℝ) ^ K ≤ 2 * (3 : ℝ) ^ m := by
      have hnat : 2 ^ K ≤ 2 * 3 ^ m := by
        cases K with
        | zero =>
          have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
          omega
        | succ k => rw [Nat.add_sub_cancel] at hgt; rw [pow_succ']; omega
      exact_mod_cast hnat
    have hsq_pow : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (Real.sqrt a) ^ n = Real.sqrt (a ^ n) := by
      intro a n ha
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg ha n)]
    have hsqrt_le : (Real.sqrt 2) ^ K ≤ Real.sqrt 2 * (Real.sqrt 3) ^ m := by
      rw [hsq_pow 2 K (by norm_num), hsq_pow 3 m (by norm_num),
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt h2K
    have h1_le : (1 : ℝ) ≤ Real.sqrt 2 * (Real.sqrt 2)⁻¹ ^ K * (Real.sqrt 3) ^ m := by
      rw [inv_pow]
      have hpos : (0 : ℝ) < (Real.sqrt 2) ^ K := pow_pos hsq2_pos K
      have hdiv := div_le_div_of_nonneg_right hsqrt_le hpos.le
      rw [div_self (ne_of_gt hpos)] at hdiv
      have hrew : Real.sqrt 2 * ((Real.sqrt 2) ^ K)⁻¹ * (Real.sqrt 3) ^ m =
          Real.sqrt 2 * (Real.sqrt 3) ^ m / (Real.sqrt 2) ^ K := by ring
      rw [hrew]; exact hdiv
    have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg (α := ℝ) (Nat.choose K m))
    linarith
  have hsum1 :
      (∑ m ∈ (Finset.range (K + 1)).filter (fun m => 2 ^ (K - 1) < 3 ^ m), (Nat.choose K m : ℝ)) ≤
      ∑ m ∈ Finset.range (K + 1),
        Real.sqrt 2 * (Real.sqrt 2)⁻¹ ^ K * ((Nat.choose K m : ℝ) * (Real.sqrt 3) ^ m) := by
    calc _ ≤ ∑ m ∈ (Finset.range (K + 1)).filter (fun m => 2 ^ (K - 1) < 3 ^ m),
              Real.sqrt 2 * (Real.sqrt 2)⁻¹ ^ K * ((Nat.choose K m : ℝ) * (Real.sqrt 3) ^ m) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.range (K + 1),
              Real.sqrt 2 * (Real.sqrt 2)⁻¹ ^ K * ((Nat.choose K m : ℝ) * (Real.sqrt 3) ^ m) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m _ _; positivity
  have hbinom :
      (∑ m ∈ Finset.range (K + 1), (Nat.choose K m : ℝ) * (Real.sqrt 3) ^ m) = (1 + Real.sqrt 3) ^ K := by
    conv_rhs => rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro m _; simp [mul_comm]
  rw [← Finset.mul_sum, hbinom] at hsum1
  have hrew : Real.sqrt 2 * (Real.sqrt 2)⁻¹ ^ K * (1 + Real.sqrt 3) ^ K =
      Real.sqrt 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ K := by
    rw [div_pow, inv_pow]; ring
  rw [hrew] at hsum1
  exact hsum1

/-- **Lemma 2.2(2) (Exact Algebraic Comparison in `ℤ[√3]`)**:
`(1 + √3) / √2 < 2^(19/20)` (equivalently `(4 + 2√3)^10 < 2^29`, proved with pure integer arithmetic). -/
theorem one_add_sqrt_three_div_sqrt_two_lt_rpow_19_20 :
    (1 + Real.sqrt 3) / Real.sqrt 2 < (2 : ℝ) ^ ((19 : ℝ) / 20) := by
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbase_sq : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by
    nlinarith [hsq3_sq]
  -- Exact expansion `(4 + 2√3)^10 = 268377088 + 154947584√3 < 2^29 = 536870912`
  have hexp10 : (4 + 2 * Real.sqrt 3) ^ 10 = 268377088 + 154947584 * Real.sqrt 3 := by
    have h2 : (4 + 2 * Real.sqrt 3) ^ 2 = 28 + 16 * Real.sqrt 3 := by nlinarith [hsq3_sq]
    have h4 : (4 + 2 * Real.sqrt 3) ^ 4 = 1552 + 896 * Real.sqrt 3 := by
      have : (4 + 2 * Real.sqrt 3) ^ 4 = ((4 + 2 * Real.sqrt 3) ^ 2) ^ 2 := by ring
      rw [this, h2]; nlinarith [hsq3_sq]
    have h8 : (4 + 2 * Real.sqrt 3) ^ 8 = 4817152 + 2781184 * Real.sqrt 3 := by
      have : (4 + 2 * Real.sqrt 3) ^ 8 = ((4 + 2 * Real.sqrt 3) ^ 4) ^ 2 := by ring
      rw [this, h4]; nlinarith [hsq3_sq]
    have h10 : (4 + 2 * Real.sqrt 3) ^ 10 = (4 + 2 * Real.sqrt 3) ^ 8 * (4 + 2 * Real.sqrt 3) ^ 2 := by ring
    rw [h10, h8, h2]; nlinarith [hsq3_sq]
  have h10_lt : (4 + 2 * Real.sqrt 3) ^ 10 < (2 : ℝ) ^ 29 := by
    rw [hexp10]
    have hsq_lt : (154947584 * Real.sqrt 3) ^ 2 < (268493824 : ℝ) ^ 2 := by
      have hrew : (154947584 * Real.sqrt 3) ^ 2 = 154947584 ^ 2 * (Real.sqrt 3) ^ 2 := by ring
      rw [hrew, hsq3_sq]; norm_num
    have hlin : 154947584 * Real.sqrt 3 < 268493824 := by
      nlinarith [Real.sqrt_nonneg 3]
    norm_num at hlin ⊢; linarith
  have hpow20 : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ 20 < ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ 20 := by
    have hlhs : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ 20 = (4 + 2 * Real.sqrt 3) ^ 10 / (2 : ℝ) ^ 10 := by
      rw [div_pow, show (1 + Real.sqrt 3) ^ 20 = ((1 + Real.sqrt 3) ^ 2) ^ 10 by ring, hbase_sq,
        show (Real.sqrt 2) ^ 20 = ((Real.sqrt 2) ^ 2) ^ 10 by ring, hsq2_sq]
    have hrhs : ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ 20 = (2 : ℝ) ^ 19 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hlhs, hrhs, div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 19 * (2 : ℝ) ^ 10 = (2 : ℝ) ^ 29 := by ring
    linarith
  have hlt := Real.rpow_lt_rpow (by positivity) hpow20 (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)
  rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity),
    show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast ((2 : ℝ) ^ _) 20, ← Real.rpow_mul (by positivity),
    show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at hlt
  exact hlt

private theorem compOddCount_mod_pow_two (k n : ℕ) :
    compOddCount k (n % 2 ^ k) = compOddCount k n := by
  rw [compOddCount_eq_card_true, compOddCount_eq_card_true, compParityVec_mod]

/-- **Theorem 2.3 (Quantitative Terras–Chernoff Power-Saving Bound on Minimal Orbit Seeds)**:
for EVERY `X ≥ 1`, at most `5 * X^(19/20)` positive integers up to `X` are minimal on their
Collatz orbit. -/
theorem card_isMinimalOnOrbit_le (X : ℕ) (hX : 1 ≤ X) :
    (((Finset.Icc 1 X).filter IsMinimalOnOrbit).card : ℝ) ≤ 5 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  by_cases hsmall : X ≤ 16
  · have hcard : ((Finset.Icc 1 X).filter IsMinimalOnOrbit).card ≤ X := by
      calc ((Finset.Icc 1 X).filter IsMinimalOnOrbit).card ≤ (Finset.Icc 1 X).card :=
            Finset.card_filter_le _ _
        _ = X := by simp
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hX16 : (X : ℝ) ≤ 16 := by exact_mod_cast hsmall
    have hX20 : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ 5 := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (16 : ℝ) ^ ((1 : ℝ) / 20) :=
        Real.rpow_le_rpow (by positivity) hX16 (by norm_num)
      have h2 : (16 : ℝ) ^ ((1 : ℝ) / 20) ≤ (16 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (16 : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 := by
        have hp : ((16 : ℝ) ^ ((1 : ℝ) / 20)) ^ 20 ≤ (2 : ℝ) ^ 20 := by
          rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (16 : ℝ) ^ ((1 : ℝ) / 20))
          (le_refl ((16 : ℝ) ^ ((1 : ℝ) / 20))) 20,
          Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 20),
          show (((16 : ℝ) ^ ((1 : ℝ) / 20)) ^ 20) ^ ((1 : ℝ) / 20) = (16 : ℝ) ^ ((1 : ℝ) / 20) by
            rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity)]; norm_num,
          show ((2 : ℝ) ^ 20) ^ ((1 : ℝ) / 20) = 2 by
            rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity)]; norm_num]
      linarith
    have hsplit : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; norm_num
    calc (((Finset.Icc 1 X).filter IsMinimalOnOrbit).card : ℝ)
        ≤ (X : ℝ) := Nat.cast_le.mpr hcard
      _ = (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((19 : ℝ) / 20) := hsplit
      _ ≤ 5 * (X : ℝ) ^ ((19 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right hX20 (by positivity)
  · have hX17 : 17 ≤ X := by omega
    let K : ℕ := Nat.log 2 X
    have h2K_le : 2 ^ K ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hX_lt : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hK4 : 4 ≤ K := by
      have h16 : 2 ^ 4 ≤ X := by omega
      exact Nat.le_log_of_pow_le (by decide) h16
    let B : ℕ := 2 ^ (K / 2 + 1)
    have hB_sq : 2 ^ (K + 1) ≤ B ^ 2 := by
      dsimp only [B]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    -- Split `S = (Icc 1 X).filter IsMinimalOnOrbit` into `n ≤ B` and `B < n`
    let S := (Finset.Icc 1 X).filter IsMinimalOnOrbit
    let Slow := S.filter (fun n => n ≤ B)
    let Shigh := S.filter (fun n => ¬ (n ≤ B))
    have hcard_split : S.card = Slow.card + Shigh.card := by
      have hdisj : Disjoint Slow Shigh := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        exact (Finset.mem_filter.mp hn2).2 (Finset.mem_filter.mp hn1).2
      have hunion : Slow ∪ Shigh = S := by
        ext n
        simp only [Slow, Shigh, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hlow_card : Slow.card ≤ B := by
      have hsub : Slow ⊆ Finset.Icc 1 B := by
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn.1).1).1, hn.2⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    -- Every `n ∈ Shigh` has `2^(K - 1) < 3^(compOddCount K (n % 2^K))`
    let badRes : Finset (Fin (2 ^ K)) :=
      Finset.univ.filter (fun r : Fin (2 ^ K) => 2 ^ (K - 1) < 3 ^ compOddCount K r.1)
    have hhigh_bad : ∀ n ∈ Shigh,
        (⟨n % 2 ^ K, Nat.mod_lt n (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)) ∈ badRes := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn with ⟨hnS, hnB⟩
      rw [Finset.mem_filter] at hnS
      rcases hnS with ⟨_, hmin⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [compOddCount_mod_pow_two]
      by_contra hle
      push Not at hle
      set m := compOddCount K n
      have hmk : m ≤ K := compOddCount_le K n
      have h9le12 : 9 ^ m ≤ 4 ^ m * 3 ^ m := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) m
      have h3sq : (3 ^ m) ^ 2 = 9 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      have h4m : (2 ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      have hsq_lt : (2 * 3 ^ m) ^ 2 < (n * 2 ^ m) ^ 2 := by
        have hBn : B < n := by omega
        have hB2_lt : B ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hBn (by decide)
        have h2K1_lt : 2 ^ (K + 1) < n ^ 2 := lt_of_le_of_lt hB_sq hB2_lt
        have h2K1_eq : 2 ^ (K + 1) = 4 * 2 ^ (K - 1) := by
          have h1 : 2 ^ (K + 1) = 2 * 2 ^ K := pow_succ' 2 K
          have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := two_pow_eq_two_mul_pred (by omega)
          omega
        calc (2 * 3 ^ m) ^ 2 = 4 * (3 ^ m) ^ 2 := by ring
          _ = 4 * 9 ^ m := by rw [h3sq]
          _ ≤ 4 * (4 ^ m * 3 ^ m) := Nat.mul_le_mul_left 4 h9le12
          _ = (4 * 3 ^ m) * (2 ^ m) ^ 2 := by rw [h4m]; ring
          _ ≤ (4 * 2 ^ (K - 1)) * (2 ^ m) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hle)
          _ = 2 ^ (K + 1) * (2 ^ m) ^ 2 := by rw [h2K1_eq]
          _ < n ^ 2 * (2 ^ m) ^ 2 :=
              Nat.mul_lt_mul_of_pos_right h2K1_lt (pow_pos (Nat.two_pow_pos m) 2)
          _ = (n * 2 ^ m) ^ 2 := by ring
      have hlin_lt : 2 * 3 ^ m < n * 2 ^ m := by
        by_contra hge
        push Not at hge
        have := Nat.pow_le_pow_left hge 2
        omega
      -- Now `compConst K n ≤ 2^(K-m) * 3^m` and `2^(K-m) * 3^m < 2^(K-1) * n ≤ (2^K - 3^m) * n`
      have hC_lt : compConst K n < 2 ^ (K - 1) * n := by
        have hC_le : compConst K n ≤ 2 ^ (K - m) * 3 ^ m := compConst_le_pow_two_mul_pow_three K n
        have hmul_lt : 2 ^ (K - m) * (2 * 3 ^ m) < 2 ^ (K - m) * (n * 2 ^ m) :=
          Nat.mul_lt_mul_of_pos_left hlin_lt (Nat.two_pow_pos _)
        have hpow_comb : 2 ^ (K - m) * 2 ^ m = 2 ^ K := by
          rw [← pow_add, Nat.sub_add_cancel hmk]
        have h2K_eq : 2 ^ K = 2 * 2 ^ (K - 1) := two_pow_eq_two_mul_pred (by omega)
        have hstrict : 2 * (2 ^ (K - m) * 3 ^ m) < 2 * (2 ^ (K - 1) * n) := by
          calc 2 * (2 ^ (K - m) * 3 ^ m) = 2 ^ (K - m) * (2 * 3 ^ m) := by ring
            _ < 2 ^ (K - m) * (n * 2 ^ m) := hmul_lt
            _ = (2 ^ (K - m) * 2 ^ m) * n := by ring
            _ = 2 ^ K * n := by rw [hpow_comb]
            _ = 2 * (2 ^ (K - 1) * n) := by rw [h2K_eq]; ring
        omega
      have haff : 2 ^ K * compIter K n = 3 ^ m * n + compConst K n := comp_affine K n
      have h2K_sub : 2 ^ (K - 1) + 3 ^ m ≤ 2 ^ K := by
        have h2K_eq : 2 ^ K = 2 * 2 ^ (K - 1) := two_pow_eq_two_mul_pred (by omega)
        omega
      have hcomp_lt : compIter K n < n := by
        have h1 : 2 ^ K * compIter K n < 2 ^ K * n := by
          calc 2 ^ K * compIter K n = 3 ^ m * n + compConst K n := haff
            _ < 3 ^ m * n + 2 ^ (K - 1) * n := Nat.add_lt_add_left hC_lt _
            _ = (2 ^ (K - 1) + 3 ^ m) * n := by ring
            _ ≤ 2 ^ K * n := Nat.mul_le_mul_right n h2K_sub
        exact Nat.lt_of_mul_lt_mul_left h1
      have hminK : n ≤ compIter K n := by
        have := hmin (K + compOddCount K n)
        rwa [collatzIter_compIter] at this
      omega
    -- Map `Shigh` injectively into `badRes ×ˢ Finset.range 2` via `n ↦ (n % 2^K, n / 2^K)`
    have hhigh_card : Shigh.card ≤ 2 * badRes.card := by
      have hinj : Shigh.card ≤ (badRes ×ˢ Finset.range 2).card := by
        refine Finset.card_le_card_of_injOn
          (fun n => ((⟨n % 2 ^ K, Nat.mod_lt n (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)), n / 2 ^ K))
          ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          refine ⟨hhigh_bad n hn, ?_⟩
          have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
          have hn_lt : n < 2 ^ K * 2 := by
            have : 2 ^ (K + 1) = 2 ^ K * 2 := by rw [pow_succ]
            omega
          exact Nat.div_lt_of_lt_mul (by linarith)
        · intro a _ b _ hab
          have hmod : a % 2 ^ K = b % 2 ^ K := congrArg (fun p => p.1.val) hab
          have hdiv : a / 2 ^ K = b / 2 ^ K := congrArg Prod.snd hab
          have ha := Nat.div_add_mod a (2 ^ K)
          have hb := Nat.div_add_mod b (2 ^ K)
          rw [← ha, ← hb, hdiv, hmod]
      rw [Finset.card_product, Finset.card_range] at hinj
      omega
    -- Relate `badRes.card` to binomial sum via Terras's `card_compOddCount_eq`
    have hbad_eq : badRes.card =
        ∑ m ∈ (Finset.range (K + 1)).filter (fun m => 2 ^ (K - 1) < 3 ^ m), Nat.choose K m := by
      have hpart : badRes.card =
          ∑ m ∈ (Finset.range (K + 1)).filter (fun m => 2 ^ (K - 1) < 3 ^ m),
            (badRes.filter (fun r => compOddCount K r.1 = m)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext r
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
          constructor
          · intro hr
            refine ⟨compOddCount K r.1, ⟨Nat.lt_succ_of_le (compOddCount_le K r.1), ?_⟩, hr, rfl⟩
            exact (Finset.mem_filter.mp hr).2
          · rintro ⟨_, _, hr, _⟩; exact hr
        · intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)
      rw [hpart]
      apply Finset.sum_congr rfl
      intro m hm
      have hgt : 2 ^ (K - 1) < 3 ^ m := (Finset.mem_filter.mp hm).2
      rw [← card_compOddCount_eq K m]
      congr 1; ext r
      simp only [badRes, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ hgt, h⟩
    -- Combine low and high bounds in `ℝ`
    have h2K_R : (2 : ℝ) ^ K ≤ (X : ℝ) := by exact_mod_cast h2K_le
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2pow_le_X : ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ K ≤ (X : ℝ) ^ ((19 : ℝ) / 20) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) h2K_R (by norm_num)
    have hbad_R : (badRes.card : ℝ) ≤ Real.sqrt 2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      rw [hbad_eq, Nat.cast_sum]
      have hch := sum_choose_three_pow_gt_le_chernoff K
      have hlt := one_add_sqrt_three_div_sqrt_two_lt_rpow_19_20
      have hpow_le : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ K ≤ ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ K :=
        pow_le_pow_left₀ (by positivity) hlt.le K
      calc _ ≤ Real.sqrt 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ K := hch
        _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ K :=
            mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg 2)
        _ ≤ Real.sqrt 2 * (X : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left h2pow_le_X (Real.sqrt_nonneg 2)
    have hB_le : (B : ℝ) ≤ 2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      have hB2_le : (B : ℝ) ^ 2 ≤ 4 * (X : ℝ) := by
        have hnat : B ^ 2 ≤ 4 * 2 ^ K := by
          dsimp only [B]; rw [← pow_mul]
          have : 2 ^ ((K / 2 + 1) * 2) ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_add] at this; norm_num at this; linarith
        have hR : (B : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ K := by exact_mod_cast hnat
        linarith
      have hB_half : (B : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq : (B : ℝ) ^ 2 ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
          norm_num; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) B, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) X) ((1 : ℝ) / 2)]
      have hhalf_le : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((19 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      linarith
    have h2sq2_lt3 : 2 * Real.sqrt 2 < 3 := by
      have : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hS_R : (S.card : ℝ) ≤ (B : ℝ) + 2 * (badRes.card : ℝ) := by
      have hnat : S.card ≤ B + 2 * badRes.card := by omega
      exact_mod_cast hnat
    have h2bad : 2 * (badRes.card : ℝ) ≤ 2 * Real.sqrt 2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      linarith
    have h3bad : 2 * Real.sqrt 2 * (X : ℝ) ^ ((19 : ℝ) / 20) ≤ 3 * (X : ℝ) ^ ((19 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right h2sq2_lt3.le (by positivity)
    dsimp only [S] at hS_R
    linarith

/-- **Power-Saving Corollary #1**: minimal divergent seeds satisfy `|{n ≤ X | IsDivergentMin n}| ≤ 5 * X^(19/20)`. -/
theorem card_isDivergentMin_le (X : ℕ) (hX : 1 ≤ X) :
    (((Finset.Icc 1 X).filter IsDivergentMin).card : ℝ) ≤ 5 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  have hsub : ((Finset.Icc 1 X).filter IsDivergentMin).card ≤
      ((Finset.Icc 1 X).filter IsMinimalOnOrbit).card := by
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  exact le_trans (Nat.cast_le.mpr hsub) (card_isMinimalOnOrbit_le X hX)

/-- **Power-Saving Corollary #2**: minimal elements of nontrivial cycles satisfy `≤ 5 * X^(19/20)`. -/
theorem card_nontrivialCycleMin_le (X : ℕ) (hX : 1 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n => IsPeriodic n ∧ ¬ ReachesOne n ∧ IsMinimalOnOrbit n)).card : ℝ) ≤
      5 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  have hsub :
      ((Finset.Icc 1 X).filter (fun n => IsPeriodic n ∧ ¬ ReachesOne n ∧ IsMinimalOnOrbit n)).card ≤
      ((Finset.Icc 1 X).filter IsMinimalOnOrbit).card := by
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2.2⟩
  exact le_trans (Nat.cast_le.mpr hsub) (card_isMinimalOnOrbit_le X hX)

/-- **Power-Saving Corollary #3**: minimal Collatz counterexamples satisfy `≤ 5 * X^(19/20)`. -/
theorem card_minimalCounterexample_le (X : ℕ) (hX : 1 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n ∧ IsMinimalOnOrbit n)).card : ℝ) ≤
      5 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  have hsub : ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n ∧ IsMinimalOnOrbit n)).card ≤
      ((Finset.Icc 1 X).filter IsMinimalOnOrbit).card := by
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  exact le_trans (Nat.cast_le.mpr hsub) (card_isMinimalOnOrbit_le X hX)

end TerrasChernoff

/-!
## 3. Prime-Modulus Jensen Invariance (`γ(m · 3^k) = γ(3^k)` for `Nat.Coprime m 6`)
-/

section PrimeModulusInvariance

/-- Fiberwise 3-lift minimum on `Fin (3^(k-1)) × α` for a fixed auxiliary coordinate `a : α`. -/
def liftMin3Prod {k : ℕ} (hk : 2 ≤ k) {α : Type*}
    (c : Fin (3 ^ (k - 1)) → α → ℝ) (r : Fin (3 ^ (k - 2))) (a : α) : ℝ :=
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  min (c ⟨r.val, by have := r.isLt; omega⟩ a)
    (min (c ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ a)
         (c ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩ a))

private theorem sum_liftMin3Prod_le {k : ℕ} (hk : 2 ≤ k) {α : Type*} [Fintype α]
    (c : Fin (3 ^ (k - 1)) → α → ℝ) (r : Fin (3 ^ (k - 2))) :
    ∑ a : α, liftMin3Prod hk c r a ≤ liftMin3 hk (fun i => ∑ a : α, c i a) r := by
  unfold liftMin3
  refine le_min ?_ (le_min ?_ ?_)
  · apply Finset.sum_le_sum; intro a _; exact min_le_left _ _
  · apply Finset.sum_le_sum; intro a _; exact le_trans (min_le_right _ _) (min_le_left _ _)
  · apply Finset.sum_le_sum; intro a _; exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- **General Product Jensen Invariance Theorem**: for ANY finite auxiliary space `α` with ANY
three bijections `e4, e1, e3 : α ≃ α`, any feasible vector `c : Fin (3^(k-1)) → α → ℝ` of the
product Krasikov–Lagarias system at `λ > 0` projects via `c̄ i := ∑ a : α, c i a` to a feasible
vector of the pure `mod 3^k` system at the exact same `λ`. -/
theorem krasikov_product_jensen_invariance {k : ℕ} (hk : 2 ≤ k) {α : Type*} [Fintype α]
    (e4 e1 e3 : α ≃ α) {lam : ℝ} (hlam : 0 < lam)
    (c : Fin (3 ^ (k - 1)) → α → ℝ)
    (hineq : ∀ (i : Fin (3 ^ (k - 1))) (a : α),
      c i a ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ (e4 a) +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3Prod hk c ⟨r1 k i.val, r1_lt k i.val⟩ (e1 a)
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3Prod hk c ⟨r3 k i.val, r3_lt k i.val⟩ (e3 a)
        else 0)) :
    let cbar : Fin (3 ^ (k - 1)) → ℝ := fun i => ∑ a : α, c i a
    ∀ i : Fin (3 ^ (k - 1)),
      cbar i ≤
        lam ^ (-2 : ℝ) * cbar ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cbar ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cbar ⟨r3 k i.val, r3_lt k i.val⟩
        else 0) := by
  intro cbar i
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun a _ => hineq i a)
  simp only [Finset.sum_add_distrib] at hsum
  have hs4 : ∑ a : α, lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ (e4 a) =
      lam ^ (-2 : ℝ) * cbar ⟨next4 k i.val, next4_lt k i.val⟩ := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv e4 _ (c ⟨next4 k i.val, next4_lt k i.val⟩) (fun _ => rfl)
  have hs1 :
      (∑ a : α, if i.val % 3 = 0 then
        lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3Prod hk c ⟨r1 k i.val, r1_lt k i.val⟩ (e1 a) else 0) ≤
      (if i.val % 3 = 0 then
        lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cbar ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
    split_ifs
    · rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hlam.le _)
      rw [Fintype.sum_equiv e1 _ (liftMin3Prod hk c ⟨r1 k i.val, r1_lt k i.val⟩) (fun _ => rfl)]
      exact sum_liftMin3Prod_le hk c ⟨r1 k i.val, r1_lt k i.val⟩
    · simp
  have hs3 :
      (∑ a : α, if i.val % 3 = 2 then
        lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3Prod hk c ⟨r3 k i.val, r3_lt k i.val⟩ (e3 a) else 0) ≤
      (if i.val % 3 = 2 then
        lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cbar ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    split_ifs
    · rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hlam.le _)
      rw [Fintype.sum_equiv e3 _ (liftMin3Prod hk c ⟨r3 k i.val, r3_lt k i.val⟩) (fun _ => rfl)]
      exact sum_liftMin3Prod_le hk c ⟨r3 k i.val, r3_lt k i.val⟩
    · simp
  dsimp only [cbar] at hs4 hs1 hs3 ⊢
  linarith

private noncomputable def affineModEquiv {m : ℕ} (hm : 0 < m) (a b : ℕ) (hcop : Nat.Coprime a m) :
    Fin m ≃ Fin m :=
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  Equiv.ofBijective (fun x : Fin m => ⟨(a * x.val + b) % m, Nat.mod_lt _ hm⟩) <| by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    have heq : (a * x.val + b) % m = (a * y.val + b) % m := congrArg Fin.val hxy
    have hmodeq : a * x.val + b ≡ a * y.val + b [MOD m] := heq
    have hmul : a * x.val ≡ a * y.val [MOD m] := Nat.ModEq.add_right_cancel' b hmodeq
    have hxy_mod : x.val ≡ y.val [MOD m] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
    exact Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy_mod
      exact hxy_mod)

/-- **Prime-Modulus Jensen Invariance (`γ(m · 3^k) = γ(3^k)` for every `m ≥ 1` coprime to `6`)**:
refining the Krasikov–Lagarias system by any auxiliary modulus `m` with `Nat.Coprime m 6` (such as
`m = 5, 7, 11, ...`) yields zero increase in feasible `λ`, because `(4x) % m`, `3⁻¹(4x - 2) % m`,
and `3⁻¹(2x - 1) % m` are bijections on `Fin m`. -/
theorem krasikov_prime_modulus_jensen_invariance {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hcop : Nat.Coprime m 6) {lam : ℝ} (hlam : 0 < lam)
    (c : Fin (3 ^ (k - 1)) → Fin m → ℝ)
    (inv3 : ℕ) (hinv3 : Nat.Coprime inv3 m)
    (hineq : ∀ (i : Fin (3 ^ (k - 1))) (a : Fin m),
      c i a ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩
          ⟨(4 * a.val) % m, Nat.mod_lt _ hm⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) *
            liftMin3Prod hk c ⟨r1 k i.val, r1_lt k i.val⟩
              ⟨(4 * inv3 * a.val + (m - 2 * inv3 % m)) % m, Nat.mod_lt _ hm⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) *
            liftMin3Prod hk c ⟨r3 k i.val, r3_lt k i.val⟩
              ⟨(2 * inv3 * a.val + (m - inv3 % m)) % m, Nat.mod_lt _ hm⟩
        else 0)) :
    let cbar : Fin (3 ^ (k - 1)) → ℝ := fun i => ∑ a : Fin m, c i a
    ∀ i : Fin (3 ^ (k - 1)),
      cbar i ≤
        lam ^ (-2 : ℝ) * cbar ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cbar ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cbar ⟨r3 k i.val, r3_lt k i.val⟩
        else 0) := by
  have hcop23 : Nat.Coprime m (2 * 3) := hcop
  have h2m : Nat.Coprime 2 m := (Nat.coprime_mul_iff_right.mp hcop23).1.symm
  have hcop4 : Nat.Coprime 4 m := by
    simpa [show (4 : ℕ) = 2 * 2 by decide] using h2m.mul_left h2m
  let e4 : Fin m ≃ Fin m := affineModEquiv hm 4 0 hcop4
  let e1 : Fin m ≃ Fin m := affineModEquiv hm (4 * inv3) (m - 2 * inv3 % m) (hcop4.mul_left hinv3)
  let e3 : Fin m ≃ Fin m := affineModEquiv hm (2 * inv3) (m - inv3 % m) (h2m.mul_left hinv3)
  exact krasikov_product_jensen_invariance hk e4 e1 e3 hlam c (fun i a => by
    simpa [e4, e1, e3, affineModEquiv] using hineq i a)

end PrimeModulusInvariance

/-!
## 4. Generalized Adelic and Unbounded-`twoVal (n + 1)` Lyapunov Obstructions
-/

section LyapunovObstructions

private theorem syracuseStep_mul_two_pow_sub_one {q r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    syracuseStep (q * 2 ^ r - 1) = 3 * q * 2 ^ (r - 1) - 1 := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred (by omega)
  have h2r1 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := two_pow_eq_two_mul_pred (by omega)
  have hge1 : 1 ≤ q * 2 ^ (r - 1) := by
    have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
    nlinarith
  have h3p1 : 3 * (q * 2 ^ r - 1) + 1 = 2 * (3 * q * 2 ^ (r - 1) - 1) := by
    have hmul1 : q * 2 ^ r = 2 * (q * 2 ^ (r - 1)) := by rw [h2r]; ring
    have hmul3 : 3 * q * 2 ^ (r - 1) = 3 * (q * 2 ^ (r - 1)) := by ring
    rw [hmul1, hmul3]; omega
  have hodd_rhs : (3 * q * 2 ^ (r - 1) - 1) % 2 = 1 := by
    have hmul : 3 * q * 2 ^ (r - 1) = 2 * (3 * q * 2 ^ (r - 2)) := by rw [h2r1]; ring
    have hpos : 1 ≤ 3 * q * 2 ^ (r - 2) := by
      have : 1 ≤ 2 ^ (r - 2) := Nat.one_le_pow _ 2 (by decide)
      nlinarith
    rw [hmul]; omega
  unfold syracuseStep
  rw [h3p1, stripTwos_even (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
    stripTwos_odd_self hodd_rhs]

/-- Exact Syracuse orbit of `2^r - 1`: `syracuseIter L (2^r - 1) = 3^L * 2^(r - L) - 1` for all `L < r`. -/
theorem syracuseIter_two_pow_sub_one (L r : ℕ) (hLr : L < r) :
    syracuseIter L (2 ^ r - 1) = 3 ^ L * 2 ^ (r - L) - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [syracuseIter_succ', ih (by omega)]
    have h3ge : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
    have hstep := syracuseStep_mul_two_pow_sub_one (q := 3 ^ L) (r := r - L) h3ge (by omega)
    rw [hstep, show r - L - 1 = r - (L + 1) by omega, pow_succ']

/-- Exact compressed Collatz orbit of `2^r - 1`: `compIter L (2^r - 1) = 3^L * 2^(r - L) - 1` for `L ≤ r`. -/
theorem compIter_two_pow_sub_one (L r : ℕ) (hLr : L ≤ r) :
    compIter L (2 ^ r - 1) = 3 ^ L * 2 ^ (r - L) - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [compIter_succ', ih (by omega)]
    have h2r : 2 ^ (r - L) = 2 * 2 ^ (r - (L + 1)) := by
      have h := two_pow_eq_two_mul_pred (k := r - L) (by omega)
      rwa [show r - L - 1 = r - (L + 1) by omega] at h
    have hge1 : 1 ≤ 3 ^ L * 2 ^ (r - (L + 1)) := by
      have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow _ 3 (by decide)
      have h2 : 1 ≤ 2 ^ (r - (L + 1)) := Nat.one_le_pow _ 2 (by decide)
      nlinarith
    have hodd : (3 ^ L * 2 ^ (r - L) - 1) % 2 = 1 := by
      have hmul : 3 ^ L * 2 ^ (r - L) = 2 * (3 ^ L * 2 ^ (r - (L + 1))) := by rw [h2r]; ring
      rw [hmul]; omega
    rw [compStep_odd hodd]
    have h3p1 : 3 * (3 ^ L * 2 ^ (r - L) - 1) + 1 = 2 * (3 ^ (L + 1) * 2 ^ (r - (L + 1)) - 1) := by
      have hmul1 : 3 ^ L * 2 ^ (r - L) = 2 * (3 ^ L * 2 ^ (r - (L + 1))) := by rw [h2r]; ring
      have hmul3 : 3 ^ (L + 1) * 2 ^ (r - (L + 1)) = 3 * (3 ^ L * 2 ^ (r - (L + 1))) := by
        rw [pow_succ']; ring
      rw [hmul1, hmul3]; omega
    rw [h3p1, Nat.mul_div_cancel_left _ (by decide)]

/-- **Theorem 4.2 (Generalized Continuous/Bounded Adelic Lyapunov Obstruction)**:
for any bounded functions `Φ₂, Φ₃ : ℕ → ℝ` (in particular, any continuous functions on `ℤ₂×` and `ℤ₃`),
the coupled height `H n := log₂ n + Φ₂ n + Φ₃ n` fails to descend: for EVERY `M > 0`, there is `L₀ ≥ 1`
such that for ALL `L ≥ L₀` and ANY congruence depth `m ≥ 1`, there exists an odd `n > 1` with
`3^m ∣ n` and `2^m ∣ n + 1` (arbitrarily close to `(-1, 0) ∈ ℤ₂× × ℤ₃`) satisfying
`H (syracuseIter L n) - H n > M`. -/
theorem no_bounded_adelic_lyapunov (Φ₂ Φ₃ : ℕ → ℝ) (B : ℝ)
    (hΦ₂ : ∀ n, |Φ₂ n| ≤ B) (hΦ₃ : ∀ n, |Φ₃ n| ≤ B) :
    let H : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log 2 + Φ₂ n + Φ₃ n
    ∀ M : ℝ, 0 < M → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, 1 ≤ m →
      ∃ n : ℕ, 1 < n ∧ Odd n ∧ 3 ^ m ∣ n ∧ 2 ^ m ∣ n + 1 ∧ H (syracuseIter L n) - H n > M := by
  intro H M hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (Φ₂ 0)) (hΦ₂ 0)
  have hstep_pos : 0 < Real.log (3 / 2 : ℝ) / Real.log 2 := div_pos hlog32_pos hlog2_pos
  let L₀ : ℕ := max 1 (⌈(M + 4 * B + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2)⌉₊ + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL m hm => ?_⟩
  -- Pick `k = max m (L + 2)` so `r = 2 * 3^(k - 1) ≥ max m (L + 2)` and `3^m ∣ 2^r - 1` (Hensel lift!)
  let k : ℕ := max m (L + 2)
  let r : ℕ := 2 * 3 ^ (k - 1)
  have hk1 : 1 ≤ k := le_trans hm (le_max_left _ _)
  have h3pow_ge : k ≤ 3 ^ (k - 1) := by
    have haux : ∀ t : ℕ, t + 1 ≤ 3 ^ t := by
      intro t
      induction t with
      | zero => decide
      | succ t ih => rw [pow_succ]; omega
    have := haux (k - 1)
    omega
  have hr_ge_L2 : L + 2 ≤ r := by
    have : L + 2 ≤ k := le_max_right _ _
    dsimp only [r]; omega
  have hr_ge_m : m ≤ r := by
    have : m ≤ k := le_max_left _ _
    dsimp only [r]; omega
  let n : ℕ := 2 ^ r - 1
  have h2r_ge4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hn_gt1 : 1 < n := by dsimp only [n]; omega
  have hn_odd : Odd n := by
    refine ⟨2 ^ (r - 1) - 1, ?_⟩
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred (by omega)
    have hge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
    dsimp only [n]; omega
  have h3m_dvd : 3 ^ m ∣ n := by
    rcases two_pow_two_mul_three_pow_hensel hk1 with ⟨t, _, ht⟩
    have hk_dvd : 3 ^ k ∣ n := ⟨t, by dsimp only [n, r]; rw [ht, Nat.add_sub_cancel_left, mul_comm]⟩
    exact dvd_trans (Nat.pow_dvd_pow 3 (le_max_left m (L + 2))) hk_dvd
  have h2m_dvd : 2 ^ m ∣ n + 1 := by
    have hrew : n + 1 = 2 ^ r := by dsimp only [n]; omega
    rw [hrew]; exact Nat.pow_dvd_pow 2 hr_ge_m
  -- Lower bound `log₂(syracuseIter L n) - log₂ n ≥ L * log₂(3/2) - 1`
  have hiter : syracuseIter L n = 3 ^ L * 2 ^ (r - L) - 1 :=
    syracuseIter_two_pow_sub_one L r (by omega)
  have hratio : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ L ≤ (syracuseIter L n : ℝ) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, le_div_iff₀ hn_pos, hiter]
    have h32_ge2 : 2 ≤ 3 ^ L * 2 ^ (r - L) := by
      have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow _ 3 (by decide)
      have h2 : 2 ≤ 2 ^ (r - L) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (r - L) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hnat_le : 3 ^ L * 2 ^ (r - L) ≤ 2 * (3 ^ L * 2 ^ (r - L) - 1) := by omega
    have hR1 : (3 : ℝ) ^ L * (2 : ℝ) ^ (r - L) ≤ 2 * ((3 ^ L * 2 ^ (r - L) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ r := by
      have : n ≤ 2 ^ r := Nat.sub_le _ _
      exact_mod_cast this
    have h2r_split : (2 : ℝ) ^ r = (2 : ℝ) ^ L * (2 : ℝ) ^ (r - L) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : (1 / 2 : ℝ) * ((3 : ℝ) ^ L / (2 : ℝ) ^ L) * (n : ℝ) ≤
        (1 / 2 : ℝ) * ((3 : ℝ) ^ L / (2 : ℝ) ^ L) * (2 : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hn_le (by positivity)
    have hsimp : (1 / 2 : ℝ) * ((3 : ℝ) ^ L / (2 : ℝ) ^ L) * (2 : ℝ) ^ r =
        (1 / 2 : ℝ) * ((3 : ℝ) ^ L * (2 : ℝ) ^ (r - L)) := by
      rw [h2r_split]; field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]
    linarith
  have hlog_diff : (L : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) - 1 ≤
      Real.log (syracuseIter L n : ℝ) / Real.log 2 - Real.log (n : ℝ) / Real.log 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsyr_pos : (0 : ℝ) < (syracuseIter L n : ℝ) := by
      rw [hiter]
      have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow _ 3 (by decide)
      have h2 : 2 ≤ 2 ^ (r - L) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (r - L) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 2 ≤ 3 ^ L * 2 ^ (r - L) := by nlinarith
      exact Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_div (ne_of_gt hsyr_pos) (ne_of_gt hn_pos),
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlog2_pos.le
    rw [sub_div, add_div, neg_div, div_self (ne_of_gt hlog2_pos), mul_div_assoc] at hdiv
    linarith
  have hL_big : M + 4 * B + 2 < (L : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) := by
    have hceil : (M + 4 * B + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2) < (L₀ : ℝ) := by
      have h1 : (⌈(M + 4 * B + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2)⌉₊ : ℝ) + 1 ≤ (L₀ : ℝ) := by
        exact_mod_cast (le_max_right 1 (⌈(M + 4 * B + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2)⌉₊ + 1))
      linarith [Nat.le_ceil ((M + 4 * B + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2))]
    have hL₀_le : (L₀ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
    have hlt := lt_of_lt_of_le hceil hL₀_le
    exact (div_lt_iff₀ hstep_pos).mp hlt
  have hb1 := abs_le.mp (hΦ₂ (syracuseIter L n))
  have hb2 := abs_le.mp (hΦ₂ n)
  have hb3 := abs_le.mp (hΦ₃ (syracuseIter L n))
  have hb4 := abs_le.mp (hΦ₃ n)
  refine ⟨n, hn_gt1, hn_odd, h3m_dvd, h2m_dvd, ?_⟩
  dsimp only [H]
  linarith

private theorem two_pow_odd_mod_three (t : ℕ) : 2 ^ (2 * t + 1) % 3 = 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private theorem twoVal_pow_two (r : ℕ) : twoVal (2 ^ r) = r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ', twoVal_even (by positivity) (by omega), Nat.mul_div_cancel_left _ (by decide), ih]

/-- **Theorem 4.3 (Explicit Counterexample Family to Unbounded `twoVal (n + 1)` Potentials)**:
for every `t : ℕ` (`r = 2*t + 3` odd `≥ 3`), the odd integer `n_r = (2^(2*t + 5) - 5) / 3` satisfies:
`twoVal (n_r + 1) = 1`, `syracuseStep n_r = 2^(2*t + 3) - 1`, `twoVal (syracuseStep n_r + 1) = 2*t + 3`,
and `compIter (2*t + 3) (syracuseStep n_r) = 3^(2*t + 3) - 1`. -/
theorem unbounded_v2_lyapunov_counterexample (t : ℕ) :
    let r := 2 * t + 3
    let n := (2 ^ (r + 2) - 5) / 3
    3 * n = 2 ^ (r + 2) - 5 ∧
    1 < n ∧
    Odd n ∧
    twoVal (n + 1) = 1 ∧
    syracuseStep n = 2 ^ r - 1 ∧
    twoVal (syracuseStep n + 1) = r ∧
    compIter r (syracuseStep n) = 3 ^ r - 1 := by
  intro r n
  have hmod3 : 2 ^ (r + 2) % 3 = 2 := by
    have : r + 2 = 2 * (t + 2) + 1 := by dsimp only [r]; omega
    rw [this]; exact two_pow_odd_mod_three (t + 2)
  have h2_ge32 : 32 ≤ 2 ^ (r + 2) := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
  have h3n : 3 * n = 2 ^ (r + 2) - 5 := by dsimp only [n]; omega
  have hn_gt1 : 1 < n := by omega
  have h2even : 2 ^ (r + 2) % 2 = 0 := by
    have : 2 ∣ 2 ^ (r + 2) := ⟨2 ^ (r + 1), by rw [pow_succ']⟩
    omega
  have hn_odd_mod : n % 2 = 1 := by omega
  have hn_odd : Odd n := Nat.odd_iff.mpr hn_odd_mod
  -- Compute `twoVal (n + 1) = 1`: `n + 1 = 2 * ((2^(r+1) - 1) / 3)` where the second factor is odd
  have h2r1_ge16 : 16 ≤ 2 ^ (r + 1) := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
  have h2r2_eq : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
  have h3_n1 : 3 * (n + 1) = 2 * (2 ^ (r + 1) - 1) := by omega
  have hhalf_odd : ((n + 1) / 2) % 2 = 1 := by
    have h2r1_even : 2 ^ (r + 1) % 2 = 0 := by
      have : 2 ∣ 2 ^ (r + 1) := ⟨2 ^ r, by rw [pow_succ']⟩
      omega
    omega
  have hv2_n1 : twoVal (n + 1) = 1 := by
    rw [twoVal_even (by omega) (by omega), twoVal_odd hhalf_odd]
  -- Compute `syracuseStep n = 2^r - 1`
  have h2r_ge8 : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
  have h3n1 : 3 * n + 1 = 4 * (2 ^ r - 1) := by
    have h4 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
    omega
  have h2r_odd : (2 ^ r - 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), two_pow_eq_two_mul_pred (by dsimp only [r]; omega)⟩
    omega
  have hsyr : syracuseStep n = 2 ^ r - 1 := by
    unfold syracuseStep
    rw [h3n1, show 4 * (2 ^ r - 1) = 2 * (2 * (2 ^ r - 1)) by ring,
      stripTwos_even (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
      stripTwos_even (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
      stripTwos_odd_self h2r_odd]
  have hv2_syr : twoVal (syracuseStep n + 1) = r := by
    rw [hsyr, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ r), twoVal_pow_two r]
  have hcomp : compIter r (syracuseStep n) = 3 ^ r - 1 := by
    rw [hsyr]
    simpa [Nat.sub_self, pow_zero, mul_one] using compIter_two_pow_sub_one r r le_rfl
  exact ⟨h3n, hn_gt1, hn_odd, hv2_n1, hsyr, hv2_syr, hcomp⟩

/-- **Complete Refutation of `Ψ(n) = log₂ n + c * twoVal (n + 1)`**:
for EVERY `c : ℝ` and EVERY `M > 0`, `Ψ` increases by more than `M` along some Syracuse orbit
(in **1 single Syracuse step** whenever `c > 0`, and along `2^r - 1` whenever `c ≤ 0`). -/
theorem no_trailing_ones_lyapunov (c : ℝ) :
    let Ψ : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log 2 + c * (twoVal (n + 1) : ℝ)
    ∀ M : ℝ, 0 < M → ∃ n : ℕ, 1 < n ∧ Odd n ∧ ∃ L : ℕ, 1 ≤ L ∧ Ψ (syracuseIter L n) - Ψ n > M := by
  intro Ψ M hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hc : 0 < c
  · -- `c > 0`: fails in `L = 1` single Syracuse step via `n = (2^(r+2) - 5) / 3`!
    let t : ℕ := ⌈(M + 2) / (2 * c)⌉₊ + 1
    rcases unbounded_v2_lyapunov_counterexample t with
      ⟨h3n, hn_gt1, hn_odd, hv2_n, hsyr, hv2_syr, _⟩
    let r := 2 * t + 3
    let n := (2 ^ (r + 2) - 5) / 3
    change 3 * n = 2 ^ (r + 2) - 5 at h3n
    change 1 < n at hn_gt1
    change Odd n at hn_odd
    change twoVal (n + 1) = 1 at hv2_n
    change syracuseStep n = 2 ^ r - 1 at hsyr
    change twoVal (syracuseStep n + 1) = r at hv2_syr
    refine ⟨n, hn_gt1, hn_odd, 1, le_rfl, ?_⟩
    have hiter1 : syracuseIter 1 n = syracuseStep n := rfl
    rw [hiter1]
    have h2r_ge8 : 8 ≤ 2 ^ r := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsyr_pos : (0 : ℝ) < (syracuseStep n : ℝ) := by rw [hsyr]; exact Nat.cast_pos.mpr (by omega)
    have hratio_ge : (1 / 2 : ℝ) ≤ (syracuseStep n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, hsyr]
      have h4 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
      have hnat : n ≤ 2 * (2 ^ r - 1) := by omega
      have hR : (n : ℝ) ≤ 2 * ((2 ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog_ge : -1 ≤ Real.log (syracuseStep n : ℝ) / Real.log 2 - Real.log (n : ℝ) / Real.log 2 := by
      have hlog := Real.log_le_log (by norm_num) hratio_ge
      rw [Real.log_div (ne_of_gt hsyr_pos) (ne_of_gt hn_pos),
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hlog2_pos.le
      rw [sub_div, neg_div, div_self (ne_of_gt hlog2_pos)] at hdiv
      exact hdiv
    have hv2_jump : M + 2 < c * ((twoVal (syracuseStep n + 1) : ℝ) - (twoVal (n + 1) : ℝ)) := by
      rw [hv2_syr, hv2_n]
      have hdiff : ((r : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 2 * (t : ℝ) + 2 := by
        dsimp only [r]; push_cast; ring
      rw [hdiff]
      have ht_gt : (M + 2) / (2 * c) < (t : ℝ) := by
        have h1 : (⌈(M + 2) / (2 * c)⌉₊ : ℝ) + 1 = (t : ℝ) := by dsimp only [t]; push_cast; ring
        linarith [Nat.le_ceil ((M + 2) / (2 * c))]
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mp ht_gt
      nlinarith
    dsimp only [Ψ]; linarith
  · -- `c ≤ 0`: `n = 2^r - 1` loses trailing ones (`c * (-L) ≥ 0`) while `log₂` grows by `L * log₂(3/2) - 1`!
    have hc_le : c ≤ 0 := by linarith
    have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hstep_pos : 0 < Real.log (3 / 2 : ℝ) / Real.log 2 := div_pos hlog32_pos hlog2_pos
    let L : ℕ := max 1 (⌈(M + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2)⌉₊ + 1)
    let r : ℕ := L + 2
    let n : ℕ := 2 ^ r - 1
    have h2r_ge8 : 8 ≤ 2 ^ r := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by dsimp only [r, L]; omega)
    have hn_gt1 : 1 < n := by dsimp only [n]; omega
    have hn_odd : Odd n := by
      refine ⟨2 ^ (r - 1) - 1, ?_⟩
      have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred (by dsimp only [r, L]; omega)
      have hge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [n]; omega
    refine ⟨n, hn_gt1, hn_odd, L, le_max_left _ _, ?_⟩
    have hiter : syracuseIter L n = 3 ^ L * 2 ^ 2 - 1 := by
      simpa [n, r] using syracuseIter_two_pow_sub_one L r (by dsimp only [r]; omega)
    -- `twoVal (syracuseIter L n + 1) = twoVal (3^L * 4) = 2 < r = twoVal (n + 1)`
    have hv2_n : twoVal (n + 1) = r := by
      dsimp only [n]; rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ r), twoVal_pow_two r]
    have hv2_iter : twoVal (syracuseIter L n + 1) = 2 := by
      have h3odd : 3 ^ L % 2 = 1 := by
        induction L with
        | zero => decide
        | succ m ihm => rw [pow_succ]; omega
      have hge1 : 1 ≤ 3 ^ L * 2 ^ 2 := by
        have := Nat.one_le_pow L 3 (by decide); nlinarith
      rw [hiter, Nat.sub_add_cancel hge1,
        show 3 ^ L * 2 ^ 2 = 2 * (2 * 3 ^ L) by ring,
        twoVal_even (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
        twoVal_even (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
        twoVal_odd h3odd]
    have hv2_nonneg : 0 ≤ c * ((twoVal (syracuseIter L n + 1) : ℝ) - (twoVal (n + 1) : ℝ)) := by
      rw [hv2_iter, hv2_n]
      have hsub_le : ((2 : ℕ) : ℝ) - (r : ℝ) ≤ 0 := by
        have : 2 ≤ r := by dsimp only [r]; omega
        have hR : ((2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hc_le hsub_le
    -- `log₂(syracuseIter L n) - log₂ n ≥ L * log₂(3/2) - 1 > M`
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsyr_pos : (0 : ℝ) < (syracuseIter L n : ℝ) := by
      rw [hiter]
      have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
      have hge4 : 4 ≤ 3 ^ L * 2 ^ 2 := by nlinarith
      exact Nat.cast_pos.mpr (by omega)
    have hratio : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ L ≤ (syracuseIter L n : ℝ) / (n : ℝ) := by
      rw [div_pow, le_div_iff₀ hn_pos, hiter]
      have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
      have hge4 : 4 ≤ 3 ^ L * 2 ^ 2 := by nlinarith
      have hnat_le : 3 ^ L * 4 ≤ 2 * (3 ^ L * 2 ^ 2 - 1) := by omega
      have hR1 : (3 : ℝ) ^ L * 4 ≤ 2 * ((3 ^ L * 2 ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat_le
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.sub_le (2 ^ r) 1
      have h2r_split : (2 : ℝ) ^ r = (2 : ℝ) ^ L * 4 := by
        dsimp only [r]; rw [pow_add]; norm_num
      calc (1 / 2 : ℝ) * ((3 : ℝ) ^ L / (2 : ℝ) ^ L) * (n : ℝ)
          ≤ (1 / 2 : ℝ) * ((3 : ℝ) ^ L / (2 : ℝ) ^ L) * (2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hn_le (by positivity)
        _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ L * 4) := by
            rw [h2r_split]; field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]
        _ ≤ (1 / 2 : ℝ) * (2 * ((3 ^ L * 2 ^ 2 - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hR1 (by norm_num)
        _ = ((3 ^ L * 2 ^ 2 - 1 : ℕ) : ℝ) := by ring
    have hlog_diff : (L : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) - 1 ≤
        Real.log (syracuseIter L n : ℝ) / Real.log 2 - Real.log (n : ℝ) / Real.log 2 := by
      have hlog := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_div (ne_of_gt hsyr_pos) (ne_of_gt hn_pos),
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hlog2_pos.le
      rw [sub_div, add_div, neg_div, div_self (ne_of_gt hlog2_pos), mul_div_assoc] at hdiv
      linarith
    have hL_big : M + 2 < (L : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) := by
      have h1 : (⌈(M + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2)⌉₊ : ℝ) + 1 ≤ (L : ℝ) := by
        exact_mod_cast le_max_right 1 (⌈(M + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2)⌉₊ + 1)
      have hlt : (M + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2) < (L : ℝ) := by
        linarith [Nat.le_ceil ((M + 2) / (Real.log (3 / 2 : ℝ) / Real.log 2))]
      exact (div_lt_iff₀ hstep_pos).mp hlt
    dsimp only [Ψ]; linarith

end LyapunovObstructions

end
