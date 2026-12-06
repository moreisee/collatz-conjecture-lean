module

public import Collatz.Basic
public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasEightyFiveHundredthsBeyondRecordPiOneBound
public import Collatz.KrasikovLagariasK13TreeAndFirstThirdCert
public import Collatz.KrasikovLagariasEightySixHundredthsPiOneBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supercritical `5x + 1` (`3/8`), `7x + 1` (`1/5`), and Negative-Collatz `3x - 1` Multi-Basin Bounds

This module proves unconditional polynomial lower bounds on finite orbit-basin counting functions
for two supercritical generalizations (`5x + 1`, `7x + 1`) and all three known cycle basins of the
negative-Collatz (`3x - 1`) map using pure `ℕ`/`ℚ` discrete-Mellin verification:

1. **§1 Unified `(a, ord₂)`-Adic Discrete-Mellin Engine & `5x + 1` Bounds (`1/4` at `K = 2`, `3/8` at `K = 5`)**:
   - Generic `(a, ord₂)`-adic `AxTree` / `AxKLParams` difference inequality and Mellin shift theorem.
   - `piOne5_lower_bound_one_fourth_nat` / `_real` (`K = 2`, `5` states, `γ = 1/4`) and
     `piOne5_lower_bound_three_eighths_nat` / `_real` (`K = 5`, `625` states, `γ = 3/8`).
2. **§2 Supercritical `7x + 1` Basin-of-`1` Lower Bound (`K = 4`, `343` states, `γ = 1/5`)**:
   - `piOne7_lower_bound_one_fifth_nat` / `_real` using the same unified `AxKL` engine.
3. **§3 Negative-Integer `3x - 1` Multi-Basin Bounds (`{1}`, `{5, 7}`, `{17..136}`)**:
   - Cycle-basin pairwise disjointness (`reaches3m_disjoint_1_5_17`).
   - `klTree13_three_x_minus_one_sign_flip_large_y`: exact `r ↦ 3^{13} - r` sign-flip `2`-step
     transfer of Wave 4C's `klTree13_check` (`531,441` states, `γ = 43/50 = 0.860`) for all `y ≥ 2,606`
     with zero extra `531k` checks (marking the `O(1)` `-1/2` boundary obstruction for `y < 2,606`).
   - Simultaneous unconditional zero-discrepancy `K = 9` (`6,561`-state, `γ = 7/10 = 0.700`,
     zero `-1/2` loss for all `q ≥ 0` on `m ≥ 4`) lower bounds for all three cycle basins
     `target ∈ {1, 5, 17}`.
4. **§4 Master Capstone**: `five_x_seven_x_fractal_basin_and_three_x_minus_one_multibasin_master`.
-/

@[expose] public section

/-!
## 1. Counting Functions, Unified `(a, ord₂)`-Adic Discrete-Mellin Engine, and `5x + 1`
-/

/-- One compressed step of the generalized `(a x + 1)/2` map (`collatzA a`). -/
def collatzA (a n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (a * n + 1) / 2

/-- `n` reaches `target` under finitely many iterates of `collatzA a`. -/
def ReachesA (a target n : ℕ) : Prop :=
  ∃ k : ℕ, ((collatzA a)^[k]) n = target

/-- Number of integers `n ∈ [1..x]` reaching `1` under `collatzA a`. -/
noncomputable def piOneA (a x : ℕ) : ℕ :=
  letI := Classical.decPred (ReachesA a 1)
  ((Finset.Icc 1 x).filter (ReachesA a 1)).card

/-- Compressed `5x + 1` step function. -/
def collatz5 (n : ℕ) : ℕ := collatzA 5 n

/-- Reachability of `1` under `collatz5`. -/
def ReachesOne5 (n : ℕ) : Prop := ReachesA 5 1 n

/-- Counting function `π₁^{(5x+1)}(x)` of `n ∈ [1..x]` reaching `1` under `collatz5`. -/
noncomputable def piOne5 (x : ℕ) : ℕ := piOneA 5 x

/-- Compressed `7x + 1` step function. -/
def collatz7 (n : ℕ) : ℕ := collatzA 7 n

/-- Reachability of `1` under `collatz7`. -/
def ReachesOne7 (n : ℕ) : Prop := ReachesA 7 1 n

/-- Counting function `π₁^{(7x+1)}(x)` of `n ∈ [1..x]` reaching `1` under `collatz7`. -/
noncomputable def piOne7 (x : ℕ) : ℕ := piOneA 7 x

/-- Number of `n ∈ [1..x]` with `n % M = r` reaching `1` under `collatzA a`. -/
noncomputable def piModA (a M r x : ℕ) : ℕ :=
  letI := Classical.decPred (ReachesA a 1)
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ ReachesA a 1 n)).card

/-- Number of even `n ∈ [1..x]` with `n % M = r` reaching `1` under `collatzA a`. -/
noncomputable def piEvenModA (a M r x : ℕ) : ℕ :=
  letI := Classical.decPred (ReachesA a 1)
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ ReachesA a 1 n)).card

/-- Number of odd `n ∈ [1..x]` with `n % M = r` reaching `1` under `collatzA a`. -/
noncomputable def piOddModA (a M r x : ℕ) : ℕ :=
  letI := Classical.decPred (ReachesA a 1)
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ ReachesA a 1 n)).card

/-- Generalized `a`-ary weight lookup tree (`AxTree`). -/
inductive AxTree where
  | l (v : ℕ)
  | n (ch : List AxTree)

/-- `a ^ s` lookup helper for `AxTree`. -/
def axPow (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => a * axPow a s

/-- Depth-indexed `a`-ary tree lookup (`i < a ^ d`). -/
def AxTree.get (a : ℕ) : ℕ → AxTree → ℕ → ℕ
  | 0, .l v, _ => v
  | d + 1, .n ch, i =>
      let blk := axPow a d
      AxTree.get a d (ch.getD (i / blk) (.l 0)) (i % blk)
  | _, _, _ => 0

/-- Helper loop over `0 .. m - 1` at stride `blk`. -/
def goMul (f : ℕ → Bool) (lo blk : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => f (lo + m * blk) && goMul f lo blk m

/-- Structural range check across `[lo .. lo + a ^ d - 1]`. -/
def checkPow (a : ℕ) (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => goMul (checkPow a p d) lo (axPow a d) a

/-- First exponent `t < ord2` satisfying `2 ^ t * m ≡ (a + 1) / 2 (mod a)`. -/
def thitOpt (a ord2 m : ℕ) : Option ℕ :=
  (List.range ord2).find? (fun t => (2 ^ t * m) % a == (a + 1) / 2)

/-- Parameter bundle for a generalized `(a, ord₂)`-adic discrete-Mellin certificate. -/
structure AxKLParams where
  a : ℕ
  ord2 : ℕ
  k : ℕ
  pg : ℕ
  qg : ℕ
  rhoN : ℕ
  rhoD : ℕ
  muN : ℕ
  muD : ℕ
  t0 : ℕ
  wl : ℕ
  kwm : ℕ
  dm : ℕ
  dts : List ℕ
  kws : List ℕ
  cmx : ℕ

/-- Decidable certificate-parameter validity checker over pure `ℕ`. -/
def AxKLParams.ok (P : AxKLParams) : Bool :=
  let inv2a := (P.a + 1) / 2
  (2 ≤ P.k) && (3 ≤ P.a) && (P.a % 2 == 1) && (0 < P.ord2) &&
  (2 ^ P.ord2 % P.a == 1) &&
  ((List.range P.ord2).all (fun t => t == 0 || (2 ^ t % P.a != 1))) &&
  ((List.range P.a).all (fun m => m == 0 || (Nat.gcd m P.a == 1))) &&
  (0 < P.pg) && (P.pg < P.qg) && (1 ≤ P.t0) &&
  (0 < P.rhoD) && (P.rhoD < P.rhoN) && (inv2a ≤ P.rhoN) &&
  (0 < P.muD) && (P.muD < P.muN) && (0 < P.wl) && (1 ≤ P.cmx) &&
  (P.rhoN ^ P.pg * P.muD ^ P.qg ≤ P.muN ^ P.qg * P.rhoD ^ P.pg) &&
  (inv2a * P.rhoD ^ P.t0 ≤ P.rhoN ^ P.t0) &&
  (P.rhoN ^ P.t0 < (inv2a + 1) * P.rhoD ^ P.t0) &&
  (0 < P.dm) &&
  (2 ^ P.ord2 * P.rhoD ^ P.dm ≤ P.rhoN ^ P.dm) &&
  (P.kwm * P.muN ^ P.dm ≤ P.wl * P.muD ^ P.dm) &&
  (P.dts.length == P.ord2) && (P.kws.length == P.ord2) &&
  ((List.range P.ord2).all (fun t =>
    let d := P.dts.getD t 0
    let kw := P.kws.getD t 0
    if P.a < 2 ^ (t + 1) then
      (2 ^ (t + 1) * P.rhoD ^ d ≤ P.a * P.rhoN ^ d) && (kw * P.muN ^ d ≤ P.wl * P.muD ^ d)
    else
      (2 ^ (t + 1) * P.rhoN ^ d ≤ P.a * P.rhoD ^ d) && (kw * P.muD ^ d ≤ P.wl * P.muN ^ d)))

/-- Single-state inequality check for `AxKLParams` over `(ct, wt)`. -/
def axLeafOk (P : AxKLParams) (ct wt : AxTree) (i : ℕ) : Bool :=
  let N := axPow P.a (P.k - 1)
  let M := axPow P.a (P.k - 2)
  let inv2a := (P.a + 1) / 2
  let stepMul := ((2 ^ P.ord2 - 1) * inv2a) / P.a
  let nxt := (2 ^ P.ord2 * i + stepMul) % N
  let v := AxTree.get P.a (P.k - 1) ct i
  let v_m := AxTree.get P.a (P.k - 1) ct nxt
  let m0 := 2 * i + 1
  let oddTerm := match thitOpt P.a P.ord2 (m0 % P.a) with
    | some t =>
        let r0 := ((2 ^ t * m0 - inv2a) / P.a) % M
        P.kws.getD t 0 * AxTree.get P.a (P.k - 2) wt r0
    | none => 0
  (1 ≤ v) && (v ≤ P.cmx) && (P.wl * v + 1 ≤ P.kwm * v_m + oddTerm)

/-- Single-fiber lower-bound check `wt[r] ≤ ct[r + s * M]`. -/
def axZipOk (a k : ℕ) (ct wt : AxTree) : Bool :=
  let M := axPow a (k - 2)
  checkPow a (fun r =>
    checkPow a (fun s => decide (AxTree.get a (k - 2) wt r ≤ AxTree.get a (k - 1) ct (r + s * M))) 1 0) (k - 2) 0

/-- Full state check across all `a ^ (k - 1)` states of `AxKLParams`. -/
def axFullCheckOk (P : AxKLParams) (ct wt : AxTree) : Bool :=
  checkPow P.a (axLeafOk P ct wt) (P.k - 1) 0

section SharedMellinHelpers

open scoped Classical

theorem rpow_lower_bound_of_nat_pow_le_gen (f : ℕ → ℕ) {a b C X0 : ℕ}
    (hb : 0 < b) (hC : 0 < C) (h : ∀ X : ℕ, X0 ≤ X → X ^ a ≤ C * (f X) ^ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, X0 ≤ X → c * (X : ℝ) ^ ((a : ℝ) / (b : ℝ)) ≤ (f X : ℝ) := by
  let c : ℝ := (C : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨c, Real.rpow_pos_of_pos hC_pos _, fun X hX => ?_⟩
  have hR : (X : ℝ) ^ a ≤ (C : ℝ) * (f X : ℝ) ^ b := by exact_mod_cast h X hX
  have hc_pow : (c * (X : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b ≤ (f X : ℝ) ^ b := by
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (Nat.cast_nonneg X), div_mul_cancel₀ _ (ne_of_gt hb_pos), Real.rpow_natCast,
      ← Real.rpow_natCast c b]
    dsimp [c]
    rw [← Real.rpow_mul (le_of_lt hC_pos), show (-(1 : ℝ) / (b : ℝ)) * (b : ℝ) = -1 by
        field_simp [ne_of_gt hb_pos],
      Real.rpow_neg_one, inv_mul_le_iff₀ hC_pos]
    exact hR
  exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hb) (Nat.cast_nonneg _) hc_pow

private theorem rat_pow_ge_one_add_mul {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have hq_nonneg : 0 ≤ q := by linarith
    have hmul : q * (1 + (n : ℚ) * (q - 1)) ≤ q * q ^ n := mul_le_mul_of_nonneg_left ih hq_nonneg
    have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
    push_cast
    nlinarith

theorem exists_grid_bracket_gen {rho : ℚ} (hrho : 1 < rho) {t0 Xcut X : ℕ}
    (hXcut : 1 ≤ Xcut) (hX : Xcut ≤ X) (ht0_lt : rho ^ t0 < (Xcut : ℚ)) :
    ∃ N : ℕ, t0 ≤ N ∧ rho ^ N ≤ (X : ℚ) ∧ (X : ℚ) < rho ^ (N + 1) := by
  have hex : ∃ M : ℕ, (X : ℚ) < rho ^ M := by
    let K := Nat.ceil ((X : ℚ) / (rho - 1)) + 1
    refine ⟨K, ?_⟩
    have hK_le : (X : ℚ) / (rho - 1) ≤ (K : ℚ) - 1 := by
      have : (X : ℚ) / (rho - 1) ≤ ↑(Nat.ceil ((X : ℚ) / (rho - 1))) := Nat.le_ceil _
      push_cast [K]
      linarith
    have hmul : (X : ℚ) ≤ ((K : ℚ) - 1) * (rho - 1) :=
      (div_le_iff₀ (by linarith : 0 < rho - 1)).mp hK_le
    have hbern := rat_pow_ge_one_add_mul (le_of_lt hrho) K
    nlinarith
  let M := Nat.find hex
  have hM : (X : ℚ) < rho ^ M := Nat.find_spec hex
  have hM_pos : 0 < M := by
    by_contra hm0
    have hz : M = 0 := by omega
    rw [hz, pow_zero] at hM
    have hX1 : (1 : ℚ) ≤ (X : ℚ) := by exact_mod_cast (by omega : 1 ≤ X)
    linarith
  let N := M - 1
  have hM_eq : M = N + 1 := by omega
  have hN_le : rho ^ N ≤ (X : ℚ) := by
    by_contra hnot
    exact Nat.find_min hex (show N < M by omega) (lt_of_not_ge hnot)
  have ht0_le : t0 ≤ N := by
    by_contra hnot
    have hpow : rho ^ (N + 1) ≤ rho ^ t0 := pow_le_pow_right₀ (le_of_lt hrho) (by omega)
    have hXc : (Xcut : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX
    linarith [hM_eq ▸ hM]
  exact ⟨N, ht0_le, hN_le, hM_eq ▸ hM⟩

theorem mellin_backward_shift_ge (f : ℚ → ℕ) (hf_mono : ∀ {a b : ℚ}, a ≤ b → f a ≤ f b)
    (rho mu alpha : ℚ) (hrho : 1 ≤ rho) (hmu : 1 ≤ mu) (_halpha : 0 ≤ alpha)
    (d N : ℕ) (hstep : 1 ≤ alpha * rho ^ d) :
    (mu⁻¹) ^ d * (∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ))
      - (d : ℚ) * (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) ≤
      ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (alpha * rho ^ t) : ℚ) := by
  have hmu_inv_nn : 0 ≤ mu⁻¹ := by positivity
  have hmu_inv_le1 : mu⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmu
  have hkeep :
      (mu⁻¹) ^ d * ∑ u ∈ Finset.range (N + 1 - d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) ≤
        ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (alpha * rho ^ t) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun u => u + d) ?_ ?_ ?_ ?_
    · intro u₁ _ u₂ _ heq; exact Nat.add_right_cancel heq
    · intro u hu; rw [Finset.mem_image] at hu; rcases hu with ⟨v, hv, rfl⟩; rw [Finset.mem_range] at hv ⊢; omega
    · intro u hu
      rw [Finset.mem_range] at hu
      rw [← mul_assoc, ← pow_add, add_comm d u]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hmu_inv_nn _)
      have harg : rho ^ u ≤ alpha * rho ^ (u + d) := by
        rw [pow_add, ← mul_assoc, mul_comm alpha (rho ^ u), mul_assoc]
        exact le_mul_of_one_le_right (pow_nonneg (by linarith) u) hstep
      exact_mod_cast hf_mono harg
    · intro _ _ _; exact mul_nonneg (pow_nonneg hmu_inv_nn _) (Nat.cast_nonneg _)
  have hsplit_full :
      ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) =
        (∑ u ∈ Finset.range (N + 1 - d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) +
        ∑ u ∈ Finset.Ico (N + 1 - d) (N + 1), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : N + 1 - d ≤ N + 1)).symm
  have htail :
      (mu⁻¹) ^ d * ∑ u ∈ Finset.Ico (N + 1 - d) (N + 1), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) ≤
        (d : ℚ) * (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ u ∈ Finset.Ico (N + 1 - d) (N + 1),
        (mu⁻¹) ^ d * ((mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) ≤ (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      rw [← mul_assoc, ← pow_add]
      have hpow_le : (mu⁻¹) ^ (d + u) ≤ (mu⁻¹) ^ N :=
        pow_le_pow_of_le_one hmu_inv_nn hmu_inv_le1 (by omega)
      have hf_le : (f (rho ^ u) : ℚ) ≤ (f (rho ^ N) : ℚ) :=
        by exact_mod_cast hf_mono (pow_le_pow_right₀ hrho (by omega))
      exact mul_le_mul hpow_le hf_le (Nat.cast_nonneg _) (pow_nonneg hmu_inv_nn _)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum_le
    have hcard : ((N + 1 - (N + 1 - d) : ℕ) : ℚ) ≤ (d : ℚ) := by
      exact_mod_cast (by omega : N + 1 - (N + 1 - d) ≤ d)
    have hnn : 0 ≤ (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) :=
      mul_nonneg (pow_nonneg hmu_inv_nn _) (Nat.cast_nonneg _)
    exact le_trans hsum_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard hnn)
  rw [hsplit_full, mul_add]
  linarith

theorem mellin_forward_shift_gen (f : ℚ → ℕ) (hf_mono : ∀ {a b : ℚ}, a ≤ b → f a ≤ f b)
    {y0 : ℚ} (hf_vanish : ∀ {y : ℚ}, y < y0 → f y = 0)
    (rho mu alpha : ℚ) (hrho : 1 < rho) (hmu : 0 < mu)
    (d N : ℕ) (hd_lt : rho ^ d < y0) (hstep : rho ^ d ≤ alpha) :
    mu ^ d * (∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ)) ≤
      ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (alpha * rho ^ t) : ℚ) := by
  have hzero : ∀ u ∈ Finset.range d, (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) = 0 := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hlt : rho ^ u < y0 := lt_of_le_of_lt (pow_le_pow_right₀ (le_of_lt hrho) (le_of_lt hu)) hd_lt
    rw [hf_vanish hlt, Nat.cast_zero, mul_zero]
  have hshift_eq :
      mu ^ d * ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) ≤
        ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ (t + d)) : ℚ) := by
    have hsplit : ∑ u ∈ Finset.range (N + 1 + d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) =
        (∑ u ∈ Finset.range d, (mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) +
        ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ (t + d)) : ℚ) := by
      have h1 := Finset.sum_range_add_sum_Ico (fun u => (mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) (by omega : d ≤ N + 1 + d)
      rw [← h1]
      congr 1
      refine Finset.sum_bij (fun u _ => u - d) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu; exact Finset.mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ heq; rw [Finset.mem_Ico] at hu₁ hu₂; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨t + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rw [Finset.mem_Ico] at hu; rw [show u - d + d = u by omega]
    have hle_ext : ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) ≤
        ∑ u ∈ Finset.range (N + 1 + d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
      intro _ _ _; exact mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)
    rw [hsplit, Finset.sum_eq_zero hzero, zero_add] at hle_ext
    have hmul := mul_le_mul_of_nonneg_left hle_ext (pow_nonneg (le_of_lt hmu) d)
    refine le_trans hmul ?_
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun t _ => ?_)
    have hcancel : mu ^ d * (mu⁻¹) ^ (t + d) = (mu⁻¹) ^ t := by
      rw [pow_add, ← mul_assoc, mul_comm (mu ^ d) ((mu⁻¹) ^ t), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (ne_of_gt hmu), one_pow, mul_one]
    rw [← mul_assoc, hcancel]
  refine le_trans hshift_eq (Finset.sum_le_sum fun t _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
  have harg : rho ^ (t + d) ≤ alpha * rho ^ t := by
    rw [pow_add, mul_comm (rho ^ t) (rho ^ d)]
    exact mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) t)
  exact_mod_cast hf_mono harg

theorem mellin_finish_nat_pow_gen (f : ℕ → ℕ) {a b rhoN rhoD muN muD tSeed wl dSum cmx : ℕ}
    {rho mu : ℚ} (hrhoD_pos : 0 < rhoD) (hmuD_pos : 0 < muD) (hmu_pos : 0 < mu) (hrho_nn : 0 ≤ rho)
    (hwl_pos : 0 < wl) (hmu_def : mu = (muN : ℚ) / (muD : ℚ)) (hrho_def : rho = (rhoN : ℚ) / (rhoD : ℚ))
    (hrho_exp_le : rho ^ a ≤ mu ^ b)
    {M X : ℕ} (hM_lt : (X : ℚ) < rho ^ (M + 1))
    (hmain_q : (1 : ℚ) / wl * (mu⁻¹) ^ tSeed ≤ (dSum : ℚ) * cmx * (mu⁻¹) ^ M * f X) :
    X ^ a ≤ (rhoN ^ a * (wl * dSum * cmx * muN ^ tSeed) ^ b) * (f X) ^ b := by
  have hmuM_pos : 0 < mu ^ M := pow_pos hmu_pos M
  have hmut_pos : 0 < mu ^ tSeed := pow_pos hmu_pos tSeed
  have hwl_q : (0 : ℚ) < wl := by exact_mod_cast hwl_pos
  have hmuM_le : mu ^ M ≤ (wl : ℚ) * (dSum : ℚ) * (cmx : ℚ) * mu ^ tSeed * (f X : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hmain_q
      (mul_nonneg (le_of_lt hwl_q) (mul_nonneg (le_of_lt hmuM_pos) (le_of_lt hmut_pos)))
    have hcancel_l : (wl : ℚ) * (mu ^ M * mu ^ tSeed) * ((1 : ℚ) / wl * (mu⁻¹) ^ tSeed) = mu ^ M := by
      have hw_ne : (wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      calc (wl : ℚ) * (mu ^ M * mu ^ tSeed) * ((1 : ℚ) / wl * (mu⁻¹) ^ tSeed)
          = ((wl : ℚ) * (1 / wl)) * (mu ^ tSeed * (mu⁻¹) ^ tSeed) * mu ^ M := by ring
        _ = 1 * 1 * mu ^ M := by rw [mul_one_div_cancel hw_ne, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hmu_pos), one_pow]
        _ = mu ^ M := by ring
    have hcancel_r : (wl : ℚ) * (mu ^ M * mu ^ tSeed) * ((dSum : ℚ) * cmx * (mu⁻¹) ^ M * f X) =
        (wl : ℚ) * dSum * cmx * mu ^ tSeed * f X := by
      calc (wl : ℚ) * (mu ^ M * mu ^ tSeed) * ((dSum : ℚ) * cmx * (mu⁻¹) ^ M * f X)
          = ((wl : ℚ) * dSum * cmx * mu ^ tSeed * f X) * (mu ^ M * (mu⁻¹) ^ M) := by ring
        _ = ((wl : ℚ) * dSum * cmx * mu ^ tSeed * f X) * 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hmu_pos), one_pow]
        _ = (wl : ℚ) * dSum * cmx * mu ^ tSeed * f X := mul_one _
    rw [hcancel_l, hcancel_r] at hmul
    exact hmul
  have hmut_le : mu ^ tSeed ≤ (muN : ℚ) ^ tSeed := by
    rw [hmu_def, div_pow]
    exact div_le_self (pow_nonneg (by positivity) tSeed) (one_le_pow₀ (by exact_mod_cast hmuD_pos))
  have hmuM_le2 : mu ^ M ≤ ((wl * dSum * cmx * muN ^ tSeed : ℕ) : ℚ) * (f X : ℚ) := by
    refine le_trans hmuM_le ?_
    push_cast
    have : (wl : ℚ) * dSum * cmx * mu ^ tSeed * f X ≤ (wl : ℚ) * dSum * cmx * (muN : ℚ) ^ tSeed * f X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmut_le (by positivity)) (Nat.cast_nonneg _)
    simpa [mul_assoc] using this
  have hpow_b : (mu ^ b) ^ M ≤ ((wl * dSum * cmx * muN ^ tSeed : ℕ) : ℚ) ^ b * (f X : ℚ) ^ b := by
    rw [← pow_mul, mul_comm b M, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg (le_of_lt hmu_pos) M) hmuM_le2 b
  have hX_pow_q : (X : ℚ) ^ a ≤ ((rhoN : ℚ) ^ a) * (rho ^ a) ^ M := by
    have hrho_le_N : rho ^ (M + 1) ≤ (rhoN : ℚ) * rho ^ M := by
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho_nn M)
      rw [hrho_def]; exact div_le_self (by positivity) (by exact_mod_cast hrhoD_pos)
    have hXa := pow_le_pow_left₀ (Nat.cast_nonneg X) (le_trans (le_of_lt hM_lt) hrho_le_N) a
    rw [mul_pow, ← pow_mul, mul_comm M a, pow_mul] at hXa
    exact hXa
  have hmid : (rho ^ a) ^ M ≤ (mu ^ b) ^ M := pow_le_pow_left₀ (pow_nonneg hrho_nn a) hrho_exp_le M
  have h1 : (X : ℚ) ^ a ≤ ((rhoN ^ a * (wl * dSum * cmx * muN ^ tSeed) ^ b * (f X) ^ b : ℕ) : ℚ) := by
    have hle := le_trans hX_pow_q (mul_le_mul_of_nonneg_left (le_trans hmid hpow_b) (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hle
  exact_mod_cast h1

end SharedMellinHelpers

section AxAdicEngine

open scoped Classical

theorem axPow_eq (a s : ℕ) : axPow a s = a ^ s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [axPow, ih, pow_succ']

private theorem axPow_pos {a : ℕ} (ha : 0 < a) (s : ℕ) : 0 < axPow a s := by
  rw [axPow_eq]; exact Nat.pow_pos ha

private theorem goMul_sound {f : ℕ → Bool} {lo blk m : ℕ} (h : goMul f lo blk m = true) :
    ∀ j < m, f (lo + j * blk) = true := by
  induction m with
  | zero => intro _ hj; omega
  | succ m ih =>
    simp only [goMul, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private theorem checkPow_sound {a : ℕ} (ha : 0 < a) {p : ℕ → Bool} {d lo : ℕ}
    (h : checkPow a p d lo = true) : ∀ i, lo ≤ i → i < lo + axPow a d → p i = true := by
  induction d generalizing lo with
  | zero =>
    intro i h1 h2
    simp only [axPow] at h2
    have : i = lo := by omega
    subst this; exact h
  | succ d ih =>
    intro i h1 h2
    simp only [checkPow] at h
    have hg := goMul_sound h
    have hblk := axPow_pos ha d
    have hblk_mul : axPow a (d + 1) = a * axPow a d := rfl
    rw [hblk_mul] at h2
    let j := (i - lo) / axPow a d
    let r := (i - lo) % axPow a d
    have hj : j < a := by
      dsimp [j]
      exact (Nat.div_lt_iff_lt_mul hblk).mpr (Nat.sub_lt_left_of_lt_add h1 h2)
    have hdec : i = (lo + j * axPow a d) + r := by
      dsimp [j, r]
      have hd := Nat.div_add_mod (i - lo) (axPow a d)
      rw [mul_comm] at hd; omega
    have hr : r < axPow a d := Nat.mod_lt _ hblk
    exact ih (hg j hj) i (by omega) (by omega)

theorem axZipOk_sound {a k : ℕ} (ha : 0 < a) (ct wt : AxTree)
    (h : axZipOk a k ct wt = true) :
    ∀ r < axPow a (k - 2), ∀ s < a,
      AxTree.get a (k - 2) wt r ≤ AxTree.get a (k - 1) ct (r + s * axPow a (k - 2)) := by
  intro r hr s hs
  unfold axZipOk at h
  have h1 := checkPow_sound ha h r (Nat.zero_le r) (by simpa using hr)
  have h2 := checkPow_sound ha h1 s (Nat.zero_le s) (by simp only [axPow, mul_one, zero_add]; exact hs)
  exact decide_eq_true_eq.mp h2

theorem axFullCheckOk_sound (P : AxKLParams) (ha : 0 < P.a) (ct wt : AxTree)
    (h : axFullCheckOk P ct wt = true) :
    ∀ i < axPow P.a (P.k - 1), axLeafOk P ct wt i = true := by
  intro i hi
  exact checkPow_sound ha h i (Nat.zero_le i) (by simpa using hi)

private theorem pow_odd {a k : ℕ} (ha : a % 2 = 1) : a ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha]

private theorem mul_mod_eq_cancel_gen {c M x y : ℕ} (hcop : Nat.Coprime c M)
    (hx : x < M) (hy : y < M) (h : (c * x) % M = (c * y) % M) : x = y := by
  by_cases hle : y ≤ x
  · have hsub : M ∣ c * (x - y) := by
      rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h)
    have hxy : M ∣ x - y := hcop.symm.dvd_of_dvd_mul_left hsub
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hxy (by omega)
    omega
  · have hsub : M ∣ c * (y - x) := by
      rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have hyx : M ∣ y - x := hcop.symm.dvd_of_dvd_mul_left hsub
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hyx (by omega)
    omega

private theorem reachesA_of_step {a target n : ℕ} (h : ReachesA a target (collatzA a n)) :
    ReachesA a target n := by
  rcases h with ⟨k, hk⟩; exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

private theorem reachesA_two_mul_iff {a target : ℕ} (ht : target % 2 = 1) (n : ℕ) :
    ReachesA a target (2 * n) ↔ ReachesA a target n := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      simp only [Function.iterate_succ_apply] at hk
      rw [show collatzA a (2 * n) = n by simp [collatzA]] at hk
      exact ⟨k, hk⟩
  · intro h
    refine reachesA_of_step ?_
    rwa [show collatzA a (2 * n) = n by simp [collatzA]]

private theorem reachesA_odd_preimage_iff {a : ℕ} (ha : a % 2 = 1) (_ha3 : 3 ≤ a)
    (hseed : ReachesA a 1 ((a + 1) / 2)) {m : ℕ} (hm1 : 1 ≤ m) (hdiv : a ∣ 2 * m - 1) :
    ReachesA a 1 ((2 * m - 1) / a) ↔ ReachesA a 1 m := by
  have han : a * ((2 * m - 1) / a) = 2 * m - 1 := Nat.mul_div_cancel' hdiv
  have hn_odd : ((2 * m - 1) / a) % 2 = 1 := by
    by_contra he
    have hn_even : ((2 * m - 1) / a) % 2 = 0 := by omega
    have h2 : 2 ∣ a * ((2 * m - 1) / a) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hn_even) a
    rw [han] at h2; omega
  have hstep : collatzA a ((2 * m - 1) / a) = m := by
    unfold collatzA
    split_ifs with he
    · omega
    · rw [han]; omega
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      have hma : m = (a + 1) / 2 := by
        have h1 : (2 * m - 1) / a = 1 := hk
        rw [h1, mul_one] at han
        omega
      rwa [hma]
    | succ k =>
      simp only [Function.iterate_succ_apply, hstep] at hk
      exact ⟨k, hk⟩
  · intro hm_reach
    exact reachesA_of_step (by rw [hstep]; exact hm_reach)

private theorem inv2_pow_lt {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    ((inv2Mod M)^[t]) r < M := by
  induction t generalizing r with
  | zero => simpa using hr
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact inv2Mod_lt hM (ih hr)

private theorem two_pow_inv2_pow {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * ((inv2Mod M)^[t]) r) % M = r := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ t ih =>
    calc (2 ^ (t + 1) * ((inv2Mod M)^[t + 1]) r) % M
        = (2 ^ t * (2 * inv2Mod M ((inv2Mod M)^[t] r))) % M := by
          rw [pow_succ', Function.iterate_succ_apply']; ring_nf
      _ = ((2 ^ t % M) * ((2 * inv2Mod M ((inv2Mod M)^[t] r)) % M)) % M := Nat.mul_mod _ _ _
      _ = ((2 ^ t % M) * ((((inv2Mod M)^[t]) r) % M)) % M := by
          rw [two_mul_inv2Mod hM (inv2_pow_lt hM hr), Nat.mod_eq_of_lt (inv2_pow_lt hM hr)]
      _ = (2 ^ t * ((inv2Mod M)^[t]) r) % M := (Nat.mul_mod _ _ _).symm
      _ = r := ih

private theorem two_pow_mod_eq_iff_inv2_pow {M r m t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * m) % M = r ↔ m % M = ((inv2Mod M)^[t]) r := by
  have hcop : Nat.Coprime (2 ^ t) M := Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM))
  have hM_pos : 0 < M := by omega
  have hinv_lt : ((inv2Mod M)^[t]) r < M := inv2_pow_lt hM hr
  constructor
  · intro h
    have heq : (2 ^ t * (m % M)) % M = (2 ^ t * ((inv2Mod M)^[t]) r) % M := by
      rw [Nat.mul_mod_mod, h, two_pow_inv2_pow hM hr]
    exact mul_mod_eq_cancel_gen hcop (Nat.mod_lt m hM_pos) hinv_lt heq
  · intro h
    rw [← Nat.mul_mod_mod, h, two_pow_inv2_pow hM hr]

private theorem piModA_mono {a M r x y : ℕ} (h : x ≤ y) : piModA a M r x ≤ piModA a M r y := by
  unfold piModA; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piModA_zero_of_lt {a M r x : ℕ} (hr : x < r) : piModA a M r x = 0 := by
  unfold piModA; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro n hn
  simp only [Finset.mem_Icc] at hn; intro hcond; have := Nat.mod_le n M; omega

private theorem piModA_split_parity (a M r x : ℕ) :
    piModA a M r x = piEvenModA a M r x + piOddModA a M r x := by
  unfold piModA piEvenModA piOddModA
  have hdisj : Disjoint
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ ReachesA a 1 n))
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ ReachesA a 1 n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hm, hr⟩; by_cases he : n % 2 = 0
    · left; exact ⟨hI, hm, he, hr⟩
    · right; exact ⟨hI, hm, by omega, hr⟩
  · rintro (⟨hI, hm, _, hr⟩ | ⟨hI, hm, _, hr⟩) <;> exact ⟨hI, hm, hr⟩

private theorem piEvenModA_eq_rat {a M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piEvenModA a M r ⌊q⌋₊ = piModA a M (inv2Mod M r) ⌊q / 2⌋₊ := by
  unfold piEvenModA piModA
  by_cases hq : 0 ≤ q
  · have hq2 : 0 ≤ q / 2 := by linarith
    refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn_le : (n : ℚ) ≤ q := (Nat.le_floor_iff hq).mp hn.1.2
      have hdiv_le : ((n / 2 : ℕ) : ℚ) ≤ q / 2 := by
        have : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast (show 2 * (n / 2) = n by omega)
        linarith
      have hmod_inv : (n / 2) % M = inv2Mod M r := by
        refine (two_mul_mod_eq_iff_inv2 hM hr).mp ?_; rw [show 2 * (n / 2) = n by omega]; exact hn.2.1
      have hreach : ReachesA a 1 (n / 2) := (reachesA_two_mul_iff (by decide : 1 % 2 = 1) (n / 2)).mp (by
        rw [show 2 * (n / 2) = n by omega]; exact hn.2.2.2)
      exact ⟨⟨by omega, (Nat.le_floor_iff hq2).mpr hdiv_le⟩, hmod_inv, hreach⟩
    · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_filter] at hn₁ hn₂; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm_le : (m : ℚ) ≤ q / 2 := (Nat.le_floor_iff hq2).mp hm.1.2
      have h2m_le : ((2 * m : ℕ) : ℚ) ≤ q := by push_cast; linarith
      have h2m_mod : (2 * m) % M = r := (two_mul_mod_eq_iff_inv2 hM hr).mpr hm.2.1
      have h2m_reach : ReachesA a 1 (2 * m) := (reachesA_two_mul_iff (by decide : 1 % 2 = 1) m).mpr hm.2.2
      refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hq).mpr h2m_le⟩,
        h2m_mod, by omega, h2m_reach⟩, by omega⟩
  · have hq0 : q < 0 := lt_of_not_ge hq
    rw [Nat.floor_of_nonpos (le_of_lt hq0), Nat.floor_of_nonpos (by linarith)]
    simp

private theorem piModA_iter_split {a M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (s : ℕ) (q : ℚ) :
    piModA a M r ⌊q⌋₊ =
      piModA a M ((inv2Mod M)^[s] r) ⌊q / (2 ^ s : ℚ)⌋₊ +
      ∑ t ∈ Finset.range s, piOddModA a M ((inv2Mod M)^[t] r) ⌊q / (2 ^ t : ℚ)⌋₊ := by
  induction s generalizing r q with
  | zero => simp
  | succ s ih =>
    rw [piModA_split_parity a M r ⌊q⌋₊, piEvenModA_eq_rat hM hr q]
    rw [ih (inv2Mod_lt hM hr) (q / 2)]
    have h_inv_step : ((inv2Mod M)^[s]) (inv2Mod M r) = ((inv2Mod M)^[s + 1]) r :=
      (Function.iterate_succ_apply (inv2Mod M) s r).symm
    have h_q_div : q / 2 / (2 ^ s : ℚ) = q / (2 ^ (s + 1) : ℚ) := by
      rw [div_div, pow_succ']
    rw [h_inv_step, h_q_div, Finset.sum_range_succ']
    have hsum_congr :
        ∑ t ∈ Finset.range s, piOddModA a M ((inv2Mod M)^[t] (inv2Mod M r)) ⌊q / 2 / (2 ^ t : ℚ)⌋₊ =
        ∑ t ∈ Finset.range s, piOddModA a M ((inv2Mod M)^[t + 1] r) ⌊q / (2 ^ (t + 1) : ℚ)⌋₊ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Function.iterate_succ_apply (inv2Mod M) t r, div_div, show (2 : ℚ) * (2 : ℚ) ^ t = (2 ^ (t + 1) : ℚ) by
        rw [pow_succ']]
    rw [hsum_congr]
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
    ring

private theorem sum_piOddModA_fiber_collapse (a M1 : ℕ) (ha : 0 < a) (hM1 : 0 < M1) (c0 x : ℕ) (hc0 : c0 < M1) :
    ∑ s : Fin a, piOddModA a (a * M1) (c0 + s.val * M1) x =
      ((Finset.Icc 1 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ ReachesA a 1 n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a)) : Set (Fin a))
      (fun s : Fin a =>
        (Finset.Icc 1 x).filter (fun n => n % (a * M1) = c0 + s.val * M1 ∧ n % 2 = 1 ∧ ReachesA a 1 n)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + s₁.val * M1 = c0 + s₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piOddModA
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hR⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 a), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hR⟩
  · rintro ⟨hI, hm1, hodd, hR⟩
    have hdiv_lt : (n % (a * M1)) / M1 < a := by
      rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by nlinarith)
    refine ⟨⟨(n % (a * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hR⟩
    have hmod2 : (n % (a * M1)) % M1 = c0 := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 a)]; exact hm1
    have hq := Nat.mod_add_div (n % (a * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq
    exact hq.symm

private theorem sum_piOddModA_fiber_eq {a k r : ℕ} (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hk : 2 ≤ k)
    (hseed : ReachesA a 1 ((a + 1) / 2)) (hr : r < a ^ k) (hr_mod : r % a = (a + 1) / 2) (y : ℚ) :
    ∑ s : Fin a, piOddModA a (a ^ k) (((2 * r - 1) / a) % a ^ (k - 1) + s.val * a ^ (k - 1)) ⌊y⌋₊ =
      piModA a (a ^ k) r ⌊((a : ℚ) * y + 1) / 2⌋₊ := by
  let M1 := a ^ (k - 1)
  let c0 := ((2 * r - 1) / a) % M1
  have ha_pos : 0 < a := by omega
  have hM1_pos : 0 < M1 := Nat.pow_pos ha_pos
  have hM_eq : a ^ k = a * M1 := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hinv2_mul : 2 * ((a + 1) / 2) = a + 1 := by omega
  have hdiv_r : a ∣ 2 * r - 1 := by
    have hr_ge : (a + 1) / 2 ≤ r := by
      have := Nat.mod_le r a; omega
    have hr_decomp : r = (a + 1) / 2 + a * (r / a) := by
      have := (Nat.mod_add_div r a).symm; rwa [hr_mod] at this
    refine ⟨2 * (r / a) + 1, ?_⟩
    have h2inv : 2 * ((a + 1) / 2) = a + 1 := by omega
    have hr1 : 1 ≤ 2 * r := by omega
    zify [hr1]
    have hrq : (r : ℤ) = ((a + 1) / 2 : ℕ) + (a : ℤ) * (r / a : ℕ) := by exact_mod_cast hr_decomp
    have h2q : (2 : ℤ) * ((a + 1) / 2 : ℕ) = (a : ℤ) + 1 := by exact_mod_cast h2inv
    nlinarith
  have hr_ge : (a + 1) / 2 ≤ r := by
    have := Nat.mod_le r a; omega
  have h_ar_sub : a * ((2 * r - 1) / a) = 2 * r - 1 := Nat.mul_div_cancel' hdiv_r
  have hac0 : (a * c0 + 1) % a ^ k = (2 * r) % a ^ k := by
    let q0 := (2 * r - 1) / a
    let z := M1 * (q0 / M1)
    have hdiv : q0 = c0 + z := (Nat.mod_add_div q0 M1).symm
    have haz : a * z = a ^ k * (q0 / M1) := by dsimp [z]; rw [hM_eq]; ring
    have h2r : 2 * r = a * c0 + 1 + a ^ k * (q0 / M1) := by
      dsimp [q0] at hdiv h_ar_sub
      calc 2 * r = 2 * r - 1 + 1 := by omega
        _ = a * (c0 + z) + 1 := by rw [← hdiv, h_ar_sub]
        _ = a * c0 + 1 + a ^ k * (q0 / M1) := by rw [mul_add, haz]; ring
    rw [h2r, Nat.add_mul_mod_self_left]
  have hsum_eq :
      ∑ s : Fin a, piOddModA a (a ^ k) (c0 + s.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ ReachesA a 1 n)).card := by
    rw [hM_eq]; exact sum_piOddModA_fiber_collapse a M1 ha_pos hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]; unfold piModA
  by_cases hy : 0 ≤ y
  · have hy2 : 0 ≤ ((a : ℚ) * y + 1) / 2 := by positivity
    refine Finset.card_bij (fun n _ => (a * n + 1) / 2) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn1 : 1 ≤ n := hn.1.1
      have hn_le : (n : ℚ) ≤ y := (Nat.le_floor_iff hy).mp hn.1.2
      have han_even : (a * n + 1) % 2 = 0 := by
        simp [Nat.add_mod, Nat.mul_mod, ha_odd, hn.2.2.1]
      have h2m_eq : 2 * ((a * n + 1) / 2) = a * n + 1 := by omega
      have hfn_le : (((a * n + 1) / 2 : ℕ) : ℚ) ≤ ((a : ℚ) * y + 1) / 2 := by
        have h2q : (2 : ℚ) * (((a * n + 1) / 2 : ℕ) : ℚ) = (a : ℚ) * (n : ℚ) + 1 := by exact_mod_cast h2m_eq
        have ha_q : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
        nlinarith
      let zn := M1 * (n / M1)
      have hn_decomp : n = c0 + zn := by dsimp [zn]; rw [← hn.2.1]; exact (Nat.mod_add_div n M1).symm
      have hazn : a * zn = a ^ k * (n / M1) := by dsimp [zn]; rw [hM_eq]; ring
      have hmod_2m : (2 * ((a * n + 1) / 2)) % a ^ k = (2 * r) % a ^ k := by
        rw [h2m_eq]
        have hrel : a * n + 1 = a * c0 + 1 + a ^ k * (n / M1) := by
          calc a * n + 1 = a * (c0 + zn) + 1 := by rw [← hn_decomp]
            _ = a * c0 + 1 + a ^ k * (n / M1) := by rw [mul_add, hazn]; ring
        rw [hrel, Nat.add_mul_mod_self_left, hac0]
      have hmod_r : ((a * n + 1) / 2) % a ^ k = r := by
        let m := (a * n + 1) / 2
        have hcongr : (2 * (m % a ^ k)) % a ^ k = (2 * r) % a ^ k := by rw [Nat.mul_mod_mod]; exact hmod_2m
        exact mul_mod_eq_cancel_gen (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (pow_odd ha_odd)))
          (Nat.mod_lt m (Nat.pow_pos ha_pos)) hr hcongr
      have hreach : ReachesA a 1 ((a * n + 1) / 2) := by
        have hstep : collatzA a n = (a * n + 1) / 2 := by simp [collatzA, hn.2.2.1]
        rcases hn.2.2.2 with ⟨j, hj⟩
        cases j with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at hj; subst hj
          rwa [show (a * 1 + 1) / 2 = (a + 1) / 2 by omega]
        | succ j =>
          simp only [Function.iterate_succ_apply, hstep] at hj
          exact ⟨j, hj⟩
      exact ⟨⟨by omega, (Nat.le_floor_iff hy2).mpr hfn_le⟩, hmod_r, hreach⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      have h1 : 2 * ((a * n₁ + 1) / 2) = a * n₁ + 1 := by
        have : (a * n₁ + 1) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod, ha_odd, hn₁.2.2.1]
        omega
      have h2 : 2 * ((a * n₂ + 1) / 2) = a * n₂ + 1 := by
        have : (a * n₂ + 1) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod, ha_odd, hn₂.2.2.1]
        omega
      have hmul_eq : a * n₁ = a * n₂ := by linarith only [h1, h2, heq]
      exact Nat.eq_of_mul_eq_mul_left ha_pos hmul_eq
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm_ge : (a + 1) / 2 ≤ m := by
        have := Nat.mod_le m (a ^ k); rw [hm.2.1] at this; omega
      have hdiv_m : a ∣ 2 * m - 1 := by
        have hm_mod : m % a = (a + 1) / 2 := by
          have hd : a ∣ a ^ k := by rw [hM_eq]; exact dvd_mul_right a M1
          rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, hr_mod]
        have hm_decomp_a : m = (a + 1) / 2 + a * (m / a) := by
          have := (Nat.mod_add_div m a).symm; rwa [hm_mod] at this
        refine ⟨2 * (m / a) + 1, ?_⟩
        have h2inv : 2 * ((a + 1) / 2) = a + 1 := by omega
        have hm1 : 1 ≤ 2 * m := by omega
        have hmq : (m : ℤ) = ((a + 1) / 2 : ℕ) + (a : ℤ) * (m / a : ℕ) := by exact_mod_cast hm_decomp_a
        have h2q : (2 : ℤ) * ((a + 1) / 2 : ℕ) = (a : ℤ) + 1 := by exact_mod_cast h2inv
        have hsub_z : (2 * (m : ℤ) - 1) = (a : ℤ) * (2 * ((m / a : ℕ) : ℤ) + 1) := by
          calc 2 * (m : ℤ) - 1 = 2 * (((a + 1) / 2 : ℕ) + (a : ℤ) * (m / a : ℕ)) - 1 := by rw [hmq]
            _ = (2 : ℤ) * ((a + 1) / 2 : ℕ) + 2 * ((a : ℤ) * (m / a : ℕ)) - 1 := by ring
            _ = ((a : ℤ) + 1) + 2 * ((a : ℤ) * (m / a : ℕ)) - 1 := by rw [h2q]
            _ = (a : ℤ) * (2 * ((m / a : ℕ) : ℤ) + 1) := by ring
        zify [hm1]
        exact hsub_z
      let n := (2 * m - 1) / a
      have han : a * n = 2 * m - 1 := Nat.mul_div_cancel' hdiv_m
      have hn_ge1 : 1 ≤ n := by
        refine Nat.pos_of_ne_zero fun hn0 => ?_
        rw [hn0, mul_zero] at han
        omega
      have hn_odd : n % 2 = 1 := by
        by_contra he; have : n % 2 = 0 := by omega
        have : 2 ∣ a * n := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) a
        rw [han] at this; omega
      have hm_le : (m : ℚ) ≤ ((a : ℚ) * y + 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have hq : (a : ℚ) * (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast (show a * n + 1 = 2 * m by omega)
        have ha_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
        nlinarith only [hm_le, hq, ha_q]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := m / a ^ k
        have hm_decomp : m = r + a * (M1 * um) := by
          have hdm := (Nat.mod_add_div m (a ^ k)).symm
          rw [hm.2.1] at hdm
          calc m = r + a ^ k * um := hdm
            _ = r + a * (M1 * um) := by rw [hM_eq]; ring
        have h2m_sub : 2 * m - 1 = a * ((2 * r - 1) / a + 2 * M1 * um) := by
          have hr1 : 1 ≤ 2 * r := by omega
          have hm1 : 1 ≤ 2 * m := by omega
          have hsub : 2 * m - 1 = (2 * r - 1) + a * (2 * M1 * um) := by
            zify [hm1, hr1]
            have hmq : (m : ℤ) = (r : ℤ) + (a : ℤ) * ((M1 : ℤ) * (um : ℤ)) := by exact_mod_cast hm_decomp
            linarith only [hmq]
          rw [hsub]
          nth_rw 1 [← h_ar_sub]
          rw [← mul_add]
        have hquot : n = (2 * r - 1) / a + M1 * (2 * um) := by
          dsimp [n]; rw [h2m_sub, Nat.mul_div_cancel_left _ ha_pos]; ring
        rw [hquot, Nat.add_mul_mod_self_left]
      have hn_reach : ReachesA a 1 n := (reachesA_odd_preimage_iff ha_odd ha3 hseed (by omega) hdiv_m).mpr hm.2.2
      have hm_back : (a * n + 1) / 2 = m := by
        rw [han, Nat.sub_add_cancel (by omega)]
        exact Nat.mul_div_cancel_left m (by decide)
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_ge1, (Nat.le_floor_iff hy).mpr hn_le⟩,
        hn_mod_c0, hn_odd, hn_reach⟩, hm_back⟩
  · have hy0 : y < 0 := lt_of_not_ge hy
    have hf1 : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hy0)
    have hy_empty : ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ ReachesA a 1 n)).card = 0 := by
      rw [hf1, Finset.Icc_eq_empty (by decide), Finset.filter_empty, Finset.card_empty]
    have hm_empty : ((Finset.Icc 1 ⌊((a : ℚ) * y + 1) / 2⌋₊).filter (fun m => m % a ^ k = r ∧ ReachesA a 1 m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm; simp only [Finset.mem_Icc] at hm; intro hcond
      have hm_ge : (a + 1) / 2 ≤ m := by
        have := Nat.mod_le m (a ^ k); rw [hcond.1] at this; omega
      have hfloor_lt : ⌊((a : ℚ) * y + 1) / 2⌋₊ < 1 := by
        by_cases hneg : ((a : ℚ) * y + 1) / 2 ≤ 0
        · rw [Nat.floor_of_nonpos hneg]; decide
        · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; have : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a; nlinarith
      omega
    rw [hy_empty, hm_empty]


private theorem nextA_mod_spec (a ord2 k i : ℕ) (hk : 2 ≤ k) (ha3 : 3 ≤ a) (hpow2 : 2 ^ ord2 % a = 1) :
    let inv2a := (a + 1) / 2
    let stepMul := ((2 ^ ord2 - 1) * inv2a) / a
    let N := a ^ (k - 1)
    let nxt := (2 ^ ord2 * i + stepMul) % N
    (2 ^ ord2 * (a * i + inv2a)) % a ^ k = a * nxt + inv2a := by
  intro inv2a stepMul N nxt
  have ha_pos : 0 < a := by omega
  have hM : a ^ k = a * N := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have h2o_pos : 1 ≤ 2 ^ ord2 := Nat.one_le_pow ord2 2 (by decide)
  have hdiv_inv2 : a ∣ (2 ^ ord2 - 1) * inv2a := by
    have h1 : a ∣ 2 ^ ord2 - 1 :=
      (Nat.modEq_iff_dvd' h2o_pos).mp (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < a)] using hpow2.symm)
    exact dvd_mul_of_dvd_left h1 inv2a
  have hstep : a * stepMul + inv2a = 2 ^ ord2 * inv2a := by
    dsimp [stepMul]
    rw [Nat.mul_div_cancel' hdiv_inv2]
    calc (2 ^ ord2 - 1) * inv2a + inv2a = (2 ^ ord2 - 1 + 1) * inv2a := by ring
      _ = 2 ^ ord2 * inv2a := by rw [Nat.sub_add_cancel h2o_pos]
  have hdiv : 2 ^ ord2 * i + stepMul = nxt + N * ((2 ^ ord2 * i + stepMul) / N) :=
    (Nat.mod_add_div _ N).symm
  have h4eq : 2 ^ ord2 * (a * i + inv2a) = a * nxt + inv2a + a ^ k * ((2 ^ ord2 * i + stepMul) / N) := by
    calc 2 ^ ord2 * (a * i + inv2a)
        = a * (2 ^ ord2 * i) + 2 ^ ord2 * inv2a := by ring
      _ = a * (2 ^ ord2 * i) + (a * stepMul + inv2a) := by rw [hstep]
      _ = a * (2 ^ ord2 * i + stepMul) + inv2a := by ring
      _ = a * (nxt + N * ((2 ^ ord2 * i + stepMul) / N)) + inv2a := by nth_rw 1 [hdiv]
      _ = a * nxt + inv2a + a ^ k * ((2 ^ ord2 * i + stepMul) / N) := by rw [hM]; ring
  have hlt : nxt < N := Nat.mod_lt _ (Nat.pow_pos ha_pos)
  have hlt_inv : inv2a < a := by dsimp [inv2a]; omega
  have hlt_ak : a * nxt + inv2a < a ^ k := by rw [hM]; nlinarith
  rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_ak]

private theorem nextA_bijective (a ord2 k : ℕ) (hk : 2 ≤ k) (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a)
    (hpow2 : 2 ^ ord2 % a = 1) :
    let inv2a := (a + 1) / 2
    let stepMul := ((2 ^ ord2 - 1) * inv2a) / a
    let N := a ^ (k - 1)
    ∀ j ∈ Finset.range N, ∃! i ∈ Finset.range N, (2 ^ ord2 * i + stepMul) % N = j := by
  intro inv2a stepMul N j hj
  rw [Finset.mem_range] at hj
  have hM : a ^ k = a * N := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have ha_pos : 0 < a := by omega
  have hlt_inv : inv2a < a := by dsimp [inv2a]; omega
  have hMK_odd : a ^ k % 2 = 1 := pow_odd ha_odd
  have hN_odd : N % 2 = 1 := pow_odd ha_odd
  have h3j_lt : a * j + inv2a < a ^ k := by rw [hM]; nlinarith
  let x := ((inv2Mod (a ^ k))^[ord2]) (a * j + inv2a)
  have hpx : (2 ^ ord2 * x) % a ^ k = a * j + inv2a := two_pow_inv2_pow hMK_odd h3j_lt
  have hx_lt : x < a ^ k := inv2_pow_lt hMK_odd h3j_lt
  have hx_moda : x % a = inv2a := by
    have hd : a ∣ a ^ k := by rw [hM]; exact dvd_mul_right a N
    have hpx_a : (2 ^ ord2 * x) % a = (a * j + inv2a) % a := by
      rw [← Nat.mod_mod_of_dvd (2 ^ ord2 * x) hd, hpx]
    have h2x_a : x % a = (2 ^ ord2 * x) % a := by
      rw [Nat.mul_mod, hpow2, one_mul, Nat.mod_mod]
    rw [h2x_a, hpx_a, add_comm (a * j) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]
  let i0 := x / a
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; exact Nat.div_lt_of_lt_mul hx_lt
  have hx_eq : x = a * i0 + inv2a := by
    have hdm := Nat.div_add_mod x a
    rw [hx_moda] at hdm; exact hdm.symm
  have hnxt : (2 ^ ord2 * i0 + stepMul) % N = j := by
    have hspec := nextA_mod_spec a ord2 k i0 hk ha3 hpow2
    dsimp only at hspec
    rw [← hx_eq, hpx] at hspec
    exact Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_right_cancel hspec.symm)
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩
  rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (2 ^ ord2 * i₁ + stepMul) % N = (2 ^ ord2 * i0 + stepMul) % N := hi₁_eq.trans hnxt.symm
  have h2i : (2 ^ ord2 * i₁) % N = (2 ^ ord2 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 2 ^ ord2 * (i0 - i₁) := by
        have hsub : (2 ^ ord2 * i0 + stepMul) - (2 ^ ord2 * i₁ + stepMul) = 2 ^ ord2 * (i0 - i₁) := by
          have : 2 ^ ord2 * i₁ ≤ 2 ^ ord2 * i0 := Nat.mul_le_mul_left _ hle
          calc (2 ^ ord2 * i0 + stepMul) - (2 ^ ord2 * i₁ + stepMul) = 2 ^ ord2 * i0 - 2 ^ ord2 * i₁ := by omega
            _ = 2 ^ ord2 * (i0 - i₁) := (Nat.mul_sub _ _ _).symm
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm)
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_left ord2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))).symm.dvd_of_dvd_mul_left hd)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi0_lt)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 2 ^ ord2 * (i₁ - i0) := by
        have hsub : (2 ^ ord2 * i₁ + stepMul) - (2 ^ ord2 * i0 + stepMul) = 2 ^ ord2 * (i₁ - i0) := by
          have : 2 ^ ord2 * i0 ≤ 2 ^ ord2 * i₁ := Nat.mul_le_mul_left _ (by omega)
          calc (2 ^ ord2 * i₁ + stepMul) - (2 ^ ord2 * i0 + stepMul) = 2 ^ ord2 * i₁ - 2 ^ ord2 * i0 := by omega
            _ = 2 ^ ord2 * (i₁ - i0) := (Nat.mul_sub _ _ _).symm
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq)
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_left ord2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))).symm.dvd_of_dvd_mul_left hd)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi₁_mem)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel_gen (Nat.Coprime.pow_left ord2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))) hi₁_mem hi0_lt h2i

private theorem sum_inv2Pow_triple_eq_fiber (a k r0 c0 x t : ℕ) (hk : 2 ≤ k) (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a)
    (hr0 : r0 < a ^ (k - 2)) (hc0 : c0 < a ^ (k - 1))
    (hrel : (2 ^ t * c0) % a ^ (k - 1) = (a * r0 + (a + 1) / 2) % a ^ (k - 1)) :
    let inv2a := (a + 1) / 2
    let MK := a ^ k
    let N := a ^ (k - 1)
    let M := a ^ (k - 2)
    ∑ s : Fin a, piOddModA a MK (((inv2Mod MK)^[t]) (a * (r0 + s.val * M) + inv2a)) x =
      ∑ j : Fin a, piOddModA a MK (c0 + j.val * N) x := by
  intro inv2a MK N M
  have ha_pos : 0 < a := by omega
  have hlt_inv : inv2a < a := by dsimp [inv2a]; omega
  have hM_pos : 0 < M := Nat.pow_pos ha_pos
  have hN_pos : 0 < N := Nat.pow_pos ha_pos
  have hN_eq : N = a * M := by
    calc N = a ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = a ^ (k - 2) * a := pow_succ a (k - 2)
      _ = a * M := mul_comm _ _
  have hMK_eq : MK = a * N := by
    calc MK = a ^ ((k - 1) + 1) := by dsimp [MK]; congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have hMK_odd : MK % 2 = 1 := pow_odd ha_odd
  have hN_odd : N % 2 = 1 := pow_odd ha_odd
  have har0 : a * r0 + inv2a < N := by
    rw [hN_eq]
    calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
      _ = a * (r0 + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hr0
  rw [hMK_eq, sum_piOddModA_fiber_collapse a N ha_pos hN_pos c0 x hc0, ← hMK_eq]
  have hlt_fib : ∀ (s : Fin a), a * (r0 + s.val * M) + inv2a < MK := fun s => by
    have hr0' : r0 < M := hr0
    have hsN : r0 + s.val * M < N := by
      rw [hN_eq]
      calc r0 + s.val * M < M + s.val * M := Nat.add_lt_add_right hr0' _
        _ = (s.val + 1) * M := by ring
        _ ≤ a * M := Nat.mul_le_mul_right _ s.isLt
    rw [hMK_eq]
    calc a * (r0 + s.val * M) + inv2a < a * (r0 + s.val * M) + a := Nat.add_lt_add_left hlt_inv _
      _ = a * (r0 + s.val * M + 1) := by ring
      _ ≤ a * N := Nat.mul_le_mul_left _ hsN
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a)) : Set (Fin a))
      (fun s : Fin a =>
        (Finset.Icc 1 x).filter (fun n => n % MK = ((inv2Mod MK)^[t]) (a * (r0 + s.val * M) + inv2a) ∧ n % 2 = 1 ∧ ReachesA a 1 n)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have hs1 := hlt_fib s₁; have hs2 := hlt_fib s₂
    have heq := congrArg (fun z => (2 ^ t * z) % MK) (h1.2.1.symm.trans h2.2.1)
    rw [two_pow_inv2_pow hMK_odd hs1, two_pow_inv2_pow hMK_odd hs2] at heq
    have : a * (r0 + s₁.val * M) + inv2a = a * (r0 + s₂.val * M) + inv2a := heq
    have hmulM : s₁.val * M = s₂.val * M := by nlinarith
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmulM))
  unfold piOddModA
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hR⟩
    have hlt := hlt_fib s
    have h2n : (2 ^ t * n) % MK = a * (r0 + s.val * M) + inv2a :=
      (two_pow_mod_eq_iff_inv2_pow hMK_odd hlt).mpr hmod
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N a
    have h2n_N : (2 ^ t * n) % N = a * r0 + inv2a := by
      rw [← Nat.mod_mod_of_dvd (2 ^ t * n) hd, h2n]
      rw [show a * (r0 + s.val * M) + inv2a = (a * r0 + inv2a) + N * s.val by rw [hN_eq]; ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt har0]
    have hcongr : (2 ^ t * (n % N)) % N = (2 ^ t * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt har0]
    have hn_N : n % N = c0 :=
      mul_mod_eq_cancel_gen (Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)))
        (Nat.mod_lt n hN_pos) hc0 hcongr
    exact ⟨hI, hn_N, hodd, hR⟩
  · rintro ⟨hI, hn_N, hodd, hR⟩
    have h2n_N : (2 ^ t * n) % N = a * r0 + inv2a := by
      calc (2 ^ t * n) % N = (2 ^ t * (n % N)) % N := (Nat.mul_mod_mod (2 ^ t) n N).symm
        _ = (2 ^ t * c0) % N := by rw [hn_N]
        _ = (a * r0 + inv2a) % N := hrel
        _ = a * r0 + inv2a := Nat.mod_eq_of_lt har0
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N a
    have hdiv : (2 ^ t * n) % MK = a * r0 + inv2a + N * (((2 ^ t * n) % MK) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 ^ t * n) hd
      have hq := (Nat.mod_add_div ((2 ^ t * n) % MK) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 ^ t * n) % MK) / N < a := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← hMK_eq]; exact Nat.mod_lt _ (Nat.pow_pos ha_pos)
    let s : Fin a := ⟨((2 ^ t * n) % MK) / N, hq_lt⟩
    refine ⟨s, hI, ?_, hodd, hR⟩
    refine (two_pow_mod_eq_iff_inv2_pow hMK_odd (hlt_fib s)).mp ?_
    rw [hdiv]; dsimp [s]; rw [hN_eq]; ring

private theorem coprime_of_all_gcd {a m : ℕ} (ha : 0 < a)
    (hall : (List.range a).all (fun x => x == 0 || (Nat.gcd x a == 1)) = true)
    (hm : m % a ≠ 0) : Nat.Coprime m a := by
  have hm_lt : m % a < a := Nat.mod_lt m ha
  have h1 := List.all_eq_true.mp hall (m % a) (List.mem_range.mpr hm_lt)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with hz | hg
  · exact absurd hz hm
  · exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec]; exact hg)

private theorem thitOpt_some_iff {a ord2 m t : ℕ} (ha3 : 3 ≤ a) (_hord_pos : 0 < ord2)
    (hord_min : ∀ s, 0 < s → s < ord2 → 2 ^ s % a ≠ 1)
    (hall : (List.range a).all (fun x => x == 0 || (Nat.gcd x a == 1)) = true) :
    thitOpt a ord2 m = some t ↔ t < ord2 ∧ (2 ^ t * m) % a = (a + 1) / 2 := by
  have ha_pos : 0 < a := by omega
  have huniq : ∀ t₁ t₂, t₁ < ord2 → t₂ < ord2 →
      (2 ^ t₁ * m) % a = (a + 1) / 2 → (2 ^ t₂ * m) % a = (a + 1) / 2 → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ h1 h2
    have hm_ne : m % a ≠ 0 := by
      intro hz
      have : (2 ^ t₁ * m) % a = 0 := by rw [Nat.mul_mod, hz, mul_zero, Nat.zero_mod]
      omega
    have hcop_m : Nat.Coprime m a := coprime_of_all_gcd ha_pos hall hm_ne
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this t₂ t₁ ht₂ ht₁ h2 h1 (by omega)).symm
    by_cases heq : t₁ = t₂
    · exact heq
    · have hdif_pos : 0 < t₂ - t₁ := by omega
      have hdif_lt : t₂ - t₁ < ord2 := by omega
      have hcon : (2 ^ t₁ * m * (2 ^ (t₂ - t₁))) % a = (2 ^ t₁ * m * 1) % a := by
        have hp : 2 ^ t₁ * 2 ^ (t₂ - t₁) = 2 ^ t₂ := by rw [← pow_add, Nat.add_sub_cancel' hle]
        calc (2 ^ t₁ * m * 2 ^ (t₂ - t₁)) % a = (2 ^ t₂ * m) % a := by rw [mul_right_comm, hp]
          _ = (a + 1) / 2 := h2
          _ = (2 ^ t₁ * m * 1) % a := by rw [mul_one, h1]
      have hdvd : a ∣ 2 ^ t₁ * m * (2 ^ (t₂ - t₁) - 1) := by
        have hsub_ge : 1 ≤ 2 ^ (t₂ - t₁) := Nat.one_le_pow _ _ (by decide)
        have hmul_sub : 2 ^ t₁ * m * 2 ^ (t₂ - t₁) - 2 ^ t₁ * m * 1 = 2 ^ t₁ * m * (2 ^ (t₂ - t₁) - 1) := by
          rw [Nat.mul_sub]
        exact Nat.dvd_of_mod_eq_zero (by rw [← hmul_sub]; exact Nat.sub_mod_eq_zero_of_mod_eq hcon)
      have ha_odd : a % 2 = 1 := by
        have hcop2 : Nat.Coprime 2 a := by
          have h2lt : 2 < a := by omega
          have h1 := List.all_eq_true.mp hall 2 (List.mem_range.mpr h2lt)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1 with h0 | hg
          · omega
          · exact Nat.coprime_iff_gcd_eq_one.mpr hg
        exact Nat.odd_iff.mp (Nat.coprime_two_left.mp hcop2)
      have hcop_lhs : Nat.Coprime (2 ^ t₁ * m) a :=
        Nat.Coprime.mul_left (Nat.Coprime.pow_left t₁ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha_odd))) hcop_m
      have hdvd2 : a ∣ 2 ^ (t₂ - t₁) - 1 := hcop_lhs.symm.dvd_of_dvd_mul_left hdvd
      have hmod1 : 2 ^ (t₂ - t₁) % a = 1 := by
        have h1_le : 1 ≤ 2 ^ (t₂ - t₁) := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (t₂ - t₁) = (2 ^ (t₂ - t₁) - 1) + 1 := (Nat.sub_add_cancel h1_le).symm
        rw [h2, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd2, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      exact absurd hmod1 (hord_min (t₂ - t₁) hdif_pos hdif_lt)
  unfold thitOpt
  constructor
  · intro hfind
    have hmem := List.find?_some (p := fun s => (2 ^ s * m) % a == (a + 1) / 2) hfind
    have hmem_l : t ∈ List.range ord2 := List.mem_of_find?_eq_some hfind
    exact ⟨List.mem_range.mp hmem_l, beq_iff_eq.mp hmem⟩
  · rintro ⟨ht, hmod⟩
    cases hfind : (List.range ord2).find? (fun s => (2 ^ s * m) % a == (a + 1) / 2) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind t (List.mem_range.mpr ht)
      simp only [beq_iff_eq] at hnone
      exact absurd hmod hnone
    | some t0 =>
      have ht0_mem : t0 < ord2 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have ht0_mod : (2 ^ t0 * m) % a = (a + 1) / 2 := beq_iff_eq.mp (List.find?_some (p := fun s => (2 ^ s * m) % a == (a + 1) / 2) hfind)
      rw [huniq t0 t ht0_mem ht ht0_mod hmod]

private theorem ax_weighted_diff_ineq (a ord2 k : ℕ) (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hk : 2 ≤ k)
    (hord_pos : 0 < ord2) (hpow2 : 2 ^ ord2 % a = 1)
    (hord_min : ∀ s, 0 < s → s < ord2 → 2 ^ s % a ≠ 1)
    (hall : (List.range a).all (fun x => x == 0 || (Nat.gcd x a == 1)) = true)
    (hseed : ReachesA a 1 ((a + 1) / 2))
    (c : ℕ → ℕ) (wt : ℕ → ℕ) (hwt : ∀ r < a ^ (k - 2), ∀ s < a, wt r ≤ c (r + s * a ^ (k - 2)))
    {q : ℚ} (_hq : 0 ≤ q) :
    let N := a ^ (k - 1)
    let M := a ^ (k - 2)
    let inv2a := (a + 1) / 2
    let stepMul := ((2 ^ ord2 - 1) * inv2a) / a
    ∑ i ∈ Finset.range N,
      c ((2 ^ ord2 * i + stepMul) % N) * piModA a (a ^ k) (a * i + inv2a) ⌊q / (2 ^ ord2 : ℚ)⌋₊ +
    ∑ i ∈ Finset.range N,
      (match thitOpt a ord2 ((2 * i + 1) % a) with
       | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
       | none => 0)
    ≤ ∑ i ∈ Finset.range N, c i * piModA a (a ^ k) (a * i + inv2a) ⌊q⌋₊ := by
  intro N M inv2a stepMul
  have ha_pos : 0 < a := by omega
  have hlt_inv : inv2a < a := by dsimp [inv2a]; omega
  have hM_pos : 0 < M := Nat.pow_pos ha_pos
  have hN_pos : 0 < N := Nat.pow_pos ha_pos
  have hN_eq : N = a * M := by
    calc N = a ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = a ^ (k - 2) * a := pow_succ a (k - 2)
      _ = a * M := mul_comm _ _
  have hMK_eq : a ^ k = a * N := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have hMK_odd : a ^ k % 2 = 1 := pow_odd ha_odd
  have hN_odd : N % 2 = 1 := pow_odd ha_odd
  have hrhs_expand :
      ∑ i ∈ Finset.range N, c i * piModA a (a ^ k) (a * i + inv2a) ⌊q⌋₊ =
        (∑ i ∈ Finset.range N, c i * piModA a (a ^ k) ((inv2Mod (a ^ k))^[ord2] (a * i + inv2a)) ⌊q / (2 ^ ord2 : ℚ)⌋₊) +
        ∑ t ∈ Finset.range ord2, ∑ j ∈ Finset.range N,
          c j * piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * j + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
    have hsplit : ∀ i ∈ Finset.range N,
        c i * piModA a (a ^ k) (a * i + inv2a) ⌊q⌋₊ =
          c i * piModA a (a ^ k) ((inv2Mod (a ^ k))^[ord2] (a * i + inv2a)) ⌊q / (2 ^ ord2 : ℚ)⌋₊ +
          ∑ t ∈ Finset.range ord2, c i * piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * i + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
      intro i hi; rw [Finset.mem_range] at hi
      have hlt : a * i + inv2a < a ^ k := by rw [hMK_eq]; nlinarith
      rw [piModA_iter_split hMK_odd hlt ord2 q, mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm]
  rw [hrhs_expand]
  have hterm1 :
      ∑ i ∈ Finset.range N, c ((2 ^ ord2 * i + stepMul) % N) * piModA a (a ^ k) (a * i + inv2a) ⌊q / (2 ^ ord2 : ℚ)⌋₊ =
        ∑ j ∈ Finset.range N, c j * piModA a (a ^ k) ((inv2Mod (a ^ k))^[ord2] (a * j + inv2a)) ⌊q / (2 ^ ord2 : ℚ)⌋₊ := by
    refine Finset.sum_bij (fun i _ => (2 ^ ord2 * i + stepMul) % N) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases nextA_bijective a ord2 k hk ha_odd ha3 hpow2 ((2 ^ ord2 * i₁ + stepMul) % N)
          (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases nextA_bijective a ord2 k hk ha_odd ha3 hpow2 j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have h3i_lt : a * i + inv2a < a ^ k := by rw [hMK_eq]; nlinarith
      have hlt_m : a * ((2 ^ ord2 * i + stepMul) % N) + inv2a < a ^ k := by
        rw [hMK_eq]; have := Nat.mod_lt (2 ^ ord2 * i + stepMul) hN_pos; nlinarith
      have h4eq : (2 ^ ord2 * (a * i + inv2a)) % a ^ k = a * ((2 ^ ord2 * i + stepMul) % N) + inv2a :=
        nextA_mod_spec a ord2 k i hk ha3 hpow2
      have hinv : ((inv2Mod (a ^ k))^[ord2]) (a * ((2 ^ ord2 * i + stepMul) % N) + inv2a) = a * i + inv2a := by
        have := (two_pow_mod_eq_iff_inv2_pow hMK_odd hlt_m (m := a * i + inv2a) (t := ord2)).mp h4eq
        rw [Nat.mod_eq_of_lt h3i_lt] at this; exact this.symm
      rw [hinv]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range M, ∑ s : Fin a, f (r + s.val * M) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin a) _ => p.1 + p.2.val * M) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have := p.2.isLt; exact Finset.mem_range.mpr (by rw [hN_eq]; nlinarith)
    · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + s₁.val * M) / M = (r₂ + s₂.val * M) / M := congrArg (· / M) heq
      have hmod : (r₁ + s₁.val * M) % M = (r₂ + s₂.val * M) % M := congrArg (· % M) heq
      rw [Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_s : j / M < a := by rw [Nat.div_lt_iff_lt_mul hM_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % M, ⟨j / M, hlt_s⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hM_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / M) M, Nat.mod_add_div]
    · intro _ _; rfl
  let idxMap : (Σ _ : ℕ, ℕ) → ℕ := fun p =>
    let t := p.1; let r0 := p.2
    let w := ((inv2Mod N)^[t]) (a * r0 + inv2a)
    inv2Mod N (if w = 0 then N - 1 else w - 1)
  have hodd_step :
      ∑ i ∈ Finset.range N,
        (match thitOpt a ord2 ((2 * i + 1) % a) with
         | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
      ≤ ∑ t ∈ Finset.range ord2, ∑ j ∈ Finset.range N,
          c j * piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * j + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
    have hrhs_step :
        ∑ t ∈ Finset.range ord2, ∑ j ∈ Finset.range N,
            c j * piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * j + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ =
          ∑ t ∈ Finset.range ord2, ∑ r ∈ Finset.range M,
            ∑ s : Fin a, c (r + s.val * M) *
              piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * (r + s.val * M) + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ :=
      Finset.sum_congr rfl fun t _ => hregroup _
    rw [hrhs_step, Finset.sum_sigma']
    have h_pair_le : ∀ p ∈ (Finset.range ord2).sigma (fun _ => Finset.range M),
        (match thitOpt a ord2 ((2 * idxMap p + 1) % a) with
         | some t => wt (((2 ^ t * (2 * idxMap p + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * idxMap p + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
        ≤ ∑ s : Fin a, c (p.2 + s.val * M) *
            piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[p.1] (a * (p.2 + s.val * M) + inv2a)) ⌊q / (2 ^ p.1 : ℚ)⌋₊ := by
      rintro ⟨t, r0⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rcases hp with ⟨ht, hr0⟩
      let w := ((inv2Mod N)^[t]) (a * r0 + inv2a)
      have har0 : a * r0 + inv2a < N := by rw [hN_eq]; nlinarith
      have hw_lt : w < N := inv2_pow_lt hN_odd har0
      have hw_pos : 1 ≤ w := by
        by_contra h0; have hw0 : w = 0 := by omega
        have hrel := two_pow_inv2_pow hN_odd har0 (t := t)
        change (2 ^ t * w) % N = a * r0 + inv2a at hrel
        rw [hw0, mul_zero, Nat.zero_mod] at hrel
        omega
      have hw_ne0 : w ≠ 0 := by omega
      have hi_lt : idxMap ⟨t, r0⟩ < N := inv2Mod_lt hN_odd (by dsimp [idxMap]; split_ifs <;> omega)
      have hi_21 : (2 * idxMap ⟨t, r0⟩ + 1) % N = w := by
        dsimp [idxMap]
        change (2 * inv2Mod N (if w = 0 then N - 1 else w - 1) + 1) % N = w
        have hlt_sub : (if w = 0 then N - 1 else w - 1) < N := by split_ifs <;> omega
        have hm2 := two_mul_inv2Mod hN_odd hlt_sub
        simp only [hw_ne0, ↓reduceIte] at hm2 ⊢
        have hadd : (2 * inv2Mod N (w - 1) + 1) % N = ((2 * inv2Mod N (w - 1)) % N + 1) % N := by
          rw [Nat.add_mod]; simp
        rw [hadd, hm2, show w - 1 + 1 = w by omega, Nat.mod_eq_of_lt hw_lt]
      have h2t_rel : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N = a * r0 + inv2a := by
        rw [← Nat.mul_mod_mod, hi_21]
        exact two_pow_inv2_pow hN_odd har0
      have h2t_a : (2 ^ t * ((2 * idxMap ⟨t, r0⟩ + 1) % a)) % a = inv2a := by
        have hd : a ∣ N := by rw [hN_eq]; exact dvd_mul_right a M
        rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) hd, h2t_rel,
            add_comm (a * r0) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]
      have hthit_eq : thitOpt a ord2 ((2 * idxMap ⟨t, r0⟩ + 1) % a) = some t :=
        (thitOpt_some_iff ha3 hord_pos hord_min hall).mpr ⟨ht, h2t_a⟩
      rw [hthit_eq]
      have hinv2_ge : inv2a ≤ 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) := by
        have hpos_lhs : 1 ≤ 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        have hmod_lhs : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % a = inv2a := by
          rw [← Nat.mul_mod_mod]; exact h2t_a
        have hdm := (Nat.mod_add_div (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) a).symm
        rw [hmod_lhs] at hdm; omega
      have hdiv_r0 : ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) - inv2a) / a) % M = r0 := by
        have hmN := Nat.mod_add_div (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) N
        rw [h2t_rel] at hmN
        have hmul_eq : a * (r0 + M * ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) / N)) =
            a * r0 + N * ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) / N) := by
          rw [mul_add, ← mul_assoc, ← hN_eq]
        have hN_sub : 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) - inv2a =
            a * (r0 + M * ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) / N)) := by
          rw [hmul_eq]; omega
        rw [hN_sub, Nat.mul_div_cancel_left _ ha_pos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      dsimp only
      rw [hdiv_r0]
      have hfib_lb : wt r0 * ∑ s : Fin a, piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * (r0 + s.val * M) + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ ≤
          ∑ s : Fin a, c (r0 + s.val * M) * piOddModA a (a ^ k) ((inv2Mod (a ^ k))^[t] (a * (r0 + s.val * M) + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hwt r0 hr0 s.val s.isLt)
      refine le_trans ?_ hfib_lb
      have hfib_eq := sum_inv2Pow_triple_eq_fiber a k r0 w ⌊q / (2 ^ t : ℚ)⌋₊ t hk ha_odd ha3 hr0 hw_lt
        (by rw [two_pow_inv2_pow hN_odd har0 (t := t), Nat.mod_eq_of_lt har0])
      have hr_lt : a * idxMap ⟨t, r0⟩ + inv2a < a ^ k := by
        rw [hMK_eq]
        calc a * idxMap ⟨t, r0⟩ + inv2a < a * idxMap ⟨t, r0⟩ + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (idxMap ⟨t, r0⟩ + 1) := by ring
          _ ≤ a * N := Nat.mul_le_mul_left _ hi_lt
      have hc0_eq : ((2 * (a * idxMap ⟨t, r0⟩ + inv2a) - 1) / a) % N = w := by
        have h2inv : 2 * inv2a = a + 1 := by dsimp [inv2a]; omega
        have hadd : 2 * (a * idxMap ⟨t, r0⟩ + inv2a) = a * (2 * idxMap ⟨t, r0⟩ + 1) + 1 := by
          calc 2 * (a * idxMap ⟨t, r0⟩ + inv2a) = 2 * a * idxMap ⟨t, r0⟩ + 2 * inv2a := by ring
            _ = 2 * a * idxMap ⟨t, r0⟩ + (a + 1) := by rw [h2inv]
            _ = a * (2 * idxMap ⟨t, r0⟩ + 1) + 1 := by ring
        have hnum : 2 * (a * idxMap ⟨t, r0⟩ + inv2a) - 1 = a * (2 * idxMap ⟨t, r0⟩ + 1) := by omega
        rw [hnum, Nat.mul_div_cancel_left _ ha_pos, hi_21]
      have hfib_m := sum_piOddModA_fiber_eq ha_odd ha3 hk hseed hr_lt
        (by rw [add_comm (a * idxMap ⟨t, r0⟩) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]) (q / (2 ^ t : ℚ))
      dsimp only at hfib_eq hfib_m
      rw [hfib_eq, ← hc0_eq, hfib_m]
      refine Nat.mul_le_mul_left _ (piModA_mono (Nat.floor_mono ?_))
      have hdiv_eq : (a : ℚ) / (2 ^ (t + 1) : ℚ) * q = ((a : ℚ) * (q / (2 ^ t : ℚ))) / 2 := by
        rw [pow_succ']; ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hinj : Set.InjOn idxMap (↑((Finset.range ord2).sigma (fun _ => Finset.range M)) : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have har1 : a * r₁ + inv2a < N := by
        rw [hN_eq]
        calc a * r₁ + inv2a < a * r₁ + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (r₁ + 1) := by ring
          _ ≤ a * M := Nat.mul_le_mul_left _ hp₁.2
      have har2 : a * r₂ + inv2a < N := by
        rw [hN_eq]
        calc a * r₂ + inv2a < a * r₂ + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (r₂ + 1) := by ring
          _ ≤ a * M := Nat.mul_le_mul_left _ hp₂.2
      have hw1_lt : ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) < N := inv2_pow_lt hN_odd har1
      have hw2_lt : ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) < N := inv2_pow_lt hN_odd har2
      have hi1_21 : (2 * idxMap ⟨t₁, r₁⟩ + 1) % N = ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) := by
        have hw1_pos : 1 ≤ ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) := by
          by_contra h0; have : ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) = 0 := by omega
          have hrel := two_pow_inv2_pow hN_odd har1 (t := t₁)
          rw [this, mul_zero, Nat.zero_mod] at hrel; omega
        have hne1 : ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) ≠ 0 := by omega
        dsimp [idxMap]
        have hlt_sub : (if ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) = 0 then N - 1 else ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1) < N := by split_ifs <;> omega
        have hm2 := two_mul_inv2Mod hN_odd hlt_sub
        simp only [hne1, ↓reduceIte] at hm2 ⊢
        have hadd : (2 * inv2Mod N (((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1) + 1) % N =
            ((2 * inv2Mod N (((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1)) % N + 1) % N := by
          rw [Nat.add_mod]; simp
        rw [hadd, hm2, show ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1 + 1 = ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) by omega, Nat.mod_eq_of_lt hw1_lt]
      have hi2_21 : (2 * idxMap ⟨t₂, r₂⟩ + 1) % N = ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) := by
        have hw2_pos : 1 ≤ ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) := by
          by_contra h0; have : ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) = 0 := by omega
          have hrel := two_pow_inv2_pow hN_odd har2 (t := t₂)
          rw [this, mul_zero, Nat.zero_mod] at hrel; omega
        have hne2 : ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) ≠ 0 := by omega
        dsimp [idxMap]
        have hlt_sub : (if ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) = 0 then N - 1 else ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1) < N := by split_ifs <;> omega
        have hm2 := two_mul_inv2Mod hN_odd hlt_sub
        simp only [hne2, ↓reduceIte] at hm2 ⊢
        have hadd : (2 * inv2Mod N (((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1) + 1) % N =
            ((2 * inv2Mod N (((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1)) % N + 1) % N := by
          rw [Nat.add_mod]; simp
        rw [hadd, hm2, show ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1 + 1 = ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) by omega, Nat.mod_eq_of_lt hw2_lt]
      have h2t1 : (2 ^ t₁ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) % N = a * r₁ + inv2a := by
        rw [← Nat.mul_mod_mod, hi1_21]; exact two_pow_inv2_pow hN_odd har1
      have h2t2 : (2 ^ t₂ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) % N = a * r₂ + inv2a := by
        rw [heq, ← Nat.mul_mod_mod, hi2_21]; exact two_pow_inv2_pow hN_odd har2
      have hd : a ∣ N := by rw [hN_eq]; exact dvd_mul_right a M
      have h2t1_a : (2 ^ t₁ * ((2 * idxMap ⟨t₁, r₁⟩ + 1) % a)) % a = inv2a := by
        rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd (2 ^ t₁ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) hd, h2t1,
            add_comm (a * r₁) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]
      have h2t2_a : (2 ^ t₂ * ((2 * idxMap ⟨t₁, r₁⟩ + 1) % a)) % a = inv2a := by
        rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd (2 ^ t₂ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) hd, h2t2,
            add_comm (a * r₂) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]
      have hth1 := (thitOpt_some_iff ha3 hord_pos hord_min hall).mpr ⟨hp₁.1, h2t1_a⟩
      have hth2 := (thitOpt_some_iff ha3 hord_pos hord_min hall).mpr ⟨hp₂.1, h2t2_a⟩
      have ht_eq : t₁ = t₂ := Option.some.inj (hth1.symm.trans hth2)
      subst ht_eq
      have hr_eq : a * r₁ + inv2a = a * r₂ + inv2a := h2t1.symm.trans h2t2
      have : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_right_cancel hr_eq)
      subst this; rfl
    have himg_sub : ((Finset.range ord2).sigma (fun _ => Finset.range M)).image idxMap ⊆ Finset.range N := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨⟨t, r0⟩, hp, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have har0 : a * r0 + inv2a < N := by
        rw [hN_eq]
        calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (r0 + 1) := by ring
          _ ≤ a * M := Nat.mul_le_mul_left _ hp.2
      have hw_lt : ((inv2Mod N)^[t]) (a * r0 + inv2a) < N := inv2_pow_lt hN_odd har0
      dsimp [idxMap]; exact Finset.mem_range.mpr (inv2Mod_lt hN_odd (by split_ifs <;> omega))
    have hzero_rest : ∀ i ∈ Finset.range N, i ∉ ((Finset.range ord2).sigma (fun _ => Finset.range M)).image idxMap →
        (match thitOpt a ord2 ((2 * i + 1) % a) with
         | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0) = 0 := by
      intro i hi hnot
      cases hth : thitOpt a ord2 ((2 * i + 1) % a) with
      | none => rfl
      | some t =>
        exfalso; apply hnot
        rcases (thitOpt_some_iff ha3 hord_pos hord_min hall).mp hth with ⟨ht_lt, hmod_t⟩
        have hin_N : i < N := Finset.mem_range.mp hi
        have hmodN := Nat.mod_lt (2 ^ t * (2 * i + 1)) hN_pos
        have hmoda : (2 ^ t * (2 * i + 1)) % N % a = inv2a := by
          have hd : a ∣ N := by rw [hN_eq]; exact dvd_mul_right a M
          rw [Nat.mod_mod_of_dvd _ hd, ← Nat.mul_mod_mod]; exact hmod_t
        let r0 := ((2 ^ t * (2 * i + 1)) % N) / a
        have hr0_lt : r0 < M := by
          dsimp [r0]
          rw [Nat.div_lt_iff_lt_mul ha_pos, Nat.mul_comm M a, ← hN_eq]
          exact hmodN
        have hr0_eq : a * r0 + inv2a = (2 ^ t * (2 * i + 1)) % N := by
          dsimp [r0]; have hdm := Nat.div_add_mod ((2 ^ t * (2 * i + 1)) % N) a
          rw [hmoda] at hdm; omega
        refine Finset.mem_image.mpr ⟨⟨t, r0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ht_lt, Finset.mem_range.mpr hr0_lt⟩, ?_⟩
        have har0 : a * r0 + inv2a < N := by
          rw [hN_eq]
          calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
            _ = a * (r0 + 1) := by ring
            _ ≤ a * M := Nat.mul_le_mul_left _ hr0_lt
        have hrel_w : (2 * i + 1) % N = ((inv2Mod N)^[t]) (a * r0 + inv2a) :=
          (two_pow_mod_eq_iff_inv2_pow hN_odd har0).mp hr0_eq.symm
        let w := ((inv2Mod N)^[t]) (a * r0 + inv2a)
        have hw_pos : 1 ≤ w := by
          by_contra h0; have : w = 0 := by omega
          have hp := two_pow_inv2_pow hN_odd har0 (t := t)
          change (2 ^ t * w) % N = a * r0 + inv2a at hp
          rw [this, mul_zero, Nat.zero_mod] at hp; omega
        have hne_w : w ≠ 0 := by omega
        have hsub1 : (2 * i) % N = w - 1 := by
          have hw_lt : w < N := inv2_pow_lt hN_odd har0
          have h2i_sub : (2 * i) % N < N := Nat.mod_lt _ hN_pos
          have hadd : (2 * i + 1) % N = ((2 * i) % N + 1) % N := by rw [Nat.add_mod]; simp
          rw [hadd] at hrel_w
          change ((2 * i) % N + 1) % N = w at hrel_w
          by_cases hwrap : (2 * i) % N + 1 < N
          · rw [Nat.mod_eq_of_lt hwrap] at hrel_w; omega
          · have : (2 * i) % N + 1 = N := by omega
            rw [this, Nat.mod_self] at hrel_w; omega
        have hi_eq : inv2Mod N (if w = 0 then N - 1 else w - 1) = i := by
          simp only [hne_w, ↓reduceIte]
          have hlt_sub : w - 1 < N := by have hw_lt : w < N := inv2_pow_lt hN_odd har0; omega
          have hiff := (two_mul_mod_eq_iff_inv2 hN_odd hlt_sub (m := i)).mp hsub1
          rw [Nat.mod_eq_of_lt hin_N] at hiff; exact hiff.symm
        exact hi_eq
    have hsum_img := Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)
      (f := fun i =>
        match thitOpt a ord2 ((2 * i + 1) % a) with
        | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
        | none => 0)
    have hsum_eq_zero : ∑ i ∈ Finset.range N,
        (match thitOpt a ord2 ((2 * i + 1) % a) with
         | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
        = ∑ i ∈ ((Finset.range ord2).sigma (fun _ => Finset.range M)).image idxMap,
        (match thitOpt a ord2 ((2 * i + 1) % a) with
         | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0) := by
      refine le_antisymm ?_ hsum_img
      rw [← Finset.sum_sdiff himg_sub]
      have hzero_sdiff : ∑ i ∈ Finset.range N \ ((Finset.range ord2).sigma (fun _ => Finset.range M)).image idxMap,
          (match thitOpt a ord2 ((2 * i + 1) % a) with
           | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piModA a (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_sdiff] at hi; exact hzero_rest i hi.1 hi.2
      rw [hzero_sdiff, zero_add]
    rw [hsum_eq_zero, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => hinj hp₁ hp₂ heq)]
    exact Finset.sum_le_sum h_pair_le
  rw [hterm1]
  exact Nat.add_le_add_left hodd_step _

private theorem ax_pow_lower_bound_of_cert (P : AxKLParams) (ct wt : AxTree)
    (hok : P.ok = true)
    (hzip : axZipOk P.a P.k ct wt = true)
    (hchk : axFullCheckOk P ct wt = true)
    (hseed : ReachesA P.a 1 ((P.a + 1) / 2)) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ P.pg ≤ C * (piOneA P.a X) ^ P.qg := by
  have hok' := hok
  unfold AxKLParams.ok at hok'
  dsimp only at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, ha3⟩, ha_odd⟩, hord_pos⟩, hpow2⟩, hord_min⟩, hcop_all⟩,
    hpg_pos⟩, hpg_lt⟩, ht0_pos⟩, hrhoD_pos⟩, hrho_lt⟩, hinv2_rhoN⟩, hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx_pos⟩,
    hexp⟩, hseed_lb⟩, hseed_lt⟩, hdm_pos⟩, hdm_step⟩, hkwm_le⟩, hdt_len⟩, hkw_len⟩, hts_all⟩
  have hord_min' : ∀ s, 0 < s → s < P.ord2 → 2 ^ s % P.a ≠ 1 := by
    intro s hs0 hs
    have h1 := List.all_eq_true.mp hord_min s (List.mem_range.mpr hs)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1
    rcases h1 with hz | hne
    · omega
    · simpa using hne
  have ha_pos : 0 < P.a := by omega
  have hzip_fn : ∀ r < P.a ^ (P.k - 2), ∀ s < P.a,
      AxTree.get P.a (P.k - 2) wt r ≤ AxTree.get P.a (P.k - 1) ct (r + s * P.a ^ (P.k - 2)) := by
    have hz := axZipOk_sound ha_pos ct wt hzip
    rw [axPow_eq] at hz
    exact hz
  have hchk_fn := axFullCheckOk_sound P ha_pos ct wt hchk
  rw [axPow_eq] at hchk_fn
  let rho : ℚ := (P.rhoN : ℚ) / (P.rhoD : ℚ)
  let mu : ℚ := (P.muN : ℚ) / (P.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < (P.rhoD : ℚ) := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < (P.muD : ℚ) := by exact_mod_cast hmuD_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hrho_exp_le : rho ^ P.pg ≤ mu ^ P.qg := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q P.pg) (pow_pos hmuD_q P.qg)]
    exact_mod_cast hexp
  let inv2a := (P.a + 1) / 2
  have hinv2_ge : (inv2a : ℚ) ≤ rho ^ P.t0 := by
    dsimp [rho, inv2a]; rw [div_pow, le_div_iff₀ (pow_pos hrhoD_q P.t0)]; exact_mod_cast hseed_lb
  have hinv2_lt : rho ^ P.t0 < ((inv2a + 1 : ℕ) : ℚ) := by
    dsimp [rho, inv2a]; rw [div_pow, div_lt_iff₀ (pow_pos hrhoD_q P.t0)]; exact_mod_cast hseed_lt
  have hstep_dm : 1 ≤ ((1 : ℚ) / (2 ^ P.ord2 : ℚ)) * rho ^ P.dm := by
    dsimp [rho]; rw [one_div, div_pow, inv_mul_eq_div, div_div, one_le_div (by positivity), mul_comm]
    exact_mod_cast hdm_step
  have hkwm_q : (P.kwm : ℚ) / P.wl ≤ (mu⁻¹) ^ P.dm := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    have hmn_q : (0 : ℚ) < P.muN := by exact_mod_cast (show 0 < P.muN by omega)
    have hq_nat : (P.kwm : ℚ) * P.muN ^ P.dm ≤ P.muD ^ P.dm * P.wl := by
      have h1 : (P.kwm : ℚ) * P.muN ^ P.dm ≤ P.wl * P.muD ^ P.dm := by exact_mod_cast hkwm_le
      linarith only [h1]
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q P.dm)]
    exact hq_nat
  let dSum := P.dm + ∑ t ∈ Finset.range P.ord2, if P.a < 2 ^ (t + 1) then P.dts.getD t 0 else 0
  have hdSum_pos : 0 < dSum := by omega
  let N := P.a ^ (P.k - 1)
  let M := P.a ^ (P.k - 2)
  let c : ℕ → ℕ := fun i => AxTree.get P.a (P.k - 1) ct i
  let wt_fn : ℕ → ℕ := fun r => AxTree.get P.a (P.k - 2) wt r
  let stepMul := ((2 ^ P.ord2 - 1) * inv2a) / P.a
  let C := P.rhoN ^ P.pg * (P.wl * dSum * P.cmx * P.muN ^ P.t0) ^ P.qg
  have hC_pos : 0 < C := Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos hdSum_pos) hcmx_pos) (Nat.pow_pos (by omega))))
  refine ⟨C, hC_pos, fun X hX1 => ?_⟩
  have hpi1_pos : ∀ Y : ℕ, 1 ≤ Y → 1 ≤ piOneA P.a Y := fun Y hY1 => by
    unfold piOneA; exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hY1⟩, ⟨0, rfl⟩⟩⟩
  by_cases hXcut : X < inv2a + 1
  · have hX_rhoN : X ≤ P.rhoN := by omega
    have hX_pow := Nat.pow_le_pow_left hX_rhoN P.pg
    have hK_pos : 1 ≤ (P.wl * dSum * P.cmx * P.muN ^ P.t0) ^ P.qg :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos hdSum_pos) hcmx_pos) (Nat.pow_pos (by omega)))
    have hpi_pow := Nat.one_le_pow P.qg (piOneA P.a X) (hpi1_pos X hX1)
    have hprod := Nat.mul_pos hK_pos hpi_pow
    calc X ^ P.pg ≤ P.rhoN ^ P.pg * 1 := (Nat.mul_one _).symm ▸ hX_pow
      _ ≤ P.rhoN ^ P.pg * ((P.wl * dSum * P.cmx * P.muN ^ P.t0) ^ P.qg * (piOneA P.a X) ^ P.qg) :=
          Nat.mul_le_mul_left _ hprod
      _ = C * (piOneA P.a X) ^ P.qg := by ring
  · have hX_ge : inv2a + 1 ≤ X := by omega
    rcases exists_grid_bracket_gen hrho_gt1 (by omega : 1 ≤ inv2a + 1) hX_ge hinv2_lt with ⟨K_end, hK_ge_t0, hK_le, hK_lt⟩
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (u v : ℚ), u ≤ v →
        piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊u⌋₊ ≤ piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊v⌋₊ :=
      fun i _ _ huv => piModA_mono (Nat.floor_mono huv)
    have hvanish_mod : ∀ i (y : ℚ), y < (inv2a : ℚ) → piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hy0 : y ≤ 0
      · rw [Nat.floor_of_nonpos hy0]; exact piModA_zero_of_lt (by omega)
      · have hfl : ⌊y⌋₊ < inv2a := (Nat.floor_lt (le_of_lt (lt_of_not_ge hy0))).mpr hy
        exact piModA_zero_of_lt (by omega)
    have hineq_t : ∀ t ∈ Finset.range (K_end + 1),
        (mu⁻¹) ^ t * ((∑ i ∈ Finset.range N, (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) *
            (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t / (2 ^ P.ord2 : ℚ)⌋₊ : ℚ)) +
          ∑ i ∈ Finset.range N,
            (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
             | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) *
                 (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
             | none => 0))
        ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ) := by
      intro t _
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
      have hnat := ax_weighted_diff_ineq P.a P.ord2 P.k ha_odd ha3 hk2 hord_pos hpow2 hord_min' hcop_all hseed
        c wt_fn hzip_fn (q := rho ^ t) (pow_nonneg (by linarith) t)
      have hq : ((∑ i ∈ Finset.range N, c ((2 ^ P.ord2 * i + stepMul) % N) *
              piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t / (2 ^ P.ord2 : ℚ)⌋₊ +
            ∑ i ∈ Finset.range N,
              (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
               | some s => wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) *
                   piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊
               | none => 0) : ℕ) : ℚ)
          ≤ ((∑ i ∈ Finset.range N, c i * piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      have hmatch_cast : ∀ i,
          ((match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
            | some s => wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) *
                piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊
            | none => 0 : ℕ) : ℚ)
          = (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
             | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) *
                 (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
             | none => 0) := by
        intro i; cases thitOpt P.a P.ord2 ((2 * i + 1) % P.a) <;> simp
      simpa only [hmatch_cast] using hq
    have hsum_t_raw := Finset.sum_le_sum hineq_t
    have hsum_t :
        (∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) *
            (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t / (2 ^ P.ord2 : ℚ)⌋₊ : ℚ)) +
        (∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
          (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
           | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) *
               (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
           | none => 0))
        ≤ ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
            (c i : ℚ) * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => (mul_add _ _ _).symm)) hsum_t_raw
    have hswap1 :
        ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
            (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t / (2 ^ P.ord2 : ℚ)⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ P.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      rw [show ((1 : ℚ) / (2 ^ P.ord2 : ℚ)) * rho ^ t = rho ^ t / (2 ^ P.ord2 : ℚ) by ring]; ring
    have hswap2 :
        ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
          (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
           | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) *
               (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
           | none => 0) =
        ∑ i ∈ Finset.range N,
          (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
           | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) *
               ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
           | none => 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases thitOpt P.a P.ord2 ((2 * i + 1) % P.a)
      · simp
      · refine Finset.sum_congr rfl fun t _ => by ring
    have hswap_rhs :
        ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hswap1, hswap2, hswap_rhs] at hsum_t
    have hb1 : ∀ i ∈ Finset.range N,
        ((P.kwm : ℚ) / P.wl * S i - (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ)) *
          (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) ≤
          (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ P.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ) := by
      intro i _
      rw [mul_comm _ (c _ : ℚ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu ((1 : ℚ) / (2 ^ P.ord2 : ℚ)) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity)
        P.dm K_end hstep_dm
      have hmul_w : (P.kwm : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.dm * S i := mul_le_mul_of_nonneg_right hkwm_q (hS_nn i)
      linarith
    have hts_spec : ∀ s ∈ Finset.range P.ord2,
        let d := P.dts.getD s 0; let kw := P.kws.getD s 0
        if P.a < 2 ^ (s + 1) then
          (2 ^ (s + 1) * P.rhoD ^ d ≤ P.a * P.rhoN ^ d) ∧ (kw * P.muN ^ d ≤ P.wl * P.muD ^ d)
        else
          (2 ^ (s + 1) * P.rhoN ^ d ≤ P.a * P.rhoD ^ d) ∧ (kw * P.muD ^ d ≤ P.wl * P.muN ^ d) := by
      intro s hs
      have h1 := List.all_eq_true.mp hts_all s (List.mem_range.mpr (Finset.mem_range.mp hs))
      dsimp only at h1 ⊢
      split_ifs at h1 ⊢ <;> simpa only [Bool.and_eq_true, decide_eq_true_eq] using h1
    have hb2 : ∀ i ∈ Finset.range N,
        (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
         | some s =>
             let d := P.dts.getD s 0
             let kw := P.kws.getD s 0
             let tail := if P.a < 2 ^ (s + 1) then (d : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0
             ((kw : ℚ) / P.wl * S i - tail) * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ)
         | none => 0)
        ≤ (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
           | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) *
               ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
           | none => 0) := by
      intro i _
      cases hth : thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
      | none => exact le_rfl
      | some s =>
        have hs : s < P.ord2 := ((thitOpt_some_iff ha3 hord_pos hord_min' hcop_all).mp hth).1
        have hsp := hts_spec s (Finset.mem_range.mpr hs)
        dsimp only at hsp ⊢
        rw [mul_comm _ (wt_fn _ : ℚ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        split_ifs at hsp ⊢ with hbranch
        · rcases hsp with ⟨hstep_s, hkw_s⟩
          have hstep_q : 1 ≤ ((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ (P.dts.getD s 0) := by
            dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]; exact_mod_cast hstep_s
          have hkw_q : (P.kws.getD s 0 : ℚ) / P.wl ≤ (mu⁻¹) ^ (P.dts.getD s 0) := by
            have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
            have hmn_q : (0 : ℚ) < P.muN := by exact_mod_cast (show 0 < P.muN by omega)
            have hq_nat : (P.kws.getD s 0 : ℚ) * P.muN ^ (P.dts.getD s 0) ≤ P.muD ^ (P.dts.getD s 0) * P.wl := by
              have h1 : (P.kws.getD s 0 : ℚ) * P.muN ^ (P.dts.getD s 0) ≤ P.wl * P.muD ^ (P.dts.getD s 0) := by
                exact_mod_cast hkw_s
              linarith only [h1]
            dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q _)]
            exact hq_nat
          have hsh := mellin_backward_shift_ge (fun y => piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊y⌋₊)
            (fun h => hmono_mod i _ _ h) rho mu ((P.a : ℚ) / (2 ^ (s + 1) : ℚ)) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity)
            (P.dts.getD s 0) K_end hstep_q
          have hmul_w : (P.kws.getD s 0 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ (P.dts.getD s 0) * S i :=
            mul_le_mul_of_nonneg_right hkw_q (hS_nn i)
          linarith only [hsh, hmul_w]
        · rcases hsp with ⟨hstep_s, hkw_s⟩
          have hstep_q : rho ^ (P.dts.getD s 0) ≤ (P.a : ℚ) / (2 ^ (s + 1) : ℚ) := by
            have hq_nat : (P.rhoN : ℚ) ^ (P.dts.getD s 0) * (2 ^ (s + 1) : ℚ) ≤ P.a * P.rhoD ^ (P.dts.getD s 0) := by
              have h1 : (2 ^ (s + 1) : ℚ) * P.rhoN ^ (P.dts.getD s 0) ≤ P.a * P.rhoD ^ (P.dts.getD s 0) := by
                exact_mod_cast hstep_s
              linarith only [h1]
            dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by positivity)]; exact hq_nat
          have ha_half : (P.a : ℚ) / (2 ^ (s + 1) : ℚ) < (inv2a : ℚ) := by
            have h2s : (2 : ℚ) ≤ (2 ^ (s + 1) : ℚ) := by
              have : 2 ≤ 2 ^ (s + 1) := by calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              exact_mod_cast this
            have hdiv : (P.a : ℚ) / (2 ^ (s + 1) : ℚ) ≤ (P.a : ℚ) / 2 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2s
            have hhalf_lt : (P.a : ℚ) / 2 < (inv2a : ℚ) := by
              dsimp [inv2a]
              have hinv_eq : (2 : ℕ) * ((P.a + 1) / 2) = P.a + 1 := by omega
              have hq : (2 : ℚ) * (((P.a + 1) / 2 : ℕ) : ℚ) = (P.a : ℚ) + 1 := by exact_mod_cast hinv_eq
              linarith only [hq]
            exact lt_of_le_of_lt hdiv hhalf_lt
          have hd_lt : rho ^ (P.dts.getD s 0) < (inv2a : ℚ) := lt_of_le_of_lt hstep_q ha_half
          have hkw_q : (P.kws.getD s 0 : ℚ) / P.wl ≤ mu ^ (P.dts.getD s 0) := by
            have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
            have hq_nat : (P.kws.getD s 0 : ℚ) * P.muD ^ (P.dts.getD s 0) ≤ P.muN ^ (P.dts.getD s 0) * P.wl := by
              have h1 : (P.kws.getD s 0 : ℚ) * P.muD ^ (P.dts.getD s 0) ≤ P.wl * P.muN ^ (P.dts.getD s 0) := by
                exact_mod_cast hkw_s
              linarith only [h1]
            dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]; exact hq_nat
          have hsh := mellin_forward_shift_gen (fun y => piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊y⌋₊)
            (fun h => hmono_mod i _ _ h) (fun h => hvanish_mod i _ h) rho mu ((P.a : ℚ) / (2 ^ (s + 1) : ℚ))
            hrho_gt1 (by linarith only [hmu_gt1]) (P.dts.getD s 0) K_end hd_lt hstep_q
          have hmul_w : (P.kws.getD s 0 : ℚ) / P.wl * S i ≤ mu ^ (P.dts.getD s 0) * S i :=
            mul_le_mul_of_nonneg_right hkw_q (hS_nn i)
          linarith only [hsh, hmul_w]
    have htot := le_trans (add_le_add (Finset.sum_le_sum hb1) (Finset.sum_le_sum hb2)) hsum_t
    -- Rearrange htot into ∑ (RHS_coeff - c i) * S i ≤ tail!
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / P.wl * S i ≤
          (((P.kwm : ℚ) / P.wl * c ((2 ^ P.ord2 * i + stepMul) % N) +
            (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
             | some s => (P.kws.getD s 0 : ℚ) / P.wl * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M)
             | none => 0) - c i) * S i) := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hli := hchk_fn i hi
      unfold axLeafOk at hli; simp only [axPow_eq, Bool.and_eq_true, decide_eq_true_eq] at hli
      have hsub_nat := hli.2
      have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
      have hsub_q : (P.wl : ℚ) * c i + 1 ≤ P.kwm * c ((2 ^ P.ord2 * i + stepMul) % N) +
          ((match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
            | some s => P.kws.getD s 0 * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M)
            | none => 0 : ℕ) : ℚ) := by
        have hq' := (by exact_mod_cast hsub_nat :
          ((P.wl * c i + 1 : ℕ) : ℚ) ≤
            ((P.kwm * c ((2 ^ P.ord2 * i + stepMul) % N) +
              (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
               | some s => P.kws.getD s 0 * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M)
               | none => 0) : ℕ) : ℚ))
        push_cast at hq'; exact hq'
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      simp only [Nat.cast_one] at hdiv
      have hwl_ne : (P.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hc_l : ((P.wl : ℚ) * c i + 1) / P.wl = (c i : ℚ) + 1 / P.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hc_l] at hdiv
      cases hth : thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
      | none =>
        simp only [hth, Nat.cast_zero, add_zero] at hdiv ⊢
        have : (P.kwm * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ)) / P.wl =
            (P.kwm : ℚ) / P.wl * c ((2 ^ P.ord2 * i + stepMul) % N) := by ring
        linarith only [hdiv, this]
      | some s =>
        simp only [hth, Nat.cast_mul] at hdiv ⊢
        have : ((P.kwm : ℚ) * c ((2 ^ P.ord2 * i + stepMul) % N) +
              (P.kws.getD s 0 : ℚ) * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M)) / P.wl =
            (P.kwm : ℚ) / P.wl * c ((2 ^ P.ord2 * i + stepMul) % N) +
            (P.kws.getD s 0 : ℚ) / P.wl * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) := by ring
        linarith only [hdiv, this]
    have hc_le_cmx : ∀ j < N, c j ≤ P.cmx := fun j hj => by
      have hli := hchk_fn j hj; unfold axLeafOk at hli; simp only [axPow_eq, Bool.and_eq_true, decide_eq_true_eq] at hli
      exact hli.1.2
    have hwt_le_cmx : ∀ r < M, wt_fn r ≤ P.cmx := fun r hr => by
      have hr_N : r < N := lt_of_lt_of_le hr (by
        have hNM : N = P.a * M := by
          calc N = P.a ^ ((P.k - 2) + 1) := by dsimp [N]; congr 1; omega
            _ = P.a ^ (P.k - 2) * P.a := pow_succ P.a (P.k - 2)
            _ = P.a * M := mul_comm _ _
        rw [hNM]; exact Nat.le_mul_of_pos_left M ha_pos)
      have hz := hzip_fn r hr 0 ha_pos
      rw [zero_mul, add_zero] at hz
      exact le_trans hz (hc_le_cmx r hr_N)
    have htail_ub :
        (∑ i ∈ Finset.range N, (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
            (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ)) +
        (∑ i ∈ Finset.range N,
          (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
           | some s => (if P.a < 2 ^ (s + 1) then (P.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0) *
               (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ)
           | none => 0))
        ≤ (dSum : ℚ) * P.cmx * (mu⁻¹) ^ K_end * piOneA P.a X := by
      have hsum_pi : ∑ i ∈ Finset.range N, piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ ≤ piOneA P.a X := by
        have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
            (fun i => (Finset.Icc 1 ⌊rho ^ K_end⌋₊).filter (fun n => n % P.a ^ P.k = P.a * i + inv2a ∧ ReachesA P.a 1 n)) := by
          intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro n h1 h2; simp only [Finset.mem_filter] at h1 h2
          exact hne (Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_right_cancel (h1.2.1.symm.trans h2.2.1)))
        have hcard_le : ∑ i ∈ Finset.range N, piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ ≤ piOneA P.a ⌊rho ^ K_end⌋₊ := by
          unfold piModA piOneA; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
          intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
          simp only [Finset.mem_filter] at hni ⊢; exact ⟨hni.1, hni.2.2⟩
        have hfl_le : ⌊rho ^ K_end⌋₊ ≤ X := by
          rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hK_le
        have hpi_mono : piOneA P.a ⌊rho ^ K_end⌋₊ ≤ piOneA P.a X := by
          unfold piOneA; apply Finset.card_le_card; intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, le_trans hn.1.2 hfl_le⟩, hn.2⟩
        exact le_trans hcard_le hpi_mono
      have hsum_pi_q : ∑ i ∈ Finset.range N, (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) ≤ (piOneA P.a X : ℚ) := by
        exact_mod_cast hsum_pi
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ)) +
          (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
           | some s => (if P.a < 2 ^ (s + 1) then (P.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0) *
               (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ)
           | none => 0)
          ≤ (dSum : ℚ) * P.cmx * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) ≤ P.cmx := by
          exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos ha_pos))
        have hw1 : ∀ r, (wt_fn (r % M) : ℚ) ≤ P.cmx := fun r => by
          exact_mod_cast hwt_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos ha_pos))
        let qx : ℚ := (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        cases hth : thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
        | none =>
          simp only [add_zero]
          have hd_le : (P.dm : ℚ) ≤ dSum := by exact_mod_cast (show P.dm ≤ dSum by omega)
          have h1 : (P.dm : ℚ) * qx * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) ≤ (dSum : ℚ) * qx * P.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) =
              (P.dm : ℚ) * qx * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) := by dsimp [qx]; ring
          have h3 : (dSum : ℚ) * qx * P.cmx =
              (dSum : ℚ) * P.cmx * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by
            dsimp [qx]; ring
          rw [h2, ← h3]; exact h1
        | some s =>
          dsimp only
          have hs : s < P.ord2 := ((thitOpt_some_iff ha3 hord_pos hord_min' hcop_all).mp hth).1
          have hterm_le : (if P.a < 2 ^ (s + 1) then (P.dts.getD s 0 : ℚ) else 0) ≤
              ((∑ u ∈ Finset.range P.ord2, if P.a < 2 ^ (u + 1) then P.dts.getD u 0 else 0 : ℕ) : ℚ) := by
            have hle_nat := Finset.single_le_sum (f := fun u => if P.a < 2 ^ (u + 1) then P.dts.getD u 0 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
            split_ifs at hle_nat ⊢ <;> exact_mod_cast hle_nat
          have hd_sum_le : (P.dm : ℚ) + (if P.a < 2 ^ (s + 1) then (P.dts.getD s 0 : ℚ) else 0) ≤ dSum := by
            have hd_def : (dSum : ℚ) = (P.dm : ℚ) + ((∑ u ∈ Finset.range P.ord2, if P.a < 2 ^ (u + 1) then P.dts.getD u 0 else 0 : ℕ) : ℚ) := by
              dsimp [dSum]; push_cast; rfl
            linarith only [hd_def, hterm_le]
          have hwt_s := hw1 ((2 ^ s * (2 * i + 1) - inv2a) / P.a)
          split_ifs at hd_sum_le ⊢
          · have h1 : (P.dm : ℚ) * qx * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) ≤ (P.dm : ℚ) * qx * P.cmx :=
              mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
            have h2 : (P.dts.getD s 0 : ℚ) * qx * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) ≤
                (P.dts.getD s 0 : ℚ) * qx * P.cmx :=
              mul_le_mul_of_nonneg_left hwt_s (mul_nonneg (Nat.cast_nonneg _) hnn)
            have h3 : ((P.dm : ℚ) + P.dts.getD s 0) * (qx * P.cmx) ≤ (dSum : ℚ) * (qx * P.cmx) :=
              mul_le_mul_of_nonneg_right hd_sum_le (mul_nonneg hnn (Nat.cast_nonneg _))
            have hL : (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
                (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) +
                (P.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
                (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) =
                (P.dm : ℚ) * qx * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) +
                (P.dts.getD s 0 : ℚ) * qx * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ) := by
              dsimp [qx]; ring
            have hM : (P.dm : ℚ) * qx * P.cmx + (P.dts.getD s 0 : ℚ) * qx * P.cmx =
                ((P.dm : ℚ) + P.dts.getD s 0) * (qx * P.cmx) := by ring
            have hR : (dSum : ℚ) * (qx * P.cmx) =
                (dSum : ℚ) * P.cmx * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by
              dsimp [qx]; ring
            rw [hL, ← hR]; exact le_trans (add_le_add h1 h2) (hM ▸ h3)
          · simp only [zero_mul, add_zero] at hd_sum_le ⊢
            have hle_dm : (P.dm : ℚ) ≤ dSum := hd_sum_le
            have h1 : (P.dm : ℚ) * qx * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) ≤ (dSum : ℚ) * qx * P.cmx :=
              mul_le_mul (mul_le_mul_of_nonneg_right hle_dm hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
            have h2 : (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
                (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) =
                (P.dm : ℚ) * qx * (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ) := by dsimp [qx]; ring
            have h3 : (dSum : ℚ) * qx * P.cmx =
                (dSum : ℚ) * P.cmx * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by
              dsimp [qx]; ring
            rw [h2, ← h3]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((P.kwm : ℚ) / P.wl * c ((2 ^ P.ord2 * i + stepMul) % N) +
            (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
             | some s => (P.kws.getD s 0 : ℚ) / P.wl * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M)
             | none => 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((P.kwm : ℚ) / P.wl * S i - (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ)) *
              (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ))
          + (∑ i ∈ Finset.range N,
              (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
               | some s => ((P.kws.getD s 0 : ℚ) / P.wl * S i -
                   (if P.a < 2 ^ (s + 1) then (P.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0)) *
                   (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ)
               | none => 0))
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (P.dm : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
                (c ((2 ^ P.ord2 * i + stepMul) % N) : ℚ)) +
             (∑ i ∈ Finset.range N,
               (match thitOpt P.a P.ord2 ((2 * i + 1) % P.a) with
                | some s => (if P.a < 2 ^ (s + 1) then (P.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piModA P.a (P.a ^ P.k) (P.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0) *
                    (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / P.a) % M) : ℚ)
                | none => 0))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases thitOpt P.a P.ord2 ((2 * i + 1) % P.a) <;> dsimp <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i ≤ (dSum : ℚ) * P.cmx * (mu⁻¹) ^ K_end * piOneA P.a X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1
      linarith only [h1, htail_ub, htot]
    have hS0_lb : (mu⁻¹) ^ P.t0 ≤ S 0 := by
      have ht0_mem : P.t0 ∈ Finset.range (K_end + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ P.t0 * (piModA P.a (P.a ^ P.k) inv2a ⌊rho ^ P.t0⌋₊ : ℚ) ≤ S 0 := by
        dsimp [S]
        rw [zero_add]
        exact Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piModA P.a (P.a ^ P.k) inv2a ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) ht0_mem
      have hinv2_lt_MK : inv2a < P.a ^ P.k := by
        have hMK_ge : P.a ^ 2 ≤ P.a ^ P.k := Nat.pow_le_pow_right ha_pos hk2
        have hsq : P.a ≤ P.a ^ 2 := Nat.le_self_pow (by decide) P.a
        have hinv_lt_a : inv2a < P.a := by dsimp [inv2a]; omega
        exact lt_of_lt_of_le hinv_lt_a (le_trans hsq hMK_ge)
      have hpi_seed : 1 ≤ piModA P.a (P.a ^ P.k) inv2a ⌊rho ^ P.t0⌋₊ := by
        unfold piModA
        have hinv2_le_fl : inv2a ≤ ⌊rho ^ P.t0⌋₊ :=
          (Nat.le_floor_iff (pow_nonneg (le_trans zero_le_one (le_of_lt hrho_gt1)) P.t0)).mpr hinv2_ge
        exact Finset.card_pos.mpr ⟨inv2a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [inv2a]; omega, hinv2_le_fl⟩,
          Nat.mod_eq_of_lt hinv2_lt_MK, hseed⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piModA P.a (P.a ^ P.k) inv2a ⌊rho ^ P.t0⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ P.t0 = (mu⁻¹) ^ P.t0 * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ P.t0 * (piModA P.a (P.a ^ P.k) inv2a ⌊rho ^ P.t0⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) P.t0)
        _ ≤ S 0 := hterm_le
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (Nat.pow_pos ha_pos)
    have hS_sum_lb : (1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i := by
      have hstep1 : (1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0 ≤ (1 : ℚ) / P.wl * S 0 :=
        mul_le_mul_of_nonneg_left hS0_lb (by positivity)
      have hstep2 : (1 : ℚ) / P.wl * S 0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / P.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) h0_mem
      exact le_trans hstep1 hstep2
    exact mellin_finish_nat_pow_gen (piOneA P.a) hrhoD_pos hmuD_pos
      (lt_trans zero_lt_one hmu_gt1) (le_trans zero_le_one (le_of_lt hrho_gt1)) hwl_pos
      rfl rfl hrho_exp_le hK_lt (le_trans hS_sum_lb hcomb_S)

end AxAdicEngine


section FiveXPlusOneCerts

private theorem reachesOne5_three : ReachesA 5 1 3 := ⟨4, rfl⟩

private def kl5K2Params : AxKLParams where
  a := 5
  ord2 := 4
  k := 2
  pg := 1
  qg := 4
  rhoN := 12
  rhoD := 11
  muN := 511
  muD := 500
  t0 := 13
  wl := 100000
  kwm := 49839
  dm := 32
  dts := [10, 2, 6, 14]
  kws := [124310, 104448, 87759, 73737]
  cmx := 2019

private theorem kl5K2Params_ok : kl5K2Params.ok = true := by decide

private def kl5K2_ct : AxTree :=
  .n [.l 1582, .l 2019, .l 1000, .l 1367, .l 1715]
private def kl5K2_wt : AxTree :=
  .l 1000

private theorem kl5K2_zip_ok : axZipOk 5 2 kl5K2_ct kl5K2_wt = true := by rfl
private theorem kl5K2_chk_ok : axFullCheckOk kl5K2Params kl5K2_ct kl5K2_wt = true := by rfl

/-- Unconditional `K = 2` (`5`-state) polynomial lower bound for `5x + 1`: `∃ C > 0, ∀ X ≥ 1, X ≤ C * (piOne5 X) ^ 4`. -/
theorem piOne5_lower_bound_one_fourth_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ≤ C * (piOne5 X) ^ 4 := by
  simpa [piOne5, kl5K2Params] using
    ax_pow_lower_bound_of_cert kl5K2Params kl5K2_ct kl5K2_wt kl5K2Params_ok kl5K2_zip_ok kl5K2_chk_ok reachesOne5_three

/-- Unconditional `5x + 1` fractal basin-of-`1` `Real.rpow` lower bound (`γ = 1/4 = 0.250`). -/
theorem piOne5_lower_bound_one_fourth_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (piOne5 X : ℝ) := by
  rcases piOne5_lower_bound_one_fourth_nat with ⟨C, hC, h⟩
  simpa [show ((1 : ℝ) / (4 : ℕ)) = (1 / 4 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen piOne5 (a := 1) (b := 4) (by decide) hC (by simpa using h)

/-- Certified `K = 5` (`625`-state, `γ = 3/8`) discrete-Mellin parameters for `5x + 1`. -/
def kl5K5Params : AxKLParams where
  a := 5
  ord2 := 4
  k := 5
  pg := 3
  qg := 8
  rhoN := 46
  rhoD := 45
  muN := 1340
  muD := 1329
  t0 := 50
  wl := 100000
  kwm := 35104
  dm := 127
  dts := [41, 10, 22, 53]
  kws := [140207, 108592, 83414, 64605]
  cmx := 19001

private theorem kl5K5Params_ok : kl5K5Params.ok = true := by decide

private def kl5K5_c0 : AxTree :=
  .n [.n [.n [.l 6038, .l 9724, .l 4257, .l 3992, .l 5478], .n [.l 4612, .l 8066, .l 2325, .l 5050, .l 3863], .n [.l 5881, .l 9631, .l 2525, .l 5445, .l 9622], .n [.l 8233, .l 9719, .l 1899, .l 4240, .l 10197], .n [.l 5903, .l 6886, .l 4725, .l 5208, .l 10892]], .n [.n [.l 4949, .l 9315, .l 4570, .l 4619, .l 4892], .n [.l 5130, .l 4654, .l 2176, .l 4639, .l 6221], .n [.l 3857, .l 12581, .l 3525, .l 7955, .l 6811], .n [.l 7282, .l 12155, .l 2489, .l 5974, .l 6462], .n [.l 5275, .l 7943, .l 3654, .l 4754, .l 8507]], .n [.n [.l 7449, .l 9307, .l 3774, .l 4119, .l 7837], .n [.l 5190, .l 7107, .l 3497, .l 5297, .l 4402], .n [.l 5020, .l 12383, .l 2546, .l 8787, .l 9878], .n [.l 5662, .l 12985, .l 2041, .l 4977, .l 7183], .n [.l 5265, .l 7749, .l 4333, .l 3292, .l 6141]], .n [.n [.l 7304, .l 9384, .l 3396, .l 5568, .l 8562], .n [.l 3636, .l 4766, .l 2714, .l 4231, .l 3658], .n [.l 4682, .l 7998, .l 3267, .l 6520, .l 10171], .n [.l 5508, .l 14737, .l 1000, .l 6967, .l 8536], .n [.l 4788, .l 9999, .l 4556, .l 3091, .l 7981]], .n [.n [.l 6599, .l 9984, .l 3290, .l 5488, .l 5447], .n [.l 6030, .l 3988, .l 3694, .l 4009, .l 4736], .n [.l 6448, .l 11359, .l 2678, .l 5038, .l 13365], .n [.l 6793, .l 13016, .l 2825, .l 8919, .l 6727], .n [.l 5744, .l 6638, .l 2801, .l 3665, .l 9621]]]
private def kl5K5_c1 : AxTree :=
  .n [.n [.n [.l 6350, .l 9269, .l 6396, .l 4146, .l 6685], .n [.l 4788, .l 6954, .l 2060, .l 6539, .l 4063], .n [.l 6227, .l 10434, .l 2298, .l 5522, .l 11504], .n [.l 7242, .l 10721, .l 2167, .l 4845, .l 8193], .n [.l 5225, .l 7536, .l 3366, .l 4341, .l 9043]], .n [.n [.l 3916, .l 9329, .l 5507, .l 5026, .l 4099], .n [.l 5450, .l 5177, .l 2411, .l 4557, .l 6054], .n [.l 5803, .l 13850, .l 3496, .l 7506, .l 7808], .n [.l 5707, .l 18264, .l 2301, .l 8361, .l 8414], .n [.l 5120, .l 7527, .l 2944, .l 4981, .l 11025]], .n [.n [.l 6992, .l 10040, .l 4759, .l 4436, .l 5889], .n [.l 5890, .l 6570, .l 3515, .l 6108, .l 5401], .n [.l 6014, .l 8603, .l 3399, .l 6998, .l 10357], .n [.l 6723, .l 11629, .l 1861, .l 4494, .l 6634], .n [.l 5600, .l 7783, .l 4406, .l 2655, .l 6248]], .n [.n [.l 5707, .l 7210, .l 4558, .l 5470, .l 7788], .n [.l 4093, .l 5694, .l 2726, .l 4186, .l 4005], .n [.l 4975, .l 5927, .l 3562, .l 9628, .l 10204], .n [.l 7643, .l 10778, .l 1244, .l 5877, .l 7903], .n [.l 3638, .l 10647, .l 4958, .l 3155, .l 8996]], .n [.n [.l 5456, .l 10411, .l 3129, .l 5607, .l 6592], .n [.l 4783, .l 2855, .l 2134, .l 3250, .l 4156], .n [.l 6144, .l 10478, .l 3259, .l 4954, .l 14079], .n [.l 8076, .l 10902, .l 2435, .l 7730, .l 7899], .n [.l 4549, .l 5884, .l 2076, .l 3897, .l 7852]]]
private def kl5K5_c2 : AxTree :=
  .n [.n [.n [.l 6564, .l 9180, .l 5582, .l 5353, .l 5486], .n [.l 3859, .l 5094, .l 2365, .l 5873, .l 4670], .n [.l 4895, .l 8405, .l 3179, .l 6720, .l 7873], .n [.l 7407, .l 6867, .l 1719, .l 6074, .l 8405], .n [.l 6565, .l 6020, .l 4017, .l 3609, .l 8554]], .n [.n [.l 5462, .l 10171, .l 4547, .l 4999, .l 4121], .n [.l 6850, .l 5422, .l 2639, .l 4625, .l 4159], .n [.l 6052, .l 14474, .l 3646, .l 5785, .l 5150], .n [.l 6785, .l 15939, .l 1884, .l 7129, .l 9641], .n [.l 5446, .l 9985, .l 2742, .l 3427, .l 12366]], .n [.n [.l 5646, .l 9432, .l 5100, .l 5805, .l 7412], .n [.l 5313, .l 5380, .l 3096, .l 5851, .l 4132], .n [.l 6308, .l 13009, .l 3405, .l 6715, .l 9501], .n [.l 5469, .l 12152, .l 1669, .l 4810, .l 5367], .n [.l 4865, .l 7414, .l 4850, .l 3023, .l 5758]], .n [.n [.l 9236, .l 6563, .l 3818, .l 4087, .l 6790], .n [.l 3503, .l 4575, .l 2596, .l 4750, .l 3626], .n [.l 4052, .l 7226, .l 2747, .l 10805, .l 8070], .n [.l 7101, .l 13590, .l 1287, .l 7988, .l 6525], .n [.l 4846, .l 8723, .l 3691, .l 3780, .l 5997]], .n [.n [.l 5195, .l 12245, .l 3404, .l 5313, .l 6597], .n [.l 4941, .l 3553, .l 3502, .l 3117, .l 5198], .n [.l 5407, .l 13493, .l 3516, .l 4459, .l 14634], .n [.l 7315, .l 11248, .l 1784, .l 7778, .l 6752], .n [.l 5831, .l 6752, .l 2531, .l 3699, .l 11940]]]
private def kl5K5_c3 : AxTree :=
  .n [.n [.n [.l 5713, .l 7270, .l 6654, .l 4954, .l 5380], .n [.l 3326, .l 7747, .l 1964, .l 3709, .l 4234], .n [.l 5207, .l 7831, .l 3022, .l 5101, .l 10569], .n [.l 9126, .l 9393, .l 1630, .l 5756, .l 9002], .n [.l 7666, .l 8045, .l 3978, .l 4152, .l 7499]], .n [.n [.l 5120, .l 7844, .l 4072, .l 5303, .l 3942], .n [.l 6698, .l 6188, .l 2108, .l 4553, .l 5711], .n [.l 5888, .l 8623, .l 4288, .l 7800, .l 6256], .n [.l 5710, .l 19001, .l 1972, .l 7153, .l 7479], .n [.l 4363, .l 10037, .l 2960, .l 4631, .l 10625]], .n [.n [.l 8011, .l 9067, .l 5383, .l 5247, .l 6244], .n [.l 6113, .l 5632, .l 2782, .l 4422, .l 5214], .n [.l 5722, .l 14158, .l 3246, .l 6220, .l 12292], .n [.l 6542, .l 13050, .l 1994, .l 4243, .l 6916], .n [.l 5560, .l 8061, .l 5069, .l 2618, .l 6187]], .n [.n [.l 8765, .l 9078, .l 3939, .l 5011, .l 4785], .n [.l 3864, .l 5828, .l 2823, .l 3531, .l 4339], .n [.l 4746, .l 7410, .l 2677, .l 8820, .l 7656], .n [.l 7530, .l 14564, .l 1303, .l 7500, .l 8096], .n [.l 3857, .l 10548, .l 4336, .l 2804, .l 8268]], .n [.n [.l 5539, .l 9873, .l 3754, .l 6871, .l 5763], .n [.l 5855, .l 3675, .l 3729, .l 4145, .l 4364], .n [.l 5599, .l 9611, .l 3303, .l 4458, .l 9102], .n [.l 5552, .l 12932, .l 2713, .l 5679, .l 8392], .n [.l 4798, .l 5610, .l 2595, .l 3597, .l 10113]]]
private def kl5K5_c4 : AxTree :=
  .n [.n [.n [.l 7730, .l 9706, .l 6033, .l 5242, .l 5474], .n [.l 4111, .l 6489, .l 1941, .l 6060, .l 3902], .n [.l 4654, .l 8451, .l 3286, .l 6520, .l 10745], .n [.l 8203, .l 8936, .l 1813, .l 5013, .l 8634], .n [.l 6406, .l 6213, .l 3670, .l 4183, .l 9128]], .n [.n [.l 4924, .l 7645, .l 4256, .l 3937, .l 5037], .n [.l 7071, .l 4910, .l 2817, .l 5923, .l 5926], .n [.l 6624, .l 12371, .l 3458, .l 8948, .l 7950], .n [.l 6146, .l 17227, .l 2144, .l 6655, .l 9132], .n [.l 4534, .l 8841, .l 3373, .l 5143, .l 11549]], .n [.n [.l 6589, .l 7646, .l 5161, .l 5166, .l 5880], .n [.l 6653, .l 6123, .l 2636, .l 4719, .l 5187], .n [.l 6618, .l 10541, .l 3215, .l 6964, .l 8729], .n [.l 6994, .l 15725, .l 1602, .l 4753, .l 5356], .n [.l 5562, .l 10116, .l 3020, .l 3453, .l 4749]], .n [.n [.l 8466, .l 8630, .l 4529, .l 5378, .l 8528], .n [.l 4160, .l 5315, .l 3543, .l 4822, .l 3012], .n [.l 4479, .l 7873, .l 3262, .l 10548, .l 8457], .n [.l 7225, .l 15372, .l 1397, .l 4933, .l 7562], .n [.l 4742, .l 6094, .l 3013, .l 3757, .l 7016]], .n [.n [.l 6307, .l 10065, .l 2405, .l 5507, .l 4577], .n [.l 4968, .l 3722, .l 3055, .l 3565, .l 4636], .n [.l 5786, .l 11471, .l 3175, .l 3075, .l 11741], .n [.l 7101, .l 9696, .l 2273, .l 8860, .l 8061], .n [.l 5544, .l 5542, .l 2757, .l 2569, .l 11609]]]
private def kl5K5_ct : AxTree :=
  .n [kl5K5_c0, kl5K5_c1, kl5K5_c2, kl5K5_c3, kl5K5_c4]
private def kl5K5_w0 : AxTree :=
  .n [.n [.l 5713, .l 7270, .l 4257, .l 3992, .l 5380], .n [.l 3326, .l 5094, .l 1941, .l 3709, .l 3863], .n [.l 4654, .l 7831, .l 2298, .l 5101, .l 7873], .n [.l 7242, .l 6867, .l 1630, .l 4240, .l 8193], .n [.l 5225, .l 6020, .l 3366, .l 3609, .l 7499]]
private def kl5K5_w1 : AxTree :=
  .n [.n [.l 3916, .l 7645, .l 4072, .l 3937, .l 3942], .n [.l 5130, .l 4654, .l 2108, .l 4553, .l 4159], .n [.l 3857, .l 8623, .l 3458, .l 5785, .l 5150], .n [.l 5707, .l 12155, .l 1884, .l 5974, .l 6462], .n [.l 4363, .l 7527, .l 2742, .l 3427, .l 8507]]
private def kl5K5_w2 : AxTree :=
  .n [.n [.l 5646, .l 7646, .l 3774, .l 4119, .l 5880], .n [.l 5190, .l 5380, .l 2636, .l 4422, .l 4132], .n [.l 5020, .l 8603, .l 2546, .l 6220, .l 8729], .n [.l 5469, .l 11629, .l 1602, .l 4243, .l 5356], .n [.l 4865, .l 7414, .l 3020, .l 2618, .l 4749]]
private def kl5K5_w3 : AxTree :=
  .n [.n [.l 5707, .l 6563, .l 3396, .l 4087, .l 4785], .n [.l 3503, .l 4575, .l 2596, .l 3531, .l 3012], .n [.l 4052, .l 5927, .l 2677, .l 6520, .l 7656], .n [.l 5508, .l 10778, .l 1000, .l 4933, .l 6525], .n [.l 3638, .l 6094, .l 3013, .l 2804, .l 5997]]
private def kl5K5_w4 : AxTree :=
  .n [.n [.l 5195, .l 9873, .l 2405, .l 5313, .l 4577], .n [.l 4783, .l 2855, .l 2134, .l 3117, .l 4156], .n [.l 5407, .l 9611, .l 2678, .l 3075, .l 9102], .n [.l 5552, .l 9696, .l 1784, .l 5679, .l 6727], .n [.l 4549, .l 5542, .l 2076, .l 2569, .l 7852]]
private def kl5K5_wt : AxTree :=
  .n [kl5K5_w0, kl5K5_w1, kl5K5_w2, kl5K5_w3, kl5K5_w4]

private theorem kl5K5_zip_ok : axZipOk 5 5 kl5K5_ct kl5K5_wt = true := by rfl
private theorem kl5K5_chk_ok : axFullCheckOk kl5K5Params kl5K5_ct kl5K5_wt = true := by rfl

/-- Exposed verified `5x + 1` (`K = 5`, `625`-state, `γ = 3/8`) certificate witness for downstream reuse. -/
theorem kl5K5_cert_witness :
    ∃ ct wt : AxTree,
      kl5K5Params.ok = true ∧ axZipOk 5 5 ct wt = true ∧ axFullCheckOk kl5K5Params ct wt = true :=
  ⟨kl5K5_ct, kl5K5_wt, kl5K5Params_ok, kl5K5_zip_ok, kl5K5_chk_ok⟩

/-- Unconditional `K = 5` (`625`-state) polynomial lower bound for `5x + 1`: `∃ C > 0, ∀ X ≥ 1, X ^ 3 ≤ C * (piOne5 X) ^ 8`. -/
theorem piOne5_lower_bound_three_eighths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 3 ≤ C * (piOne5 X) ^ 8 :=
  ax_pow_lower_bound_of_cert kl5K5Params kl5K5_ct kl5K5_wt kl5K5Params_ok kl5K5_zip_ok kl5K5_chk_ok reachesOne5_three

/-- Unconditional `5x + 1` fractal basin-of-`1` `Real.rpow` lower bound (`γ = 3/8 = 0.375`). -/
theorem piOne5_lower_bound_three_eighths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piOne5 X : ℝ) := by
  rcases piOne5_lower_bound_three_eighths_nat with ⟨C, hC, h⟩
  simpa [show ((3 : ℝ) / (8 : ℕ)) = (3 / 8 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen piOne5 (by decide) hC h

end FiveXPlusOneCerts

/-!
## 2. Supercritical `7x + 1` Fractal Basin-of-`1` Lower Bound (`K = 4`, `343` States, `γ = 1/5 = 0.200`)
-/

section SevenXPlusOneCert

private theorem reachesOne7_four : ReachesA 7 1 4 := ⟨2, rfl⟩

/-- Certified `K = 4` (`343`-state, `γ = 1/5`) discrete-Mellin parameters for `7x + 1`. -/
def kl7K4Params : AxKLParams where
  a := 7
  ord2 := 3
  k := 4
  pg := 1
  qg := 5
  rhoN := 46
  rhoD := 45
  muN := 1367
  muD := 1361
  t0 := 64
  wl := 100000
  kwm := 65843
  dm := 95
  dts := [56, 25, 7]
  kws := [127932, 111624, 96967]
  cmx := 12058

private theorem kl7K4Params_ok : kl7K4Params.ok = true := by decide

private def kl7K4_c0 : AxTree :=
  .n [.n [.l 7789, .l 4349, .l 2012, .l 7769, .l 3238, .l 4411, .l 3119], .n [.l 5018, .l 4142, .l 1608, .l 3451, .l 5429, .l 6749, .l 2706], .n [.l 5213, .l 4144, .l 1228, .l 3962, .l 5745, .l 4474, .l 3123], .n [.l 9624, .l 1935, .l 1357, .l 5360, .l 7659, .l 5324, .l 2559], .n [.l 12058, .l 4556, .l 2461, .l 2957, .l 6933, .l 2799, .l 2249], .n [.l 7829, .l 2404, .l 3226, .l 2939, .l 2886, .l 5549, .l 2146], .n [.l 6522, .l 2842, .l 1744, .l 6201, .l 8752, .l 4376, .l 3996]]
private def kl7K4_c1 : AxTree :=
  .n [.n [.l 6163, .l 3935, .l 1546, .l 4841, .l 4060, .l 5461, .l 4092], .n [.l 5334, .l 2645, .l 2331, .l 2851, .l 3892, .l 6107, .l 2808], .n [.l 5074, .l 5358, .l 1602, .l 3957, .l 4711, .l 6428, .l 2399], .n [.l 8292, .l 1536, .l 1657, .l 4071, .l 9463, .l 9138, .l 2495], .n [.l 7513, .l 6033, .l 2354, .l 3860, .l 10345, .l 2207, .l 2161], .n [.l 5356, .l 3329, .l 2010, .l 3359, .l 4115, .l 9677, .l 1894], .n [.l 8386, .l 3519, .l 1809, .l 5343, .l 6840, .l 4419, .l 3442]]
private def kl7K4_c2 : AxTree :=
  .n [.n [.l 6010, .l 2626, .l 1745, .l 6351, .l 3573, .l 5290, .l 2895], .n [.l 3738, .l 3693, .l 2225, .l 4200, .l 3226, .l 4075, .l 3189], .n [.l 6194, .l 3817, .l 1342, .l 4330, .l 6618, .l 4106, .l 2708], .n [.l 6553, .l 1848, .l 1756, .l 4814, .l 9016, .l 6431, .l 3618], .n [.l 9856, .l 5565, .l 2499, .l 3233, .l 9730, .l 3210, .l 1905], .n [.l 4425, .l 2819, .l 2637, .l 3269, .l 4450, .l 5046, .l 2164], .n [.l 6149, .l 3408, .l 2055, .l 4223, .l 5997, .l 3730, .l 2721]]
private def kl7K4_c3 : AxTree :=
  .n [.n [.l 8714, .l 4088, .l 2243, .l 4493, .l 3872, .l 2943, .l 4038], .n [.l 5418, .l 3955, .l 1690, .l 4358, .l 3707, .l 6345, .l 1835], .n [.l 6566, .l 6182, .l 1427, .l 4846, .l 6335, .l 5732, .l 3482], .n [.l 8760, .l 1528, .l 1045, .l 5019, .l 9234, .l 8315, .l 3453], .n [.l 6973, .l 3575, .l 2574, .l 3437, .l 6337, .l 3003, .l 2487], .n [.l 6519, .l 2847, .l 1865, .l 3991, .l 4081, .l 4916, .l 2106], .n [.l 6141, .l 1896, .l 1182, .l 5644, .l 6755, .l 4826, .l 3637]]
private def kl7K4_c4 : AxTree :=
  .n [.n [.l 8318, .l 3044, .l 1645, .l 6267, .l 2641, .l 4661, .l 4306], .n [.l 5204, .l 5263, .l 1999, .l 4950, .l 3743, .l 4724, .l 3250], .n [.l 3907, .l 5254, .l 1000, .l 3724, .l 7032, .l 6138, .l 2553], .n [.l 9198, .l 1803, .l 1383, .l 3971, .l 9321, .l 5924, .l 2623], .n [.l 9727, .l 6235, .l 2218, .l 2409, .l 9382, .l 2384, .l 2083], .n [.l 6763, .l 2403, .l 2602, .l 4231, .l 3610, .l 7071, .l 2572], .n [.l 6720, .l 3003, .l 2094, .l 5927, .l 9388, .l 4680, .l 3819]]
private def kl7K4_c5 : AxTree :=
  .n [.n [.l 6318, .l 3959, .l 1643, .l 6683, .l 3295, .l 2704, .l 4241], .n [.l 4589, .l 4890, .l 2084, .l 2848, .l 4538, .l 6144, .l 2224], .n [.l 5169, .l 3431, .l 1449, .l 4202, .l 7443, .l 8168, .l 2549], .n [.l 8800, .l 1422, .l 1220, .l 3872, .l 6463, .l 9594, .l 3102], .n [.l 10371, .l 3252, .l 1753, .l 3491, .l 7508, .l 2868, .l 2215], .n [.l 7682, .l 3110, .l 2774, .l 2518, .l 4909, .l 9362, .l 2726], .n [.l 7522, .l 1742, .l 1433, .l 5670, .l 6580, .l 3731, .l 3654]]
private def kl7K4_c6 : AxTree :=
  .n [.n [.l 7472, .l 2673, .l 1798, .l 6582, .l 3085, .l 3771, .l 5006], .n [.l 5990, .l 2883, .l 1649, .l 5044, .l 4557, .l 4148, .l 1837], .n [.l 4561, .l 5888, .l 1392, .l 5403, .l 4323, .l 7589, .l 2790], .n [.l 9343, .l 2068, .l 1395, .l 5614, .l 7377, .l 8154, .l 3234], .n [.l 10216, .l 3168, .l 2343, .l 3353, .l 6465, .l 2371, .l 1552], .n [.l 4420, .l 3016, .l 2733, .l 3330, .l 2819, .l 8637, .l 1622], .n [.l 5779, .l 2430, .l 1184, .l 6020, .l 6115, .l 5167, .l 3879]]
private def kl7K4_ct : AxTree :=
  .n [kl7K4_c0, kl7K4_c1, kl7K4_c2, kl7K4_c3, kl7K4_c4, kl7K4_c5, kl7K4_c6]
private def kl7K4_w0 : AxTree :=
  .n [.l 6010, .l 2626, .l 1546, .l 4493, .l 2641, .l 2704, .l 2895]
private def kl7K4_w1 : AxTree :=
  .n [.l 3738, .l 2645, .l 1608, .l 2848, .l 3226, .l 4075, .l 1835]
private def kl7K4_w2 : AxTree :=
  .n [.l 3907, .l 3431, .l 1000, .l 3724, .l 4323, .l 4106, .l 2399]
private def kl7K4_w3 : AxTree :=
  .n [.l 6553, .l 1422, .l 1045, .l 3872, .l 6463, .l 5324, .l 2495]
private def kl7K4_w4 : AxTree :=
  .n [.l 6973, .l 3168, .l 1753, .l 2409, .l 6337, .l 2207, .l 1552]
private def kl7K4_w5 : AxTree :=
  .n [.l 4420, .l 2403, .l 1865, .l 2518, .l 2819, .l 4916, .l 1622]
private def kl7K4_w6 : AxTree :=
  .n [.l 5779, .l 1742, .l 1182, .l 4223, .l 5997, .l 3730, .l 2721]
private def kl7K4_wt : AxTree :=
  .n [kl7K4_w0, kl7K4_w1, kl7K4_w2, kl7K4_w3, kl7K4_w4, kl7K4_w5, kl7K4_w6]

private theorem kl7K4_zip_ok : axZipOk 7 4 kl7K4_ct kl7K4_wt = true := by rfl
private theorem kl7K4_chk_ok : axFullCheckOk kl7K4Params kl7K4_ct kl7K4_wt = true := by rfl

/-- Exposed verified `7x + 1` (`K = 4`, `343`-state, `γ = 1/5`) certificate witness for downstream reuse. -/
theorem kl7K4_cert_witness :
    ∃ ct wt : AxTree,
      kl7K4Params.ok = true ∧ axZipOk 7 4 ct wt = true ∧ axFullCheckOk kl7K4Params ct wt = true :=
  ⟨kl7K4_ct, kl7K4_wt, kl7K4Params_ok, kl7K4_zip_ok, kl7K4_chk_ok⟩

/-- Unconditional `K = 4` (`343`-state) polynomial lower bound for `7x + 1`: `∃ C > 0, ∀ X ≥ 1, X ≤ C * (piOne7 X) ^ 5`. -/
theorem piOne7_lower_bound_one_fifth_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ≤ C * (piOne7 X) ^ 5 := by
  simpa [piOne7, kl7K4Params] using
    ax_pow_lower_bound_of_cert kl7K4Params kl7K4_ct kl7K4_wt kl7K4Params_ok kl7K4_zip_ok kl7K4_chk_ok reachesOne7_four

/-- Unconditional `7x + 1` fractal basin-of-`1` `Real.rpow` lower bound (`γ = 1/5 = 0.200`). -/
theorem piOne7_lower_bound_one_fifth_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (piOne7 X : ℝ) := by
  rcases piOne7_lower_bound_one_fifth_nat with ⟨C, hC, h⟩
  simpa [show ((1 : ℝ) / (5 : ℕ)) = (1 / 5 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen piOne7 (a := 1) (b := 5) (by decide) hC (by simpa using h)

end SevenXPlusOneCert


/-!
## 3. Negative-Integer `3x - 1` Multi-Basin Theorem (`{1}`, `{5, 7}`, `{17..136}`)
-/

/-- Compressed negative-integer Collatz (`3x - 1`) step function on positive integers. -/
def collatz3m (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- `n` reaches `target` under finitely many iterates of `collatz3m`. -/
def Reaches3m (target n : ℕ) : Prop :=
  ∃ k : ℕ, (collatz3m^[k]) n = target

/-- Basin counting function `π_{target}^{(3x-1)}(x) = |{n ∈ [1..x] : ∃ k, collatz3m^[k] n = target}|`. -/
noncomputable def piBasin3m (target x : ℕ) : ℕ :=
  letI := Classical.decPred (Reaches3m target)
  ((Finset.Icc 1 x).filter (Reaches3m target)).card

/-- Restricted basin counting function over `n ∈ [2..x]`. -/
noncomputable def piBasin3mGt1 (target x : ℕ) : ℕ :=
  letI := Classical.decPred (Reaches3m target)
  ((Finset.Icc 2 x).filter (Reaches3m target)).card

/-- Congruence-restricted basin counting function over `n ∈ [2..x]` (`n ≡ r (mod M)`). -/
noncomputable def piBasinModGt1 (target M r x : ℕ) : ℕ :=
  letI := Classical.decPred (Reaches3m target)
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ Reaches3m target n)).card

private noncomputable def piBasinEvenModGt1 (target M r x : ℕ) : ℕ :=
  letI := Classical.decPred (Reaches3m target)
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ Reaches3m target n)).card

private noncomputable def piBasinOddModGt1 (target M r x : ℕ) : ℕ :=
  letI := Classical.decPred (Reaches3m target)
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ Reaches3m target n)).card

/-- Sign-flipped `3^k`-adic residue class index `r ↦ 3^k - (3i + 2) ≡ 1 (mod 3)` for `3x - 1`. -/
def negR (k i : ℕ) : ℕ :=
  3 ^ k - (3 * i + 2)

section ThreeXMinusOneEngine

open scoped Classical

private theorem piBasin3mGt1_le (target x : ℕ) : piBasin3mGt1 target x ≤ piBasin3m target x := by
  unfold piBasin3mGt1 piBasin3m
  apply Finset.card_le_card
  intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩

private theorem piBasin3mGt1_mono {target x y : ℕ} (h : x ≤ y) :
    piBasin3mGt1 target x ≤ piBasin3mGt1 target y := by
  unfold piBasin3mGt1; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piBasinModGt1_mono {target M r x y : ℕ} (h : x ≤ y) :
    piBasinModGt1 target M r x ≤ piBasinModGt1 target M r y := by
  unfold piBasinModGt1; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piBasinModGt1_zero_of_lt2 {target M r x : ℕ} (hx : x < 2) :
    piBasinModGt1 target M r x = 0 := by
  unfold piBasinModGt1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro n hn
  simp only [Finset.mem_Icc] at hn; omega

private theorem negR_mod3 (k i : ℕ) (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    negR k i < 3 ^ k ∧ negR k i % 3 = 1 := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  dsimp [negR]; constructor <;> omega

private theorem piBasinModGt1_negR_lt4 {target k i x : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    (hx : x < 4) : piBasinModGt1 target (3 ^ k) (negR k i) x = 0 := by
  have hm3 : negR k i % 3 = 1 := (negR_mod3 k i hk hi).2
  have hd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  unfold piBasinModGt1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn; simp only [Finset.mem_Icc] at hn; intro hcond
  have hn3 : n % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd n hd3, hcond.1, hm3]
  omega

private theorem reaches3m_of_step {target n : ℕ} (h : Reaches3m target (collatz3m n)) :
    Reaches3m target n := by
  rcases h with ⟨k, hk⟩; exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

private theorem reaches3m_two_mul_iff {target : ℕ} (ht : target % 2 = 1) (n : ℕ) :
    Reaches3m target (2 * n) ↔ Reaches3m target n := by
  constructor
  · rintro ⟨k, hk⟩; cases k with
    | zero => simp at hk; omega
    | succ k =>
      simp only [Function.iterate_succ_apply] at hk
      rw [show collatz3m (2 * n) = n by simp [collatz3m]] at hk
      exact ⟨k, hk⟩
  · intro h; refine reaches3m_of_step ?_; rwa [show collatz3m (2 * n) = n by simp [collatz3m]]

private theorem reaches3m_two_mul_add_one_div_three_iff {target : ℕ}
    (ht_cyc : Reaches3m target (collatz3m target)) {m : ℕ} (hm : m % 3 = 1) :
    Reaches3m target ((2 * m + 1) / 3) ↔ Reaches3m target m := by
  have h3n : 3 * ((2 * m + 1) / 3) = 2 * m + 1 := by omega
  have hn_odd : ((2 * m + 1) / 3) % 2 = 1 := by omega
  have hstep : collatz3m ((2 * m + 1) / 3) = m := by
    unfold collatz3m; split_ifs with h <;> omega
  constructor
  · rintro ⟨k, hk⟩; cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      have : collatz3m target = m := by rw [← hk]; exact hstep
      rwa [← this]
    | succ k =>
      simp only [Function.iterate_succ_apply, hstep] at hk; exact ⟨k, hk⟩
  · intro hm_reach; exact reaches3m_of_step (by rw [hstep]; exact hm_reach)

private theorem piBasinModGt1_split_parity (target M r x : ℕ) :
    piBasinModGt1 target M r x = piBasinEvenModGt1 target M r x + piBasinOddModGt1 target M r x := by
  unfold piBasinModGt1 piBasinEvenModGt1 piBasinOddModGt1
  have hdisj : Disjoint
      ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ Reaches3m target n))
      ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ Reaches3m target n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hm, hr⟩; by_cases he : n % 2 = 0
    · left; exact ⟨hI, hm, he, hr⟩
    · right; exact ⟨hI, hm, by omega, hr⟩
  · rintro (⟨hI, hm, _, hr⟩ | ⟨hI, hm, _, hr⟩) <;> exact ⟨hI, hm, hr⟩

private theorem piBasinModGt1_le_evenMod {target M r : ℕ} (ht_odd : target % 2 = 1)
    (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piBasinModGt1 target M (inv2Mod M r) ⌊q / 2⌋₊ ≤ piBasinEvenModGt1 target M r ⌊q⌋₊ := by
  unfold piBasinModGt1 piBasinEvenModGt1
  by_cases hq2 : 0 ≤ q / 2
  · have hq : 0 ≤ q := by linarith
    refine Finset.card_le_card_of_injOn (fun n => 2 * n) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn_le : (n : ℚ) ≤ q / 2 := (Nat.le_floor_iff hq2).mp hn.1.2
      have h2n_le : ((2 * n : ℕ) : ℚ) ≤ q := by push_cast; linarith
      have h2n_mod : (2 * n) % M = r := (two_mul_mod_eq_iff_inv2 hM hr).mpr hn.2.1
      have h2n_reach : Reaches3m target (2 * n) := (reaches3m_two_mul_iff ht_odd n).mpr hn.2.2
      exact ⟨⟨by omega, (Nat.le_floor_iff hq).mpr h2n_le⟩, h2n_mod, by omega, h2n_reach⟩
    · intro n₁ _ n₂ _ heq; dsimp only at heq; omega
  · have hq2_neg : q / 2 < 0 := lt_of_not_ge hq2
    rw [Nat.floor_of_nonpos (le_of_lt hq2_neg)]
    simp

private theorem sum_piBasinOddModGt1_fiber_collapse (target M1 : ℕ) (hM1 : 0 < M1) (c0 x : ℕ) (hc0 : c0 < M1) :
    ∑ j : Fin 3, piBasinOddModGt1 target (3 * M1) (c0 + j.val * M1) x =
      ((Finset.Icc 2 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ Reaches3m target n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun j : Fin 3 =>
        (Finset.Icc 2 x).filter (fun n => n % (3 * M1) = c0 + j.val * M1 ∧ n % 2 = 1 ∧ Reaches3m target n)) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + j₁.val * M1 = c0 + j₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piBasinOddModGt1; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, hI, hmod, hodd, hR⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 3), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hR⟩
  · rintro ⟨hI, hm1, hodd, hR⟩
    have hdiv_lt : (n % (3 * M1)) / M1 < 3 := by
      rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by omega)
    refine ⟨⟨(n % (3 * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hR⟩
    have hmod2 : (n % (3 * M1)) % M1 = c0 := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 3)]; exact hm1
    have hq := Nat.mod_add_div (n % (3 * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq; exact hq.symm

private theorem sum_piBasinOddModGt1_fiber_eq {target k r : ℕ} (ht_cyc : Reaches3m target (collatz3m target))
    (hk : 2 ≤ k) (hr : r < 3 ^ k) (hr3 : r % 3 = 1) (y : ℚ) :
    ∑ j : Fin 3, piBasinOddModGt1 target (3 ^ k) (((2 * r + 1) / 3) % 3 ^ (k - 1) + j.val * 3 ^ (k - 1)) ⌊y⌋₊ =
      piBasinModGt1 target (3 ^ k) r ⌊(3 * y - 1) / 2⌋₊ := by
  let M1 := 3 ^ (k - 1)
  let c0 := ((2 * r + 1) / 3) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 3 ^ k = 3 * M1 := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hr1 : 1 ≤ r := by omega
  have h3c0 : (3 * c0) % 3 ^ k = (2 * r + 1) % 3 ^ k := by
    let q0 := (2 * r + 1) / 3
    have hq0 : 3 * q0 = 2 * r + 1 := by dsimp [q0]; omega
    let z := M1 * (q0 / M1)
    have hdiv : q0 = c0 + z := (Nat.mod_add_div q0 M1).symm
    have h3z : 3 * z = 3 ^ k * (q0 / M1) := by dsimp [z]; rw [hM_eq]; ring
    have h2r : 2 * r + 1 = 3 * c0 + 3 ^ k * (q0 / M1) := by linarith
    rw [h2r, Nat.add_mul_mod_self_left]
  have hsum_eq :
      ∑ j : Fin 3, piBasinOddModGt1 target (3 ^ k) (c0 + j.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 2 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ Reaches3m target n)).card := by
    rw [hM_eq]; exact sum_piBasinOddModGt1_fiber_collapse target M1 hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]; unfold piBasinModGt1
  by_cases hy : 1 ≤ y
  · have hy2 : 0 ≤ (3 * y - 1) / 2 := by linarith
    have hy0 : 0 ≤ y := by linarith
    refine Finset.card_bij (fun n _ => (3 * n - 1) / 2) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn3 : 3 ≤ n := by omega
      have hn_le : (n : ℚ) ≤ y := (Nat.le_floor_iff hy0).mp hn.1.2
      have hfn_le : (((3 * n - 1) / 2 : ℕ) : ℚ) ≤ (3 * y - 1) / 2 := by
        have : 2 * ((3 * n - 1) / 2) + 1 = 3 * n := by omega
        have hq : (2 : ℚ) * (((3 * n - 1) / 2 : ℕ) : ℚ) + 1 = 3 * (n : ℚ) := by exact_mod_cast this
        linarith
      let zn := M1 * (n / M1)
      have hn_decomp : n = c0 + zn := by dsimp [zn]; rw [← hn.2.1]; exact (Nat.mod_add_div n M1).symm
      have h3zn : 3 * zn = 3 ^ k * (n / M1) := by dsimp [zn]; rw [hM_eq]; ring
      have hmod_2m : (2 * ((3 * n - 1) / 2) + 1) % 3 ^ k = (2 * r + 1) % 3 ^ k := by
        rw [show 2 * ((3 * n - 1) / 2) + 1 = 3 * n by omega]
        have hrel : 3 * n = 3 * c0 + 3 ^ k * (n / M1) := by linarith
        rw [hrel, Nat.add_mul_mod_self_left, h3c0]
      have hmod_r : ((3 * n - 1) / 2) % 3 ^ k = r := by
        let m := (3 * n - 1) / 2
        have h3k_odd := three_pow_odd k
        have hsub : (2 * m) % 3 ^ k = (2 * r) % 3 ^ k := by
          by_cases hle : r ≤ m
          · have h2le : 2 * r ≤ 2 * m := by omega
            have hd : 3 ^ k ∣ (2 * m + 1) - (2 * r + 1) :=
              (Nat.modEq_iff_dvd' (by omega)).mp hmod_2m.symm
            rw [show (2 * m + 1) - (2 * r + 1) = 2 * m - 2 * r by omega] at hd
            exact ((Nat.modEq_iff_dvd' h2le).mpr hd).symm
          · have h2le : 2 * m ≤ 2 * r := by omega
            have hd : 3 ^ k ∣ (2 * r + 1) - (2 * m + 1) :=
              (Nat.modEq_iff_dvd' (by omega)).mp hmod_2m
            rw [show (2 * r + 1) - (2 * m + 1) = 2 * r - 2 * m by omega] at hd
            exact (Nat.modEq_iff_dvd' h2le).mpr hd
        have hcongr : (2 * (m % 3 ^ k)) % 3 ^ k = (2 * r) % 3 ^ k := by rw [Nat.mul_mod_mod]; exact hsub
        exact mul_mod_eq_cancel_gen (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h3k_odd))
          (Nat.mod_lt m (Nat.pow_pos (by decide))) hr hcongr
      have hreach : Reaches3m target ((3 * n - 1) / 2) := by
        have hstep : collatz3m n = (3 * n - 1) / 2 := by simp [collatz3m, hn.2.2.1]
        rcases hn.2.2.2 with ⟨j, hj⟩
        cases j with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at hj; subst hj
          rwa [← hstep]
        | succ j =>
          simp only [Function.iterate_succ_apply, hstep] at hj; exact ⟨j, hj⟩
      exact ⟨⟨by omega, (Nat.le_floor_iff hy2).mpr hfn_le⟩, hmod_r, hreach⟩
    · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_filter] at hn₁ hn₂; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm_mod3 : m % 3 = 1 := by
        have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
        rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, hr3]
      have hm4 : 4 ≤ m := by omega
      let n := (2 * m + 1) / 3
      have h3n : 3 * n = 2 * m + 1 := by dsimp [n]; omega
      have hm_le : (m : ℚ) ≤ (3 * y - 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have : 3 * (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast h3n
        linarith
      have hn_mod_c0 : n % M1 = c0 := by
        let um := M1 * (m / 3 ^ k)
        have h3k_um : 3 ^ k * (m / 3 ^ k) = 3 * um := by dsimp [um]; rw [hM_eq]; ring
        have hm_decomp : m = r + 3 * um := by
          have hdm := (Nat.mod_add_div m (3 ^ k)).symm; rw [hm.2.1] at hdm; linarith
        have hr3' : 3 * ((2 * r + 1) / 3) = 2 * r + 1 := by omega
        have h2m_add : 2 * m + 1 = 3 * ((2 * r + 1) / 3 + 2 * um) := by linarith
        have hquot : n = (2 * r + 1) / 3 + M1 * (2 * (m / 3 ^ k)) := by
          dsimp [n]; rw [h2m_add, Nat.mul_div_cancel_left _ (by decide)]; dsimp [um]; ring
        rw [hquot, Nat.add_mul_mod_self_left]
      have hn_reach : Reaches3m target n :=
        (reaches3m_two_mul_add_one_div_three_iff ht_cyc hm_mod3).mpr hm.2.2
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hy0).mpr hn_le⟩,
        hn_mod_c0, by dsimp [n]; omega, hn_reach⟩, by dsimp [n]; omega⟩
  · have hy1 : y < 1 := lt_of_not_ge hy
    have hf1 : ⌊y⌋₊ = 0 := by
      by_cases hy0 : y ≤ 0
      · exact Nat.floor_of_nonpos hy0
      · exact Nat.lt_one_iff.mp ((Nat.floor_lt (le_of_lt (lt_of_not_ge hy0))).mpr hy1)
    have hy_empty : ((Finset.Icc 2 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ Reaches3m target n)).card = 0 := by
      rw [hf1, Finset.Icc_eq_empty (by decide), Finset.filter_empty, Finset.card_empty]
    have hm_empty : ((Finset.Icc 2 ⌊(3 * y - 1) / 2⌋₊).filter (fun m => m % 3 ^ k = r ∧ Reaches3m target m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm; simp only [Finset.mem_Icc] at hm
      have hfloor_lt : ⌊(3 * y - 1) / 2⌋₊ < 2 := by
        by_cases hneg : (3 * y - 1) / 2 ≤ 0
        · rw [Nat.floor_of_nonpos hneg]; decide
        · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; linarith
      omega
    rw [hy_empty, hm_empty]

private theorem negR_next4_spec (k i : ℕ) (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (4 * negR k i) % 3 ^ k = negR k (next4Idx k i) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  have hN_pos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have hdiv : 4 * i + 2 = next4Idx k i + 3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1)) := by
    dsimp [next4Idx]; exact (Nat.mod_add_div _ _).symm
  have h4pos : 4 * (3 * i + 2) = 3 * next4Idx k i + 2 + 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by
    rw [h3k]; linarith
  have hnxt_lt : next4Idx k i < 3 ^ (k - 1) := Nat.mod_lt _ hN_pos
  have hnr_lt : negR k (next4Idx k i) < 3 ^ k := (negR_mod3 k (next4Idx k i) hk hnxt_lt).1
  have hq_le3 : (4 * i + 2) / 3 ^ (k - 1) ≤ 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred hN_pos]; omega
  have h1 : 3 * i + 2 ≤ 3 ^ k := by rw [h3k]; omega
  have h2 : 3 * next4Idx k i + 2 ≤ 3 ^ k := by rw [h3k]; omega
  dsimp [negR] at hnr_lt ⊢
  have heq_z : (4 : ℤ) * ((3 ^ k : ℕ) - (3 * i + 2)) - ((3 ^ k : ℕ) - (3 * next4Idx k i + 2)) =
      (3 ^ k : ℕ) * (3 - ((4 * i + 2) / 3 ^ (k - 1) : ℕ)) := by
    have h4z : (4 : ℤ) * (3 * (i : ℤ) + 2) =
        3 * (next4Idx k i : ℤ) + 2 + (3 ^ k : ℤ) * (((4 * i + 2) / 3 ^ (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast h4pos
    zify [h1, h2, hq_le3]; linarith
  have hge_rhs : 3 ^ k - (3 * next4Idx k i + 2) ≤ 4 * (3 ^ k - (3 * i + 2)) := by
    have hnn : (0 : ℤ) ≤ (3 ^ k : ℕ) * (3 - ((4 * i + 2) / 3 ^ (k - 1) : ℕ)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hq_le3))
    zify [h1, h2]
    push_cast at heq_z hnn
    linarith only [heq_z, hnn]
  have hsub_eq : 4 * (3 ^ k - (3 * i + 2)) - (3 ^ k - (3 * next4Idx k i + 2)) =
      3 ^ k * (3 - (4 * i + 2) / 3 ^ (k - 1)) := by
    zify [h1, h2, hge_rhs, hq_le3]; exact heq_z
  have hdvd : 3 ^ k ∣ 4 * (3 ^ k - (3 * i + 2)) - (3 ^ k - (3 * next4Idx k i + 2)) := by
    rw [hsub_eq]; exact dvd_mul_right _ _
  have hmod_eq := (Nat.modEq_iff_dvd' hge_rhs).mpr hdvd
  rw [Nat.ModEq, Nat.mod_eq_of_lt hnr_lt] at hmod_eq
  exact hmod_eq.symm

private theorem next4Idx_bijective_3m (k : ℕ) (hk : 2 ≤ k) :
    ∀ j ∈ Finset.range (3 ^ (k - 1)), ∃! i ∈ Finset.range (3 ^ (k - 1)), next4Idx k i = j := by
  let N := 3 ^ (k - 1)
  have hN_odd := three_pow_odd (k - 1)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  intro j hj; rw [Finset.mem_range] at hj
  have h4inv : ∃ x0 < N, (4 * x0 + 2) % N = j := by
    let t := (j + N - 2) % N
    have ht_lt : t < N := Nat.mod_lt _ hN_pos
    let x0 := ((inv2Mod N)^[2]) t
    have hx0_lt : x0 < N := inv2_pow_lt hN_odd ht_lt
    have h4x0 : (4 * x0) % N = t := by
      dsimp [x0]; rw [show 4 = 2 ^ 2 by decide]; exact two_pow_inv2_pow hN_odd ht_lt
    refine ⟨x0, hx0_lt, ?_⟩
    rw [← Nat.mod_add_mod, h4x0]
    have hN3 : 3 ≤ N := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hj' : j < N := hj
    by_cases hj2 : 2 ≤ j
    · have ht_eq : t = j - 2 := by
        dsimp [t]; rw [show j + N - 2 = (j - 2) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ht_eq, show j - 2 + 2 = j by omega, Nat.mod_eq_of_lt hj']
    · have ht_eq : t = j + N - 2 := by dsimp [t]; exact Nat.mod_eq_of_lt (by omega)
      rw [ht_eq, show j + N - 2 + 2 = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
  rcases h4inv with ⟨i0, hi0_lt, hi0_eq⟩
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hi0_eq⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩; rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (4 * i₁ + 2) % N = (4 * i0 + 2) % N := hi₁_eq.trans hi0_eq.symm
  have h4i : (4 * i₁) % N = (4 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 4 * (i0 - i₁) := by
        have hsub : (4 * i0 + 2) - (4 * i₁ + 2) = 4 * (i0 - i₁) := by omega
        have hmod : 4 * i₁ + 2 ≤ 4 * i0 + 2 := by omega
        exact hsub ▸ (Nat.modEq_iff_dvd' hmod).mp hi_eq
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 4 * (i₁ - i0) := by
        have hsub : (4 * i₁ + 2) - (4 * i0 + 2) = 4 * (i₁ - i0) := by omega
        have hmod : 4 * i0 + 2 ≤ 4 * i₁ + 2 := by omega
        exact hsub ▸ (Nat.modEq_iff_dvd' hmod).mp hi_eq.symm
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel_gen (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hi₁_mem hi0_lt h4i

private theorem sum_inv2_triple_eq_fiber_3m (target k r c0 x : ℕ) (hk : 2 ≤ k) (hr : r < 3 ^ (k - 2))
    (hc0 : c0 < 3 ^ (k - 1)) (hrel : (2 * c0) % 3 ^ (k - 1) = (3 ^ (k - 1) - (3 * r + 2)) % 3 ^ (k - 1)) :
    ∑ t : Fin 3, piBasinOddModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * 3 ^ (k - 2)))) x =
      ∑ j : Fin 3, piBasinOddModGt1 target (3 ^ k) (c0 + j.val * 3 ^ (k - 1)) x := by
  let N1 := 3 ^ (k - 2)
  let N := 3 ^ (k - 1)
  have hr' : r < N1 := hr
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hN_odd := three_pow_odd (k - 1)
  have har : N - (3 * r + 2) < N := by rw [hN_eq]; omega
  rw [h3k_eq, sum_piBasinOddModGt1_fiber_collapse target N hN_pos c0 x hc0, ← h3k_eq]
  have hlt_triple : ∀ (t : Fin 3), negR k (r + t.val * N1) < 3 ^ k := fun t => by
    have : r + t.val * N1 < N := by
      rw [hN_eq]
      calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr' _
        _ = (t.val + 1) * N1 := by ring
        _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
    exact (negR_mod3 k _ hk this).1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun t : Fin 3 =>
        (Finset.Icc 2 x).filter (fun n => n % 3 ^ k = inv2Mod (3 ^ k) (negR k (r + t.val * N1)) ∧ n % 2 = 1 ∧ Reaches3m target n)) := by
    intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 * z) % 3 ^ k) (h1.2.1.symm.trans h2.2.1)
    rw [two_mul_inv2Mod h3k_odd (hlt_triple t₁), two_mul_inv2Mod h3k_odd (hlt_triple t₂)] at heq
    dsimp [negR] at heq
    have hmulN1 : t₁.val * N1 = t₂.val * N1 := by
      have ht1 : t₁.val * N1 + r < N := by
        rw [Nat.add_comm, hN_eq]
        calc r + t₁.val * N1 < N1 + t₁.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t₁.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t₁.isLt
      have ht2 : t₂.val * N1 + r < N := by
        rw [Nat.add_comm, hN_eq]
        calc r + t₂.val * N1 < N1 + t₂.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t₂.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t₂.isLt
      have hle1 : 3 * (r + t₁.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      have hle2 : 3 * (r + t₂.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hN1_pos hmulN1))
  unfold piBasinOddModGt1; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨t, hI, hmod, hodd, hR⟩
    have h2n := (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mpr hmod
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hneg_eq : negR k (r + t.val * N1) = (N - (3 * r + 2)) + (2 - t.val) * N := by
      dsimp [negR]
      have ht_le2 : t.val ≤ 2 := by have := t.isLt; omega
      have hrN : r + t.val * N1 < N := by
        rw [hN_eq]
        calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
      have h3rN : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
      have h3rk : 3 * (r + t.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      zify [h3rN, h3rk, ht_le2]
      have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
      have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
      nlinarith only [hz1, hz2]
    have h2n_N : (2 * n) % N = N - (3 * r + 2) := by
      rw [← Nat.mod_mod_of_dvd (2 * n) hd, h2n, hneg_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt har]
    have hcongr : (2 * (n % N)) % N = (2 * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt har]
    exact ⟨hI, mul_mod_eq_cancel_gen (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)) (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hR⟩
  · rintro ⟨hI, hn_N, hodd, hR⟩
    have h2n_N : (2 * n) % N = N - (3 * r + 2) := by
      calc (2 * n) % N = (2 * (n % N)) % N := (Nat.mul_mod_mod 2 n N).symm
        _ = (2 * c0) % N := by rw [hn_N]
        _ = (N - (3 * r + 2)) % N := hrel
        _ = N - (3 * r + 2) := Nat.mod_eq_of_lt har
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hdiv : (2 * n) % 3 ^ k = (N - (3 * r + 2)) + N * (((2 * n) % 3 ^ k) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 * n) hd
      have hq := (Nat.mod_add_div ((2 * n) % 3 ^ k) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 * n) % 3 ^ k) / N < 3 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← h3k_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let t : Fin 3 := ⟨2 - ((2 * n) % 3 ^ k) / N, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    refine ⟨t, hI, ?_, hodd, hR⟩
    refine (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mp ?_
    rw [hdiv]; dsimp [t, negR]
    set qdiv : ℕ := ((2 * n) % 3 ^ k) / N
    have hq_le2 : qdiv ≤ 2 := by omega
    have h3rN : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
    have hsub_N : r + (2 - qdiv) * N1 < N := by
      have hlt3 : r + (2 - qdiv) * N1 < 3 * N1 := by
        calc r + (2 - qdiv) * N1 < N1 + (2 - qdiv) * N1 := Nat.add_lt_add_right hr' _
          _ = (2 - qdiv + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le 2 qdiv))
      rwa [← hN_eq] at hlt3
    have hsub_le : 3 * (r + (2 - qdiv) * N1) + 2 ≤ 3 ^ k := by
      calc 3 * (r + (2 - qdiv) * N1) + 2 ≤ 3 * N := by omega
        _ = 3 ^ k := h3k_eq.symm
    zify [hq_le2, h3rN, hsub_le]
    have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
    have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
    rw [hz1, hz2]; ring


private theorem two_step_weighted_diff_ineq_3m_exact {target : ℕ} (ht_odd : target % 2 = 1)
    (ht_cyc : Reaches3m target (collatz3m target)) (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ)
    {q : ℚ} (_hq : 0 ≤ q) :
    ∑ i ∈ Finset.range (3 ^ (k - 1)),
        c (next4Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊q / 4⌋₊
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 0 then min3Val (3 ^ (k - 2)) c (r1Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 2 then min3Val (3 ^ (k - 2)) c (r3Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ (k - 1)), c i * piBasinModGt1 target (3 ^ k) (negR k i) ⌊q⌋₊ := by
  let N := 3 ^ (k - 1)
  let N1 := 3 ^ (k - 2)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3N1 : 3 ^ (k - 1) = 3 * N1 := hN_eq
  have h3k_odd := three_pow_odd k
  have hsplit : ∀ i ∈ Finset.range N,
      piBasinModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k i))) ⌊q / 4⌋₊
        + piBasinOddModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊
        + piBasinOddModGt1 target (3 ^ k) (negR k i) ⌊q⌋₊
      ≤ piBasinModGt1 target (3 ^ k) (negR k i) ⌊q⌋₊ := by
    intro i hi; rw [Finset.mem_range] at hi
    have hlt1 : negR k i < 3 ^ k := (negR_mod3 k i hk hi).1
    have hlt2 : inv2Mod (3 ^ k) (negR k i) < 3 ^ k := inv2Mod_lt h3k_odd hlt1
    have h1 := piBasinModGt1_le_evenMod ht_odd h3k_odd hlt1 q (target := target)
    have h2 := piBasinModGt1_le_evenMod ht_odd h3k_odd hlt2 (q / 2) (target := target)
    rw [show q / 2 / 2 = q / 4 by ring] at h2
    rw [piBasinModGt1_split_parity target (3 ^ k) (negR k i) ⌊q⌋₊]
    rw [piBasinModGt1_split_parity target (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊] at h1
    omega
  have hrhs_expand :
      (∑ i ∈ Finset.range N, c i * piBasinModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k i))) ⌊q / 4⌋₊)
        + (∑ i ∈ Finset.range N, c i * piBasinOddModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊)
        + (∑ i ∈ Finset.range N, c i * piBasinOddModGt1 target (3 ^ k) (negR k i) ⌊q⌋₊)
      ≤ ∑ i ∈ Finset.range N, c i * piBasinModGt1 target (3 ^ k) (negR k i) ⌊q⌋₊ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hsi := Nat.mul_le_mul_left (c i) (hsplit i hi)
    simpa [mul_add, add_assoc] using hsi
  have hterm1 :
      ∑ i ∈ Finset.range N, c (next4Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊q / 4⌋₊ =
        ∑ j ∈ Finset.range N, c j * piBasinModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k j))) ⌊q / 4⌋₊ := by
    refine Finset.sum_bij (fun i _ => next4Idx k i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next4Idx_bijective_3m k hk (next4Idx k i₁) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj; rcases next4Idx_bijective_3m k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩; exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have h3i_lt : negR k i < 3 ^ k := (negR_mod3 k i hk hi).1
      have hnxt_lt : next4Idx k i < N := Nat.mod_lt _ hN_pos
      have hlt_m : negR k (next4Idx k i) < 3 ^ k := (negR_mod3 k _ hk hnxt_lt).1
      have h4eq : (4 * negR k i) % 3 ^ k = negR k (next4Idx k i) := negR_next4_spec k i hk hi
      have hstep1 : inv2Mod (3 ^ k) (negR k (next4Idx k i)) = (2 * negR k i) % 3 ^ k :=
        ((two_mul_mod_eq_iff_inv2 h3k_odd hlt_m (m := 2 * negR k i)).mp (by
          rw [show 2 * (2 * negR k i) = 4 * negR k i by ring]; exact h4eq)).symm
      rw [hstep1]
      have h2 := (two_mul_mod_eq_iff_inv2 h3k_odd (Nat.mod_lt (2 * negR k i) (Nat.pow_pos (by decide))) (m := negR k i)).mp rfl
      rw [Nat.mod_eq_of_lt h3i_lt] at h2; rw [← h2]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range N1, ∑ t : Fin 3, f (r + t.val * N1) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 3) _ => p.1 + p.2.val * N1) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have := p.2.isLt; exact Finset.mem_range.mpr (by rw [hN_eq]; nlinarith)
    · intro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + t₁.val * N1) / N1 = (r₂ + t₂.val * N1) / N1 := congrArg (· / N1) heq
      have hmod : (r₁ + t₁.val * N1) % N1 = (r₂ + t₂.val * N1) % N1 := congrArg (· % N1) heq
      rw [Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_t : j / N1 < 3 := by rw [Nat.div_lt_iff_lt_mul hN1_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % N1, ⟨j / N1, hlt_t⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hN1_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / N1) N1, Nat.mod_add_div]
    · intro _ _; rfl
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piBasinOddModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (negR k j)) ⌊q / 2⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((4 * q_idx) % N1) * piBasinModGt1 target (3 ^ k) (negR k (3 * q_idx)) ⌊(3 * (q / 2) - 1) / 2⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show r1Idx k i = (4 * (i / 3)) % N1 from rfl, show 3 * (i / 3) = i by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piBasinOddModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * N1))) ⌊q / 2⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piBasinOddModGt1 target (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * N1))) ⌊q / 2⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (4 * q_idx) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      exact mul_mod_eq_cancel_gen (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hq₁ hq₂ heq
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      have hq_idx' : q_idx < N1 := hq_idx
      let r := (4 * q_idx) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := negR k (3 * q_idx)
      have ha_lt : a < 3 ^ k := (negR_mod3 k (3 * q_idx) hk (by rw [h3N1]; omega)).1
      have ha_m3 : a % 3 = 1 := (negR_mod3 k (3 * q_idx) hk (by rw [h3N1]; omega)).2
      have hfib := sum_piBasinOddModGt1_fiber_eq ht_cyc hk ha_lt ha_m3 (q / 2)
      let c0 := ((2 * a + 1) / 3) % N
      have h2a_div : (2 * a + 1) / 3 = 2 * N - 6 * q_idx - 1 := by
        dsimp [a, negR]; rw [h3k_eq, hN_eq]; omega
      have hrel : (2 * c0) % N = (N - (3 * r + 2)) % N := by
        let d := (4 * q_idx) / N1
        let w := N1 * d
        have h4q : 4 * q_idx = r + w := (Nat.mod_add_div (4 * q_idx) N1).symm
        have h3w : 3 * w = N * d := by dsimp [w]; rw [hN_eq]; ring
        have hd_le : d ≤ 3 := by dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hN1_pos]; omega
        have h3r_le : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
        have h1 : 6 * q_idx + 1 ≤ 2 * N := by rw [hN_eq]; omega
        have hsub_1 : 6 * q_idx ≤ 2 * N := by omega
        have hsub_2 : 1 ≤ 2 * N - 6 * q_idx := by omega
        have hsub_z : (2 : ℤ) * ((2 * N - 6 * q_idx - 1 : ℕ) : ℤ) - ((N - (3 * r + 2) : ℕ) : ℤ) =
            (N : ℤ) * (3 - (d : ℤ)) := by
          zify [hsub_1, hsub_2, h3r_le]
          have h4q_z : (4 * (q_idx : ℤ)) = (r : ℤ) + (w : ℤ) := by exact_mod_cast h4q
          have h3w_z : 3 * (w : ℤ) = (N : ℤ) * (d : ℤ) := by exact_mod_cast h3w
          nlinarith only [h4q_z, h3w_z]
        have hle_rhs : N - (3 * r + 2) ≤ 2 * (2 * N - 6 * q_idx - 1) := by
          have hnn : (0 : ℤ) ≤ (N : ℤ) * (3 - (d : ℤ)) :=
            mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hd_le))
          have hle_z : ((N - (3 * r + 2) : ℕ) : ℤ) ≤ (2 : ℤ) * ((2 * N - 6 * q_idx - 1 : ℕ) : ℤ) := by
            linarith only [hsub_z, hnn]
          exact_mod_cast hle_z
        have hsub : 2 * (2 * N - 6 * q_idx - 1) - (N - (3 * r + 2)) = N * (3 - d) := by
          zify [hle_rhs, hd_le]
          exact hsub_z
        have hc0_eq : (2 * (2 * N - 6 * q_idx - 1)) % N = (N - (3 * r + 2)) % N :=
          ((Nat.modEq_iff_dvd' hle_rhs).mpr (by rw [hsub]; exact dvd_mul_right _ _)).symm
        calc (2 * c0) % N = (2 * (2 * N - 6 * q_idx - 1)) % N := by dsimp [c0]; rw [h2a_div, Nat.mul_mod_mod]
          _ = (N - (3 * r + 2)) % N := hc0_eq
      rw [sum_inv2_triple_eq_fiber_3m target k r c0 ⌊q / 2⌋₊ hk hr_lt (Nat.mod_lt _ hN_pos) hrel]
      rw [hfib]
    · exact fun _ _ _ => Nat.zero_le _
  have hterm3 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piBasinOddModGt1 target (3 ^ k) (negR k j) ⌊q⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((2 * q_idx + 1) % N1) * piBasinModGt1 target (3 ^ k) (negR k (3 * q_idx + 2)) ⌊(3 * q - 1) / 2⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show r3Idx k i = (2 * (i / 3) + 1) % N1 from rfl, show 3 * (i / 3) + 2 = i by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piBasinOddModGt1 target (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piBasinOddModGt1 target (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (2 * q_idx + 1) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      have h2q : (2 * q₁) % N1 = (2 * q₂) % N1 := by
        by_cases hle : q₁ ≤ q₂
        · have hsub : (2 * q₂ + 1) - (2 * q₁ + 1) = 2 * (q₂ - q₁) := by omega
          have hmod : 2 * q₁ + 1 ≤ 2 * q₂ + 1 := by omega
          have hd : N1 ∣ 2 * (q₂ - q₁) := hsub ▸ (Nat.modEq_iff_dvd' hmod).mp heq
          have : q₂ - q₁ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₂ = q₁ by omega]
        · have hsub : (2 * q₁ + 1) - (2 * q₂ + 1) = 2 * (q₁ - q₂) := by omega
          have hmod : 2 * q₂ + 1 ≤ 2 * q₁ + 1 := by omega
          have hd : N1 ∣ 2 * (q₁ - q₂) := hsub ▸ (Nat.modEq_iff_dvd' hmod).mp heq.symm
          have : q₁ - q₂ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₁ = q₂ by omega]
      exact mul_mod_eq_cancel_gen (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) hq₁ hq₂ h2q
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      have hq_idx' : q_idx < N1 := hq_idx
      let r := (2 * q_idx + 1) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := negR k (3 * q_idx + 2)
      have ha_lt : a < 3 ^ k := (negR_mod3 k (3 * q_idx + 2) hk (by rw [h3N1]; omega)).1
      have ha_m3 : a % 3 = 1 := (negR_mod3 k (3 * q_idx + 2) hk (by rw [h3N1]; omega)).2
      have hfib := sum_piBasinOddModGt1_fiber_eq ht_cyc hk ha_lt ha_m3 q
      have hc0_eq : ((2 * a + 1) / 3) % N = N - (3 * r + 2) := by
        have h2a_div : (2 * a + 1) / 3 = 2 * N - 3 * (2 * q_idx + 1) - 2 := by
          dsimp [a, negR]; rw [h3k_eq, hN_eq]; omega
        let d := (2 * q_idx + 1) / N1
        let w := N1 * d
        have h2q : 2 * q_idx + 1 = r + w := (Nat.mod_add_div _ N1).symm
        have h3w : 3 * w = N * d := by dsimp [w]; rw [hN_eq]; ring
        have hd_le : d ≤ 1 := by dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hN1_pos]; omega
        have hsum_rel : 2 * N - 3 * (2 * q_idx + 1) - 2 = (N - (3 * r + 2)) + N * (1 - d) := by
          have h1 : 3 * (2 * q_idx + 1) ≤ 2 * N := by rw [hN_eq]; omega
          have h1b : 2 ≤ 2 * N - 3 * (2 * q_idx + 1) := by rw [hN_eq]; omega
          have h2 : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
          zify [h1, h1b, h2, hd_le]
          have h2q_z : 2 * (q_idx : ℤ) + 1 = (r : ℤ) + (w : ℤ) := by exact_mod_cast h2q
          have h3w_z : 3 * (w : ℤ) = (N : ℤ) * (d : ℤ) := by exact_mod_cast h3w
          nlinarith only [h2q_z, h3w_z]
        have h3r2 : N - (3 * r + 2) < N := by rw [hN_eq]; omega
        rw [h2a_div, hsum_rel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3r2]
      rw [hc0_eq] at hfib
      have hr_sum_eq :
          ∑ t : Fin 3, piBasinOddModGt1 target (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ =
            piBasinModGt1 target (3 ^ k) a ⌊(3 * q - 1) / 2⌋₊ := by
        rw [← hfib]
        have hbij : ∑ t : Fin 3, piBasinOddModGt1 target (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ =
            ∑ j : Fin 3, piBasinOddModGt1 target (3 ^ k) ((N - (3 * r + 2)) + j.val * N) ⌊q⌋₊ := by
          refine Finset.sum_bij (fun t _ => ⟨2 - t.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro t₁ _ t₂ _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
          · intro j _; refine ⟨⟨2 - j.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
          · intro t _; dsimp [negR]
            have hrt_N : r + t.val * N1 < N := by
              rw [hN_eq]
              calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr_lt _
                _ = (t.val + 1) * N1 := by ring
                _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
            have ht_le2 : t.val ≤ 2 := by have := t.isLt; omega
            have h1 : 3 * (r + t.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
            have h2 : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
            have heq_sub : 3 ^ k - (3 * (r + t.val * N1) + 2) = (N - (3 * r + 2)) + (2 - t.val) * N := by
              zify [h1, h2, ht_le2]
              have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
              have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
              nlinarith only [hz1, hz2]
            rw [heq_sub]
        exact hbij
      rw [hr_sum_eq]
    · exact fun _ _ _ => Nat.zero_le _
  have hcomb : ∑ i ∈ Finset.range N, c (next4Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊q / 4⌋₊
      + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
      + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piBasinModGt1 target (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
      ≤ ∑ i ∈ Finset.range N, c i * piBasinModGt1 target (3 ^ k) (negR k i) ⌊q⌋₊ := by
    rw [hterm1]; exact le_trans (Nat.add_le_add (Nat.add_le_add_left hterm2 _) hterm3) hrhs_expand
  exact hcomb

private theorem piBasin3m_pow_lower_bound_zero_disc (P : KLParams) (ct wt : KLTree)
    (hok : P.ok = true)
    (hzip : ∀ r, r < 3 ^ (P.k - 2) →
      KLTree.get (P.k - 2) wt r =
        min (KLTree.get (P.k - 1) ct r)
          (min (KLTree.get (P.k - 1) ct (r + 3 ^ (P.k - 2)))
               (KLTree.get (P.k - 1) ct (r + 2 * 3 ^ (P.k - 2)))))
    (hsub : ∀ i, i < 3 ^ (P.k - 1) →
      1 ≤ KLTree.get (P.k - 1) ct i ∧ KLTree.get (P.k - 1) ct i ≤ P.cmx ∧
      P.wl * KLTree.get (P.k - 1) ct i + 1 ≤
        P.w4 * KLTree.get (P.k - 1) ct ((4 * i + 2) % 3 ^ (P.k - 1)) +
        (if i % 3 = 0 then P.w34 * KLTree.get (P.k - 2) wt ((4 * (i / 3)) % 3 ^ (P.k - 2))
         else if i % 3 = 2 then P.w32 * KLTree.get (P.k - 2) wt ((2 * (i / 3) + 1) % 3 ^ (P.k - 2))
         else 0))
    (hzd34 : 3 * P.rhoD ^ P.d34 ≤ 2 * P.rhoN ^ P.d34)
    (hzd32 : 3 * P.rhoN ^ P.d32 ≤ 4 * P.rhoD ^ P.d32)
    {target n0 tSeed Xcut : ℕ}
    (ht_pos : 1 ≤ target) (ht_odd : target % 2 = 1) (ht_cyc : Reaches3m target (collatz3m target))
    (hn0_ge2 : 2 ≤ n0) (hn0_mod3 : n0 % 3 = 1) (hn0_lt_3k : n0 < 3 ^ P.k) (hn0_reach : Reaches3m target n0)
    (_hXcut_ge_t : target ≤ Xcut) (hXcut_le_rhoN : Xcut ≤ P.rhoN) (hXcut_pos : 1 ≤ Xcut)
    (hseed_lb : (n0 : ℚ) ≤ ((P.rhoN : ℚ) / (P.rhoD : ℚ)) ^ tSeed)
    (hcut_lt : ((P.rhoN : ℚ) / (P.rhoD : ℚ)) ^ tSeed < (Xcut : ℚ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, target ≤ X → X ^ P.a ≤ C * (piBasin3m target X) ^ P.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha_pos⟩, hab⟩, hd4⟩, hd34⟩, hd32⟩, ht0⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, h_exp⟩, h_d4⟩, h_d34⟩, h_d32⟩, h_t0_ge2⟩, h_t0_lt3⟩,
    hw4⟩, hw34⟩, hw32⟩
  let rho : ℚ := (P.rhoN : ℚ) / (P.rhoD : ℚ)
  let mu : ℚ := (P.muN : ℚ) / (P.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < (P.rhoD : ℚ) := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < (P.muD : ℚ) := by exact_mod_cast hmuD_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hrho_exp_le : rho ^ P.a ≤ mu ^ P.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q P.a) (pow_pos hmuD_q P.b)]; exact_mod_cast h_exp
  have hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ P.d4 := by
    have hq : (4 : ℚ) * P.rhoD ^ P.d4 ≤ P.rhoN ^ P.d4 := by exact_mod_cast h_d4
    dsimp [rho]; rw [one_div, div_pow, inv_mul_eq_div, div_div, one_le_div (by positivity)]
    linarith only [hq]
  have hzd34_q : (3 / 2 : ℚ) ≤ rho ^ P.d34 := by
    have hq : (3 : ℚ) * P.rhoD ^ P.d34 ≤ 2 * P.rhoN ^ P.d34 := by exact_mod_cast hzd34
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hrhoD_q P.d34)]
    linarith only [hq]
  have hzd32_q : rho ^ P.d32 ≤ 4 / 3 := by
    have hq : (3 : ℚ) * P.rhoN ^ P.d32 ≤ 4 * P.rhoD ^ P.d32 := by exact_mod_cast hzd32
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q P.d32) (by positivity)]
    linarith only [hq]
  have hzd32_lt4 : rho ^ P.d32 < 4 := lt_of_le_of_lt hzd32_q (by norm_num)
  have hstep_d34_q : 1 ≤ (2 / 3 : ℚ) * rho ^ P.d34 := by linarith only [hzd34_q]
  have hw4_q : (P.w4 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d4 := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    have hmn_q : (0 : ℚ) < P.muN := by exact_mod_cast (show 0 < P.muN by omega)
    have hq : (P.w4 : ℚ) * P.muN ^ P.d4 ≤ P.wl * P.muD ^ P.d4 := by exact_mod_cast hw4
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q P.d4)]
    linarith only [hq]
  have hw34_q : (P.w34 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d34 := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    have hmn_q : (0 : ℚ) < P.muN := by exact_mod_cast (show 0 < P.muN by omega)
    have hq : (P.w34 : ℚ) * P.muN ^ P.d34 ≤ P.wl * P.muD ^ P.d34 := by exact_mod_cast hw34
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q P.d34)]
    linarith only [hq]
  have hw32_q : (P.w32 : ℚ) / P.wl ≤ mu ^ P.d32 := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    have hq : (P.w32 : ℚ) * P.muD ^ P.d32 ≤ P.wl * P.muN ^ P.d32 := by exact_mod_cast hw32
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q P.d32)]
    linarith only [hq]
  let N := 3 ^ (P.k - 1)
  let N1 := 3 ^ (P.k - 2)
  have hk2 : 2 ≤ P.k := by omega
  let c : ℕ → ℕ := fun i => KLTree.get (P.k - 1) ct i
  let C := P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ tSeed) ^ P.b
  have hC_pos : 0 < C := Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx) (Nat.pow_pos (by omega))))
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hpi_t_pos : 1 ≤ piBasin3m target X := by
    unfold piBasin3m
    exact Finset.card_pos.mpr ⟨target, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, hX⟩, ⟨0, rfl⟩⟩⟩
  by_cases hXsmall : X < Xcut
  · have hX_rhoN : X ≤ P.rhoN := by omega
    have hX_pow := Nat.pow_le_pow_left hX_rhoN P.a
    have hK_pos : 1 ≤ (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ tSeed) ^ P.b :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx) (Nat.pow_pos (by omega)))
    have hpi_pow := Nat.one_le_pow P.b (piBasin3m target X) hpi_t_pos
    have hprod := Nat.mul_pos hK_pos hpi_pow
    calc X ^ P.a ≤ P.rhoN ^ P.a * 1 := (Nat.mul_one _).symm ▸ hX_pow
      _ ≤ P.rhoN ^ P.a * ((P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ tSeed) ^ P.b * (piBasin3m target X) ^ P.b) :=
          Nat.mul_le_mul_left _ hprod
      _ = C * (piBasin3m target X) ^ P.b := by ring
  · have hX_ge : Xcut ≤ X := by omega
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨M, hM_ge_seed, hM_le, hM_lt⟩
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (a b : ℚ), a ≤ b →
        piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊a⌋₊ ≤ piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊b⌋₊ :=
      fun i _ _ hab => piBasinModGt1_mono (Nat.floor_mono hab)
    have hvanish_mod : ∀ i, i < N → ∀ (y : ℚ), y < 4 →
        piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊y⌋₊ = 0 := by
      intro i hi y hy
      by_cases hy0 : y ≤ 0
      · rw [Nat.floor_of_nonpos hy0]; exact piBasinModGt1_negR_lt4 hk2 hi (by decide)
      · exact piBasinModGt1_negR_lt4 hk2 hi ((Nat.floor_lt (le_of_lt (lt_of_not_ge hy0))).mpr hy)
    have hzd34_term : ∀ i, i < N → ∀ t : ℕ,
        piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ ≤
          piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(3 * (rho ^ t / 2) - 1) / 2⌋₊ := by
      intro i hi t
      by_cases hfl : ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ < 4
      · rw [piBasinModGt1_negR_lt4 hk2 hi hfl]; exact Nat.zero_le _
      · have hfl_ge4 : 4 ≤ ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ := Nat.not_lt.mp hfl
        have harg_ge4 : (4 : ℚ) ≤ ((2 : ℚ) / 3) * rho ^ t :=
          le_trans (by exact_mod_cast hfl_ge4) (Nat.floor_le (by positivity))
        have hgap : ((2 : ℚ) / 3) * rho ^ t ≤ (3 * (rho ^ t / 2) - 1) / 2 := by linarith
        exact piBasinModGt1_mono (Nat.floor_mono hgap)
    have hzd32_term : ∀ i, i < N → ∀ t : ℕ,
        piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ P.d32 * rho ^ t⌋₊ ≤
          piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(3 * rho ^ t - 1) / 2⌋₊ := by
      intro i hi t
      by_cases hfl : ⌊rho ^ P.d32 * rho ^ t⌋₊ < 4
      · rw [piBasinModGt1_negR_lt4 hk2 hi hfl]; exact Nat.zero_le _
      · have hfl_ge4 : 4 ≤ ⌊rho ^ P.d32 * rho ^ t⌋₊ := Nat.not_lt.mp hfl
        have harg_ge4 : (4 : ℚ) ≤ rho ^ P.d32 * rho ^ t :=
          le_trans (by exact_mod_cast hfl_ge4) (Nat.floor_le (by positivity))
        have hrho_nn : 0 ≤ rho ^ t := pow_nonneg (by positivity) t
        have h43_ge4 : (4 : ℚ) ≤ (4 / 3 : ℚ) * rho ^ t := by nlinarith
        have hgap : rho ^ P.d32 * rho ^ t ≤ (3 * rho ^ t - 1) / 2 := by nlinarith
        exact piBasinModGt1_mono (Nat.floor_mono hgap)
    have hineq_t : ∀ t ∈ Finset.range (M + 1),
        (mu⁻¹) ^ t * ((∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
          + (∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
              (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ : ℚ) else 0))
          + (∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
              (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ P.d32 * rho ^ t⌋₊ : ℚ) else 0)))
        ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ t⌋₊ : ℚ) := by
      intro t _; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
      have hnat := two_step_weighted_diff_ineq_3m_exact ht_odd ht_cyc P.k hk2 c (q := rho ^ t) (pow_nonneg (by linarith) t)
      have hq : ((∑ i ∈ Finset.range N, c (next4Idx P.k i) * piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ t / 4⌋₊
          + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx P.k i) * piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(3 * (rho ^ t / 2) - 1) / 2⌋₊ else 0)
          + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx P.k i) * piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(3 * rho ^ t - 1) / 2⌋₊ else 0) : ℕ) : ℚ)
        ≤ ((∑ i ∈ Finset.range N, c i * piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq
      have hs1 : ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ)
          = ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ t / 4⌋₊ : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (1 / 4 : ℚ) * rho ^ t = rho ^ t / 4 by ring]
      have hs2 : ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ : ℚ) else 0)
          ≤ ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(3 * (rho ^ t / 2) - 1) / 2⌋₊ : ℚ) else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hzd34_term i (Finset.mem_range.mp hi) t) (Nat.cast_nonneg _)
        · exact le_rfl
      have hs3 : ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ P.d32 * rho ^ t⌋₊ : ℚ) else 0)
          ≤ ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
            (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(3 * rho ^ t - 1) / 2⌋₊ : ℚ) else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hzd32_term i (Finset.mem_range.mp hi) t) (Nat.cast_nonneg _)
        · exact le_rfl
      linarith
    have hsum_t := Finset.sum_le_sum hineq_t
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_t
    have hswap1 :
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
            (c (next4Idx P.k i) : ℚ) * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ)
          = ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
    have hswap2 :
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
            (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
              (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ : ℚ) else 0)
          = ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
              ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ : ℚ) else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact Finset.sum_congr rfl fun t _ => by ring
      · simp
    have hswap3 :
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
            (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
              (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ P.d32 * rho ^ t⌋₊ : ℚ) else 0)
          = ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
              ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ P.d32 * rho ^ t⌋₊ : ℚ) else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact Finset.sum_congr rfl fun t _ => by ring
      · simp
    have hswap_rhs :
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
            (c i : ℚ) * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ t⌋₊ : ℚ)
          = ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hswap1, hswap2, hswap3, hswap_rhs] at hsum_t
    have hb1 : ∀ i ∈ Finset.range N,
        ((P.w4 : ℚ) / P.wl * S i - (P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ)) *
          (c (next4Idx P.k i) : ℚ) ≤
          (c (next4Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
      intro i _
      rw [mul_comm _ (c _ : ℚ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu (1 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity)
        P.d4 M hstep_d4
      have hmul_w : (P.w4 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.d4 * S i := mul_le_mul_of_nonneg_right hw4_q (hS_nn i)
      linarith
    have hb2 : ∀ i ∈ Finset.range N,
        (if i % 3 = 0 then
          ((P.w34 : ℚ) / P.wl * S i - (P.d34 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ)) *
            (min3Val N1 c (r1Idx P.k i) : ℚ) else 0) ≤
          (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊((2 : ℚ) / 3) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _
      split_ifs
      · rw [mul_comm _ (min3Val N1 c _ : ℚ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu ((2 : ℚ) / 3) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity)
          P.d34 M hstep_d34_q
        have hmul_w : (P.w34 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.d34 * S i := mul_le_mul_of_nonneg_right hw34_q (hS_nn i)
        linarith
      · exact le_rfl
    have hb3 : ∀ i ∈ Finset.range N,
        (if i % 3 = 2 then ((P.w32 : ℚ) / P.wl * S i) * (min3Val N1 c (r3Idx P.k i) : ℚ) else 0) ≤
          (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ P.d32 * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i hi
      split_ifs
      · rw [mul_comm _ (min3Val N1 c _ : ℚ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (fun h => hvanish_mod i (Finset.mem_range.mp hi) _ h)
          rho mu (rho ^ P.d32) hrho_gt1 (by linarith) P.d32 M hzd32_lt4 le_rfl
        have hmul_w : (P.w32 : ℚ) / P.wl * S i ≤ mu ^ P.d32 * S i := mul_le_mul_of_nonneg_right hw32_q (hS_nn i)
        linarith
      · exact le_rfl
    have htot := le_trans (add_le_add (add_le_add (Finset.sum_le_sum hb1) (Finset.sum_le_sum hb2)) (Finset.sum_le_sum hb3)) hsum_t
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / P.wl * S i ≤
          (((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
            (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) else 0) +
            (if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) else 0) - c i) * S i) := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hsi := (hsub i hi).2.2
      have hzip1 : KLTree.get (P.k - 2) wt (r1Idx P.k i) = min3Val N1 c (r1Idx P.k i) :=
        hzip (r1Idx P.k i) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      have hzip3 : KLTree.get (P.k - 2) wt (r3Idx P.k i) = min3Val N1 c (r3Idx P.k i) :=
        hzip (r3Idx P.k i) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      change P.wl * c i + 1 ≤ P.w4 * c (next4Idx P.k i) +
        (if i % 3 = 0 then P.w34 * KLTree.get (P.k - 2) wt (r1Idx P.k i)
         else if i % 3 = 2 then P.w32 * KLTree.get (P.k - 2) wt (r3Idx P.k i)
         else 0) at hsi
      rw [hzip1, hzip3] at hsi
      have hsub_q : (P.wl : ℚ) * c i + 1 ≤ (P.w4 : ℚ) * c (next4Idx P.k i) +
          ((if i % 3 = 0 then (P.w34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0) +
           (if i % 3 = 2 then (P.w32 : ℚ) * min3Val N1 c (r3Idx P.k i) else 0)) := by
        have hnat_sp : P.wl * c i + 1 ≤ P.w4 * c (next4Idx P.k i) +
            ((if i % 3 = 0 then P.w34 * min3Val N1 c (r1Idx P.k i) else 0) +
             (if i % 3 = 2 then P.w32 * min3Val N1 c (r3Idx P.k i) else 0)) := by
          split_ifs at hsi ⊢ <;> omega
        have hq' := (by exact_mod_cast hnat_sp :
          ((P.wl * c i + 1 : ℕ) : ℚ) ≤
            ((P.w4 * c (next4Idx P.k i) +
              ((if i % 3 = 0 then P.w34 * min3Val N1 c (r1Idx P.k i) else 0) +
               (if i % 3 = 2 then P.w32 * min3Val N1 c (r3Idx P.k i) else 0)) : ℕ) : ℚ))
        push_cast at hq'
        have hite1 : ((if i % 3 = 0 then P.w34 * min3Val N1 c (r1Idx P.k i) else 0 : ℕ) : ℚ) =
            if i % 3 = 0 then (P.w34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0 := by
          split_ifs <;> simp
        have hite2 : ((if i % 3 = 2 then P.w32 * min3Val N1 c (r3Idx P.k i) else 0 : ℕ) : ℚ) =
            if i % 3 = 2 then (P.w32 : ℚ) * min3Val N1 c (r3Idx P.k i) else 0 := by
          split_ifs <;> simp
        linarith only [hq', hite1, hite2]
      have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      have hwl_ne : (P.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hc_l : ((P.wl : ℚ) * c i + 1) / P.wl = (c i : ℚ) + 1 / P.wl := by
        rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hc_l, add_div, add_div, mul_div_right_comm (P.w4 : ℚ)] at hdiv
      have hdiv1 : (if i % 3 = 0 then (P.w34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0) / (P.wl : ℚ) =
          if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) else 0 := by
        split_ifs <;> [exact mul_div_right_comm _ _ _; exact zero_div _]
      have hdiv2 : (if i % 3 = 2 then (P.w32 : ℚ) * min3Val N1 c (r3Idx P.k i) else 0) / (P.wl : ℚ) =
          if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) else 0 := by
        split_ifs <;> [exact mul_div_right_comm _ _ _; exact zero_div _]
      rw [hdiv1, hdiv2] at hdiv
      linarith only [hdiv]
    have hc_le_cmx : ∀ j < N, c j ≤ P.cmx := fun j hj => (hsub j hj).2.1
    have hN_eq : N = 3 * N1 := by
      calc N = 3 ^ ((P.k - 2) + 1) := by dsimp [N]; congr 1; omega
        _ = 3 ^ (P.k - 2) * 3 := pow_succ 3 (P.k - 2)
        _ = 3 * N1 := mul_comm _ _
    have hmin_le_cmx : ∀ r < N1, min3Val N1 c r ≤ P.cmx := fun r hr =>
      le_trans (min_le_left _ _) (hc_le_cmx r (by rw [hN_eq]; omega))
    have htail_ub :
        (∑ i ∈ Finset.range N, (P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) *
            (c (next4Idx P.k i) : ℚ)) +
        (∑ i ∈ Finset.range N, (if i % 3 = 0 then (P.d34 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) *
            (min3Val N1 c (r1Idx P.k i) : ℚ) else 0))
        ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piBasin3m target X := by
      have hN_pos : 0 < N := Nat.pow_pos (by decide)
      have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
      have hsum_pi : ∑ i ∈ Finset.range N, piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ ≤ piBasin3m target X := by
        have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
            (fun i => (Finset.Icc 2 ⌊rho ^ M⌋₊).filter (fun n => n % 3 ^ P.k = negR P.k i ∧ Reaches3m target n)) := by
          intro i₁ hi₁ i₂ hi₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro n h1 h2; simp only [Finset.mem_filter] at h1 h2
          have h3k_eq : 3 ^ P.k = 3 * N := by
            calc 3 ^ P.k = 3 ^ ((P.k - 1) + 1) := by congr 1; omega
              _ = 3 ^ (P.k - 1) * 3 := pow_succ 3 (P.k - 1)
              _ = 3 * N := mul_comm _ _
          have hi1' : i₁ < N := Finset.mem_coe.mp hi₁ |> Finset.mem_range.mp
          have hi2' : i₂ < N := Finset.mem_coe.mp hi₂ |> Finset.mem_range.mp
          have heq_neg : negR P.k i₁ = negR P.k i₂ := h1.2.1.symm.trans h2.2.1
          dsimp [negR] at heq_neg
          have hb1' : 3 * i₁ + 2 ≤ 3 ^ P.k := by rw [h3k_eq]; omega
          have hb2' : 3 * i₂ + 2 ≤ 3 ^ P.k := by rw [h3k_eq]; omega
          exact hne (by omega)
        have hfl_le : ⌊rho ^ M⌋₊ ≤ X := by
          rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hM_le
        unfold piBasinModGt1 piBasin3m; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
        intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
        simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
        exact ⟨⟨by omega, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
      have hsum_pi_q : ∑ i ∈ Finset.range N, (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) ≤ (piBasin3m target X : ℚ) := by
        exact_mod_cast hsum_pi
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ)) +
          (if i % 3 = 0 then (P.d34 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx P.k i) : ℚ) else 0)
          ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c (next4Idx P.k i) : ℚ) ≤ P.cmx := by exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ hN_pos)
        have hm1 : (min3Val N1 c (r1Idx P.k i) : ℚ) ≤ P.cmx := by exact_mod_cast hmin_le_cmx _ (Nat.mod_lt _ hN1_pos)
        let qx : ℚ := (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        split_ifs
        · have h1 : (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) ≤ (P.d4 : ℚ) * qx * P.cmx :=
            mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (P.d34 : ℚ) * qx * (min3Val N1 c (r1Idx P.k i) : ℚ) ≤ (P.d34 : ℚ) * qx * P.cmx :=
            mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ) +
              (P.d34 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx P.k i) : ℚ) =
              (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) + (P.d34 : ℚ) * qx * (min3Val N1 c (r1Idx P.k i) : ℚ) := by
            dsimp [qx]; ring
          have hR : (P.d4 : ℚ) * qx * P.cmx + (P.d34 : ℚ) * qx * P.cmx =
              ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) := by
            dsimp [qx]; push_cast; ring
          rw [hL, ← hR]; exact add_le_add h1 h2
        · simp only [add_zero]
          have hd_le : (P.d4 : ℚ) ≤ ((P.d4 + P.d34 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right P.d4 P.d34
          have h1 : (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * qx * P.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ) =
              (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) := by dsimp [qx]; ring
          have hR : ((P.d4 + P.d34 : ℕ) : ℚ) * qx * P.cmx =
              ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) := by
            dsimp [qx]; ring
          rw [hL, ← hR]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
            (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) else 0) +
            (if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) else 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((P.w4 : ℚ) / P.wl * S i - (P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ)) *
              (c (next4Idx P.k i) : ℚ))
          + (∑ i ∈ Finset.range N,
              (if i % 3 = 0 then ((P.w34 : ℚ) / P.wl * S i - (P.d34 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ)) *
                (min3Val N1 c (r1Idx P.k i) : ℚ) else 0))
          + (∑ i ∈ Finset.range N,
              (if i % 3 = 2 then ((P.w32 : ℚ) / P.wl * S i) * (min3Val N1 c (r3Idx P.k i) : ℚ) else 0))
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (P.d4 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) *
                (c (next4Idx P.k i) : ℚ)) +
             (∑ i ∈ Finset.range N, (if i % 3 = 0 then (P.d34 : ℚ) * (mu⁻¹) ^ M * (piBasinModGt1 target (3 ^ P.k) (negR P.k i) ⌊rho ^ M⌋₊ : ℚ) *
                (min3Val N1 c (r1Idx P.k i) : ℚ) else 0))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piBasin3m target X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1
      linarith only [h1, htail_ub, htot]
    let i0 : ℕ := (3 ^ P.k - n0 - 2) / 3
    have h3k_eq : 3 ^ P.k = 3 * N := by
      calc 3 ^ P.k = 3 ^ ((P.k - 1) + 1) := by congr 1; omega
        _ = 3 ^ (P.k - 1) * 3 := pow_succ 3 (P.k - 1)
        _ = 3 * N := mul_comm _ _
    have hi0_lt : i0 < N := by
      dsimp [i0]; rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
    have hi0_negR : negR P.k i0 = n0 := by
      dsimp [negR, i0]
      have hdiv3 : (3 ^ P.k - n0 - 2) % 3 = 0 := by
        have h3k_m3 : 3 ^ P.k % 3 = 0 := by rw [h3k_eq]; omega
        omega
      have hq : 3 * ((3 ^ P.k - n0 - 2) / 3) = 3 ^ P.k - n0 - 2 := by omega
      omega
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piBasinModGt1 target (3 ^ P.k) (negR P.k i0) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piBasinModGt1 target (3 ^ P.k) (negR P.k i0) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piBasinModGt1 target (3 ^ P.k) (negR P.k i0) ⌊rho ^ tSeed⌋₊ := by
        unfold piBasinModGt1
        have hn0_le_fl : n0 ≤ ⌊rho ^ tSeed⌋₊ :=
          (Nat.le_floor_iff (pow_nonneg (by linarith) tSeed)).mpr hseed_lb
        exact Finset.card_pos.mpr ⟨n0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn0_ge2, hn0_le_fl⟩,
          (Nat.mod_eq_of_lt hn0_lt_3k).trans hi0_negR.symm, hn0_reach⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piBasinModGt1 target (3 ^ P.k) (negR P.k i0) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piBasinModGt1 target (3 ^ P.k) (negR P.k i0) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / P.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i := by
      have hstep1 : (1 : ℚ) / P.wl * (mu⁻¹) ^ tSeed ≤ (1 : ℚ) / P.wl * S i0 :=
        mul_le_mul_of_nonneg_left hSi0_lb (by positivity)
      have hstep2 : (1 : ℚ) / P.wl * S i0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / P.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    exact mellin_finish_nat_pow_gen (piBasin3m target) hrhoD_pos hmuD_pos
      (lt_trans zero_lt_one hmu_gt1) (le_trans zero_le_one (le_of_lt hrho_gt1)) hwl_pos
      rfl rfl hrho_exp_le hM_lt (le_trans hS_sum_lb hcomb_S)

end ThreeXMinusOneEngine


section ThreeXMinusOneCertificates

/-- Certified zero-discrepancy `K = 9` (`6,561`-state, `γ = 7/10`) parameters for `3x - 1`. -/
def klParams9_3m : KLParams where
  k := 9; a := 7; b := 10; d4 := 92; d34 := 27; d32 := 19; t0 := 46
  rhoN := 200; rhoD := 197; muN := 95; muD := 94
  wl := 100000; w4 := 37773; w34 := 75147; w32 := 122269; cmx := 17649

private theorem klParams9_3m_valid : klParams9_3m.ok = true := by decide

private def kl9_3m_c4_0 : KLTree :=
  .n (.n (.n (.n (.l 4409) (.l 2137) (.l 3138)) (.n (.l 3044) (.l 1671) (.l 4204)) (.n (.l 5704) (.l 1312) (.l 5643))) (.n (.n (.l 3813) (.l 1663) (.l 2102)) (.n (.l 3815) (.l 1770) (.l 4910)) (.n (.l 5020) (.l 1332) (.l 2956))) (.n (.n (.l 4461) (.l 2294) (.l 3253)) (.n (.l 3404) (.l 1366) (.l 6618)) (.n (.l 4907) (.l 1988) (.l 4091)))) (.n (.n (.n (.l 3511) (.l 2423) (.l 3579)) (.n (.l 3500) (.l 2553) (.l 4491)) (.n (.l 5774) (.l 1451) (.l 8171))) (.n (.n (.l 3142) (.l 1655) (.l 2855)) (.n (.l 3284) (.l 2066) (.l 5408)) (.n (.l 4437) (.l 1738) (.l 4742))) (.n (.n (.l 9703) (.l 1547) (.l 3940)) (.n (.l 3020) (.l 1482) (.l 7561)) (.n (.l 8742) (.l 1173) (.l 10220)))) (.n (.n (.n (.l 4724) (.l 4284) (.l 2626)) (.n (.l 3458) (.l 1787) (.l 4385)) (.n (.l 11620) (.l 1204) (.l 6926))) (.n (.n (.l 3202) (.l 2011) (.l 2954)) (.n (.l 3554) (.l 1348) (.l 10399)) (.n (.l 4460) (.l 1107) (.l 4799))) (.n (.n (.l 4913) (.l 2224) (.l 2608)) (.n (.l 4009) (.l 1173) (.l 9565)) (.n (.l 6123) (.l 1472) (.l 12368))))
private def kl9_3m_c4_1 : KLTree :=
  .n (.n (.n (.n (.l 3898) (.l 3265) (.l 5461)) (.n (.l 3316) (.l 2225) (.l 4508)) (.n (.l 9003) (.l 1493) (.l 5349))) (.n (.n (.l 3645) (.l 1887) (.l 2183)) (.n (.l 3879) (.l 1562) (.l 4308)) (.n (.l 4606) (.l 1267) (.l 4161))) (.n (.n (.l 4751) (.l 2880) (.l 2753)) (.n (.l 5307) (.l 1234) (.l 6371)) (.n (.l 4973) (.l 1373) (.l 6085)))) (.n (.n (.n (.l 3310) (.l 2557) (.l 3335)) (.n (.l 3059) (.l 2040) (.l 5205)) (.n (.l 6466) (.l 1126) (.l 10692))) (.n (.n (.l 3388) (.l 2124) (.l 2473)) (.n (.l 3629) (.l 2060) (.l 5232)) (.n (.l 4977) (.l 1412) (.l 6365))) (.n (.n (.l 6814) (.l 1713) (.l 3348)) (.n (.l 3026) (.l 1146) (.l 10106)) (.n (.l 4824) (.l 1149) (.l 6657)))) (.n (.n (.n (.l 5455) (.l 5279) (.l 2932)) (.n (.l 3873) (.l 1809) (.l 5087)) (.n (.l 8617) (.l 1294) (.l 5673))) (.n (.n (.l 3100) (.l 1840) (.l 2775)) (.n (.l 3473) (.l 1293) (.l 6523)) (.n (.l 4418) (.l 1875) (.l 3861))) (.n (.n (.l 5204) (.l 1724) (.l 2763)) (.n (.l 3497) (.l 1199) (.l 6603)) (.n (.l 8104) (.l 1134) (.l 7525))))
private def kl9_3m_c4_2 : KLTree :=
  .n (.n (.n (.n (.l 5512) (.l 2285) (.l 3674)) (.n (.l 3213) (.l 3068) (.l 4404)) (.n (.l 7929) (.l 1199) (.l 6617))) (.n (.n (.l 3395) (.l 1629) (.l 1969)) (.n (.l 4637) (.l 1812) (.l 4748)) (.n (.l 5020) (.l 1123) (.l 3505))) (.n (.n (.l 6139) (.l 3166) (.l 3027)) (.n (.l 3311) (.l 1522) (.l 5978)) (.n (.l 4130) (.l 1381) (.l 7135)))) (.n (.n (.n (.l 4461) (.l 2249) (.l 2556)) (.n (.l 3137) (.l 2792) (.l 4177)) (.n (.l 6351) (.l 1294) (.l 11599))) (.n (.n (.l 3955) (.l 1599) (.l 2460)) (.n (.l 4057) (.l 1488) (.l 7366)) (.n (.l 5483) (.l 1436) (.l 3779))) (.n (.n (.l 5417) (.l 1789) (.l 3355)) (.n (.l 3131) (.l 1194) (.l 10138)) (.n (.l 6607) (.l 1423) (.l 7192)))) (.n (.n (.n (.l 5925) (.l 2851) (.l 2832)) (.n (.l 4134) (.l 1885) (.l 4349)) (.n (.l 11433) (.l 1116) (.l 8127))) (.n (.n (.l 3356) (.l 1862) (.l 3218)) (.n (.l 3613) (.l 1700) (.l 6980)) (.n (.l 6353) (.l 1501) (.l 3898))) (.n (.n (.l 4768) (.l 2013) (.l 2370)) (.n (.l 3478) (.l 1219) (.l 10408)) (.n (.l 6791) (.l 1321) (.l 8907))))
private def kl9_3m_c4_3 : KLTree :=
  .n (.n (.n (.n (.l 5006) (.l 2429) (.l 3327)) (.n (.l 3214) (.l 1664) (.l 4411)) (.n (.l 5876) (.l 1392) (.l 5932))) (.n (.n (.l 4485) (.l 1601) (.l 2043)) (.n (.l 4383) (.l 1631) (.l 4606)) (.n (.l 5368) (.l 1219) (.l 2776))) (.n (.n (.l 4402) (.l 2326) (.l 3313)) (.n (.l 3433) (.l 1258) (.l 6671)) (.n (.l 4652) (.l 1475) (.l 4398)))) (.n (.n (.n (.l 3596) (.l 2473) (.l 4422)) (.n (.l 3489) (.l 2036) (.l 4442)) (.n (.l 6022) (.l 1801) (.l 7730))) (.n (.n (.l 2980) (.l 2015) (.l 2276)) (.n (.l 2954) (.l 1813) (.l 5844)) (.n (.l 4019) (.l 1596) (.l 3576))) (.n (.n (.l 7656) (.l 1677) (.l 4293)) (.n (.l 2780) (.l 1548) (.l 7739)) (.n (.l 5936) (.l 1202) (.l 14477)))) (.n (.n (.n (.l 4133) (.l 2695) (.l 2545)) (.n (.l 3294) (.l 1645) (.l 5288)) (.n (.l 9373) (.l 1336) (.l 8785))) (.n (.n (.l 3130) (.l 1805) (.l 2637)) (.n (.l 3247) (.l 1399) (.l 7562)) (.n (.l 4910) (.l 1097) (.l 4638))) (.n (.n (.l 4801) (.l 2212) (.l 2537)) (.n (.l 3928) (.l 1171) (.l 8168)) (.n (.l 5596) (.l 1141) (.l 9254))))
private def kl9_3m_c4_4 : KLTree :=
  .n (.n (.n (.n (.l 4735) (.l 2754) (.l 3860)) (.n (.l 3415) (.l 2055) (.l 5020)) (.n (.l 8714) (.l 1330) (.l 5723))) (.n (.n (.l 3588) (.l 1930) (.l 1933)) (.n (.l 5319) (.l 1856) (.l 4792)) (.n (.l 4463) (.l 1480) (.l 4197))) (.n (.n (.l 5938) (.l 2721) (.l 2902)) (.n (.l 3709) (.l 1272) (.l 8173)) (.n (.l 4305) (.l 1487) (.l 5040)))) (.n (.n (.n (.l 3804) (.l 2514) (.l 3070)) (.n (.l 3984) (.l 2509) (.l 4746)) (.n (.l 6950) (.l 1477) (.l 13048))) (.n (.n (.l 3373) (.l 2318) (.l 2508)) (.n (.l 3785) (.l 1841) (.l 6668)) (.n (.l 5035) (.l 1553) (.l 4505))) (.n (.n (.l 5372) (.l 1928) (.l 2736)) (.n (.l 2669) (.l 1186) (.l 7545)) (.n (.l 5330) (.l 1065) (.l 7632)))) (.n (.n (.n (.l 4167) (.l 3404) (.l 2647)) (.n (.l 4206) (.l 1792) (.l 5032)) (.n (.l 9868) (.l 1293) (.l 5836))) (.n (.n (.l 3406) (.l 1717) (.l 2560)) (.n (.l 3380) (.l 1243) (.l 5952)) (.n (.l 5384) (.l 1543) (.l 4492))) (.n (.n (.l 4273) (.l 1832) (.l 3081)) (.n (.l 3329) (.l 1217) (.l 5676)) (.n (.l 7686) (.l 1646) (.l 5656))))
private def kl9_3m_c4_5 : KLTree :=
  .n (.n (.n (.n (.l 4750) (.l 2985) (.l 3620)) (.n (.l 3230) (.l 2311) (.l 4681)) (.n (.l 7591) (.l 1227) (.l 5612))) (.n (.n (.l 3293) (.l 1746) (.l 2882)) (.n (.l 4437) (.l 2631) (.l 4346)) (.n (.l 4965) (.l 1176) (.l 3237))) (.n (.n (.l 5699) (.l 2906) (.l 2963)) (.n (.l 3665) (.l 1394) (.l 5277)) (.n (.l 5128) (.l 1419) (.l 4858)))) (.n (.n (.n (.l 3790) (.l 2566) (.l 2667)) (.n (.l 3747) (.l 2571) (.l 3931)) (.n (.l 6824) (.l 1274) (.l 9376))) (.n (.n (.l 4349) (.l 1886) (.l 2319)) (.n (.l 3653) (.l 1831) (.l 5782)) (.n (.l 4323) (.l 1748) (.l 3640))) (.n (.n (.l 5444) (.l 1661) (.l 2881)) (.n (.l 3218) (.l 1329) (.l 11686)) (.n (.l 6508) (.l 1057) (.l 9573)))) (.n (.n (.n (.l 5828) (.l 3240) (.l 2824)) (.n (.l 3004) (.l 1503) (.l 4300)) (.n (.l 7630) (.l 1204) (.l 8813))) (.n (.n (.l 3447) (.l 1983) (.l 2208)) (.n (.l 2952) (.l 1493) (.l 6830)) (.n (.l 5669) (.l 1485) (.l 3682))) (.n (.n (.l 5635) (.l 2150) (.l 2384)) (.n (.l 3104) (.l 1467) (.l 7428)) (.n (.l 5575) (.l 1186) (.l 11630))))
private def kl9_3m_c4_6 : KLTree :=
  .n (.n (.n (.n (.l 5499) (.l 2227) (.l 3900)) (.n (.l 3321) (.l 1691) (.l 4587)) (.n (.l 5775) (.l 1450) (.l 5972))) (.n (.n (.l 4875) (.l 1513) (.l 2108)) (.n (.l 3769) (.l 1796) (.l 4966)) (.n (.l 5354) (.l 1258) (.l 2771))) (.n (.n (.l 4219) (.l 2395) (.l 3262)) (.n (.l 3223) (.l 1165) (.l 6005)) (.n (.l 4571) (.l 1675) (.l 5130)))) (.n (.n (.n (.l 3602) (.l 2283) (.l 4189)) (.n (.l 3454) (.l 2800) (.l 4943)) (.n (.l 5308) (.l 1447) (.l 9520))) (.n (.n (.l 3058) (.l 2047) (.l 2420)) (.n (.l 2984) (.l 1678) (.l 5334)) (.n (.l 4063) (.l 2374) (.l 4133))) (.n (.n (.l 6815) (.l 1635) (.l 3473)) (.n (.l 3065) (.l 1337) (.l 8419)) (.n (.l 6130) (.l 1072) (.l 13591)))) (.n (.n (.n (.l 5037) (.l 3974) (.l 3546)) (.n (.l 3443) (.l 2486) (.l 5069)) (.n (.l 14088) (.l 1151) (.l 7194))) (.n (.n (.l 3304) (.l 1917) (.l 2603)) (.n (.l 3354) (.l 1337) (.l 7552)) (.n (.l 4520) (.l 1338) (.l 3984))) (.n (.n (.l 4829) (.l 2918) (.l 3249)) (.n (.l 3357) (.l 1124) (.l 6614)) (.n (.l 6400) (.l 1492) (.l 9761))))
private def kl9_3m_c4_7 : KLTree :=
  .n (.n (.n (.n (.l 4562) (.l 2928) (.l 4882)) (.n (.l 3452) (.l 1838) (.l 5220)) (.n (.l 8279) (.l 1192) (.l 6414))) (.n (.n (.l 3125) (.l 1650) (.l 2067)) (.n (.l 4971) (.l 2018) (.l 4671)) (.n (.l 4909) (.l 1189) (.l 3694))) (.n (.n (.l 5973) (.l 3307) (.l 2315)) (.n (.l 4254) (.l 1220) (.l 6860)) (.n (.l 4051) (.l 1257) (.l 5933)))) (.n (.n (.n (.l 3450) (.l 2174) (.l 2834)) (.n (.l 3937) (.l 2030) (.l 4540)) (.n (.l 5980) (.l 1430) (.l 7309))) (.n (.n (.l 3930) (.l 2277) (.l 2486)) (.n (.l 5003) (.l 1878) (.l 5961)) (.n (.l 5780) (.l 1426) (.l 4834))) (.n (.n (.l 7787) (.l 1610) (.l 3741)) (.n (.l 2821) (.l 1155) (.l 9625)) (.n (.l 4601) (.l 1026) (.l 7279)))) (.n (.n (.n (.l 4797) (.l 3405) (.l 2675)) (.n (.l 3659) (.l 1842) (.l 5773)) (.n (.l 7550) (.l 1325) (.l 5691))) (.n (.n (.l 3201) (.l 1586) (.l 2436)) (.n (.l 4113) (.l 1523) (.l 7747)) (.n (.l 6001) (.l 1562) (.l 3874))) (.n (.n (.l 4511) (.l 2213) (.l 2964)) (.n (.l 3026) (.l 1227) (.l 6106)) (.n (.l 9033) (.l 1360) (.l 6387))))
private def kl9_3m_c4_8 : KLTree :=
  .n (.n (.n (.n (.l 5062) (.l 2770) (.l 3652)) (.n (.l 3089) (.l 2163) (.l 4558)) (.n (.l 6098) (.l 1250) (.l 5110))) (.n (.n (.l 3178) (.l 1529) (.l 2204)) (.n (.l 5642) (.l 2503) (.l 5292)) (.n (.l 5568) (.l 1135) (.l 3346))) (.n (.n (.l 8186) (.l 2109) (.l 3066)) (.n (.l 3774) (.l 1851) (.l 5542)) (.n (.l 4358) (.l 1199) (.l 4992)))) (.n (.n (.n (.l 4117) (.l 1919) (.l 2742)) (.n (.l 3200) (.l 2935) (.l 4330)) (.n (.l 6786) (.l 1302) (.l 14039))) (.n (.n (.l 3310) (.l 1740) (.l 2328)) (.n (.l 3512) (.l 1671) (.l 7777)) (.n (.l 4348) (.l 2090) (.l 3878))) (.n (.n (.l 4933) (.l 1612) (.l 2669)) (.n (.l 2956) (.l 1580) (.l 9414)) (.n (.l 6194) (.l 1109) (.l 11074)))) (.n (.n (.n (.l 4835) (.l 2835) (.l 3026)) (.n (.l 3529) (.l 1704) (.l 4079)) (.n (.l 7903) (.l 1107) (.l 8682))) (.n (.n (.l 3575) (.l 2032) (.l 2548)) (.n (.l 2998) (.l 1488) (.l 7177)) (.n (.l 8573) (.l 1347) (.l 3603))) (.n (.n (.l 5069) (.l 2268) (.l 2871)) (.n (.l 3144) (.l 1224) (.l 7318)) (.n (.l 8448) (.l 1223) (.l 14531))))
private def kl9_3m_c4_9 : KLTree :=
  .n (.n (.n (.n (.l 4731) (.l 2303) (.l 3255)) (.n (.l 3323) (.l 1643) (.l 4244)) (.n (.l 5908) (.l 1279) (.l 6154))) (.n (.n (.l 4062) (.l 1623) (.l 2327)) (.n (.l 3520) (.l 1701) (.l 6554)) (.n (.l 4853) (.l 1489) (.l 2922))) (.n (.n (.l 4269) (.l 2517) (.l 3651)) (.n (.l 3684) (.l 1358) (.l 6284)) (.n (.l 4744) (.l 1730) (.l 3986)))) (.n (.n (.n (.l 3677) (.l 2379) (.l 3794)) (.n (.l 3339) (.l 2623) (.l 4353)) (.n (.l 6001) (.l 1596) (.l 7733))) (.n (.n (.l 3283) (.l 1605) (.l 2507)) (.n (.l 3290) (.l 1863) (.l 5191)) (.n (.l 4129) (.l 2032) (.l 5567))) (.n (.n (.l 7451) (.l 1594) (.l 4044)) (.n (.l 2941) (.l 1384) (.l 6756)) (.n (.l 6601) (.l 1251) (.l 11426)))) (.n (.n (.n (.l 4831) (.l 3401) (.l 3053)) (.n (.l 3453) (.l 1736) (.l 4048)) (.n (.l 12036) (.l 1091) (.l 6173))) (.n (.n (.l 3332) (.l 1730) (.l 3724)) (.n (.l 3824) (.l 1383) (.l 9033)) (.n (.l 4268) (.l 1084) (.l 4327))) (.n (.n (.l 4645) (.l 2846) (.l 2638)) (.n (.l 3814) (.l 1123) (.l 7961)) (.n (.l 7517) (.l 1379) (.l 14538))))
private def kl9_3m_c4_10 : KLTree :=
  .n (.n (.n (.n (.l 3970) (.l 3957) (.l 5128)) (.n (.l 3237) (.l 2229) (.l 4665)) (.n (.l 8812) (.l 1332) (.l 6567))) (.n (.n (.l 4035) (.l 1669) (.l 2073)) (.n (.l 3833) (.l 1573) (.l 4398)) (.n (.l 4518) (.l 1289) (.l 3489))) (.n (.n (.l 5416) (.l 2541) (.l 2709)) (.n (.l 4947) (.l 1327) (.l 6314)) (.n (.l 4774) (.l 1501) (.l 5314)))) (.n (.n (.n (.l 3436) (.l 3097) (.l 4077)) (.n (.l 3236) (.l 2122) (.l 4352)) (.n (.l 6576) (.l 1152) (.l 8476))) (.n (.n (.l 3186) (.l 2065) (.l 2678)) (.n (.l 3952) (.l 2087) (.l 6001)) (.n (.l 4656) (.l 1485) (.l 6392))) (.n (.n (.l 6404) (.l 1660) (.l 2999)) (.n (.l 3796) (.l 1152) (.l 10698)) (.n (.l 4896) (.l 1118) (.l 7653)))) (.n (.n (.n (.l 5306) (.l 4206) (.l 2683)) (.n (.l 4604) (.l 2022) (.l 6498)) (.n (.l 7609) (.l 1177) (.l 6120))) (.n (.n (.l 3251) (.l 2059) (.l 2886)) (.n (.l 3114) (.l 1204) (.l 7951)) (.n (.l 4639) (.l 1871) (.l 3403))) (.n (.n (.l 5029) (.l 1782) (.l 2843)) (.n (.l 3468) (.l 1334) (.l 5364)) (.n (.l 10278) (.l 1181) (.l 7179))))
private def kl9_3m_c4_11 : KLTree :=
  .n (.n (.n (.n (.l 5164) (.l 2590) (.l 3313)) (.n (.l 2979) (.l 2369) (.l 4932)) (.n (.l 9620) (.l 1389) (.l 5493))) (.n (.n (.l 3092) (.l 1869) (.l 2403)) (.n (.l 6012) (.l 1897) (.l 5414)) (.n (.l 4970) (.l 1315) (.l 3272))) (.n (.n (.l 5095) (.l 2615) (.l 3147)) (.n (.l 3229) (.l 1370) (.l 6984)) (.n (.l 4097) (.l 1289) (.l 6156)))) (.n (.n (.n (.l 4536) (.l 2122) (.l 2579)) (.n (.l 3321) (.l 3942) (.l 3928)) (.n (.l 5863) (.l 1168) (.l 11708))) (.n (.n (.l 3610) (.l 1535) (.l 2092)) (.n (.l 4006) (.l 1534) (.l 6018)) (.n (.l 5474) (.l 1461) (.l 3765))) (.n (.n (.l 5031) (.l 2012) (.l 3504)) (.n (.l 3515) (.l 1171) (.l 9893)) (.n (.l 5371) (.l 1112) (.l 7344)))) (.n (.n (.n (.l 7022) (.l 2680) (.l 2540)) (.n (.l 3688) (.l 1658) (.l 4883)) (.n (.l 9761) (.l 1170) (.l 9072))) (.n (.n (.l 3253) (.l 1871) (.l 2696)) (.n (.l 3376) (.l 1543) (.l 6433)) (.n (.l 5486) (.l 1691) (.l 4135))) (.n (.n (.l 4485) (.l 2201) (.l 2571)) (.n (.l 3525) (.l 1182) (.l 11054)) (.n (.l 6348) (.l 1393) (.l 8239))))
private def kl9_3m_c4_12 : KLTree :=
  .n (.n (.n (.n (.l 4760) (.l 2425) (.l 3940)) (.n (.l 3126) (.l 1706) (.l 4078)) (.n (.l 6482) (.l 1308) (.l 5947))) (.n (.n (.l 4506) (.l 1621) (.l 2236)) (.n (.l 4239) (.l 1620) (.l 4569)) (.n (.l 4619) (.l 1242) (.l 2994))) (.n (.n (.l 4441) (.l 2444) (.l 3832)) (.n (.l 3046) (.l 1440) (.l 7106)) (.n (.l 4653) (.l 1327) (.l 4296)))) (.n (.n (.n (.l 4013) (.l 2821) (.l 3599)) (.n (.l 3714) (.l 2194) (.l 4541)) (.n (.l 5839) (.l 1577) (.l 7145))) (.n (.n (.l 3224) (.l 1683) (.l 2141)) (.n (.l 2892) (.l 1655) (.l 5528)) (.n (.l 4271) (.l 1712) (.l 3743))) (.n (.n (.l 7170) (.l 1730) (.l 3960)) (.n (.l 2814) (.l 1565) (.l 8753)) (.n (.l 7015) (.l 1269) (.l 17426)))) (.n (.n (.n (.l 4351) (.l 2688) (.l 2755)) (.n (.l 3517) (.l 1922) (.l 4723)) (.n (.l 9880) (.l 1331) (.l 8582))) (.n (.n (.l 2953) (.l 1831) (.l 3186)) (.n (.l 3254) (.l 1524) (.l 7067)) (.n (.l 4529) (.l 1043) (.l 4068))) (.n (.n (.l 5673) (.l 2329) (.l 3183)) (.n (.l 3938) (.l 1310) (.l 7839)) (.n (.l 6209) (.l 1239) (.l 14011))))
private def kl9_3m_c4_13 : KLTree :=
  .n (.n (.n (.n (.l 4665) (.l 2976) (.l 4124)) (.n (.l 3825) (.l 2049) (.l 4715)) (.n (.l 10381) (.l 1203) (.l 5332))) (.n (.n (.l 3356) (.l 2475) (.l 1992)) (.n (.l 4304) (.l 1937) (.l 4631)) (.n (.l 4625) (.l 1469) (.l 3469))) (.n (.n (.l 5821) (.l 3302) (.l 2961)) (.n (.l 3937) (.l 1407) (.l 9762)) (.n (.l 4422) (.l 1384) (.l 4868)))) (.n (.n (.n (.l 3205) (.l 2122) (.l 3437)) (.n (.l 3508) (.l 2036) (.l 4145)) (.n (.l 6600) (.l 1676) (.l 9204))) (.n (.n (.l 3254) (.l 2371) (.l 2389)) (.n (.l 4638) (.l 1780) (.l 5784)) (.n (.l 4480) (.l 1379) (.l 4288))) (.n (.n (.l 5434) (.l 1807) (.l 2840)) (.n (.l 2988) (.l 1136) (.l 8036)) (.n (.l 5603) (.l 1142) (.l 7109)))) (.n (.n (.n (.l 4142) (.l 4927) (.l 2568)) (.n (.l 4805) (.l 1993) (.l 4572)) (.n (.l 7470) (.l 1276) (.l 7269))) (.n (.n (.l 3461) (.l 1766) (.l 2644)) (.n (.l 3554) (.l 1232) (.l 5879)) (.n (.l 5378) (.l 1431) (.l 4624))) (.n (.n (.l 4677) (.l 1881) (.l 3524)) (.n (.l 3066) (.l 1205) (.l 5856)) (.n (.l 7138) (.l 1287) (.l 5269))))
private def kl9_3m_c4_14 : KLTree :=
  .n (.n (.n (.n (.l 4837) (.l 2811) (.l 3465)) (.n (.l 2874) (.l 2327) (.l 4581)) (.n (.l 8097) (.l 1169) (.l 5734))) (.n (.n (.l 3369) (.l 1911) (.l 2639)) (.n (.l 4258) (.l 2083) (.l 4320)) (.n (.l 5497) (.l 1268) (.l 3546))) (.n (.n (.l 5445) (.l 2658) (.l 3125)) (.n (.l 4093) (.l 1591) (.l 5379)) (.n (.l 4475) (.l 1363) (.l 6836)))) (.n (.n (.n (.l 4568) (.l 2420) (.l 2616)) (.n (.l 3374) (.l 2487) (.l 4002)) (.n (.l 7497) (.l 1273) (.l 8708))) (.n (.n (.l 4132) (.l 1788) (.l 2370)) (.n (.l 3635) (.l 1870) (.l 6354)) (.n (.l 4813) (.l 1851) (.l 4302))) (.n (.n (.l 5664) (.l 1673) (.l 3016)) (.n (.l 3207) (.l 1214) (.l 12823)) (.n (.l 6548) (.l 1090) (.l 7857)))) (.n (.n (.n (.l 5303) (.l 3260) (.l 2808)) (.n (.l 3096) (.l 1611) (.l 4801)) (.n (.l 7193) (.l 1169) (.l 10618))) (.n (.n (.l 4368) (.l 1796) (.l 2279)) (.n (.l 3112) (.l 1314) (.l 6477)) (.n (.l 5678) (.l 1373) (.l 3666))) (.n (.n (.l 4391) (.l 2368) (.l 2437)) (.n (.l 2881) (.l 1387) (.l 8743)) (.n (.l 5666) (.l 1178) (.l 14099))))
private def kl9_3m_c4_15 : KLTree :=
  .n (.n (.n (.n (.l 5061) (.l 2132) (.l 5275)) (.n (.l 3565) (.l 1603) (.l 4055)) (.n (.l 5666) (.l 1291) (.l 5902))) (.n (.n (.l 4381) (.l 1596) (.l 2217)) (.n (.l 3942) (.l 2001) (.l 5216)) (.n (.l 4818) (.l 1280) (.l 2938))) (.n (.n (.l 4256) (.l 2444) (.l 3139)) (.n (.l 3970) (.l 1252) (.l 6246)) (.n (.l 4215) (.l 1709) (.l 4697)))) (.n (.n (.n (.l 3732) (.l 2289) (.l 3871)) (.n (.l 3431) (.l 2648) (.l 5578)) (.n (.l 5242) (.l 1404) (.l 7907))) (.n (.n (.l 3278) (.l 2523) (.l 2570)) (.n (.l 2929) (.l 2012) (.l 4950)) (.n (.l 3989) (.l 2156) (.l 4833))) (.n (.n (.l 7935) (.l 1619) (.l 3319)) (.n (.l 3015) (.l 1290) (.l 8273)) (.n (.l 5902) (.l 1069) (.l 9766)))) (.n (.n (.n (.l 4206) (.l 2906) (.l 3287)) (.n (.l 3277) (.l 2072) (.l 5258)) (.n (.l 11563) (.l 1350) (.l 7408))) (.n (.n (.l 3125) (.l 1775) (.l 2847)) (.n (.l 3365) (.l 1405) (.l 8667)) (.n (.l 4478) (.l 1089) (.l 4434))) (.n (.n (.l 5031) (.l 2451) (.l 2768)) (.n (.l 3045) (.l 1268) (.l 6490)) (.n (.l 6543) (.l 1416) (.l 9836))))
private def kl9_3m_c4_16 : KLTree :=
  .n (.n (.n (.n (.l 4323) (.l 3710) (.l 5658)) (.n (.l 3116) (.l 1900) (.l 5639)) (.n (.l 7349) (.l 1228) (.l 8141))) (.n (.n (.l 3167) (.l 1840) (.l 2008)) (.n (.l 4847) (.l 2052) (.l 4598)) (.n (.l 5047) (.l 1193) (.l 3995))) (.n (.n (.l 5483) (.l 3653) (.l 2384)) (.n (.l 3748) (.l 1152) (.l 5961)) (.n (.l 4873) (.l 1207) (.l 4604)))) (.n (.n (.n (.l 3184) (.l 2056) (.l 2667)) (.n (.l 3550) (.l 1841) (.l 4653)) (.n (.l 5953) (.l 1465) (.l 6952))) (.n (.n (.l 3985) (.l 2024) (.l 2307)) (.n (.l 4398) (.l 1809) (.l 6686)) (.n (.l 5150) (.l 1620) (.l 4267))) (.n (.n (.l 8191) (.l 1629) (.l 3635)) (.n (.l 3303) (.l 1136) (.l 10804)) (.n (.l 5252) (.l 1034) (.l 7114)))) (.n (.n (.n (.l 4953) (.l 3309) (.l 2680)) (.n (.l 4037) (.l 1923) (.l 7012)) (.n (.l 8171) (.l 1387) (.l 6178))) (.n (.n (.l 3475) (.l 1636) (.l 2576)) (.n (.l 3949) (.l 1306) (.l 7000)) (.n (.l 5331) (.l 1591) (.l 3715))) (.n (.n (.l 4612) (.l 2147) (.l 3275)) (.n (.l 3124) (.l 1233) (.l 5454)) (.n (.l 7261) (.l 1156) (.l 7512))))
private def kl9_3m_c4_17 : KLTree :=
  .n (.n (.n (.n (.l 4405) (.l 2656) (.l 3232)) (.n (.l 2981) (.l 2212) (.l 4433)) (.n (.l 6671) (.l 1225) (.l 5250))) (.n (.n (.l 3395) (.l 1862) (.l 2053)) (.n (.l 5473) (.l 2141) (.l 4774)) (.n (.l 6003) (.l 1113) (.l 3095))) (.n (.n (.l 5924) (.l 2063) (.l 2538)) (.n (.l 3969) (.l 1841) (.l 7132)) (.n (.l 4434) (.l 1349) (.l 4915)))) (.n (.n (.n (.l 3844) (.l 2119) (.l 3293)) (.n (.l 3382) (.l 2962) (.l 4439)) (.n (.l 6709) (.l 1201) (.l 12474))) (.n (.n (.l 3706) (.l 1679) (.l 2334)) (.n (.l 3297) (.l 1727) (.l 7783)) (.n (.l 4675) (.l 1911) (.l 3533))) (.n (.n (.l 6697) (.l 1695) (.l 2771)) (.n (.l 3134) (.l 1406) (.l 11685)) (.n (.l 5997) (.l 1289) (.l 11224)))) (.n (.n (.n (.l 5465) (.l 3113) (.l 2884)) (.n (.l 3943) (.l 1640) (.l 4240)) (.n (.l 9377) (.l 1130) (.l 8274))) (.n (.n (.l 3079) (.l 2723) (.l 2825)) (.n (.l 3048) (.l 1524) (.l 6693)) (.n (.l 6186) (.l 1254) (.l 3844))) (.n (.n (.l 4839) (.l 2419) (.l 2652)) (.n (.l 3169) (.l 1153) (.l 7828)) (.n (.l 7525) (.l 1303) (.l 10297))))
private def kl9_3m_c4_18 : KLTree :=
  .n (.n (.n (.n (.l 4912) (.l 2138) (.l 3157)) (.n (.l 3050) (.l 1592) (.l 4165)) (.n (.l 6206) (.l 1420) (.l 5678))) (.n (.n (.l 3799) (.l 1687) (.l 2190)) (.n (.l 4145) (.l 1787) (.l 6063)) (.n (.l 5262) (.l 1252) (.l 3002))) (.n (.n (.l 4283) (.l 2268) (.l 3305)) (.n (.l 3393) (.l 1559) (.l 6189)) (.n (.l 5146) (.l 1570) (.l 4050)))) (.n (.n (.n (.l 3761) (.l 2322) (.l 3457)) (.n (.l 3660) (.l 2381) (.l 4165)) (.n (.l 5426) (.l 1692) (.l 9103))) (.n (.n (.l 3164) (.l 1644) (.l 2267)) (.n (.l 3040) (.l 1855) (.l 5373)) (.n (.l 4617) (.l 1750) (.l 4780))) (.n (.n (.l 9359) (.l 1577) (.l 3417)) (.n (.l 2841) (.l 1396) (.l 7614)) (.n (.l 7872) (.l 1166) (.l 9127)))) (.n (.n (.n (.l 4585) (.l 3426) (.l 2729)) (.n (.l 3106) (.l 1609) (.l 3934)) (.n (.l 9083) (.l 1163) (.l 7021))) (.n (.n (.l 3348) (.l 1903) (.l 2860)) (.n (.l 3566) (.l 1334) (.l 9052)) (.n (.l 4203) (.l 1101) (.l 5113))) (.n (.n (.l 4782) (.l 2527) (.l 2739)) (.n (.l 4269) (.l 1113) (.l 8871)) (.n (.l 6871) (.l 1525) (.l 17649))))
private def kl9_3m_c4_19 : KLTree :=
  .n (.n (.n (.n (.l 3929) (.l 3444) (.l 4081)) (.n (.l 3450) (.l 2080) (.l 4640)) (.n (.l 7198) (.l 1429) (.l 5886))) (.n (.n (.l 4019) (.l 1895) (.l 2234)) (.n (.l 4007) (.l 1753) (.l 4233)) (.n (.l 4582) (.l 1271) (.l 4395))) (.n (.n (.l 4553) (.l 3003) (.l 2923)) (.n (.l 4466) (.l 1176) (.l 6269)) (.n (.l 6457) (.l 1436) (.l 5382)))) (.n (.n (.n (.l 3316) (.l 2898) (.l 3448)) (.n (.l 3140) (.l 2339) (.l 4900)) (.n (.l 6221) (.l 1149) (.l 9742))) (.n (.n (.l 3175) (.l 2052) (.l 2363)) (.n (.l 4118) (.l 1864) (.l 6237)) (.n (.l 4627) (.l 1465) (.l 5478))) (.n (.n (.l 6187) (.l 1685) (.l 3320)) (.n (.l 3233) (.l 1240) (.l 13203)) (.n (.l 4890) (.l 1117) (.l 6891)))) (.n (.n (.n (.l 6211) (.l 4198) (.l 3326)) (.n (.l 4611) (.l 1824) (.l 5655)) (.n (.l 6742) (.l 1412) (.l 5742))) (.n (.n (.l 3248) (.l 1747) (.l 3041)) (.n (.l 3595) (.l 1238) (.l 7773)) (.n (.l 4460) (.l 1678) (.l 3990))) (.n (.n (.l 4887) (.l 1711) (.l 3043)) (.n (.l 4392) (.l 1160) (.l 5566)) (.n (.l 8877) (.l 1208) (.l 6422))))
private def kl9_3m_c4_20 : KLTree :=
  .n (.n (.n (.n (.l 4736) (.l 2386) (.l 3201)) (.n (.l 3172) (.l 2536) (.l 4850)) (.n (.l 7966) (.l 1187) (.l 5510))) (.n (.n (.l 3123) (.l 1967) (.l 2579)) (.n (.l 5422) (.l 1800) (.l 4530)) (.n (.l 5088) (.l 1238) (.l 3276))) (.n (.n (.l 6169) (.l 3062) (.l 2772)) (.n (.l 3121) (.l 1429) (.l 6035)) (.n (.l 4241) (.l 1275) (.l 5946)))) (.n (.n (.n (.l 3948) (.l 2164) (.l 2744)) (.n (.l 3273) (.l 3636) (.l 3938)) (.n (.l 6027) (.l 1296) (.l 9531))) (.n (.n (.l 3603) (.l 1671) (.l 2115)) (.n (.l 4942) (.l 1461) (.l 5836)) (.n (.l 4660) (.l 1453) (.l 3589))) (.n (.n (.l 5336) (.l 1864) (.l 3191)) (.n (.l 3135) (.l 1270) (.l 9426)) (.n (.l 6321) (.l 1134) (.l 8333)))) (.n (.n (.n (.l 7021) (.l 3229) (.l 2704)) (.n (.l 3427) (.l 1950) (.l 4566)) (.n (.l 10158) (.l 1204) (.l 7580))) (.n (.n (.l 3215) (.l 1881) (.l 2836)) (.n (.l 3138) (.l 1672) (.l 6085)) (.n (.l 6548) (.l 1520) (.l 4812))) (.n (.n (.l 4567) (.l 2476) (.l 2477)) (.n (.l 3245) (.l 1258) (.l 8586)) (.n (.l 7755) (.l 1303) (.l 6793))))
private def kl9_3m_c4_21 : KLTree :=
  .n (.n (.n (.n (.l 4073) (.l 2202) (.l 4009)) (.n (.l 3258) (.l 1650) (.l 3957)) (.n (.l 5492) (.l 1307) (.l 6231))) (.n (.n (.l 3720) (.l 1506) (.l 2046)) (.n (.l 3844) (.l 1549) (.l 4703)) (.n (.l 5337) (.l 1217) (.l 3299))) (.n (.n (.l 4658) (.l 2097) (.l 3558)) (.n (.l 3787) (.l 1344) (.l 6748)) (.n (.l 5339) (.l 1390) (.l 4569)))) (.n (.n (.n (.l 3676) (.l 2604) (.l 3955)) (.n (.l 3828) (.l 2013) (.l 5304)) (.n (.l 6847) (.l 1576) (.l 7009))) (.n (.n (.l 3208) (.l 2018) (.l 2247)) (.n (.l 2983) (.l 1780) (.l 5986)) (.n (.l 4129) (.l 1663) (.l 3614))) (.n (.n (.l 6861) (.l 1921) (.l 3961)) (.n (.l 2740) (.l 1630) (.l 9171)) (.n (.l 6039) (.l 1206) (.l 10958)))) (.n (.n (.n (.l 4441) (.l 2859) (.l 2849)) (.n (.l 3399) (.l 2111) (.l 4959)) (.n (.l 9511) (.l 1245) (.l 8045))) (.n (.n (.l 3169) (.l 2006) (.l 3143)) (.n (.l 3107) (.l 1350) (.l 7918)) (.n (.l 5033) (.l 1118) (.l 4250))) (.n (.n (.l 4956) (.l 2297) (.l 2896)) (.n (.l 4071) (.l 1238) (.l 7279)) (.n (.l 5949) (.l 1258) (.l 10089))))
private def kl9_3m_c4_22 : KLTree :=
  .n (.n (.n (.n (.l 4885) (.l 3102) (.l 4572)) (.n (.l 3832) (.l 2238) (.l 4186)) (.n (.l 10870) (.l 1475) (.l 5982))) (.n (.n (.l 3862) (.l 2166) (.l 2005)) (.n (.l 4665) (.l 1798) (.l 5404)) (.n (.l 4486) (.l 1541) (.l 3350))) (.n (.n (.l 5807) (.l 3385) (.l 2632)) (.n (.l 3657) (.l 1191) (.l 7623)) (.n (.l 4434) (.l 1414) (.l 4896)))) (.n (.n (.n (.l 3529) (.l 2543) (.l 3524)) (.n (.l 4086) (.l 1849) (.l 4058)) (.n (.l 6937) (.l 1322) (.l 9971))) (.n (.n (.l 3548) (.l 3212) (.l 2261)) (.n (.l 3727) (.l 1773) (.l 6754)) (.n (.l 4786) (.l 1319) (.l 5892))) (.n (.n (.l 5578) (.l 1778) (.l 2809)) (.n (.l 2820) (.l 1230) (.l 7570)) (.n (.l 5344) (.l 1102) (.l 7373)))) (.n (.n (.n (.l 4263) (.l 4510) (.l 2495)) (.n (.l 4312) (.l 1740) (.l 5202)) (.n (.l 8646) (.l 1213) (.l 6825))) (.n (.n (.l 3324) (.l 1693) (.l 2477)) (.n (.l 3708) (.l 1287) (.l 5795)) (.n (.l 4816) (.l 1481) (.l 4185))) (.n (.n (.l 4010) (.l 1835) (.l 2983)) (.n (.l 3610) (.l 1218) (.l 5564)) (.n (.l 6751) (.l 1300) (.l 6139))))
private def kl9_3m_c4_23 : KLTree :=
  .n (.n (.n (.n (.l 4280) (.l 3605) (.l 3418)) (.n (.l 3214) (.l 1909) (.l 4446)) (.n (.l 7936) (.l 1244) (.l 7124))) (.n (.n (.l 3146) (.l 2051) (.l 2324)) (.n (.l 4516) (.l 2631) (.l 4350)) (.n (.l 5291) (.l 1265) (.l 3465))) (.n (.n (.l 5135) (.l 2379) (.l 3209)) (.n (.l 3581) (.l 1688) (.l 5331)) (.n (.l 4444) (.l 1141) (.l 5908)))) (.n (.n (.n (.l 3983) (.l 2188) (.l 2594)) (.n (.l 3455) (.l 2687) (.l 4207)) (.n (.l 9414) (.l 1318) (.l 10288))) (.n (.n (.l 3955) (.l 1697) (.l 2143)) (.n (.l 3964) (.l 1748) (.l 5869)) (.n (.l 4287) (.l 1613) (.l 4243))) (.n (.n (.l 5920) (.l 1657) (.l 3099)) (.n (.l 3214) (.l 1219) (.l 14088)) (.n (.l 5738) (.l 1120) (.l 8706)))) (.n (.n (.n (.l 4967) (.l 2799) (.l 2814)) (.n (.l 3087) (.l 1753) (.l 4533)) (.n (.l 7653) (.l 1077) (.l 10150))) (.n (.n (.l 3914) (.l 2060) (.l 2317)) (.n (.l 2913) (.l 1712) (.l 7034)) (.n (.l 5041) (.l 1362) (.l 3906))) (.n (.n (.l 4922) (.l 2454) (.l 2736)) (.n (.l 3165) (.l 1637) (.l 8429)) (.n (.l 5605) (.l 1080) (.l 10861))))
private def kl9_3m_c4_24 : KLTree :=
  .n (.n (.n (.n (.l 5240) (.l 2123) (.l 4603)) (.n (.l 3678) (.l 1595) (.l 4248)) (.n (.l 5944) (.l 1286) (.l 6667))) (.n (.n (.l 4229) (.l 1495) (.l 2078)) (.n (.l 3977) (.l 1576) (.l 4618)) (.n (.l 4830) (.l 1261) (.l 2844))) (.n (.n (.l 4513) (.l 2452) (.l 3648)) (.n (.l 3950) (.l 1187) (.l 6713)) (.n (.l 4338) (.l 1405) (.l 5246)))) (.n (.n (.n (.l 3882) (.l 2231) (.l 5190)) (.n (.l 3870) (.l 3069) (.l 4878)) (.n (.l 5380) (.l 1513) (.l 7622))) (.n (.n (.l 3303) (.l 1998) (.l 2261)) (.n (.l 2831) (.l 1651) (.l 4691)) (.n (.l 4038) (.l 2051) (.l 3612))) (.n (.n (.l 6300) (.l 1661) (.l 3027)) (.n (.l 3142) (.l 1389) (.l 7859)) (.n (.l 6344) (.l 1174) (.l 8915)))) (.n (.n (.n (.l 4793) (.l 3514) (.l 3476)) (.n (.l 3601) (.l 1813) (.l 5766)) (.n (.l 12528) (.l 1143) (.l 8348))) (.n (.n (.l 3108) (.l 1972) (.l 2777)) (.n (.l 3358) (.l 1409) (.l 10254)) (.n (.l 4961) (.l 1139) (.l 5064))) (.n (.n (.l 4786) (.l 2950) (.l 2661)) (.n (.l 3260) (.l 1255) (.l 6042)) (.n (.l 6392) (.l 1600) (.l 9156))))
private def kl9_3m_c4_25 : KLTree :=
  .n (.n (.n (.n (.l 4215) (.l 2697) (.l 4650)) (.n (.l 3546) (.l 1706) (.l 4783)) (.n (.l 8746) (.l 1177) (.l 7765))) (.n (.n (.l 3110) (.l 1734) (.l 2180)) (.n (.l 6717) (.l 2327) (.l 4795)) (.n (.l 4396) (.l 1347) (.l 3585))) (.n (.n (.l 5702) (.l 3326) (.l 2351)) (.n (.l 4471) (.l 1170) (.l 6942)) (.n (.l 4909) (.l 1169) (.l 4984)))) (.n (.n (.n (.l 3307) (.l 2259) (.l 3098)) (.n (.l 3168) (.l 1999) (.l 4265)) (.n (.l 6092) (.l 1284) (.l 7047))) (.n (.n (.l 3446) (.l 2454) (.l 2315)) (.n (.l 4301) (.l 1526) (.l 5893)) (.n (.l 5974) (.l 1440) (.l 4375))) (.n (.n (.l 7471) (.l 2001) (.l 3450)) (.n (.l 3218) (.l 1202) (.l 8759)) (.n (.l 4836) (.l 1027) (.l 6501)))) (.n (.n (.n (.l 5520) (.l 3564) (.l 2857)) (.n (.l 3862) (.l 1857) (.l 7102)) (.n (.l 7928) (.l 1436) (.l 6343))) (.n (.n (.l 3405) (.l 1681) (.l 2600)) (.n (.l 3913) (.l 1323) (.l 7793)) (.n (.l 5463) (.l 1397) (.l 3568))) (.n (.n (.l 4949) (.l 2002) (.l 3654)) (.n (.l 3150) (.l 1246) (.l 5860)) (.n (.l 8483) (.l 1353) (.l 6270))))
private def kl9_3m_c4_26 : KLTree :=
  .n (.n (.n (.n (.l 4479) (.l 2974) (.l 3151)) (.n (.l 2971) (.l 1924) (.l 4697)) (.n (.l 6456) (.l 1295) (.l 5345))) (.n (.n (.l 3510) (.l 1606) (.l 2077)) (.n (.l 6336) (.l 1861) (.l 5122)) (.n (.l 6013) (.l 1092) (.l 3298))) (.n (.n (.l 7407) (.l 2100) (.l 2760)) (.n (.l 3656) (.l 1585) (.l 5933)) (.n (.l 4363) (.l 1480) (.l 4812)))) (.n (.n (.n (.l 4314) (.l 2016) (.l 2805)) (.n (.l 3386) (.l 2361) (.l 4184)) (.n (.l 5680) (.l 1349) (.l 14601))) (.n (.n (.l 3568) (.l 1859) (.l 2514)) (.n (.l 3158) (.l 1579) (.l 6780)) (.n (.l 4928) (.l 2517) (.l 3937))) (.n (.n (.l 5835) (.l 1839) (.l 2835)) (.n (.l 2861) (.l 1291) (.l 11563)) (.n (.l 6626) (.l 1206) (.l 9759)))) (.n (.n (.n (.l 4748) (.l 2971) (.l 3358)) (.n (.l 4018) (.l 1855) (.l 4163)) (.n (.l 10605) (.l 1113) (.l 8094))) (.n (.n (.l 3409) (.l 2253) (.l 2285)) (.n (.l 3048) (.l 1616) (.l 6754)) (.n (.l 7287) (.l 1183) (.l 4151))) (.n (.n (.l 6634) (.l 2483) (.l 2481)) (.n (.l 3251) (.l 1277) (.l 9070)) (.n (.l 6949) (.l 1218) (.l 10990))))
private def kl9_3m_c4_27 : KLTree :=
  .n (.n (.n (.n (.l 4337) (.l 2109) (.l 3203)) (.n (.l 3071) (.l 1615) (.l 4237)) (.n (.l 5627) (.l 1261) (.l 5595))) (.n (.n (.l 3496) (.l 1762) (.l 2207)) (.n (.l 3680) (.l 1673) (.l 5070)) (.n (.l 5117) (.l 1318) (.l 3041))) (.n (.n (.l 4310) (.l 2357) (.l 3267)) (.n (.l 3349) (.l 1436) (.l 6461)) (.n (.l 4673) (.l 1822) (.l 4042)))) (.n (.n (.n (.l 3569) (.l 2300) (.l 3562)) (.n (.l 3366) (.l 2765) (.l 4504)) (.n (.l 6689) (.l 1451) (.l 7986))) (.n (.n (.l 3134) (.l 1589) (.l 2540)) (.n (.l 3571) (.l 2081) (.l 5280)) (.n (.l 4702) (.l 1774) (.l 4399))) (.n (.n (.l 8603) (.l 1537) (.l 3464)) (.n (.l 2820) (.l 1317) (.l 7156)) (.n (.l 7788) (.l 1086) (.l 10677)))) (.n (.n (.n (.l 4464) (.l 4834) (.l 2668)) (.n (.l 3328) (.l 1699) (.l 3953)) (.n (.l 11494) (.l 1262) (.l 6952))) (.n (.n (.l 2999) (.l 1951) (.l 2969)) (.n (.l 3518) (.l 1367) (.l 12092)) (.n (.l 4440) (.l 1159) (.l 4579))) (.n (.n (.l 5038) (.l 2167) (.l 2632)) (.n (.l 3982) (.l 1130) (.l 8874)) (.n (.l 6290) (.l 1393) (.l 11111))))
private def kl9_3m_c4_28 : KLTree :=
  .n (.n (.n (.n (.l 4109) (.l 3158) (.l 4859)) (.n (.l 3268) (.l 2058) (.l 4246)) (.n (.l 7814) (.l 1414) (.l 5271))) (.n (.n (.l 3831) (.l 2011) (.l 2141)) (.n (.l 3847) (.l 1593) (.l 4439)) (.n (.l 4432) (.l 1289) (.l 3809))) (.n (.n (.l 4904) (.l 2822) (.l 2743)) (.n (.l 4861) (.l 1228) (.l 5882)) (.n (.l 5896) (.l 1513) (.l 6710)))) (.n (.n (.n (.l 3454) (.l 2759) (.l 3454)) (.n (.l 3181) (.l 2066) (.l 5497)) (.n (.l 6138) (.l 1150) (.l 9543))) (.n (.n (.l 3410) (.l 2165) (.l 2559)) (.n (.l 3807) (.l 1793) (.l 5275)) (.n (.l 4403) (.l 1410) (.l 5348))) (.n (.n (.l 7378) (.l 1616) (.l 3246)) (.n (.l 3016) (.l 1226) (.l 9226)) (.n (.l 5125) (.l 1177) (.l 7531)))) (.n (.n (.n (.l 5384) (.l 4766) (.l 2874)) (.n (.l 3871) (.l 1868) (.l 5179)) (.n (.l 7714) (.l 1278) (.l 5584))) (.n (.n (.l 3111) (.l 1699) (.l 2758)) (.n (.l 3174) (.l 1225) (.l 6271)) (.n (.l 4242) (.l 2136) (.l 4049))) (.n (.n (.l 5174) (.l 1698) (.l 2927)) (.n (.l 3707) (.l 1150) (.l 7085)) (.n (.l 8825) (.l 1236) (.l 7017))))
private def kl9_3m_c4_29 : KLTree :=
  .n (.n (.n (.n (.l 5553) (.l 2282) (.l 4136)) (.n (.l 3192) (.l 2648) (.l 4586)) (.n (.l 8820) (.l 1150) (.l 6473))) (.n (.n (.l 3255) (.l 1574) (.l 1992)) (.n (.l 4735) (.l 1839) (.l 4394)) (.n (.l 5174) (.l 1217) (.l 3198))) (.n (.n (.l 5534) (.l 2913) (.l 3091)) (.n (.l 3355) (.l 1399) (.l 6249)) (.n (.l 4103) (.l 1295) (.l 6653)))) (.n (.n (.n (.l 4772) (.l 2176) (.l 2577)) (.n (.l 3261) (.l 2993) (.l 4085)) (.n (.l 5803) (.l 1257) (.l 13583))) (.n (.n (.l 3516) (.l 1631) (.l 2252)) (.n (.l 4019) (.l 1533) (.l 7757)) (.n (.l 5456) (.l 1419) (.l 4133))) (.n (.n (.l 5419) (.l 1857) (.l 3158)) (.n (.l 2899) (.l 1338) (.l 8924)) (.n (.l 6300) (.l 1332) (.l 7392)))) (.n (.n (.n (.l 6122) (.l 2614) (.l 2686)) (.n (.l 3817) (.l 1760) (.l 4798)) (.n (.l 12900) (.l 1133) (.l 9072))) (.n (.n (.l 3409) (.l 1832) (.l 2969)) (.n (.l 3858) (.l 1572) (.l 6680)) (.n (.l 6076) (.l 1488) (.l 3884))) (.n (.n (.l 4534) (.l 2033) (.l 2392)) (.n (.l 3505) (.l 1280) (.l 10610)) (.n (.l 7418) (.l 1358) (.l 8251))))
private def kl9_3m_c4_30 : KLTree :=
  .n (.n (.n (.n (.l 5012) (.l 2614) (.l 3524)) (.n (.l 3369) (.l 1740) (.l 4139)) (.n (.l 5648) (.l 1357) (.l 6569))) (.n (.n (.l 4077) (.l 1595) (.l 2022)) (.n (.l 3805) (.l 1727) (.l 4371)) (.n (.l 5207) (.l 1183) (.l 3171))) (.n (.n (.l 4185) (.l 2257) (.l 3251)) (.n (.l 3572) (.l 1243) (.l 6774)) (.n (.l 4297) (.l 1440) (.l 4290)))) (.n (.n (.n (.l 3649) (.l 2502) (.l 4055)) (.n (.l 3418) (.l 2002) (.l 4227)) (.n (.l 5905) (.l 1842) (.l 7786))) (.n (.n (.l 3082) (.l 2211) (.l 2199)) (.n (.l 3093) (.l 1763) (.l 5650)) (.n (.l 4137) (.l 1733) (.l 3705))) (.n (.n (.l 6599) (.l 1576) (.l 4456)) (.n (.l 2737) (.l 1728) (.l 7729)) (.n (.l 5784) (.l 1258) (.l 11728)))) (.n (.n (.n (.l 4225) (.l 2654) (.l 2715)) (.n (.l 3460) (.l 1589) (.l 5741)) (.n (.l 9087) (.l 1423) (.l 7552))) (.n (.n (.l 3014) (.l 1856) (.l 2647)) (.n (.l 3169) (.l 1380) (.l 7254)) (.n (.l 4634) (.l 1204) (.l 4604))) (.n (.n (.l 4916) (.l 2404) (.l 2650)) (.n (.l 3718) (.l 1225) (.l 7641)) (.n (.l 5770) (.l 1199) (.l 9576))))
private def kl9_3m_c4_31 : KLTree :=
  .n (.n (.n (.n (.l 5547) (.l 2905) (.l 4160)) (.n (.l 3536) (.l 2015) (.l 4456)) (.n (.l 8427) (.l 1225) (.l 6014))) (.n (.n (.l 3534) (.l 1876) (.l 2104)) (.n (.l 5022) (.l 1919) (.l 4499)) (.n (.l 4231) (.l 1743) (.l 4091))) (.n (.n (.l 5493) (.l 2696) (.l 3000)) (.n (.l 4071) (.l 1277) (.l 8685)) (.n (.l 4564) (.l 1377) (.l 5484)))) (.n (.n (.n (.l 4064) (.l 2235) (.l 3492)) (.n (.l 3773) (.l 2241) (.l 4496)) (.n (.l 6572) (.l 1332) (.l 10833))) (.n (.n (.l 3096) (.l 2366) (.l 2423)) (.n (.l 4168) (.l 1773) (.l 5541)) (.n (.l 5366) (.l 1418) (.l 5364))) (.n (.n (.l 5434) (.l 1949) (.l 2775)) (.n (.l 2869) (.l 1283) (.l 7327)) (.n (.l 5905) (.l 1074) (.l 7926)))) (.n (.n (.n (.l 4252) (.l 3484) (.l 2509)) (.n (.l 4147) (.l 1823) (.l 4932)) (.n (.l 9008) (.l 1326) (.l 5940))) (.n (.n (.l 3274) (.l 1854) (.l 2388)) (.n (.l 3441) (.l 1204) (.l 6352)) (.n (.l 5087) (.l 1532) (.l 4874))) (.n (.n (.l 4132) (.l 1965) (.l 3365)) (.n (.l 3628) (.l 1164) (.l 6075)) (.n (.l 7531) (.l 1421) (.l 5619))))
private def kl9_3m_c4_32 : KLTree :=
  .n (.n (.n (.n (.l 4377) (.l 3001) (.l 3625)) (.n (.l 3084) (.l 2520) (.l 4724)) (.n (.l 7391) (.l 1216) (.l 6210))) (.n (.n (.l 3276) (.l 1769) (.l 2611)) (.n (.l 5017) (.l 2485) (.l 4494)) (.n (.l 4772) (.l 1182) (.l 3094))) (.n (.n (.l 5773) (.l 2705) (.l 2782)) (.n (.l 4038) (.l 1367) (.l 5601)) (.n (.l 5130) (.l 1358) (.l 4931)))) (.n (.n (.n (.l 3887) (.l 2821) (.l 2833)) (.n (.l 3336) (.l 2340) (.l 3811)) (.n (.l 7362) (.l 1300) (.l 11354))) (.n (.n (.l 3867) (.l 1891) (.l 2284)) (.n (.l 3968) (.l 1905) (.l 6116)) (.n (.l 4081) (.l 1836) (.l 3878))) (.n (.n (.l 5514) (.l 1759) (.l 3196)) (.n (.l 3136) (.l 1327) (.l 11778)) (.n (.l 6764) (.l 1101) (.l 9610)))) (.n (.n (.n (.l 6679) (.l 2746) (.l 2778)) (.n (.l 3070) (.l 1604) (.l 4220)) (.n (.l 7426) (.l 1123) (.l 9651))) (.n (.n (.l 3602) (.l 2172) (.l 2199)) (.n (.l 3028) (.l 1432) (.l 6734)) (.n (.l 5777) (.l 1536) (.l 4021))) (.n (.n (.l 5093) (.l 2220) (.l 2452)) (.n (.l 3206) (.l 1677) (.l 7831)) (.n (.l 5629) (.l 1168) (.l 12642))))
private def kl9_3m_c4_33 : KLTree :=
  .n (.n (.n (.n (.l 4786) (.l 2258) (.l 4292)) (.n (.l 3195) (.l 1547) (.l 5098)) (.n (.l 5545) (.l 1524) (.l 5468))) (.n (.n (.l 4938) (.l 1547) (.l 2262)) (.n (.l 3764) (.l 1582) (.l 5398)) (.n (.l 4703) (.l 1340) (.l 2779))) (.n (.n (.l 4347) (.l 2532) (.l 2956)) (.n (.l 3200) (.l 1132) (.l 6351)) (.n (.l 4314) (.l 1538) (.l 4403)))) (.n (.n (.n (.l 3835) (.l 2294) (.l 4953)) (.n (.l 3729) (.l 2629) (.l 4767)) (.n (.l 5122) (.l 1383) (.l 9027))) (.n (.n (.l 3272) (.l 1938) (.l 2326)) (.n (.l 3014) (.l 1859) (.l 4766)) (.n (.l 4259) (.l 2697) (.l 4273))) (.n (.n (.l 7832) (.l 1624) (.l 3011)) (.n (.l 3141) (.l 1405) (.l 9005)) (.n (.l 6120) (.l 1044) (.l 11867)))) (.n (.n (.n (.l 4762) (.l 3559) (.l 4232)) (.n (.l 3473) (.l 2056) (.l 4938)) (.n (.l 12718) (.l 1178) (.l 8188))) (.n (.n (.l 3059) (.l 1864) (.l 2456)) (.n (.l 3377) (.l 1431) (.l 7606)) (.n (.l 4643) (.l 1214) (.l 3990))) (.n (.n (.l 4986) (.l 2793) (.l 2851)) (.n (.l 3198) (.l 1199) (.l 6886)) (.n (.l 6549) (.l 1454) (.l 9118))))
private def kl9_3m_c4_34 : KLTree :=
  .n (.n (.n (.n (.l 4459) (.l 3268) (.l 5223)) (.n (.l 3410) (.l 1889) (.l 5565)) (.n (.l 8422) (.l 1201) (.l 6472))) (.n (.n (.l 3096) (.l 1772) (.l 1970)) (.n (.l 5577) (.l 2257) (.l 4760)) (.n (.l 4535) (.l 1358) (.l 3646))) (.n (.n (.l 6203) (.l 3247) (.l 2395)) (.n (.l 4281) (.l 1200) (.l 6154)) (.n (.l 4301) (.l 1270) (.l 5563)))) (.n (.n (.n (.l 3270) (.l 2259) (.l 2799)) (.n (.l 3559) (.l 2220) (.l 4847)) (.n (.l 6562) (.l 1417) (.l 7157))) (.n (.n (.l 4218) (.l 2517) (.l 2352)) (.n (.l 5700) (.l 1896) (.l 5768)) (.n (.l 5227) (.l 1488) (.l 4558))) (.n (.n (.l 6564) (.l 1646) (.l 3207)) (.n (.l 2958) (.l 1150) (.l 10170)) (.n (.l 4531) (.l 1027) (.l 8015)))) (.n (.n (.n (.l 4290) (.l 4004) (.l 3129)) (.n (.l 3455) (.l 1958) (.l 5890)) (.n (.l 7567) (.l 1340) (.l 5746))) (.n (.n (.l 3070) (.l 1658) (.l 2433)) (.n (.l 3632) (.l 1529) (.l 7088)) (.n (.l 6075) (.l 1568) (.l 3870))) (.n (.n (.l 4548) (.l 1885) (.l 3324)) (.n (.l 3297) (.l 1332) (.l 5516)) (.n (.l 9841) (.l 1304) (.l 6482))))
private def kl9_3m_c4_35 : KLTree :=
  .n (.n (.n (.n (.l 5702) (.l 3071) (.l 3265)) (.n (.l 2953) (.l 2134) (.l 4423)) (.n (.l 6089) (.l 1371) (.l 5339))) (.n (.n (.l 3553) (.l 1658) (.l 2209)) (.n (.l 5402) (.l 2299) (.l 5219)) (.n (.l 5422) (.l 1164) (.l 3138))) (.n (.n (.l 7066) (.l 2154) (.l 3037)) (.n (.l 3495) (.l 2076) (.l 5810)) (.n (.l 4675) (.l 1254) (.l 5761)))) (.n (.n (.n (.l 3970) (.l 2035) (.l 2707)) (.n (.l 3070) (.l 3035) (.l 4415)) (.n (.l 6645) (.l 1415) (.l 17515))) (.n (.n (.l 3275) (.l 1732) (.l 2495)) (.n (.l 3596) (.l 1747) (.l 6689)) (.n (.l 4202) (.l 1898) (.l 3901))) (.n (.n (.l 5223) (.l 1596) (.l 2780)) (.n (.l 2795) (.l 1536) (.l 9405)) (.n (.l 6052) (.l 1133) (.l 11868)))) (.n (.n (.n (.l 4909) (.l 2915) (.l 2894)) (.n (.l 3773) (.l 1614) (.l 4012)) (.n (.l 8464) (.l 1116) (.l 8692))) (.n (.n (.l 3266) (.l 2009) (.l 2435)) (.n (.l 3248) (.l 1483) (.l 6277)) (.n (.l 7585) (.l 1291) (.l 3939))) (.n (.n (.l 5890) (.l 2591) (.l 2826)) (.n (.l 3264) (.l 1366) (.l 7376)) (.n (.l 7775) (.l 1135) (.l 13374))))
private def kl9_3m_c4_36 : KLTree :=
  .n (.n (.n (.n (.l 4208) (.l 2217) (.l 3155)) (.n (.l 3377) (.l 1571) (.l 4859)) (.n (.l 6147) (.l 1335) (.l 5799))) (.n (.n (.l 3733) (.l 1477) (.l 2049)) (.n (.l 3483) (.l 1698) (.l 5475)) (.n (.l 4970) (.l 1340) (.l 2835))) (.n (.n (.l 4383) (.l 2640) (.l 3369)) (.n (.l 3457) (.l 1393) (.l 6441)) (.n (.l 4937) (.l 1594) (.l 4024)))) (.n (.n (.n (.l 3681) (.l 2358) (.l 3771)) (.n (.l 3412) (.l 2505) (.l 4762)) (.n (.l 5806) (.l 1599) (.l 7751))) (.n (.n (.l 3052) (.l 1614) (.l 2406)) (.n (.l 3115) (.l 2082) (.l 5480)) (.n (.l 4332) (.l 2042) (.l 5830))) (.n (.n (.l 7986) (.l 1701) (.l 4270)) (.n (.l 2919) (.l 1296) (.l 7077)) (.n (.l 7015) (.l 1229) (.l 9699)))) (.n (.n (.n (.l 4541) (.l 4142) (.l 3063)) (.n (.l 3353) (.l 1711) (.l 3827)) (.n (.l 11118) (.l 1158) (.l 6163))) (.n (.n (.l 3683) (.l 1776) (.l 3323)) (.n (.l 3975) (.l 1593) (.l 8370)) (.n (.l 4354) (.l 1068) (.l 4306))) (.n (.n (.l 4998) (.l 2576) (.l 2748)) (.n (.l 4120) (.l 1117) (.l 8085)) (.n (.l 6716) (.l 1393) (.l 11271))))
private def kl9_3m_c4_37 : KLTree :=
  .n (.n (.n (.n (.l 4092) (.l 4621) (.l 4958)) (.n (.l 3006) (.l 2204) (.l 4661)) (.n (.l 8864) (.l 1366) (.l 7405))) (.n (.n (.l 3625) (.l 1660) (.l 2042)) (.n (.l 3788) (.l 1545) (.l 4477)) (.n (.l 4558) (.l 1272) (.l 3627))) (.n (.n (.l 5262) (.l 2456) (.l 2845)) (.n (.l 4617) (.l 1315) (.l 6484)) (.n (.l 4954) (.l 1668) (.l 6142)))) (.n (.n (.n (.l 3506) (.l 2621) (.l 3782)) (.n (.l 3323) (.l 2179) (.l 4388)) (.n (.l 6350) (.l 1214) (.l 7725))) (.n (.n (.l 3571) (.l 2372) (.l 2823)) (.n (.l 3921) (.l 1992) (.l 5721)) (.n (.l 4717) (.l 1583) (.l 6114))) (.n (.n (.l 7001) (.l 1609) (.l 2960)) (.n (.l 3554) (.l 1258) (.l 10240)) (.n (.l 4886) (.l 1143) (.l 8951)))) (.n (.n (.n (.l 4969) (.l 4146) (.l 2801)) (.n (.l 4259) (.l 1889) (.l 7275)) (.n (.l 6977) (.l 1200) (.l 5702))) (.n (.n (.l 3209) (.l 1836) (.l 3294)) (.n (.l 3219) (.l 1206) (.l 7347)) (.n (.l 4282) (.l 1739) (.l 3523))) (.n (.n (.l 4698) (.l 1712) (.l 2624)) (.n (.l 3479) (.l 1270) (.l 6383)) (.n (.l 11925) (.l 1177) (.l 6250))))
private def kl9_3m_c4_38 : KLTree :=
  .n (.n (.n (.n (.l 4973) (.l 2647) (.l 3297)) (.n (.l 3023) (.l 2193) (.l 4449)) (.n (.l 8841) (.l 1256) (.l 5537))) (.n (.n (.l 3033) (.l 1650) (.l 2233)) (.n (.l 5422) (.l 1946) (.l 4727)) (.n (.l 4888) (.l 1297) (.l 3292))) (.n (.n (.l 5180) (.l 2705) (.l 2636)) (.n (.l 3205) (.l 1437) (.l 7657)) (.n (.l 4254) (.l 1250) (.l 5768)))) (.n (.n (.n (.l 4196) (.l 2283) (.l 2714)) (.n (.l 3183) (.l 3504) (.l 4247)) (.n (.l 5414) (.l 1210) (.l 10006))) (.n (.n (.l 3694) (.l 1529) (.l 2184)) (.n (.l 3972) (.l 1450) (.l 6944)) (.n (.l 5773) (.l 1498) (.l 3557))) (.n (.n (.l 5089) (.l 2171) (.l 3273)) (.n (.l 3338) (.l 1213) (.l 10119)) (.n (.l 5426) (.l 1273) (.l 7774)))) (.n (.n (.n (.l 5807) (.l 2630) (.l 2684)) (.n (.l 3685) (.l 1723) (.l 4721)) (.n (.l 9076) (.l 1101) (.l 9904))) (.n (.n (.l 3417) (.l 1873) (.l 2697)) (.n (.l 3273) (.l 1561) (.l 6897)) (.n (.l 5495) (.l 1624) (.l 4485))) (.n (.n (.l 4634) (.l 2308) (.l 2610)) (.n (.l 3624) (.l 1144) (.l 9956)) (.n (.l 6003) (.l 1231) (.l 8120))))
private def kl9_3m_c4_39 : KLTree :=
  .n (.n (.n (.n (.l 4819) (.l 2251) (.l 4095)) (.n (.l 2911) (.l 1866) (.l 4124)) (.n (.l 6976) (.l 1415) (.l 5907))) (.n (.n (.l 4935) (.l 1681) (.l 2115)) (.n (.l 4782) (.l 1638) (.l 4915)) (.n (.l 4616) (.l 1188) (.l 2942))) (.n (.n (.l 4645) (.l 2252) (.l 3413)) (.n (.l 3199) (.l 1536) (.l 7844)) (.n (.l 4345) (.l 1438) (.l 4464)))) (.n (.n (.n (.l 3690) (.l 2942) (.l 3597)) (.n (.l 3623) (.l 2046) (.l 4873)) (.n (.l 6142) (.l 1832) (.l 7428))) (.n (.n (.l 3241) (.l 1729) (.l 2318)) (.n (.l 2892) (.l 1651) (.l 5762)) (.n (.l 4256) (.l 1802) (.l 3550))) (.n (.n (.l 6804) (.l 1552) (.l 3708)) (.n (.l 2748) (.l 1427) (.l 7526)) (.n (.l 7595) (.l 1390) (.l 14648)))) (.n (.n (.n (.l 4610) (.l 2711) (.l 2846)) (.n (.l 3451) (.l 1643) (.l 4414)) (.n (.l 8669) (.l 1326) (.l 8204))) (.n (.n (.l 2996) (.l 1900) (.l 3502)) (.n (.l 3157) (.l 1436) (.l 7474)) (.n (.l 4883) (.l 1074) (.l 4328))) (.n (.n (.l 5589) (.l 2402) (.l 2797)) (.n (.l 3679) (.l 1290) (.l 8213)) (.n (.l 6023) (.l 1253) (.l 12485))))
private def kl9_3m_c4_40 : KLTree :=
  .n (.n (.n (.n (.l 4931) (.l 2916) (.l 4219)) (.n (.l 3407) (.l 2121) (.l 5311)) (.n (.l 10560) (.l 1195) (.l 5346))) (.n (.n (.l 3318) (.l 2166) (.l 2067)) (.n (.l 4688) (.l 1917) (.l 4823)) (.n (.l 4378) (.l 1321) (.l 3221))) (.n (.n (.l 5948) (.l 2898) (.l 2985)) (.n (.l 3843) (.l 1302) (.l 8391)) (.n (.l 4207) (.l 1466) (.l 5204)))) (.n (.n (.n (.l 3681) (.l 2180) (.l 3543)) (.n (.l 3554) (.l 1918) (.l 4319)) (.n (.l 6678) (.l 1542) (.l 11388))) (.n (.n (.l 3181) (.l 2391) (.l 2323)) (.n (.l 4263) (.l 1652) (.l 5887)) (.n (.l 4454) (.l 1430) (.l 4305))) (.n (.n (.l 5344) (.l 1839) (.l 2867)) (.n (.l 2829) (.l 1178) (.l 7486)) (.n (.l 5437) (.l 1132) (.l 7226)))) (.n (.n (.n (.l 4197) (.l 4354) (.l 2618)) (.n (.l 4915) (.l 1841) (.l 4902)) (.n (.l 7564) (.l 1243) (.l 6515))) (.n (.n (.l 3315) (.l 1726) (.l 2677)) (.n (.l 3439) (.l 1240) (.l 5992)) (.n (.l 5900) (.l 1360) (.l 4474))) (.n (.n (.l 4312) (.l 1808) (.l 3635)) (.n (.l 3052) (.l 1162) (.l 6152)) (.n (.l 6781) (.l 1310) (.l 5192))))
private def kl9_3m_c4_41 : KLTree :=
  .n (.n (.n (.n (.l 4705) (.l 2971) (.l 3400)) (.n (.l 3046) (.l 2300) (.l 4634)) (.n (.l 7779) (.l 1175) (.l 5933))) (.n (.n (.l 3542) (.l 2055) (.l 2381)) (.n (.l 4624) (.l 2220) (.l 4385)) (.n (.l 4990) (.l 1354) (.l 3644))) (.n (.n (.l 5452) (.l 2545) (.l 3416)) (.n (.l 4007) (.l 1680) (.l 5586)) (.n (.l 4206) (.l 1286) (.l 5889)))) (.n (.n (.n (.l 4374) (.l 2257) (.l 2620)) (.n (.l 3354) (.l 2869) (.l 4001)) (.n (.l 8265) (.l 1234) (.l 9180))) (.n (.n (.l 4612) (.l 1840) (.l 2146)) (.n (.l 4040) (.l 1774) (.l 6185)) (.n (.l 4631) (.l 1993) (.l 3739))) (.n (.n (.l 5663) (.l 1613) (.l 3003)) (.n (.l 3356) (.l 1264) (.l 14631)) (.n (.l 5588) (.l 1000) (.l 8706)))) (.n (.n (.n (.l 6072) (.l 3698) (.l 3010)) (.n (.l 3075) (.l 1601) (.l 4720)) (.n (.l 7082) (.l 1210) (.l 12380))) (.n (.n (.l 3886) (.l 1861) (.l 2432)) (.n (.l 2930) (.l 1420) (.l 6922)) (.n (.l 5511) (.l 1369) (.l 3818))) (.n (.n (.l 4241) (.l 2438) (.l 2584)) (.n (.l 2877) (.l 1292) (.l 7986)) (.n (.l 6094) (.l 1163) (.l 13921))))
private def kl9_3m_c4_42 : KLTree :=
  .n (.n (.n (.n (.l 5571) (.l 2164) (.l 4397)) (.n (.l 3798) (.l 1581) (.l 4400)) (.n (.l 6034) (.l 1294) (.l 5693))) (.n (.n (.l 4322) (.l 1522) (.l 2327)) (.n (.l 3962) (.l 1888) (.l 5353)) (.n (.l 4952) (.l 1257) (.l 3046))) (.n (.n (.l 4276) (.l 2398) (.l 2991)) (.n (.l 3502) (.l 1171) (.l 6132)) (.n (.l 4430) (.l 1594) (.l 5092)))) (.n (.n (.n (.l 3683) (.l 2241) (.l 4151)) (.n (.l 3343) (.l 2918) (.l 6329)) (.n (.l 5525) (.l 1371) (.l 7631))) (.n (.n (.l 3074) (.l 2249) (.l 2423)) (.n (.l 3212) (.l 1897) (.l 4799)) (.n (.l 3917) (.l 2114) (.l 4471))) (.n (.n (.l 8920) (.l 1633) (.l 3193)) (.n (.l 2985) (.l 1240) (.l 8071)) (.n (.l 6415) (.l 1108) (.l 11990)))) (.n (.n (.n (.l 4514) (.l 2962) (.l 3329)) (.n (.l 3598) (.l 1899) (.l 4860)) (.n (.l 11226) (.l 1245) (.l 6825))) (.n (.n (.l 3268) (.l 1819) (.l 2654)) (.n (.l 3367) (.l 1378) (.l 9248)) (.n (.l 4405) (.l 1233) (.l 4698))) (.n (.n (.l 5397) (.l 2474) (.l 2648)) (.n (.l 3199) (.l 1249) (.l 6370)) (.n (.l 6595) (.l 1429) (.l 8591))))
private def kl9_3m_c4_43 : KLTree :=
  .n (.n (.n (.n (.l 4602) (.l 3302) (.l 6406)) (.n (.l 3141) (.l 2029) (.l 5063)) (.n (.l 7753) (.l 1213) (.l 6550))) (.n (.n (.l 3206) (.l 1745) (.l 2172)) (.n (.l 5165) (.l 1988) (.l 4518)) (.n (.l 5494) (.l 1167) (.l 3952))) (.n (.n (.l 5377) (.l 3851) (.l 2422)) (.n (.l 3826) (.l 1158) (.l 5856)) (.n (.l 5168) (.l 1210) (.l 5167)))) (.n (.n (.n (.l 3214) (.l 2197) (.l 2634)) (.n (.l 3268) (.l 1885) (.l 4605)) (.n (.l 6184) (.l 1382) (.l 8109))) (.n (.n (.l 3745) (.l 2056) (.l 2200)) (.n (.l 4993) (.l 1784) (.l 7325)) (.n (.l 5007) (.l 1588) (.l 4922))) (.n (.n (.l 7718) (.l 1744) (.l 4209)) (.n (.l 3100) (.l 1208) (.l 9719)) (.n (.l 4756) (.l 1054) (.l 7165)))) (.n (.n (.n (.l 5121) (.l 3702) (.l 2596)) (.n (.l 3580) (.l 2126) (.l 6047)) (.n (.l 9008) (.l 1433) (.l 5780))) (.n (.n (.l 3559) (.l 1733) (.l 2550)) (.n (.l 4651) (.l 1201) (.l 7476)) (.n (.l 5167) (.l 1738) (.l 4188))) (.n (.n (.l 4694) (.l 2099) (.l 3543)) (.n (.l 3151) (.l 1297) (.l 5438)) (.n (.l 7195) (.l 1149) (.l 8552))))
private def kl9_3m_c4_44 : KLTree :=
  .n (.n (.n (.n (.l 4405) (.l 3034) (.l 3231)) (.n (.l 2955) (.l 2040) (.l 4380)) (.n (.l 6912) (.l 1264) (.l 5432))) (.n (.n (.l 3408) (.l 1804) (.l 2095)) (.n (.l 5911) (.l 1987) (.l 4868)) (.n (.l 6275) (.l 1166) (.l 3246))) (.n (.n (.l 6323) (.l 2123) (.l 2603)) (.n (.l 3674) (.l 1641) (.l 6936)) (.n (.l 4590) (.l 1488) (.l 5193)))) (.n (.n (.n (.l 3889) (.l 1964) (.l 3115)) (.n (.l 3707) (.l 2973) (.l 4000)) (.n (.l 5966) (.l 1228) (.l 11330))) (.n (.n (.l 3681) (.l 1678) (.l 2421)) (.n (.l 3444) (.l 1620) (.l 7454)) (.n (.l 4987) (.l 1816) (.l 3705))) (.n (.n (.l 5980) (.l 1826) (.l 2772)) (.n (.l 3150) (.l 1493) (.l 13321)) (.n (.l 5910) (.l 1238) (.l 10245)))) (.n (.n (.n (.l 5063) (.l 3062) (.l 2830)) (.n (.l 3555) (.l 1728) (.l 4566)) (.n (.l 9951) (.l 1117) (.l 8532))) (.n (.n (.l 3009) (.l 2249) (.l 2578)) (.n (.l 3510) (.l 1440) (.l 6609)) (.n (.l 6314) (.l 1235) (.l 3590))) (.n (.n (.l 5249) (.l 2247) (.l 2645)) (.n (.l 3192) (.l 1154) (.l 8809)) (.n (.l 6978) (.l 1188) (.l 9894))))
private def kl9_3m_c4_45 : KLTree :=
  .n (.n (.n (.n (.l 4732) (.l 2325) (.l 3432)) (.n (.l 3425) (.l 1605) (.l 4483)) (.n (.l 5594) (.l 1372) (.l 5572))) (.n (.n (.l 3655) (.l 1730) (.l 2238)) (.n (.l 3785) (.l 1718) (.l 5548)) (.n (.l 4835) (.l 1336) (.l 2865))) (.n (.n (.l 4233) (.l 2575) (.l 3230)) (.n (.l 3441) (.l 1506) (.l 6973)) (.n (.l 5200) (.l 1673) (.l 3905)))) (.n (.n (.n (.l 3546) (.l 2331) (.l 3506)) (.n (.l 3588) (.l 2318) (.l 4629)) (.n (.l 5664) (.l 1728) (.l 8621))) (.n (.n (.l 3425) (.l 1671) (.l 2388)) (.n (.l 2864) (.l 1775) (.l 5312)) (.n (.l 4708) (.l 2032) (.l 5382))) (.n (.n (.l 10520) (.l 1589) (.l 3240)) (.n (.l 2865) (.l 1350) (.l 7709)) (.n (.l 6890) (.l 1175) (.l 9800)))) (.n (.n (.n (.l 4613) (.l 3806) (.l 3145)) (.n (.l 3118) (.l 1711) (.l 4055)) (.n (.l 9298) (.l 1221) (.l 7343))) (.n (.n (.l 3309) (.l 2000) (.l 2667)) (.n (.l 3383) (.l 1378) (.l 8758)) (.n (.l 4095) (.l 1118) (.l 5831))) (.n (.n (.l 4865) (.l 2263) (.l 2949)) (.n (.l 4122) (.l 1188) (.l 7521)) (.n (.l 6181) (.l 1526) (.l 14696))))
private def kl9_3m_c4_46 : KLTree :=
  .n (.n (.n (.n (.l 4094) (.l 4073) (.l 4030)) (.n (.l 3538) (.l 2176) (.l 4442)) (.n (.l 7170) (.l 1531) (.l 6909))) (.n (.n (.l 4519) (.l 1793) (.l 2286)) (.n (.l 3900) (.l 1598) (.l 4308)) (.n (.l 4948) (.l 1390) (.l 3754))) (.n (.n (.l 4495) (.l 2530) (.l 2999)) (.n (.l 4205) (.l 1179) (.l 6607)) (.n (.l 5369) (.l 1342) (.l 6012)))) (.n (.n (.n (.l 3212) (.l 3527) (.l 3318)) (.n (.l 3262) (.l 2219) (.l 4907)) (.n (.l 6147) (.l 1157) (.l 8933))) (.n (.n (.l 3124) (.l 1889) (.l 2304)) (.n (.l 4088) (.l 1963) (.l 6340)) (.n (.l 4933) (.l 1490) (.l 4993))) (.n (.n (.l 5827) (.l 1626) (.l 3280)) (.n (.l 2968) (.l 1238) (.l 10840)) (.n (.l 5244) (.l 1177) (.l 7381)))) (.n (.n (.n (.l 6472) (.l 4694) (.l 3014)) (.n (.l 5204) (.l 1794) (.l 6462)) (.n (.l 7152) (.l 1329) (.l 5898))) (.n (.n (.l 3105) (.l 1647) (.l 3041)) (.n (.l 3563) (.l 1239) (.l 7401)) (.n (.l 4360) (.l 1612) (.l 4041))) (.n (.n (.l 4425) (.l 1812) (.l 2851)) (.n (.l 3793) (.l 1276) (.l 5718)) (.n (.l 8265) (.l 1180) (.l 6620))))
private def kl9_3m_c4_47 : KLTree :=
  .n (.n (.n (.n (.l 4785) (.l 2419) (.l 3313)) (.n (.l 3123) (.l 2776) (.l 5170)) (.n (.l 8009) (.l 1269) (.l 5959))) (.n (.n (.l 3096) (.l 1846) (.l 2305)) (.n (.l 5295) (.l 1779) (.l 4451)) (.n (.l 4993) (.l 1142) (.l 3239))) (.n (.n (.l 6726) (.l 2604) (.l 2941)) (.n (.l 3238) (.l 1310) (.l 6533)) (.n (.l 4303) (.l 1255) (.l 6146)))) (.n (.n (.n (.l 4117) (.l 2507) (.l 2935)) (.n (.l 3244) (.l 3224) (.l 3731)) (.n (.l 6114) (.l 1247) (.l 9360))) (.n (.n (.l 3689) (.l 1664) (.l 2049)) (.n (.l 4514) (.l 1540) (.l 5826)) (.n (.l 4720) (.l 1441) (.l 3527))) (.n (.n (.l 5153) (.l 2209) (.l 3207)) (.n (.l 3256) (.l 1278) (.l 11223)) (.n (.l 5874) (.l 1130) (.l 7519)))) (.n (.n (.n (.l 6631) (.l 2890) (.l 2719)) (.n (.l 3316) (.l 1939) (.l 4531)) (.n (.l 9840) (.l 1196) (.l 7467))) (.n (.n (.l 3155) (.l 1939) (.l 2892)) (.n (.l 3155) (.l 1788) (.l 6133)) (.n (.l 7567) (.l 1506) (.l 4269))) (.n (.n (.l 4253) (.l 2361) (.l 2391)) (.n (.l 3718) (.l 1278) (.l 9391)) (.n (.l 7218) (.l 1314) (.l 7163))))
private def kl9_3m_c4_48 : KLTree :=
  .n (.n (.n (.n (.l 4280) (.l 2116) (.l 4103)) (.n (.l 3264) (.l 1568) (.l 4206)) (.n (.l 6470) (.l 1281) (.l 6367))) (.n (.n (.l 3648) (.l 1550) (.l 2065)) (.n (.l 3844) (.l 1583) (.l 4563)) (.n (.l 4849) (.l 1188) (.l 3619))) (.n (.n (.l 4552) (.l 2162) (.l 4103)) (.n (.l 3624) (.l 1324) (.l 6507)) (.n (.l 4625) (.l 1526) (.l 4268)))) (.n (.n (.n (.l 3684) (.l 2463) (.l 4071)) (.n (.l 3490) (.l 2036) (.l 4734)) (.n (.l 7528) (.l 1554) (.l 6898))) (.n (.n (.l 3360) (.l 1906) (.l 2383)) (.n (.l 3110) (.l 1640) (.l 5198)) (.n (.l 4327) (.l 1880) (.l 3594))) (.n (.n (.l 6243) (.l 1922) (.l 3811)) (.n (.l 2797) (.l 1449) (.l 8991)) (.n (.l 6829) (.l 1175) (.l 11784)))) (.n (.n (.n (.l 4324) (.l 2783) (.l 3102)) (.n (.l 3470) (.l 1908) (.l 5059)) (.n (.l 9223) (.l 1197) (.l 7585))) (.n (.n (.l 3016) (.l 1762) (.l 3017)) (.n (.l 3316) (.l 1437) (.l 7588)) (.n (.l 5047) (.l 1130) (.l 4505))) (.n (.n (.l 4764) (.l 2293) (.l 2851)) (.n (.l 3800) (.l 1146) (.l 8200)) (.n (.l 6522) (.l 1198) (.l 12156))))
private def kl9_3m_c4_49 : KLTree :=
  .n (.n (.n (.n (.l 5085) (.l 3156) (.l 3995)) (.n (.l 4396) (.l 2324) (.l 4094)) (.n (.l 9544) (.l 1334) (.l 5649))) (.n (.n (.l 3842) (.l 1959) (.l 1979)) (.n (.l 4900) (.l 1607) (.l 4915)) (.n (.l 4593) (.l 1361) (.l 3255))) (.n (.n (.l 5250) (.l 3688) (.l 2888)) (.n (.l 3541) (.l 1331) (.l 7713)) (.n (.l 4695) (.l 1310) (.l 4936)))) (.n (.n (.n (.l 3439) (.l 2490) (.l 3257)) (.n (.l 3609) (.l 1957) (.l 4340)) (.n (.l 7530) (.l 1414) (.l 9428))) (.n (.n (.l 3540) (.l 2842) (.l 2356)) (.n (.l 3671) (.l 1577) (.l 6362)) (.n (.l 4995) (.l 1305) (.l 5233))) (.n (.n (.l 5855) (.l 1850) (.l 2760)) (.n (.l 2938) (.l 1144) (.l 7506)) (.n (.l 5591) (.l 1094) (.l 7093)))) (.n (.n (.n (.l 4208) (.l 4166) (.l 2469)) (.n (.l 4210) (.l 1873) (.l 4984)) (.n (.l 7329) (.l 1126) (.l 6270))) (.n (.n (.l 3466) (.l 1708) (.l 2436)) (.n (.l 3605) (.l 1314) (.l 5933)) (.n (.l 4490) (.l 1469) (.l 4179))) (.n (.n (.l 4281) (.l 1831) (.l 2878)) (.n (.l 3883) (.l 1202) (.l 5669)) (.n (.l 6931) (.l 1304) (.l 5737))))
private def kl9_3m_c4_50 : KLTree :=
  .n (.n (.n (.n (.l 4416) (.l 3313) (.l 3387)) (.n (.l 2996) (.l 1941) (.l 4718)) (.n (.l 8277) (.l 1193) (.l 6235))) (.n (.n (.l 3172) (.l 2163) (.l 2491)) (.n (.l 4569) (.l 2176) (.l 4312)) (.n (.l 5796) (.l 1226) (.l 3430))) (.n (.n (.l 5468) (.l 2250) (.l 2879)) (.n (.l 3719) (.l 1849) (.l 5542)) (.n (.l 4617) (.l 1199) (.l 5552)))) (.n (.n (.n (.l 3821) (.l 2301) (.l 2618)) (.n (.l 3589) (.l 2549) (.l 4253)) (.n (.l 7890) (.l 1293) (.l 10570))) (.n (.n (.l 4177) (.l 1830) (.l 2166)) (.n (.l 4099) (.l 1848) (.l 6571)) (.n (.l 4525) (.l 1757) (.l 4796))) (.n (.n (.l 5847) (.l 1577) (.l 3311)) (.n (.l 3385) (.l 1192) (.l 16045)) (.n (.l 5925) (.l 1060) (.l 9150)))) (.n (.n (.n (.l 4965) (.l 2835) (.l 2907)) (.n (.l 3092) (.l 1616) (.l 4503)) (.n (.l 7174) (.l 1141) (.l 9463))) (.n (.n (.l 4474) (.l 1870) (.l 2426)) (.n (.l 3006) (.l 1639) (.l 6932)) (.n (.l 5361) (.l 1514) (.l 4205))) (.n (.n (.l 5128) (.l 2094) (.l 2748)) (.n (.l 3116) (.l 1456) (.l 8295)) (.n (.l 5796) (.l 1078) (.l 11423))))
private def kl9_3m_c4_51 : KLTree :=
  .n (.n (.n (.n (.l 5155) (.l 2261) (.l 4122)) (.n (.l 3552) (.l 1602) (.l 4575)) (.n (.l 6025) (.l 1253) (.l 6845))) (.n (.n (.l 3994) (.l 1468) (.l 2002)) (.n (.l 3969) (.l 1691) (.l 4467)) (.n (.l 4887) (.l 1261) (.l 2852))) (.n (.n (.l 4127) (.l 2471) (.l 3684)) (.n (.l 3547) (.l 1201) (.l 6245)) (.n (.l 4424) (.l 1434) (.l 4875)))) (.n (.n (.n (.l 4067) (.l 2317) (.l 4454)) (.n (.l 4067) (.l 2892) (.l 5612)) (.n (.l 5473) (.l 1341) (.l 8002))) (.n (.n (.l 3347) (.l 1936) (.l 2292)) (.n (.l 2783) (.l 1651) (.l 4638)) (.n (.l 4129) (.l 2215) (.l 3823))) (.n (.n (.l 6255) (.l 1720) (.l 3198)) (.n (.l 2832) (.l 1379) (.l 7860)) (.n (.l 6216) (.l 1180) (.l 9145)))) (.n (.n (.n (.l 4222) (.l 3729) (.l 3605)) (.n (.l 3439) (.l 1967) (.l 6406)) (.n (.l 14085) (.l 1283) (.l 7510))) (.n (.n (.l 3496) (.l 1812) (.l 2694)) (.n (.l 3575) (.l 1329) (.l 8831)) (.n (.l 4883) (.l 1073) (.l 4651))) (.n (.n (.l 4805) (.l 2582) (.l 2781)) (.n (.l 3307) (.l 1240) (.l 6012)) (.n (.l 6756) (.l 1545) (.l 9242))))
private def kl9_3m_c4_52 : KLTree :=
  .n (.n (.n (.n (.l 4214) (.l 2687) (.l 4802)) (.n (.l 3448) (.l 1685) (.l 4633)) (.n (.l 7941) (.l 1222) (.l 7056))) (.n (.n (.l 3022) (.l 1848) (.l 2161)) (.n (.l 5571) (.l 2425) (.l 4316)) (.n (.l 4591) (.l 1335) (.l 3555))) (.n (.n (.l 5468) (.l 3097) (.l 2635)) (.n (.l 4104) (.l 1160) (.l 7946)) (.n (.l 4837) (.l 1213) (.l 5164)))) (.n (.n (.n (.l 3290) (.l 2291) (.l 2910)) (.n (.l 3210) (.l 1931) (.l 4149)) (.n (.l 6123) (.l 1242) (.l 7139))) (.n (.n (.l 3354) (.l 2835) (.l 2398)) (.n (.l 4575) (.l 1604) (.l 6728)) (.n (.l 6604) (.l 1441) (.l 4406))) (.n (.n (.l 7016) (.l 1733) (.l 3511)) (.n (.l 3075) (.l 1259) (.l 7872)) (.n (.l 4682) (.l 1048) (.l 6639)))) (.n (.n (.n (.l 5171) (.l 3456) (.l 2515)) (.n (.l 3691) (.l 1785) (.l 6982)) (.n (.l 7987) (.l 1647) (.l 6830))) (.n (.n (.l 3178) (.l 1721) (.l 2723)) (.n (.l 3920) (.l 1289) (.l 9145)) (.n (.l 5173) (.l 1375) (.l 4111))) (.n (.n (.l 4766) (.l 2095) (.l 3777)) (.n (.l 3081) (.l 1299) (.l 5733)) (.n (.l 8811) (.l 1455) (.l 6543))))
private def kl9_3m_c4_53 : KLTree :=
  .n (.n (.n (.n (.l 4962) (.l 3102) (.l 3138)) (.n (.l 3049) (.l 2049) (.l 4416)) (.n (.l 6389) (.l 1345) (.l 5736))) (.n (.n (.l 3755) (.l 1696) (.l 2156)) (.n (.l 7198) (.l 1860) (.l 4578)) (.n (.l 5947) (.l 1126) (.l 3365))) (.n (.n (.l 6393) (.l 2172) (.l 2874)) (.n (.l 3694) (.l 1497) (.l 5730)) (.n (.l 4334) (.l 1329) (.l 5209)))) (.n (.n (.n (.l 4154) (.l 2051) (.l 2567)) (.n (.l 3219) (.l 2344) (.l 3907)) (.n (.l 5662) (.l 1289) (.l 11754))) (.n (.n (.l 3749) (.l 1830) (.l 2250)) (.n (.l 3231) (.l 1579) (.l 6496)) (.n (.l 4957) (.l 2088) (.l 3852))) (.n (.n (.l 5435) (.l 1812) (.l 2816)) (.n (.l 2785) (.l 1257) (.l 10007)) (.n (.l 7208) (.l 1152) (.l 10489)))) (.n (.n (.n (.l 5401) (.l 2993) (.l 3082)) (.n (.l 4473) (.l 1786) (.l 3991)) (.n (.l 9498) (.l 1143) (.l 8078))) (.n (.n (.l 3458) (.l 2228) (.l 2379)) (.n (.l 2972) (.l 1557) (.l 7027)) (.n (.l 6326) (.l 1211) (.l 3971))) (.n (.n (.l 5487) (.l 2701) (.l 2606)) (.n (.l 3146) (.l 1296) (.l 10014)) (.n (.l 7324) (.l 1179) (.l 16664))))
private def kl9_3m_c4_54 : KLTree :=
  .n (.n (.n (.n (.l 4749) (.l 2073) (.l 3261)) (.n (.l 3144) (.l 1812) (.l 4566)) (.n (.l 5533) (.l 1255) (.l 5676))) (.n (.n (.l 3785) (.l 1537) (.l 2095)) (.n (.l 3679) (.l 1748) (.l 5234)) (.n (.l 4974) (.l 1317) (.l 2948))) (.n (.n (.l 4836) (.l 2415) (.l 3374)) (.n (.l 3361) (.l 1430) (.l 6337)) (.n (.l 4823) (.l 1864) (.l 3931)))) (.n (.n (.n (.l 3819) (.l 2495) (.l 3846)) (.n (.l 3350) (.l 2620) (.l 4617)) (.n (.l 6658) (.l 1410) (.l 8116))) (.n (.n (.l 3033) (.l 1628) (.l 2573)) (.n (.l 3239) (.l 2321) (.l 5433)) (.n (.l 4101) (.l 1716) (.l 4873))) (.n (.n (.l 7944) (.l 1540) (.l 3688)) (.n (.l 3048) (.l 1486) (.l 7327)) (.n (.l 7453) (.l 1115) (.l 9844)))) (.n (.n (.n (.l 4665) (.l 3906) (.l 2631)) (.n (.l 3323) (.l 1886) (.l 4021)) (.n (.l 13149) (.l 1304) (.l 6849))) (.n (.n (.l 3201) (.l 2072) (.l 3311)) (.n (.l 3515) (.l 1407) (.l 9828)) (.n (.l 4793) (.l 1236) (.l 5165))) (.n (.n (.l 5319) (.l 2175) (.l 2668)) (.n (.l 3881) (.l 1153) (.l 8443)) (.n (.l 6446) (.l 1375) (.l 12167))))
private def kl9_3m_c4_55 : KLTree :=
  .n (.n (.n (.n (.l 3791) (.l 3508) (.l 4867)) (.n (.l 3406) (.l 2055) (.l 4387)) (.n (.l 8723) (.l 1678) (.l 5157))) (.n (.n (.l 3816) (.l 1825) (.l 2097)) (.n (.l 4144) (.l 1580) (.l 4755)) (.n (.l 4712) (.l 1346) (.l 4586))) (.n (.n (.l 5041) (.l 2719) (.l 2760)) (.n (.l 4975) (.l 1226) (.l 6117)) (.n (.l 5395) (.l 1314) (.l 5784)))) (.n (.n (.n (.l 3288) (.l 2760) (.l 3897)) (.n (.l 3205) (.l 2121) (.l 5053)) (.n (.l 6659) (.l 1140) (.l 9843))) (.n (.n (.l 3656) (.l 2117) (.l 2566)) (.n (.l 3820) (.l 1784) (.l 5409)) (.n (.l 4728) (.l 1433) (.l 5868))) (.n (.n (.l 6992) (.l 1612) (.l 3524)) (.n (.l 3287) (.l 1133) (.l 11400)) (.n (.l 5020) (.l 1175) (.l 8317)))) (.n (.n (.n (.l 6022) (.l 5007) (.l 2718)) (.n (.l 3764) (.l 1943) (.l 5044)) (.n (.l 7827) (.l 1318) (.l 5657))) (.n (.n (.l 3216) (.l 1764) (.l 2680)) (.n (.l 3623) (.l 1197) (.l 6911)) (.n (.l 4346) (.l 1845) (.l 3901))) (.n (.n (.l 4537) (.l 1706) (.l 2847)) (.n (.l 3435) (.l 1126) (.l 6324)) (.n (.l 8666) (.l 1157) (.l 6913))))
private def kl9_3m_c4_56 : KLTree :=
  .n (.n (.n (.n (.l 6194) (.l 2242) (.l 3787)) (.n (.l 3356) (.l 2599) (.l 4610)) (.n (.l 7501) (.l 1255) (.l 5515))) (.n (.n (.l 3204) (.l 1615) (.l 1966)) (.n (.l 4581) (.l 1889) (.l 4498)) (.n (.l 4902) (.l 1083) (.l 3653))) (.n (.n (.l 6209) (.l 3413) (.l 3130)) (.n (.l 3388) (.l 1415) (.l 6325)) (.n (.l 4110) (.l 1319) (.l 8111)))) (.n (.n (.n (.l 4099) (.l 2073) (.l 2567)) (.n (.l 3119) (.l 2980) (.l 4518)) (.n (.l 6029) (.l 1211) (.l 12165))) (.n (.n (.l 3965) (.l 1543) (.l 2342)) (.n (.l 3931) (.l 1642) (.l 6844)) (.n (.l 5101) (.l 1525) (.l 3753))) (.n (.n (.l 5923) (.l 1876) (.l 3339)) (.n (.l 2976) (.l 1250) (.l 9173)) (.n (.l 6626) (.l 1239) (.l 7339)))) (.n (.n (.n (.l 5559) (.l 2729) (.l 2936)) (.n (.l 3783) (.l 1650) (.l 4266)) (.n (.l 10424) (.l 1090) (.l 9222))) (.n (.n (.l 3399) (.l 1828) (.l 3056)) (.n (.l 3384) (.l 1847) (.l 6656)) (.n (.l 6718) (.l 1675) (.l 3739))) (.n (.n (.l 5033) (.l 2069) (.l 2487)) (.n (.l 3667) (.l 1324) (.l 12379)) (.n (.l 7094) (.l 1421) (.l 7754))))
private def kl9_3m_c4_57 : KLTree :=
  .n (.n (.n (.n (.l 5060) (.l 2308) (.l 3612)) (.n (.l 3480) (.l 1538) (.l 4071)) (.n (.l 5773) (.l 1472) (.l 6002))) (.n (.n (.l 4246) (.l 1748) (.l 2147)) (.n (.l 3971) (.l 1599) (.l 4370)) (.n (.l 5530) (.l 1292) (.l 3106))) (.n (.n (.l 4436) (.l 2259) (.l 3529)) (.n (.l 3637) (.l 1287) (.l 6691)) (.n (.l 4393) (.l 1450) (.l 4320)))) (.n (.n (.n (.l 3756) (.l 2377) (.l 4195)) (.n (.l 3553) (.l 2109) (.l 4327)) (.n (.l 6459) (.l 2077) (.l 8637))) (.n (.n (.l 3068) (.l 2012) (.l 2235)) (.n (.l 3298) (.l 1846) (.l 5866)) (.n (.l 3872) (.l 1551) (.l 3670))) (.n (.n (.l 6637) (.l 1678) (.l 5079)) (.n (.l 2741) (.l 1560) (.l 7345)) (.n (.l 5805) (.l 1208) (.l 12540)))) (.n (.n (.n (.l 4076) (.l 2927) (.l 2525)) (.n (.l 3398) (.l 1645) (.l 5324)) (.n (.l 10686) (.l 1371) (.l 7823))) (.n (.n (.l 3076) (.l 1886) (.l 2692)) (.n (.l 3288) (.l 1359) (.l 6881)) (.n (.l 4770) (.l 1085) (.l 4729))) (.n (.n (.l 5226) (.l 2345) (.l 2608)) (.n (.l 3669) (.l 1101) (.l 7032)) (.n (.l 5751) (.l 1160) (.l 9486))))
private def kl9_3m_c4_58 : KLTree :=
  .n (.n (.n (.n (.l 4989) (.l 2858) (.l 3727)) (.n (.l 3577) (.l 2289) (.l 4896)) (.n (.l 9362) (.l 1376) (.l 6244))) (.n (.n (.l 3705) (.l 1981) (.l 1945)) (.n (.l 4940) (.l 2026) (.l 4730)) (.n (.l 4425) (.l 1599) (.l 3868))) (.n (.n (.l 5484) (.l 2719) (.l 2886)) (.n (.l 3704) (.l 1249) (.l 7405)) (.n (.l 4464) (.l 1403) (.l 5507)))) (.n (.n (.n (.l 4081) (.l 2607) (.l 3288)) (.n (.l 4478) (.l 2294) (.l 4801)) (.n (.l 6453) (.l 1374) (.l 11759))) (.n (.n (.l 3239) (.l 2228) (.l 2305)) (.n (.l 4185) (.l 1896) (.l 6368)) (.n (.l 4869) (.l 1434) (.l 5067))) (.n (.n (.l 5697) (.l 2067) (.l 2932)) (.n (.l 2909) (.l 1261) (.l 8144)) (.n (.l 5031) (.l 1020) (.l 7617)))) (.n (.n (.n (.l 4216) (.l 3406) (.l 2558)) (.n (.l 3924) (.l 1904) (.l 5565)) (.n (.l 8699) (.l 1204) (.l 6049))) (.n (.n (.l 3554) (.l 1896) (.l 2386)) (.n (.l 3593) (.l 1314) (.l 5801)) (.n (.l 5095) (.l 1484) (.l 4697))) (.n (.n (.l 4300) (.l 1870) (.l 3724)) (.n (.l 3481) (.l 1240) (.l 5732)) (.n (.l 7257) (.l 1454) (.l 5486))))
private def kl9_3m_c4_59 : KLTree :=
  .n (.n (.n (.n (.l 4518) (.l 2890) (.l 3849)) (.n (.l 3120) (.l 2315) (.l 4926)) (.n (.l 8196) (.l 1243) (.l 5974))) (.n (.n (.l 3271) (.l 1632) (.l 2671)) (.n (.l 4382) (.l 2994) (.l 4313)) (.n (.l 4794) (.l 1213) (.l 3148))) (.n (.n (.l 5695) (.l 2626) (.l 2756)) (.n (.l 3507) (.l 1403) (.l 5734)) (.n (.l 4663) (.l 1497) (.l 4827)))) (.n (.n (.n (.l 3507) (.l 2464) (.l 2598)) (.n (.l 3658) (.l 2270) (.l 3914)) (.n (.l 7367) (.l 1333) (.l 9560))) (.n (.n (.l 4134) (.l 2063) (.l 2393)) (.n (.l 3664) (.l 1936) (.l 6100)) (.n (.l 4423) (.l 1705) (.l 3889))) (.n (.n (.l 5660) (.l 1709) (.l 3043)) (.n (.l 3421) (.l 1251) (.l 11211)) (.n (.l 6319) (.l 1062) (.l 10347)))) (.n (.n (.n (.l 6136) (.l 2921) (.l 2864)) (.n (.l 3042) (.l 1597) (.l 4284)) (.n (.l 7176) (.l 1245) (.l 9020))) (.n (.n (.l 3701) (.l 2029) (.l 2210)) (.n (.l 3107) (.l 1594) (.l 7183)) (.n (.l 5649) (.l 1436) (.l 4048))) (.n (.n (.l 4979) (.l 2384) (.l 2415)) (.n (.l 3143) (.l 1562) (.l 7898)) (.n (.l 5748) (.l 1142) (.l 15034))))
private def kl9_3m_c4_60 : KLTree :=
  .n (.n (.n (.n (.l 4760) (.l 2448) (.l 4084)) (.n (.l 3068) (.l 1586) (.l 4579)) (.n (.l 5689) (.l 1393) (.l 6248))) (.n (.n (.l 5541) (.l 1486) (.l 2079)) (.n (.l 3825) (.l 1629) (.l 4747)) (.n (.l 4896) (.l 1249) (.l 2826))) (.n (.n (.l 4277) (.l 2432) (.l 3313)) (.n (.l 3347) (.l 1092) (.l 6099)) (.n (.l 4302) (.l 1642) (.l 4366)))) (.n (.n (.n (.l 3805) (.l 2346) (.l 4434)) (.n (.l 3446) (.l 2695) (.l 5098)) (.n (.l 5432) (.l 1462) (.l 10149))) (.n (.n (.l 3023) (.l 2120) (.l 2398)) (.n (.l 3009) (.l 1901) (.l 4652)) (.n (.l 4260) (.l 2378) (.l 4542))) (.n (.n (.l 8101) (.l 1663) (.l 3143)) (.n (.l 3137) (.l 1379) (.l 8305)) (.n (.l 6640) (.l 1082) (.l 11599)))) (.n (.n (.n (.l 5340) (.l 3622) (.l 3800)) (.n (.l 3777) (.l 2186) (.l 5682)) (.n (.l 13362) (.l 1141) (.l 7506))) (.n (.n (.l 3057) (.l 1881) (.l 2532)) (.n (.l 3416) (.l 1316) (.l 7438)) (.n (.l 4623) (.l 1231) (.l 4030))) (.n (.n (.l 5184) (.l 3276) (.l 2984)) (.n (.l 3354) (.l 1200) (.l 7100)) (.n (.l 6522) (.l 1502) (.l 9059))))
private def kl9_3m_c4_61 : KLTree :=
  .n (.n (.n (.n (.l 4663) (.l 3373) (.l 5931)) (.n (.l 3518) (.l 1780) (.l 6291)) (.n (.l 8234) (.l 1146) (.l 5967))) (.n (.n (.l 3341) (.l 1865) (.l 2127)) (.n (.l 5066) (.l 2044) (.l 4671)) (.n (.l 4708) (.l 1301) (.l 3828))) (.n (.n (.l 6592) (.l 3037) (.l 2351)) (.n (.l 4562) (.l 1272) (.l 7192)) (.n (.l 4260) (.l 1241) (.l 5910)))) (.n (.n (.n (.l 3193) (.l 2380) (.l 2792)) (.n (.l 3765) (.l 2030) (.l 4149)) (.n (.l 6108) (.l 1549) (.l 7521))) (.n (.n (.l 4099) (.l 2381) (.l 2316)) (.n (.l 4925) (.l 1876) (.l 6330)) (.n (.l 5845) (.l 1642) (.l 4561))) (.n (.n (.l 7066) (.l 1743) (.l 3442)) (.n (.l 3025) (.l 1117) (.l 9276)) (.n (.l 4552) (.l 1042) (.l 7149)))) (.n (.n (.n (.l 4495) (.l 3512) (.l 2995)) (.n (.l 3747) (.l 1799) (.l 5460)) (.n (.l 7779) (.l 1280) (.l 5739))) (.n (.n (.l 3005) (.l 1672) (.l 2557)) (.n (.l 3902) (.l 1425) (.l 7544)) (.n (.l 6733) (.l 1418) (.l 4373))) (.n (.n (.l 4308) (.l 1997) (.l 3128)) (.n (.l 3087) (.l 1276) (.l 5567)) (.n (.l 8561) (.l 1248) (.l 7760))))
private def kl9_3m_c4_62 : KLTree :=
  .n (.n (.n (.n (.l 5370) (.l 2844) (.l 3338)) (.n (.l 2977) (.l 2136) (.l 4488)) (.n (.l 5983) (.l 1404) (.l 5266))) (.n (.n (.l 3235) (.l 1620) (.l 2120)) (.n (.l 5755) (.l 2184) (.l 5575)) (.n (.l 5362) (.l 1106) (.l 3160))) (.n (.n (.l 6935) (.l 2089) (.l 2986)) (.n (.l 3390) (.l 1827) (.l 6290)) (.n (.l 4321) (.l 1208) (.l 5163)))) (.n (.n (.n (.l 3958) (.l 1989) (.l 2724)) (.n (.l 3350) (.l 2554) (.l 4391)) (.n (.l 7477) (.l 1290) (.l 14601))) (.n (.n (.l 3444) (.l 1694) (.l 2306)) (.n (.l 3444) (.l 1709) (.l 7120)) (.n (.l 4309) (.l 1863) (.l 3852))) (.n (.n (.l 5193) (.l 1518) (.l 2693)) (.n (.l 2852) (.l 1473) (.l 9294)) (.n (.l 6913) (.l 1057) (.l 12871)))) (.n (.n (.n (.l 5041) (.l 2829) (.l 2763)) (.n (.l 3793) (.l 1690) (.l 4014)) (.n (.l 7755) (.l 1158) (.l 8324))) (.n (.n (.l 3646) (.l 2087) (.l 2451)) (.n (.l 2889) (.l 1543) (.l 6244)) (.n (.l 7474) (.l 1316) (.l 3668))) (.n (.n (.l 5530) (.l 2321) (.l 2629)) (.n (.l 3029) (.l 1340) (.l 7235)) (.n (.l 9109) (.l 1178) (.l 17344))))
private def kl9_3m_c4_63 : KLTree :=
  .n (.n (.n (.n (.l 4951) (.l 2214) (.l 3128)) (.n (.l 3603) (.l 1600) (.l 4833)) (.n (.l 5916) (.l 1251) (.l 5517))) (.n (.n (.l 3776) (.l 1547) (.l 2164)) (.n (.l 3413) (.l 1810) (.l 5893)) (.n (.l 4736) (.l 1433) (.l 3096))) (.n (.n (.l 4191) (.l 2817) (.l 3647)) (.n (.l 3520) (.l 1512) (.l 6433)) (.n (.l 4458) (.l 1854) (.l 4127)))) (.n (.n (.n (.l 3749) (.l 2464) (.l 3683)) (.n (.l 3563) (.l 2400) (.l 4679)) (.n (.l 5533) (.l 1725) (.l 7879))) (.n (.n (.l 3122) (.l 1738) (.l 2601)) (.n (.l 2906) (.l 1935) (.l 5286)) (.n (.l 3941) (.l 2253) (.l 5188))) (.n (.n (.l 7953) (.l 1535) (.l 3779)) (.n (.l 2818) (.l 1353) (.l 6933)) (.n (.l 6541) (.l 1317) (.l 9672)))) (.n (.n (.n (.l 4531) (.l 3658) (.l 3429)) (.n (.l 3231) (.l 1681) (.l 3956)) (.n (.l 9986) (.l 1171) (.l 6185))) (.n (.n (.l 3384) (.l 1731) (.l 3371)) (.n (.l 3576) (.l 1504) (.l 10409)) (.n (.l 4118) (.l 1084) (.l 4515))) (.n (.n (.l 4638) (.l 2629) (.l 2496)) (.n (.l 3780) (.l 1106) (.l 7730)) (.n (.l 7045) (.l 1476) (.l 12309))))
private def kl9_3m_c4_64 : KLTree :=
  .n (.n (.n (.n (.l 4381) (.l 3890) (.l 4452)) (.n (.l 3406) (.l 2181) (.l 4414)) (.n (.l 9900) (.l 1314) (.l 6523))) (.n (.n (.l 3716) (.l 1679) (.l 2187)) (.n (.l 4068) (.l 1552) (.l 4310)) (.n (.l 4764) (.l 1332) (.l 3755))) (.n (.n (.l 5071) (.l 2675) (.l 2724)) (.n (.l 4254) (.l 1262) (.l 6123)) (.n (.l 5006) (.l 1534) (.l 5889)))) (.n (.n (.n (.l 3421) (.l 2809) (.l 3643)) (.n (.l 3278) (.l 2122) (.l 4149)) (.n (.l 6293) (.l 1160) (.l 8164))) (.n (.n (.l 3336) (.l 2128) (.l 2605)) (.n (.l 4336) (.l 1896) (.l 5844)) (.n (.l 4910) (.l 1477) (.l 7342))) (.n (.n (.l 6686) (.l 1580) (.l 3162)) (.n (.l 3307) (.l 1228) (.l 9667)) (.n (.l 5026) (.l 1130) (.l 8345)))) (.n (.n (.n (.l 5477) (.l 4333) (.l 2781)) (.n (.l 4267) (.l 1885) (.l 6354)) (.n (.l 7284) (.l 1167) (.l 5887))) (.n (.n (.l 3239) (.l 1891) (.l 2784)) (.n (.l 3183) (.l 1193) (.l 7212)) (.n (.l 4308) (.l 1648) (.l 3499))) (.n (.n (.l 4404) (.l 1968) (.l 2618)) (.n (.l 3866) (.l 1302) (.l 5977)) (.n (.l 9749) (.l 1171) (.l 6017))))
private def kl9_3m_c4_65 : KLTree :=
  .n (.n (.n (.n (.l 5556) (.l 2500) (.l 3158)) (.n (.l 2909) (.l 2220) (.l 4654)) (.n (.l 8411) (.l 1267) (.l 6036))) (.n (.n (.l 3075) (.l 1752) (.l 2310)) (.n (.l 5449) (.l 2048) (.l 5157)) (.n (.l 4878) (.l 1142) (.l 3138))) (.n (.n (.l 5150) (.l 2820) (.l 2965)) (.n (.l 3221) (.l 1424) (.l 6742)) (.n (.l 4539) (.l 1271) (.l 5764)))) (.n (.n (.n (.l 4929) (.l 2033) (.l 2591)) (.n (.l 3193) (.l 3507) (.l 4283)) (.n (.l 5486) (.l 1164) (.l 12224))) (.n (.n (.l 3457) (.l 1575) (.l 2196)) (.n (.l 4471) (.l 1472) (.l 6787)) (.n (.l 5329) (.l 1501) (.l 3625))) (.n (.n (.l 4913) (.l 2419) (.l 3418)) (.n (.l 3281) (.l 1190) (.l 10609)) (.n (.l 5521) (.l 1212) (.l 7430)))) (.n (.n (.n (.l 6327) (.l 2526) (.l 2639)) (.n (.l 3909) (.l 1831) (.l 5224)) (.n (.l 11053) (.l 1188) (.l 8935))) (.n (.n (.l 3533) (.l 1907) (.l 3077)) (.n (.l 3112) (.l 1479) (.l 6670)) (.n (.l 5403) (.l 1852) (.l 4451))) (.n (.n (.l 4565) (.l 2369) (.l 2706)) (.n (.l 3793) (.l 1205) (.l 9353)) (.n (.l 6734) (.l 1216) (.l 9600))))
private def kl9_3m_c4_66 : KLTree :=
  .n (.n (.n (.n (.l 4826) (.l 2058) (.l 3786)) (.n (.l 3089) (.l 1746) (.l 4087)) (.n (.l 6161) (.l 1435) (.l 5903))) (.n (.n (.l 4548) (.l 1547) (.l 2206)) (.n (.l 4323) (.l 1664) (.l 4835)) (.n (.l 4740) (.l 1164) (.l 2909))) (.n (.n (.l 4106) (.l 2229) (.l 3573)) (.n (.l 3190) (.l 1447) (.l 7955)) (.n (.l 4348) (.l 1370) (.l 4166)))) (.n (.n (.n (.l 4250) (.l 2599) (.l 3706)) (.n (.l 3929) (.l 2090) (.l 4918)) (.n (.l 6161) (.l 1616) (.l 7721))) (.n (.n (.l 3031) (.l 1805) (.l 2279)) (.n (.l 2850) (.l 1604) (.l 5377)) (.n (.l 4664) (.l 1692) (.l 4238))) (.n (.n (.l 6831) (.l 1665) (.l 4412)) (.n (.l 2758) (.l 1482) (.l 7891)) (.n (.l 6874) (.l 1204) (.l 14162)))) (.n (.n (.n (.l 4266) (.l 2868) (.l 2774)) (.n (.l 3550) (.l 1844) (.l 4612)) (.n (.l 8831) (.l 1378) (.l 9523))) (.n (.n (.l 2980) (.l 1810) (.l 3121)) (.n (.l 3447) (.l 1455) (.l 8404)) (.n (.l 4436) (.l 1061) (.l 4130))) (.n (.n (.l 5131) (.l 2377) (.l 3019)) (.n (.l 3718) (.l 1165) (.l 7696)) (.n (.l 6029) (.l 1221) (.l 12064))))
private def kl9_3m_c4_67 : KLTree :=
  .n (.n (.n (.n (.l 4693) (.l 3277) (.l 4363)) (.n (.l 3700) (.l 2137) (.l 4751)) (.n (.l 12333) (.l 1187) (.l 5624))) (.n (.n (.l 3435) (.l 2239) (.l 2093)) (.n (.l 4671) (.l 2069) (.l 4345)) (.n (.l 4367) (.l 1466) (.l 3651))) (.n (.n (.l 5881) (.l 3179) (.l 2861)) (.n (.l 3869) (.l 1315) (.l 7908)) (.n (.l 4227) (.l 1370) (.l 4898)))) (.n (.n (.n (.l 3486) (.l 2128) (.l 3383)) (.n (.l 3646) (.l 2186) (.l 4328)) (.n (.l 6343) (.l 1506) (.l 9912))) (.n (.n (.l 3114) (.l 2730) (.l 2371)) (.n (.l 4245) (.l 1625) (.l 6345)) (.n (.l 4429) (.l 1379) (.l 4324))) (.n (.n (.l 5629) (.l 1751) (.l 2786)) (.n (.l 2789) (.l 1174) (.l 7565)) (.n (.l 5730) (.l 1057) (.l 7014)))) (.n (.n (.n (.l 4124) (.l 4307) (.l 2777)) (.n (.l 5543) (.l 1888) (.l 5014)) (.n (.l 7135) (.l 1224) (.l 6675))) (.n (.n (.l 3292) (.l 1661) (.l 2577)) (.n (.l 3394) (.l 1294) (.l 5909)) (.n (.l 5370) (.l 1427) (.l 4446))) (.n (.n (.l 4154) (.l 1920) (.l 3612)) (.n (.l 3085) (.l 1166) (.l 6701)) (.n (.l 6553) (.l 1389) (.l 5199))))
private def kl9_3m_c4_68 : KLTree :=
  .n (.n (.n (.n (.l 4928) (.l 3305) (.l 3384)) (.n (.l 2899) (.l 2074) (.l 4876)) (.n (.l 7087) (.l 1222) (.l 5522))) (.n (.n (.l 3509) (.l 2044) (.l 2748)) (.n (.l 4140) (.l 2294) (.l 4498)) (.n (.l 5260) (.l 1446) (.l 3307))) (.n (.n (.l 5903) (.l 2780) (.l 3132)) (.n (.l 4451) (.l 1528) (.l 6108)) (.n (.l 4479) (.l 1338) (.l 6301)))) (.n (.n (.n (.l 4221) (.l 2213) (.l 2742)) (.n (.l 3269) (.l 2473) (.l 3948)) (.n (.l 6996) (.l 1296) (.l 9769))) (.n (.n (.l 4163) (.l 1737) (.l 2315)) (.n (.l 3983) (.l 2079) (.l 6317)) (.n (.l 4969) (.l 1882) (.l 3963))) (.n (.n (.l 5815) (.l 1710) (.l 2771)) (.n (.l 3224) (.l 1160) (.l 11682)) (.n (.l 6275) (.l 1075) (.l 8632)))) (.n (.n (.n (.l 5714) (.l 3376) (.l 2899)) (.n (.l 3239) (.l 1548) (.l 4490)) (.n (.l 7811) (.l 1156) (.l 10295))) (.n (.n (.l 4154) (.l 1788) (.l 2349)) (.n (.l 2969) (.l 1456) (.l 6677)) (.n (.l 6330) (.l 1487) (.l 4010))) (.n (.n (.l 4390) (.l 2535) (.l 2379)) (.n (.l 2858) (.l 1350) (.l 7879)) (.n (.l 5506) (.l 1202) (.l 17104))))
private def kl9_3m_c4_69 : KLTree :=
  .n (.n (.n (.n (.l 5315) (.l 2078) (.l 4758)) (.n (.l 3658) (.l 1629) (.l 4323)) (.n (.l 5745) (.l 1397) (.l 5906))) (.n (.n (.l 4913) (.l 1596) (.l 2249)) (.n (.l 4226) (.l 1785) (.l 5645)) (.n (.l 5033) (.l 1265) (.l 2987))) (.n (.n (.l 4122) (.l 2454) (.l 3137)) (.n (.l 3601) (.l 1160) (.l 6403)) (.n (.l 4294) (.l 1604) (.l 5029)))) (.n (.n (.n (.l 3626) (.l 2459) (.l 4012)) (.n (.l 3243) (.l 2460) (.l 5512)) (.n (.l 5655) (.l 1295) (.l 8107))) (.n (.n (.l 3358) (.l 2276) (.l 2334)) (.n (.l 2896) (.l 2137) (.l 4696)) (.n (.l 3894) (.l 2024) (.l 4461))) (.n (.n (.l 7904) (.l 1752) (.l 3420)) (.n (.l 3049) (.l 1227) (.l 8111)) (.n (.l 6257) (.l 1047) (.l 11259)))) (.n (.n (.n (.l 4428) (.l 3172) (.l 3044)) (.n (.l 3205) (.l 2207) (.l 5316)) (.n (.l 11065) (.l 1265) (.l 8065))) (.n (.n (.l 2938) (.l 1862) (.l 2766)) (.n (.l 3388) (.l 1379) (.l 8007)) (.n (.l 4481) (.l 1167) (.l 4743))) (.n (.n (.l 5041) (.l 2629) (.l 3053)) (.n (.l 3096) (.l 1380) (.l 6528)) (.n (.l 6911) (.l 1544) (.l 8881))))
private def kl9_3m_c4_70 : KLTree :=
  .n (.n (.n (.n (.l 4608) (.l 3321) (.l 5714)) (.n (.l 3203) (.l 1972) (.l 5971)) (.n (.l 7628) (.l 1245) (.l 7314))) (.n (.n (.l 3182) (.l 1767) (.l 2170)) (.n (.l 5099) (.l 1862) (.l 4474)) (.n (.l 4901) (.l 1206) (.l 4061))) (.n (.n (.l 6108) (.l 4469) (.l 2487)) (.n (.l 3671) (.l 1136) (.l 6018)) (.n (.l 4524) (.l 1201) (.l 4995)))) (.n (.n (.n (.l 3218) (.l 2029) (.l 2649)) (.n (.l 3672) (.l 1907) (.l 5055)) (.n (.l 5946) (.l 1381) (.l 7164))) (.n (.n (.l 3753) (.l 2059) (.l 2265)) (.n (.l 4641) (.l 1806) (.l 6444)) (.n (.l 5288) (.l 1792) (.l 4328))) (.n (.n (.l 9018) (.l 1628) (.l 4008)) (.n (.l 3441) (.l 1214) (.l 9975)) (.n (.l 4570) (.l 1030) (.l 7077)))) (.n (.n (.n (.l 5406) (.l 3249) (.l 2952)) (.n (.l 3772) (.l 2094) (.l 6149)) (.n (.l 8308) (.l 1277) (.l 5846))) (.n (.n (.l 3389) (.l 1641) (.l 2437)) (.n (.l 4267) (.l 1379) (.l 8201)) (.n (.l 5999) (.l 1597) (.l 3798))) (.n (.n (.l 4376) (.l 2038) (.l 3221)) (.n (.l 3142) (.l 1242) (.l 5571)) (.n (.l 7257) (.l 1144) (.l 7704))))
private def kl9_3m_c4_71 : KLTree :=
  .n (.n (.n (.n (.l 4349) (.l 2915) (.l 3394)) (.n (.l 3015) (.l 2043) (.l 4565)) (.n (.l 7064) (.l 1257) (.l 4988))) (.n (.n (.l 3334) (.l 1735) (.l 2115)) (.n (.l 6496) (.l 2275) (.l 4971)) (.n (.l 7266) (.l 1098) (.l 2998))) (.n (.n (.l 5854) (.l 2284) (.l 2534)) (.n (.l 3744) (.l 1619) (.l 5991)) (.n (.l 4556) (.l 1312) (.l 4768)))) (.n (.n (.n (.l 4067) (.l 2070) (.l 3103)) (.n (.l 3351) (.l 3342) (.l 4239)) (.n (.l 6958) (.l 1348) (.l 11900))) (.n (.n (.l 3981) (.l 1651) (.l 2298)) (.n (.l 3346) (.l 1725) (.l 8803)) (.n (.l 4404) (.l 1935) (.l 3717))) (.n (.n (.l 6123) (.l 1936) (.l 2885)) (.n (.l 3020) (.l 1403) (.l 11758)) (.n (.l 6455) (.l 1162) (.l 9452)))) (.n (.n (.n (.l 5194) (.l 3375) (.l 2877)) (.n (.l 3666) (.l 1759) (.l 4292)) (.n (.l 9062) (.l 1107) (.l 7729))) (.n (.n (.l 3077) (.l 2352) (.l 2582)) (.n (.l 3461) (.l 1457) (.l 6273)) (.n (.l 5945) (.l 1291) (.l 3580))) (.n (.n (.l 5147) (.l 2214) (.l 2673)) (.n (.l 3476) (.l 1127) (.l 9039)) (.n (.l 7219) (.l 1196) (.l 8684))))
private def kl9_3m_c4_72 : KLTree :=
  .n (.n (.n (.n (.l 5059) (.l 2096) (.l 3215)) (.n (.l 3257) (.l 1586) (.l 4329)) (.n (.l 5707) (.l 1345) (.l 5447))) (.n (.n (.l 3834) (.l 1764) (.l 2149)) (.n (.l 3826) (.l 1729) (.l 5066)) (.n (.l 4981) (.l 1268) (.l 2901))) (.n (.n (.l 4248) (.l 2316) (.l 3379)) (.n (.l 3335) (.l 1693) (.l 6480)) (.n (.l 5516) (.l 1576) (.l 4416)))) (.n (.n (.n (.l 3535) (.l 2303) (.l 3251)) (.n (.l 3790) (.l 2184) (.l 4859)) (.n (.l 6092) (.l 1950) (.l 8391))) (.n (.n (.l 3365) (.l 1634) (.l 2362)) (.n (.l 2923) (.l 1793) (.l 5359)) (.n (.l 4502) (.l 1984) (.l 4750))) (.n (.n (.l 9350) (.l 1612) (.l 3381)) (.n (.l 2721) (.l 1382) (.l 8553)) (.n (.l 7291) (.l 1220) (.l 8790)))) (.n (.n (.n (.l 4769) (.l 3687) (.l 3039)) (.n (.l 3229) (.l 1594) (.l 4043)) (.n (.l 9088) (.l 1223) (.l 6785))) (.n (.n (.l 3096) (.l 1817) (.l 2802)) (.n (.l 3342) (.l 1380) (.l 8112)) (.n (.l 4082) (.l 1165) (.l 5327))) (.n (.n (.l 5081) (.l 2559) (.l 2800)) (.n (.l 4619) (.l 1130) (.l 7864)) (.n (.l 6053) (.l 1424) (.l 13740))))
private def kl9_3m_c4_73 : KLTree :=
  .n (.n (.n (.n (.l 3871) (.l 3576) (.l 3995)) (.n (.l 3214) (.l 1967) (.l 4621)) (.n (.l 7032) (.l 1352) (.l 6545))) (.n (.n (.l 4161) (.l 1872) (.l 2088)) (.n (.l 3997) (.l 1577) (.l 4303)) (.n (.l 5059) (.l 1351) (.l 4028))) (.n (.n (.l 4485) (.l 2597) (.l 2879)) (.n (.l 4190) (.l 1188) (.l 6921)) (.n (.l 5793) (.l 1394) (.l 5605)))) (.n (.n (.n (.l 3508) (.l 2956) (.l 3467)) (.n (.l 3358) (.l 2191) (.l 5055)) (.n (.l 6198) (.l 1159) (.l 9257))) (.n (.n (.l 3238) (.l 2009) (.l 2238)) (.n (.l 3961) (.l 1932) (.l 6526)) (.n (.l 4974) (.l 1487) (.l 5254))) (.n (.n (.l 6354) (.l 1658) (.l 3583)) (.n (.l 3397) (.l 1254) (.l 11768)) (.n (.l 4992) (.l 1061) (.l 7294)))) (.n (.n (.n (.l 5715) (.l 5278) (.l 3055)) (.n (.l 4516) (.l 1801) (.l 5984)) (.n (.l 7017) (.l 1292) (.l 6419))) (.n (.n (.l 3308) (.l 1720) (.l 2811)) (.n (.l 3873) (.l 1233) (.l 7091)) (.n (.l 4388) (.l 1714) (.l 3732))) (.n (.n (.l 4599) (.l 1754) (.l 2739)) (.n (.l 3880) (.l 1191) (.l 5861)) (.n (.l 10251) (.l 1155) (.l 6484))))
private def kl9_3m_c4_74 : KLTree :=
  .n (.n (.n (.n (.l 4950) (.l 2394) (.l 3656)) (.n (.l 2938) (.l 2396) (.l 4938)) (.n (.l 7713) (.l 1206) (.l 5405))) (.n (.n (.l 3115) (.l 1858) (.l 2283)) (.n (.l 4671) (.l 2024) (.l 4718)) (.n (.l 4999) (.l 1114) (.l 3084))) (.n (.n (.l 6178) (.l 2744) (.l 2690)) (.n (.l 3274) (.l 1418) (.l 6460)) (.n (.l 4210) (.l 1259) (.l 6932)))) (.n (.n (.n (.l 4166) (.l 2495) (.l 2636)) (.n (.l 3317) (.l 2977) (.l 3977)) (.n (.l 5824) (.l 1245) (.l 9593))) (.n (.n (.l 3727) (.l 1796) (.l 2096)) (.n (.l 4334) (.l 1421) (.l 5875)) (.n (.l 4356) (.l 1553) (.l 3438))) (.n (.n (.l 5079) (.l 2022) (.l 3142)) (.n (.l 3111) (.l 1370) (.l 9558)) (.n (.l 6159) (.l 1232) (.l 7453)))) (.n (.n (.n (.l 7989) (.l 2933) (.l 2715)) (.n (.l 3596) (.l 1700) (.l 4535)) (.n (.l 9143) (.l 1258) (.l 7499))) (.n (.n (.l 3052) (.l 1837) (.l 3061)) (.n (.l 3237) (.l 1536) (.l 5981)) (.n (.l 6547) (.l 1473) (.l 4062))) (.n (.n (.l 4294) (.l 2483) (.l 2481)) (.n (.l 3285) (.l 1274) (.l 8880)) (.n (.l 7008) (.l 1374) (.l 7491))))
private def kl9_3m_c4_75 : KLTree :=
  .n (.n (.n (.n (.l 4239) (.l 2163) (.l 4478)) (.n (.l 3104) (.l 1662) (.l 4117)) (.n (.l 6007) (.l 1331) (.l 6171))) (.n (.n (.l 3745) (.l 1451) (.l 2076)) (.n (.l 3700) (.l 1527) (.l 4424)) (.n (.l 5077) (.l 1232) (.l 3226))) (.n (.n (.l 4980) (.l 2155) (.l 3711)) (.n (.l 3995) (.l 1388) (.l 7177)) (.n (.l 5102) (.l 1388) (.l 4578)))) (.n (.n (.n (.l 3561) (.l 2418) (.l 3563)) (.n (.l 3775) (.l 2135) (.l 4816)) (.n (.l 6576) (.l 1470) (.l 6917))) (.n (.n (.l 3106) (.l 1909) (.l 2085)) (.n (.l 2939) (.l 1693) (.l 5502)) (.n (.l 4486) (.l 1642) (.l 3601))) (.n (.n (.l 6059) (.l 1747) (.l 4016)) (.n (.l 2695) (.l 1549) (.l 10105)) (.n (.l 6744) (.l 1282) (.l 12586)))) (.n (.n (.n (.l 4372) (.l 2689) (.l 2777)) (.n (.l 3556) (.l 1866) (.l 5232)) (.n (.l 10421) (.l 1150) (.l 7641))) (.n (.n (.l 2969) (.l 1835) (.l 2867)) (.n (.l 3171) (.l 1426) (.l 8102)) (.n (.l 5505) (.l 1127) (.l 4526))) (.n (.n (.l 4900) (.l 2488) (.l 2773)) (.n (.l 4071) (.l 1146) (.l 7452)) (.n (.l 6009) (.l 1257) (.l 11123))))
private def kl9_3m_c4_76 : KLTree :=
  .n (.n (.n (.n (.l 5165) (.l 3085) (.l 3942)) (.n (.l 3969) (.l 2470) (.l 4196)) (.n (.l 9192) (.l 1411) (.l 6015))) (.n (.n (.l 4099) (.l 2190) (.l 1959)) (.n (.l 4550) (.l 1684) (.l 5422)) (.n (.l 4493) (.l 1462) (.l 3342))) (.n (.n (.l 5551) (.l 3208) (.l 2985)) (.n (.l 3836) (.l 1212) (.l 6933)) (.n (.l 4562) (.l 1270) (.l 5190)))) (.n (.n (.n (.l 3296) (.l 2802) (.l 3174)) (.n (.l 3813) (.l 1946) (.l 4248)) (.n (.l 7851) (.l 1421) (.l 10495))) (.n (.n (.l 3338) (.l 2800) (.l 2169)) (.n (.l 3683) (.l 1855) (.l 6632)) (.n (.l 5056) (.l 1279) (.l 5139))) (.n (.n (.l 5461) (.l 1671) (.l 2797)) (.n (.l 2835) (.l 1170) (.l 7934)) (.n (.l 5242) (.l 1056) (.l 7898)))) (.n (.n (.n (.l 4678) (.l 3742) (.l 2419)) (.n (.l 4888) (.l 1738) (.l 5155)) (.n (.l 7794) (.l 1276) (.l 5782))) (.n (.n (.l 3421) (.l 1785) (.l 2532)) (.n (.l 3391) (.l 1282) (.l 5802)) (.n (.l 4614) (.l 1625) (.l 4979))) (.n (.n (.l 4263) (.l 1883) (.l 3063)) (.n (.l 3683) (.l 1214) (.l 5709)) (.n (.l 8014) (.l 1449) (.l 6215))))
private def kl9_3m_c4_77 : KLTree :=
  .n (.n (.n (.n (.l 4407) (.l 3152) (.l 3359)) (.n (.l 3323) (.l 1930) (.l 5043)) (.n (.l 7814) (.l 1196) (.l 6353))) (.n (.n (.l 3139) (.l 1997) (.l 2534)) (.n (.l 4809) (.l 2371) (.l 4692)) (.n (.l 5415) (.l 1166) (.l 3340))) (.n (.n (.l 5449) (.l 2523) (.l 2748)) (.n (.l 3832) (.l 1704) (.l 5435)) (.n (.l 4142) (.l 1195) (.l 4895)))) (.n (.n (.n (.l 4253) (.l 2309) (.l 2691)) (.n (.l 3213) (.l 2560) (.l 3990)) (.n (.l 7733) (.l 1330) (.l 10048))) (.n (.n (.l 3809) (.l 1662) (.l 2264)) (.n (.l 3831) (.l 1759) (.l 5922)) (.n (.l 4474) (.l 1750) (.l 4765))) (.n (.n (.l 6243) (.l 1584) (.l 2997)) (.n (.l 3710) (.l 1167) (.l 14197)) (.n (.l 6363) (.l 1045) (.l 9505)))) (.n (.n (.n (.l 5112) (.l 2674) (.l 2820)) (.n (.l 3067) (.l 1557) (.l 4481)) (.n (.l 7236) (.l 1086) (.l 11169))) (.n (.n (.l 4168) (.l 1971) (.l 2343)) (.n (.l 3129) (.l 1582) (.l 6732)) (.n (.l 5476) (.l 1492) (.l 3933))) (.n (.n (.l 4386) (.l 2351) (.l 2672)) (.n (.l 3047) (.l 1556) (.l 8299)) (.n (.l 5651) (.l 1071) (.l 10662))))
private def kl9_3m_c4_78 : KLTree :=
  .n (.n (.n (.n (.l 4973) (.l 2153) (.l 3794)) (.n (.l 3539) (.l 1545) (.l 4617)) (.n (.l 6533) (.l 1215) (.l 6105))) (.n (.n (.l 4241) (.l 1459) (.l 2083)) (.n (.l 3909) (.l 1659) (.l 4361)) (.n (.l 5070) (.l 1270) (.l 3059))) (.n (.n (.l 4231) (.l 2589) (.l 3842)) (.n (.l 3868) (.l 1192) (.l 6029)) (.n (.l 4496) (.l 1376) (.l 4762)))) (.n (.n (.n (.l 3832) (.l 2228) (.l 4528)) (.n (.l 3718) (.l 3379) (.l 5432)) (.n (.l 5815) (.l 1413) (.l 8898))) (.n (.n (.l 3309) (.l 2248) (.l 2182)) (.n (.l 2866) (.l 1630) (.l 4756)) (.n (.l 3967) (.l 2434) (.l 3941))) (.n (.n (.l 6298) (.l 1707) (.l 3084)) (.n (.l 2982) (.l 1492) (.l 8036)) (.n (.l 6411) (.l 1132) (.l 8983)))) (.n (.n (.n (.l 4348) (.l 3396) (.l 3857)) (.n (.l 3436) (.l 1929) (.l 5640)) (.n (.l 11203) (.l 1221) (.l 7651))) (.n (.n (.l 3443) (.l 1867) (.l 2549)) (.n (.l 3334) (.l 1325) (.l 9328)) (.n (.l 4637) (.l 1095) (.l 4673))) (.n (.n (.l 4868) (.l 2732) (.l 2793)) (.n (.l 3343) (.l 1160) (.l 6057)) (.n (.l 6491) (.l 1731) (.l 8419))))
private def kl9_3m_c4_79 : KLTree :=
  .n (.n (.n (.n (.l 4354) (.l 2635) (.l 4893)) (.n (.l 3769) (.l 1681) (.l 4922)) (.n (.l 7782) (.l 1258) (.l 8903))) (.n (.n (.l 2913) (.l 1864) (.l 2363)) (.n (.l 5938) (.l 2141) (.l 4429)) (.n (.l 4662) (.l 1451) (.l 3706))) (.n (.n (.l 5661) (.l 3841) (.l 2395)) (.n (.l 4382) (.l 1167) (.l 7033)) (.n (.l 5360) (.l 1227) (.l 4799)))) (.n (.n (.n (.l 3305) (.l 2182) (.l 3056)) (.n (.l 3189) (.l 1903) (.l 4251)) (.n (.l 6260) (.l 1348) (.l 7426))) (.n (.n (.l 3577) (.l 2453) (.l 2571)) (.n (.l 4479) (.l 1588) (.l 6055)) (.n (.l 5779) (.l 1386) (.l 4268))) (.n (.n (.l 7192) (.l 1912) (.l 3240)) (.n (.l 3097) (.l 1164) (.l 8358)) (.n (.l 4567) (.l 1010) (.l 6833)))) (.n (.n (.n (.l 5117) (.l 3905) (.l 2636)) (.n (.l 3901) (.l 1836) (.l 8114)) (.n (.l 7746) (.l 1487) (.l 6082))) (.n (.n (.l 3096) (.l 1684) (.l 2526)) (.n (.l 3524) (.l 1235) (.l 8484)) (.n (.l 5658) (.l 1380) (.l 3781))) (.n (.n (.l 5356) (.l 1964) (.l 3218)) (.n (.l 3224) (.l 1282) (.l 5737)) (.n (.l 7734) (.l 1380) (.l 6380))))
private def kl9_3m_c4_80 : KLTree :=
  .n (.n (.n (.n (.l 5073) (.l 2928) (.l 3193)) (.n (.l 3089) (.l 2042) (.l 4482)) (.n (.l 6368) (.l 1204) (.l 5238))) (.n (.n (.l 3475) (.l 1676) (.l 2155)) (.n (.l 6345) (.l 1915) (.l 4911)) (.n (.l 6584) (.l 1172) (.l 3288))) (.n (.n (.l 6767) (.l 2117) (.l 2722)) (.n (.l 3913) (.l 1589) (.l 6599)) (.n (.l 4438) (.l 1450) (.l 5187)))) (.n (.n (.n (.l 4288) (.l 2179) (.l 3041)) (.n (.l 3169) (.l 2360) (.l 3937)) (.n (.l 5817) (.l 1288) (.l 12595))) (.n (.n (.l 3681) (.l 1737) (.l 2421)) (.n (.l 3260) (.l 1632) (.l 6389)) (.n (.l 5250) (.l 2225) (.l 4282))) (.n (.n (.l 5118) (.l 2008) (.l 2984)) (.n (.l 2888) (.l 1340) (.l 12116)) (.n (.l 6362) (.l 1161) (.l 10176)))) (.n (.n (.n (.l 4803) (.l 2902) (.l 3334)) (.n (.l 4116) (.l 2007) (.l 4086)) (.n (.l 9666) (.l 1158) (.l 8644))) (.n (.n (.l 3803) (.l 2467) (.l 2229)) (.n (.l 3303) (.l 1607) (.l 7540)) (.n (.l 6381) (.l 1222) (.l 3843))) (.n (.n (.l 5834) (.l 2384) (.l 2637)) (.n (.l 3308) (.l 1425) (.l 9031)) (.n (.l 8172) (.l 1240) (.l 13795))))
private def kl9_3m_sub0 : KLTree :=
  .n (.n (.n kl9_3m_c4_0 kl9_3m_c4_1 kl9_3m_c4_2) (.n kl9_3m_c4_3 kl9_3m_c4_4 kl9_3m_c4_5) (.n kl9_3m_c4_6 kl9_3m_c4_7 kl9_3m_c4_8)) (.n (.n kl9_3m_c4_9 kl9_3m_c4_10 kl9_3m_c4_11) (.n kl9_3m_c4_12 kl9_3m_c4_13 kl9_3m_c4_14) (.n kl9_3m_c4_15 kl9_3m_c4_16 kl9_3m_c4_17)) (.n (.n kl9_3m_c4_18 kl9_3m_c4_19 kl9_3m_c4_20) (.n kl9_3m_c4_21 kl9_3m_c4_22 kl9_3m_c4_23) (.n kl9_3m_c4_24 kl9_3m_c4_25 kl9_3m_c4_26))
private def kl9_3m_sub1 : KLTree :=
  .n (.n (.n kl9_3m_c4_27 kl9_3m_c4_28 kl9_3m_c4_29) (.n kl9_3m_c4_30 kl9_3m_c4_31 kl9_3m_c4_32) (.n kl9_3m_c4_33 kl9_3m_c4_34 kl9_3m_c4_35)) (.n (.n kl9_3m_c4_36 kl9_3m_c4_37 kl9_3m_c4_38) (.n kl9_3m_c4_39 kl9_3m_c4_40 kl9_3m_c4_41) (.n kl9_3m_c4_42 kl9_3m_c4_43 kl9_3m_c4_44)) (.n (.n kl9_3m_c4_45 kl9_3m_c4_46 kl9_3m_c4_47) (.n kl9_3m_c4_48 kl9_3m_c4_49 kl9_3m_c4_50) (.n kl9_3m_c4_51 kl9_3m_c4_52 kl9_3m_c4_53))
private def kl9_3m_sub2 : KLTree :=
  .n (.n (.n kl9_3m_c4_54 kl9_3m_c4_55 kl9_3m_c4_56) (.n kl9_3m_c4_57 kl9_3m_c4_58 kl9_3m_c4_59) (.n kl9_3m_c4_60 kl9_3m_c4_61 kl9_3m_c4_62)) (.n (.n kl9_3m_c4_63 kl9_3m_c4_64 kl9_3m_c4_65) (.n kl9_3m_c4_66 kl9_3m_c4_67 kl9_3m_c4_68) (.n kl9_3m_c4_69 kl9_3m_c4_70 kl9_3m_c4_71)) (.n (.n kl9_3m_c4_72 kl9_3m_c4_73 kl9_3m_c4_74) (.n kl9_3m_c4_75 kl9_3m_c4_76 kl9_3m_c4_77) (.n kl9_3m_c4_78 kl9_3m_c4_79 kl9_3m_c4_80))
private def kl9_3m_ct : KLTree :=
  .n kl9_3m_sub0 kl9_3m_sub1 kl9_3m_sub2
private def kl9_3m_w4_0 : KLTree :=
  .n (.n (.n (.n (.l 4337) (.l 2073) (.l 3138)) (.n (.l 3044) (.l 1615) (.l 4204)) (.n (.l 5533) (.l 1255) (.l 5595))) (.n (.n (.l 3496) (.l 1537) (.l 2095)) (.n (.l 3679) (.l 1673) (.l 4910)) (.n (.l 4974) (.l 1317) (.l 2948))) (.n (.n (.l 4310) (.l 2294) (.l 3253)) (.n (.l 3349) (.l 1366) (.l 6337)) (.n (.l 4673) (.l 1822) (.l 3931)))) (.n (.n (.n (.l 3511) (.l 2300) (.l 3562)) (.n (.l 3350) (.l 2553) (.l 4491)) (.n (.l 5774) (.l 1410) (.l 7986))) (.n (.n (.l 3033) (.l 1589) (.l 2540)) (.n (.l 3239) (.l 2066) (.l 5280)) (.n (.l 4101) (.l 1716) (.l 4399))) (.n (.n (.l 7944) (.l 1537) (.l 3464)) (.n (.l 2820) (.l 1317) (.l 7156)) (.n (.l 7453) (.l 1086) (.l 9844)))) (.n (.n (.n (.l 4464) (.l 3906) (.l 2626)) (.n (.l 3323) (.l 1699) (.l 3953)) (.n (.l 11494) (.l 1204) (.l 6849))) (.n (.n (.l 2999) (.l 1951) (.l 2954)) (.n (.l 3515) (.l 1348) (.l 9828)) (.n (.l 4440) (.l 1107) (.l 4579))) (.n (.n (.l 4913) (.l 2167) (.l 2608)) (.n (.l 3881) (.l 1130) (.l 8443)) (.n (.l 6123) (.l 1375) (.l 11111))))
private def kl9_3m_w4_1 : KLTree :=
  .n (.n (.n (.n (.l 3791) (.l 3158) (.l 4859)) (.n (.l 3268) (.l 2055) (.l 4246)) (.n (.l 7814) (.l 1414) (.l 5157))) (.n (.n (.l 3645) (.l 1825) (.l 2097)) (.n (.l 3847) (.l 1562) (.l 4308)) (.n (.l 4432) (.l 1267) (.l 3809))) (.n (.n (.l 4751) (.l 2719) (.l 2743)) (.n (.l 4861) (.l 1226) (.l 5882)) (.n (.l 4973) (.l 1314) (.l 5784)))) (.n (.n (.n (.l 3288) (.l 2557) (.l 3335)) (.n (.l 3059) (.l 2040) (.l 5053)) (.n (.l 6138) (.l 1126) (.l 9543))) (.n (.n (.l 3388) (.l 2117) (.l 2473)) (.n (.l 3629) (.l 1784) (.l 5232)) (.n (.l 4403) (.l 1410) (.l 5348))) (.n (.n (.l 6814) (.l 1612) (.l 3246)) (.n (.l 3016) (.l 1133) (.l 9226)) (.n (.l 4824) (.l 1149) (.l 6657)))) (.n (.n (.n (.l 5384) (.l 4766) (.l 2718)) (.n (.l 3764) (.l 1809) (.l 5044)) (.n (.l 7714) (.l 1278) (.l 5584))) (.n (.n (.l 3100) (.l 1699) (.l 2680)) (.n (.l 3174) (.l 1197) (.l 6271)) (.n (.l 4242) (.l 1845) (.l 3861))) (.n (.n (.l 4537) (.l 1698) (.l 2763)) (.n (.l 3435) (.l 1126) (.l 6324)) (.n (.l 8104) (.l 1134) (.l 6913))))
private def kl9_3m_w4_2 : KLTree :=
  .n (.n (.n (.n (.l 5512) (.l 2242) (.l 3674)) (.n (.l 3192) (.l 2599) (.l 4404)) (.n (.l 7501) (.l 1150) (.l 5515))) (.n (.n (.l 3204) (.l 1574) (.l 1966)) (.n (.l 4581) (.l 1812) (.l 4394)) (.n (.l 4902) (.l 1083) (.l 3198))) (.n (.n (.l 5534) (.l 2913) (.l 3027)) (.n (.l 3311) (.l 1399) (.l 5978)) (.n (.l 4103) (.l 1295) (.l 6653)))) (.n (.n (.n (.l 4099) (.l 2073) (.l 2556)) (.n (.l 3119) (.l 2792) (.l 4085)) (.n (.l 5803) (.l 1211) (.l 11599))) (.n (.n (.l 3516) (.l 1543) (.l 2252)) (.n (.l 3931) (.l 1488) (.l 6844)) (.n (.l 5101) (.l 1419) (.l 3753))) (.n (.n (.l 5417) (.l 1789) (.l 3158)) (.n (.l 2899) (.l 1194) (.l 8924)) (.n (.l 6300) (.l 1239) (.l 7192)))) (.n (.n (.n (.l 5559) (.l 2614) (.l 2686)) (.n (.l 3783) (.l 1650) (.l 4266)) (.n (.l 10424) (.l 1090) (.l 8127))) (.n (.n (.l 3356) (.l 1828) (.l 2969)) (.n (.l 3384) (.l 1572) (.l 6656)) (.n (.l 6076) (.l 1488) (.l 3739))) (.n (.n (.l 4534) (.l 2013) (.l 2370)) (.n (.l 3478) (.l 1219) (.l 10408)) (.n (.l 6791) (.l 1321) (.l 7754))))
private def kl9_3m_w4_3 : KLTree :=
  .n (.n (.n (.n (.l 5006) (.l 2308) (.l 3327)) (.n (.l 3214) (.l 1538) (.l 4071)) (.n (.l 5648) (.l 1357) (.l 5932))) (.n (.n (.l 4077) (.l 1595) (.l 2022)) (.n (.l 3805) (.l 1599) (.l 4370)) (.n (.l 5207) (.l 1183) (.l 2776))) (.n (.n (.l 4185) (.l 2257) (.l 3251)) (.n (.l 3433) (.l 1243) (.l 6671)) (.n (.l 4297) (.l 1440) (.l 4290)))) (.n (.n (.n (.l 3596) (.l 2377) (.l 4055)) (.n (.l 3418) (.l 2002) (.l 4227)) (.n (.l 5905) (.l 1801) (.l 7730))) (.n (.n (.l 2980) (.l 2012) (.l 2199)) (.n (.l 2954) (.l 1763) (.l 5650)) (.n (.l 3872) (.l 1551) (.l 3576))) (.n (.n (.l 6599) (.l 1576) (.l 4293)) (.n (.l 2737) (.l 1548) (.l 7345)) (.n (.l 5784) (.l 1202) (.l 11728)))) (.n (.n (.n (.l 4076) (.l 2654) (.l 2525)) (.n (.l 3294) (.l 1589) (.l 5288)) (.n (.l 9087) (.l 1336) (.l 7552))) (.n (.n (.l 3014) (.l 1805) (.l 2637)) (.n (.l 3169) (.l 1359) (.l 6881)) (.n (.l 4634) (.l 1085) (.l 4604))) (.n (.n (.l 4801) (.l 2212) (.l 2537)) (.n (.l 3669) (.l 1101) (.l 7032)) (.n (.l 5596) (.l 1141) (.l 9254))))
private def kl9_3m_w4_4 : KLTree :=
  .n (.n (.n (.n (.l 4735) (.l 2754) (.l 3727)) (.n (.l 3415) (.l 2015) (.l 4456)) (.n (.l 8427) (.l 1225) (.l 5723))) (.n (.n (.l 3534) (.l 1876) (.l 1933)) (.n (.l 4940) (.l 1856) (.l 4499)) (.n (.l 4231) (.l 1480) (.l 3868))) (.n (.n (.l 5484) (.l 2696) (.l 2886)) (.n (.l 3704) (.l 1249) (.l 7405)) (.n (.l 4305) (.l 1377) (.l 5040)))) (.n (.n (.n (.l 3804) (.l 2235) (.l 3070)) (.n (.l 3773) (.l 2241) (.l 4496)) (.n (.l 6453) (.l 1332) (.l 10833))) (.n (.n (.l 3096) (.l 2228) (.l 2305)) (.n (.l 3785) (.l 1773) (.l 5541)) (.n (.l 4869) (.l 1418) (.l 4505))) (.n (.n (.l 5372) (.l 1928) (.l 2736)) (.n (.l 2669) (.l 1186) (.l 7327)) (.n (.l 5031) (.l 1020) (.l 7617)))) (.n (.n (.n (.l 4167) (.l 3404) (.l 2509)) (.n (.l 3924) (.l 1792) (.l 4932)) (.n (.l 8699) (.l 1204) (.l 5836))) (.n (.n (.l 3274) (.l 1717) (.l 2386)) (.n (.l 3380) (.l 1204) (.l 5801)) (.n (.l 5087) (.l 1484) (.l 4492))) (.n (.n (.l 4132) (.l 1832) (.l 3081)) (.n (.l 3329) (.l 1164) (.l 5676)) (.n (.l 7257) (.l 1421) (.l 5486))))
private def kl9_3m_w4_5 : KLTree :=
  .n (.n (.n (.n (.l 4377) (.l 2890) (.l 3620)) (.n (.l 3084) (.l 2311) (.l 4681)) (.n (.l 7391) (.l 1216) (.l 5612))) (.n (.n (.l 3271) (.l 1632) (.l 2611)) (.n (.l 4382) (.l 2485) (.l 4313)) (.n (.l 4772) (.l 1176) (.l 3094))) (.n (.n (.l 5695) (.l 2626) (.l 2756)) (.n (.l 3507) (.l 1367) (.l 5277)) (.n (.l 4663) (.l 1358) (.l 4827)))) (.n (.n (.n (.l 3507) (.l 2464) (.l 2598)) (.n (.l 3336) (.l 2270) (.l 3811)) (.n (.l 6824) (.l 1274) (.l 9376))) (.n (.n (.l 3867) (.l 1886) (.l 2284)) (.n (.l 3653) (.l 1831) (.l 5782)) (.n (.l 4081) (.l 1705) (.l 3640))) (.n (.n (.l 5444) (.l 1661) (.l 2881)) (.n (.l 3136) (.l 1251) (.l 11211)) (.n (.l 6319) (.l 1057) (.l 9573)))) (.n (.n (.n (.l 5828) (.l 2746) (.l 2778)) (.n (.l 3004) (.l 1503) (.l 4220)) (.n (.l 7176) (.l 1123) (.l 8813))) (.n (.n (.l 3447) (.l 1983) (.l 2199)) (.n (.l 2952) (.l 1432) (.l 6734)) (.n (.l 5649) (.l 1436) (.l 3682))) (.n (.n (.l 4979) (.l 2150) (.l 2384)) (.n (.l 3104) (.l 1467) (.l 7428)) (.n (.l 5575) (.l 1142) (.l 11630))))
private def kl9_3m_w4_6 : KLTree :=
  .n (.n (.n (.n (.l 4760) (.l 2227) (.l 3900)) (.n (.l 3068) (.l 1547) (.l 4579)) (.n (.l 5545) (.l 1393) (.l 5468))) (.n (.n (.l 4875) (.l 1486) (.l 2079)) (.n (.l 3764) (.l 1582) (.l 4747)) (.n (.l 4703) (.l 1249) (.l 2771))) (.n (.n (.l 4219) (.l 2395) (.l 2956)) (.n (.l 3200) (.l 1092) (.l 6005)) (.n (.l 4302) (.l 1538) (.l 4366)))) (.n (.n (.n (.l 3602) (.l 2283) (.l 4189)) (.n (.l 3446) (.l 2629) (.l 4767)) (.n (.l 5122) (.l 1383) (.l 9027))) (.n (.n (.l 3023) (.l 1938) (.l 2326)) (.n (.l 2984) (.l 1678) (.l 4652)) (.n (.l 4063) (.l 2374) (.l 4133))) (.n (.n (.l 6815) (.l 1624) (.l 3011)) (.n (.l 3065) (.l 1337) (.l 8305)) (.n (.l 6120) (.l 1044) (.l 11599)))) (.n (.n (.n (.l 4762) (.l 3559) (.l 3546)) (.n (.l 3443) (.l 2056) (.l 4938)) (.n (.l 12718) (.l 1141) (.l 7194))) (.n (.n (.l 3057) (.l 1864) (.l 2456)) (.n (.l 3354) (.l 1316) (.l 7438)) (.n (.l 4520) (.l 1214) (.l 3984))) (.n (.n (.l 4829) (.l 2793) (.l 2851)) (.n (.l 3198) (.l 1124) (.l 6614)) (.n (.l 6400) (.l 1454) (.l 9059))))
private def kl9_3m_w4_7 : KLTree :=
  .n (.n (.n (.n (.l 4459) (.l 2928) (.l 4882)) (.n (.l 3410) (.l 1780) (.l 5220)) (.n (.l 8234) (.l 1146) (.l 5967))) (.n (.n (.l 3096) (.l 1650) (.l 1970)) (.n (.l 4971) (.l 2018) (.l 4671)) (.n (.l 4535) (.l 1189) (.l 3646))) (.n (.n (.l 5973) (.l 3037) (.l 2315)) (.n (.l 4254) (.l 1200) (.l 6154)) (.n (.l 4051) (.l 1241) (.l 5563)))) (.n (.n (.n (.l 3193) (.l 2174) (.l 2792)) (.n (.l 3559) (.l 2030) (.l 4149)) (.n (.l 5980) (.l 1417) (.l 7157))) (.n (.n (.l 3930) (.l 2277) (.l 2316)) (.n (.l 4925) (.l 1876) (.l 5768)) (.n (.l 5227) (.l 1426) (.l 4558))) (.n (.n (.l 6564) (.l 1610) (.l 3207)) (.n (.l 2821) (.l 1117) (.l 9276)) (.n (.l 4531) (.l 1026) (.l 7149)))) (.n (.n (.n (.l 4290) (.l 3405) (.l 2675)) (.n (.l 3455) (.l 1799) (.l 5460)) (.n (.l 7550) (.l 1280) (.l 5691))) (.n (.n (.l 3005) (.l 1586) (.l 2433)) (.n (.l 3632) (.l 1425) (.l 7088)) (.n (.l 6001) (.l 1418) (.l 3870))) (.n (.n (.l 4308) (.l 1885) (.l 2964)) (.n (.l 3026) (.l 1227) (.l 5516)) (.n (.l 8561) (.l 1248) (.l 6387))))
private def kl9_3m_w4_8 : KLTree :=
  .n (.n (.n (.n (.l 5062) (.l 2770) (.l 3265)) (.n (.l 2953) (.l 2134) (.l 4423)) (.n (.l 5983) (.l 1250) (.l 5110))) (.n (.n (.l 3178) (.l 1529) (.l 2120)) (.n (.l 5402) (.l 2184) (.l 5219)) (.n (.l 5362) (.l 1106) (.l 3138))) (.n (.n (.l 6935) (.l 2089) (.l 2986)) (.n (.l 3390) (.l 1827) (.l 5542)) (.n (.l 4321) (.l 1199) (.l 4992)))) (.n (.n (.n (.l 3958) (.l 1919) (.l 2707)) (.n (.l 3070) (.l 2554) (.l 4330)) (.n (.l 6645) (.l 1290) (.l 14039))) (.n (.n (.l 3275) (.l 1694) (.l 2306)) (.n (.l 3444) (.l 1671) (.l 6689)) (.n (.l 4202) (.l 1863) (.l 3852))) (.n (.n (.l 4933) (.l 1518) (.l 2669)) (.n (.l 2795) (.l 1473) (.l 9294)) (.n (.l 6052) (.l 1057) (.l 11074)))) (.n (.n (.n (.l 4835) (.l 2829) (.l 2763)) (.n (.l 3529) (.l 1614) (.l 4012)) (.n (.l 7755) (.l 1107) (.l 8324))) (.n (.n (.l 3266) (.l 2009) (.l 2435)) (.n (.l 2889) (.l 1483) (.l 6244)) (.n (.l 7474) (.l 1291) (.l 3603))) (.n (.n (.l 5069) (.l 2268) (.l 2629)) (.n (.l 3029) (.l 1224) (.l 7235)) (.n (.l 7775) (.l 1135) (.l 13374))))
private def kl9_3m_w4_9 : KLTree :=
  .n (.n (.n (.n (.l 4208) (.l 2214) (.l 3128)) (.n (.l 3323) (.l 1571) (.l 4244)) (.n (.l 5908) (.l 1251) (.l 5517))) (.n (.n (.l 3733) (.l 1477) (.l 2049)) (.n (.l 3413) (.l 1698) (.l 5475)) (.n (.l 4736) (.l 1340) (.l 2835))) (.n (.n (.l 4191) (.l 2517) (.l 3369)) (.n (.l 3457) (.l 1358) (.l 6284)) (.n (.l 4458) (.l 1594) (.l 3986)))) (.n (.n (.n (.l 3677) (.l 2358) (.l 3683)) (.n (.l 3339) (.l 2400) (.l 4353)) (.n (.l 5533) (.l 1596) (.l 7733))) (.n (.n (.l 3052) (.l 1605) (.l 2406)) (.n (.l 2906) (.l 1863) (.l 5191)) (.n (.l 3941) (.l 2032) (.l 5188))) (.n (.n (.l 7451) (.l 1535) (.l 3779)) (.n (.l 2818) (.l 1296) (.l 6756)) (.n (.l 6541) (.l 1229) (.l 9672)))) (.n (.n (.n (.l 4531) (.l 3401) (.l 3053)) (.n (.l 3231) (.l 1681) (.l 3827)) (.n (.l 9986) (.l 1091) (.l 6163))) (.n (.n (.l 3332) (.l 1730) (.l 3323)) (.n (.l 3576) (.l 1383) (.l 8370)) (.n (.l 4118) (.l 1068) (.l 4306))) (.n (.n (.l 4638) (.l 2576) (.l 2496)) (.n (.l 3780) (.l 1106) (.l 7730)) (.n (.l 6716) (.l 1379) (.l 11271))))
private def kl9_3m_w4_10 : KLTree :=
  .n (.n (.n (.n (.l 3970) (.l 3890) (.l 4452)) (.n (.l 3006) (.l 2181) (.l 4414)) (.n (.l 8812) (.l 1314) (.l 6523))) (.n (.n (.l 3625) (.l 1660) (.l 2042)) (.n (.l 3788) (.l 1545) (.l 4310)) (.n (.l 4518) (.l 1272) (.l 3489))) (.n (.n (.l 5071) (.l 2456) (.l 2709)) (.n (.l 4254) (.l 1262) (.l 6123)) (.n (.l 4774) (.l 1501) (.l 5314)))) (.n (.n (.n (.l 3421) (.l 2621) (.l 3643)) (.n (.l 3236) (.l 2122) (.l 4149)) (.n (.l 6293) (.l 1152) (.l 7725))) (.n (.n (.l 3186) (.l 2065) (.l 2605)) (.n (.l 3921) (.l 1896) (.l 5721)) (.n (.l 4656) (.l 1477) (.l 6114))) (.n (.n (.l 6404) (.l 1580) (.l 2960)) (.n (.l 3307) (.l 1152) (.l 9667)) (.n (.l 4886) (.l 1118) (.l 7653)))) (.n (.n (.n (.l 4969) (.l 4146) (.l 2683)) (.n (.l 4259) (.l 1885) (.l 6354)) (.n (.l 6977) (.l 1167) (.l 5702))) (.n (.n (.l 3209) (.l 1836) (.l 2784)) (.n (.l 3114) (.l 1193) (.l 7212)) (.n (.l 4282) (.l 1648) (.l 3403))) (.n (.n (.l 4404) (.l 1712) (.l 2618)) (.n (.l 3468) (.l 1270) (.l 5364)) (.n (.l 9749) (.l 1171) (.l 6017))))
private def kl9_3m_w4_11 : KLTree :=
  .n (.n (.n (.n (.l 4973) (.l 2500) (.l 3158)) (.n (.l 2909) (.l 2193) (.l 4449)) (.n (.l 8411) (.l 1256) (.l 5493))) (.n (.n (.l 3033) (.l 1650) (.l 2233)) (.n (.l 5422) (.l 1897) (.l 4727)) (.n (.l 4878) (.l 1142) (.l 3138))) (.n (.n (.l 5095) (.l 2615) (.l 2636)) (.n (.l 3205) (.l 1370) (.l 6742)) (.n (.l 4097) (.l 1250) (.l 5764)))) (.n (.n (.n (.l 4196) (.l 2033) (.l 2579)) (.n (.l 3183) (.l 3504) (.l 3928)) (.n (.l 5414) (.l 1164) (.l 10006))) (.n (.n (.l 3457) (.l 1529) (.l 2092)) (.n (.l 3972) (.l 1450) (.l 6018)) (.n (.l 5329) (.l 1461) (.l 3557))) (.n (.n (.l 4913) (.l 2012) (.l 3273)) (.n (.l 3281) (.l 1171) (.l 9893)) (.n (.l 5371) (.l 1112) (.l 7344)))) (.n (.n (.n (.l 5807) (.l 2526) (.l 2540)) (.n (.l 3685) (.l 1658) (.l 4721)) (.n (.l 9076) (.l 1101) (.l 8935))) (.n (.n (.l 3253) (.l 1871) (.l 2696)) (.n (.l 3112) (.l 1479) (.l 6433)) (.n (.l 5403) (.l 1624) (.l 4135))) (.n (.n (.l 4485) (.l 2201) (.l 2571)) (.n (.l 3525) (.l 1144) (.l 9353)) (.n (.l 6003) (.l 1216) (.l 8120))))
private def kl9_3m_w4_12 : KLTree :=
  .n (.n (.n (.n (.l 4760) (.l 2058) (.l 3786)) (.n (.l 2911) (.l 1706) (.l 4078)) (.n (.l 6161) (.l 1308) (.l 5903))) (.n (.n (.l 4506) (.l 1547) (.l 2115)) (.n (.l 4239) (.l 1620) (.l 4569)) (.n (.l 4616) (.l 1164) (.l 2909))) (.n (.n (.l 4106) (.l 2229) (.l 3413)) (.n (.l 3046) (.l 1440) (.l 7106)) (.n (.l 4345) (.l 1327) (.l 4166)))) (.n (.n (.n (.l 3690) (.l 2599) (.l 3597)) (.n (.l 3623) (.l 2046) (.l 4541)) (.n (.l 5839) (.l 1577) (.l 7145))) (.n (.n (.l 3031) (.l 1683) (.l 2141)) (.n (.l 2850) (.l 1604) (.l 5377)) (.n (.l 4256) (.l 1692) (.l 3550))) (.n (.n (.l 6804) (.l 1552) (.l 3708)) (.n (.l 2748) (.l 1427) (.l 7526)) (.n (.l 6874) (.l 1204) (.l 14162)))) (.n (.n (.n (.l 4266) (.l 2688) (.l 2755)) (.n (.l 3451) (.l 1643) (.l 4414)) (.n (.l 8669) (.l 1326) (.l 8204))) (.n (.n (.l 2953) (.l 1810) (.l 3121)) (.n (.l 3157) (.l 1436) (.l 7067)) (.n (.l 4436) (.l 1043) (.l 4068))) (.n (.n (.l 5131) (.l 2329) (.l 2797)) (.n (.l 3679) (.l 1165) (.l 7696)) (.n (.l 6023) (.l 1221) (.l 12064))))
private def kl9_3m_w4_13 : KLTree :=
  .n (.n (.n (.n (.l 4665) (.l 2916) (.l 4124)) (.n (.l 3407) (.l 2049) (.l 4715)) (.n (.l 10381) (.l 1187) (.l 5332))) (.n (.n (.l 3318) (.l 2166) (.l 1992)) (.n (.l 4304) (.l 1917) (.l 4345)) (.n (.l 4367) (.l 1321) (.l 3221))) (.n (.n (.l 5821) (.l 2898) (.l 2861)) (.n (.l 3843) (.l 1302) (.l 7908)) (.n (.l 4207) (.l 1370) (.l 4868)))) (.n (.n (.n (.l 3205) (.l 2122) (.l 3383)) (.n (.l 3508) (.l 1918) (.l 4145)) (.n (.l 6343) (.l 1506) (.l 9204))) (.n (.n (.l 3114) (.l 2371) (.l 2323)) (.n (.l 4245) (.l 1625) (.l 5784)) (.n (.l 4429) (.l 1379) (.l 4288))) (.n (.n (.l 5344) (.l 1751) (.l 2786)) (.n (.l 2789) (.l 1136) (.l 7486)) (.n (.l 5437) (.l 1057) (.l 7014)))) (.n (.n (.n (.l 4124) (.l 4307) (.l 2568)) (.n (.l 4805) (.l 1841) (.l 4572)) (.n (.l 7135) (.l 1224) (.l 6515))) (.n (.n (.l 3292) (.l 1661) (.l 2577)) (.n (.l 3394) (.l 1232) (.l 5879)) (.n (.l 5370) (.l 1360) (.l 4446))) (.n (.n (.l 4154) (.l 1808) (.l 3524)) (.n (.l 3052) (.l 1162) (.l 5856)) (.n (.l 6553) (.l 1287) (.l 5192))))
private def kl9_3m_w4_14 : KLTree :=
  .n (.n (.n (.n (.l 4705) (.l 2811) (.l 3384)) (.n (.l 2874) (.l 2074) (.l 4581)) (.n (.l 7087) (.l 1169) (.l 5522))) (.n (.n (.l 3369) (.l 1911) (.l 2381)) (.n (.l 4140) (.l 2083) (.l 4320)) (.n (.l 4990) (.l 1268) (.l 3307))) (.n (.n (.l 5445) (.l 2545) (.l 3125)) (.n (.l 4007) (.l 1528) (.l 5379)) (.n (.l 4206) (.l 1286) (.l 5889)))) (.n (.n (.n (.l 4221) (.l 2213) (.l 2616)) (.n (.l 3269) (.l 2473) (.l 3948)) (.n (.l 6996) (.l 1234) (.l 8708))) (.n (.n (.l 4132) (.l 1737) (.l 2146)) (.n (.l 3635) (.l 1774) (.l 6185)) (.n (.l 4631) (.l 1851) (.l 3739))) (.n (.n (.l 5663) (.l 1613) (.l 2771)) (.n (.l 3207) (.l 1160) (.l 11682)) (.n (.l 5588) (.l 1000) (.l 7857)))) (.n (.n (.n (.l 5303) (.l 3260) (.l 2808)) (.n (.l 3075) (.l 1548) (.l 4490)) (.n (.l 7082) (.l 1156) (.l 10295))) (.n (.n (.l 3886) (.l 1788) (.l 2279)) (.n (.l 2930) (.l 1314) (.l 6477)) (.n (.l 5511) (.l 1369) (.l 3666))) (.n (.n (.l 4241) (.l 2368) (.l 2379)) (.n (.l 2858) (.l 1292) (.l 7879)) (.n (.l 5506) (.l 1163) (.l 13921))))
private def kl9_3m_w4_15 : KLTree :=
  .n (.n (.n (.n (.l 5061) (.l 2078) (.l 4397)) (.n (.l 3565) (.l 1581) (.l 4055)) (.n (.l 5666) (.l 1291) (.l 5693))) (.n (.n (.l 4322) (.l 1522) (.l 2217)) (.n (.l 3942) (.l 1785) (.l 5216)) (.n (.l 4818) (.l 1257) (.l 2938))) (.n (.n (.l 4122) (.l 2398) (.l 2991)) (.n (.l 3502) (.l 1160) (.l 6132)) (.n (.l 4215) (.l 1594) (.l 4697)))) (.n (.n (.n (.l 3626) (.l 2241) (.l 3871)) (.n (.l 3243) (.l 2460) (.l 5512)) (.n (.l 5242) (.l 1295) (.l 7631))) (.n (.n (.l 3074) (.l 2249) (.l 2334)) (.n (.l 2896) (.l 1897) (.l 4696)) (.n (.l 3894) (.l 2024) (.l 4461))) (.n (.n (.l 7904) (.l 1619) (.l 3193)) (.n (.l 2985) (.l 1227) (.l 8071)) (.n (.l 5902) (.l 1047) (.l 9766)))) (.n (.n (.n (.l 4206) (.l 2906) (.l 3044)) (.n (.l 3205) (.l 1899) (.l 4860)) (.n (.l 11065) (.l 1245) (.l 6825))) (.n (.n (.l 2938) (.l 1775) (.l 2654)) (.n (.l 3365) (.l 1378) (.l 8007)) (.n (.l 4405) (.l 1089) (.l 4434))) (.n (.n (.l 5031) (.l 2451) (.l 2648)) (.n (.l 3045) (.l 1249) (.l 6370)) (.n (.l 6543) (.l 1416) (.l 8591))))
private def kl9_3m_w4_16 : KLTree :=
  .n (.n (.n (.n (.l 4323) (.l 3302) (.l 5658)) (.n (.l 3116) (.l 1900) (.l 5063)) (.n (.l 7349) (.l 1213) (.l 6550))) (.n (.n (.l 3167) (.l 1745) (.l 2008)) (.n (.l 4847) (.l 1862) (.l 4474)) (.n (.l 4901) (.l 1167) (.l 3952))) (.n (.n (.l 5377) (.l 3653) (.l 2384)) (.n (.l 3671) (.l 1136) (.l 5856)) (.n (.l 4524) (.l 1201) (.l 4604)))) (.n (.n (.n (.l 3184) (.l 2029) (.l 2634)) (.n (.l 3268) (.l 1841) (.l 4605)) (.n (.l 5946) (.l 1381) (.l 6952))) (.n (.n (.l 3745) (.l 2024) (.l 2200)) (.n (.l 4398) (.l 1784) (.l 6444)) (.n (.l 5007) (.l 1588) (.l 4267))) (.n (.n (.l 7718) (.l 1628) (.l 3635)) (.n (.l 3100) (.l 1136) (.l 9719)) (.n (.l 4570) (.l 1030) (.l 7077)))) (.n (.n (.n (.l 4953) (.l 3249) (.l 2596)) (.n (.l 3580) (.l 1923) (.l 6047)) (.n (.l 8171) (.l 1277) (.l 5780))) (.n (.n (.l 3389) (.l 1636) (.l 2437)) (.n (.l 3949) (.l 1201) (.l 7000)) (.n (.l 5167) (.l 1591) (.l 3715))) (.n (.n (.l 4376) (.l 2038) (.l 3221)) (.n (.l 3124) (.l 1233) (.l 5438)) (.n (.l 7195) (.l 1144) (.l 7512))))
private def kl9_3m_w4_17 : KLTree :=
  .n (.n (.n (.n (.l 4349) (.l 2656) (.l 3231)) (.n (.l 2955) (.l 2040) (.l 4380)) (.n (.l 6671) (.l 1225) (.l 4988))) (.n (.n (.l 3334) (.l 1735) (.l 2053)) (.n (.l 5473) (.l 1987) (.l 4774)) (.n (.l 6003) (.l 1098) (.l 2998))) (.n (.n (.l 5854) (.l 2063) (.l 2534)) (.n (.l 3674) (.l 1619) (.l 5991)) (.n (.l 4434) (.l 1312) (.l 4768)))) (.n (.n (.n (.l 3844) (.l 1964) (.l 3103)) (.n (.l 3351) (.l 2962) (.l 4000)) (.n (.l 5966) (.l 1201) (.l 11330))) (.n (.n (.l 3681) (.l 1651) (.l 2298)) (.n (.l 3297) (.l 1620) (.l 7454)) (.n (.l 4404) (.l 1816) (.l 3533))) (.n (.n (.l 5980) (.l 1695) (.l 2771)) (.n (.l 3020) (.l 1403) (.l 11685)) (.n (.l 5910) (.l 1162) (.l 9452)))) (.n (.n (.n (.l 5063) (.l 3062) (.l 2830)) (.n (.l 3555) (.l 1640) (.l 4240)) (.n (.l 9062) (.l 1107) (.l 7729))) (.n (.n (.l 3009) (.l 2249) (.l 2578)) (.n (.l 3048) (.l 1440) (.l 6273)) (.n (.l 5945) (.l 1235) (.l 3580))) (.n (.n (.l 4839) (.l 2214) (.l 2645)) (.n (.l 3169) (.l 1127) (.l 7828)) (.n (.l 6978) (.l 1188) (.l 8684))))
private def kl9_3m_w4_18 : KLTree :=
  .n (.n (.n (.n (.l 4732) (.l 2096) (.l 3157)) (.n (.l 3050) (.l 1586) (.l 4165)) (.n (.l 5594) (.l 1345) (.l 5447))) (.n (.n (.l 3655) (.l 1687) (.l 2149)) (.n (.l 3785) (.l 1718) (.l 5066)) (.n (.l 4835) (.l 1252) (.l 2865))) (.n (.n (.l 4233) (.l 2268) (.l 3230)) (.n (.l 3335) (.l 1506) (.l 6189)) (.n (.l 5146) (.l 1570) (.l 3905)))) (.n (.n (.n (.l 3535) (.l 2303) (.l 3251)) (.n (.l 3588) (.l 2184) (.l 4165)) (.n (.l 5426) (.l 1692) (.l 8391))) (.n (.n (.l 3164) (.l 1634) (.l 2267)) (.n (.l 2864) (.l 1775) (.l 5312)) (.n (.l 4502) (.l 1750) (.l 4750))) (.n (.n (.l 9350) (.l 1577) (.l 3240)) (.n (.l 2721) (.l 1350) (.l 7614)) (.n (.l 6890) (.l 1166) (.l 8790)))) (.n (.n (.n (.l 4585) (.l 3426) (.l 2729)) (.n (.l 3106) (.l 1594) (.l 3934)) (.n (.l 9083) (.l 1163) (.l 6785))) (.n (.n (.l 3096) (.l 1817) (.l 2667)) (.n (.l 3342) (.l 1334) (.l 8112)) (.n (.l 4082) (.l 1101) (.l 5113))) (.n (.n (.l 4782) (.l 2263) (.l 2739)) (.n (.l 4122) (.l 1113) (.l 7521)) (.n (.l 6053) (.l 1424) (.l 13740))))
private def kl9_3m_w4_19 : KLTree :=
  .n (.n (.n (.n (.l 3871) (.l 3444) (.l 3995)) (.n (.l 3214) (.l 1967) (.l 4442)) (.n (.l 7032) (.l 1352) (.l 5886))) (.n (.n (.l 4019) (.l 1793) (.l 2088)) (.n (.l 3900) (.l 1577) (.l 4233)) (.n (.l 4582) (.l 1271) (.l 3754))) (.n (.n (.l 4485) (.l 2530) (.l 2879)) (.n (.l 4190) (.l 1176) (.l 6269)) (.n (.l 5369) (.l 1342) (.l 5382)))) (.n (.n (.n (.l 3212) (.l 2898) (.l 3318)) (.n (.l 3140) (.l 2191) (.l 4900)) (.n (.l 6147) (.l 1149) (.l 8933))) (.n (.n (.l 3124) (.l 1889) (.l 2238)) (.n (.l 3961) (.l 1864) (.l 6237)) (.n (.l 4627) (.l 1465) (.l 4993))) (.n (.n (.l 5827) (.l 1626) (.l 3280)) (.n (.l 2968) (.l 1238) (.l 10840)) (.n (.l 4890) (.l 1061) (.l 6891)))) (.n (.n (.n (.l 5715) (.l 4198) (.l 3014)) (.n (.l 4516) (.l 1794) (.l 5655)) (.n (.l 6742) (.l 1292) (.l 5742))) (.n (.n (.l 3105) (.l 1647) (.l 2811)) (.n (.l 3563) (.l 1233) (.l 7091)) (.n (.l 4360) (.l 1612) (.l 3732))) (.n (.n (.l 4425) (.l 1711) (.l 2739)) (.n (.l 3793) (.l 1160) (.l 5566)) (.n (.l 8265) (.l 1155) (.l 6422))))
private def kl9_3m_w4_20 : KLTree :=
  .n (.n (.n (.n (.l 4736) (.l 2386) (.l 3201)) (.n (.l 2938) (.l 2396) (.l 4850)) (.n (.l 7713) (.l 1187) (.l 5405))) (.n (.n (.l 3096) (.l 1846) (.l 2283)) (.n (.l 4671) (.l 1779) (.l 4451)) (.n (.l 4993) (.l 1114) (.l 3084))) (.n (.n (.l 6169) (.l 2604) (.l 2690)) (.n (.l 3121) (.l 1310) (.l 6035)) (.n (.l 4210) (.l 1255) (.l 5946)))) (.n (.n (.n (.l 3948) (.l 2164) (.l 2636)) (.n (.l 3244) (.l 2977) (.l 3731)) (.n (.l 5824) (.l 1245) (.l 9360))) (.n (.n (.l 3603) (.l 1664) (.l 2049)) (.n (.l 4334) (.l 1421) (.l 5826)) (.n (.l 4356) (.l 1441) (.l 3438))) (.n (.n (.l 5079) (.l 1864) (.l 3142)) (.n (.l 3111) (.l 1270) (.l 9426)) (.n (.l 5874) (.l 1130) (.l 7453)))) (.n (.n (.n (.l 6631) (.l 2890) (.l 2704)) (.n (.l 3316) (.l 1700) (.l 4531)) (.n (.l 9143) (.l 1196) (.l 7467))) (.n (.n (.l 3052) (.l 1837) (.l 2836)) (.n (.l 3138) (.l 1536) (.l 5981)) (.n (.l 6547) (.l 1473) (.l 4062))) (.n (.n (.l 4253) (.l 2361) (.l 2391)) (.n (.l 3245) (.l 1258) (.l 8586)) (.n (.l 7008) (.l 1303) (.l 6793))))
private def kl9_3m_w4_21 : KLTree :=
  .n (.n (.n (.n (.l 4073) (.l 2116) (.l 4009)) (.n (.l 3104) (.l 1568) (.l 3957)) (.n (.l 5492) (.l 1281) (.l 6171))) (.n (.n (.l 3648) (.l 1451) (.l 2046)) (.n (.l 3700) (.l 1527) (.l 4424)) (.n (.l 4849) (.l 1188) (.l 3226))) (.n (.n (.l 4552) (.l 2097) (.l 3558)) (.n (.l 3624) (.l 1324) (.l 6507)) (.n (.l 4625) (.l 1388) (.l 4268)))) (.n (.n (.n (.l 3561) (.l 2418) (.l 3563)) (.n (.l 3490) (.l 2013) (.l 4734)) (.n (.l 6576) (.l 1470) (.l 6898))) (.n (.n (.l 3106) (.l 1906) (.l 2085)) (.n (.l 2939) (.l 1640) (.l 5198)) (.n (.l 4129) (.l 1642) (.l 3594))) (.n (.n (.l 6059) (.l 1747) (.l 3811)) (.n (.l 2695) (.l 1449) (.l 8991)) (.n (.l 6039) (.l 1175) (.l 10958)))) (.n (.n (.n (.l 4324) (.l 2689) (.l 2777)) (.n (.l 3399) (.l 1866) (.l 4959)) (.n (.l 9223) (.l 1150) (.l 7585))) (.n (.n (.l 2969) (.l 1762) (.l 2867)) (.n (.l 3107) (.l 1350) (.l 7588)) (.n (.l 5033) (.l 1118) (.l 4250))) (.n (.n (.l 4764) (.l 2293) (.l 2773)) (.n (.l 3800) (.l 1146) (.l 7279)) (.n (.l 5949) (.l 1198) (.l 10089))))
private def kl9_3m_w4_22 : KLTree :=
  .n (.n (.n (.n (.l 4885) (.l 3085) (.l 3942)) (.n (.l 3832) (.l 2238) (.l 4094)) (.n (.l 9192) (.l 1334) (.l 5649))) (.n (.n (.l 3842) (.l 1959) (.l 1959)) (.n (.l 4550) (.l 1607) (.l 4915)) (.n (.l 4486) (.l 1361) (.l 3255))) (.n (.n (.l 5250) (.l 3208) (.l 2632)) (.n (.l 3541) (.l 1191) (.l 6933)) (.n (.l 4434) (.l 1270) (.l 4896)))) (.n (.n (.n (.l 3296) (.l 2490) (.l 3174)) (.n (.l 3609) (.l 1849) (.l 4058)) (.n (.l 6937) (.l 1322) (.l 9428))) (.n (.n (.l 3338) (.l 2800) (.l 2169)) (.n (.l 3671) (.l 1577) (.l 6362)) (.n (.l 4786) (.l 1279) (.l 5139))) (.n (.n (.l 5461) (.l 1671) (.l 2760)) (.n (.l 2820) (.l 1144) (.l 7506)) (.n (.l 5242) (.l 1056) (.l 7093)))) (.n (.n (.n (.l 4208) (.l 3742) (.l 2419)) (.n (.l 4210) (.l 1738) (.l 4984)) (.n (.l 7329) (.l 1126) (.l 5782))) (.n (.n (.l 3324) (.l 1693) (.l 2436)) (.n (.l 3391) (.l 1282) (.l 5795)) (.n (.l 4490) (.l 1469) (.l 4179))) (.n (.n (.l 4010) (.l 1831) (.l 2878)) (.n (.l 3610) (.l 1202) (.l 5564)) (.n (.l 6751) (.l 1300) (.l 5737))))
private def kl9_3m_w4_23 : KLTree :=
  .n (.n (.n (.n (.l 4280) (.l 3152) (.l 3359)) (.n (.l 2996) (.l 1909) (.l 4446)) (.n (.l 7814) (.l 1193) (.l 6235))) (.n (.n (.l 3139) (.l 1997) (.l 2324)) (.n (.l 4516) (.l 2176) (.l 4312)) (.n (.l 5291) (.l 1166) (.l 3340))) (.n (.n (.l 5135) (.l 2250) (.l 2748)) (.n (.l 3581) (.l 1688) (.l 5331)) (.n (.l 4142) (.l 1141) (.l 4895)))) (.n (.n (.n (.l 3821) (.l 2188) (.l 2594)) (.n (.l 3213) (.l 2549) (.l 3990)) (.n (.l 7733) (.l 1293) (.l 10048))) (.n (.n (.l 3809) (.l 1662) (.l 2143)) (.n (.l 3831) (.l 1748) (.l 5869)) (.n (.l 4287) (.l 1613) (.l 4243))) (.n (.n (.l 5847) (.l 1577) (.l 2997)) (.n (.l 3214) (.l 1167) (.l 14088)) (.n (.l 5738) (.l 1045) (.l 8706)))) (.n (.n (.n (.l 4965) (.l 2674) (.l 2814)) (.n (.l 3067) (.l 1557) (.l 4481)) (.n (.l 7174) (.l 1077) (.l 9463))) (.n (.n (.l 3914) (.l 1870) (.l 2317)) (.n (.l 2913) (.l 1582) (.l 6732)) (.n (.l 5041) (.l 1362) (.l 3906))) (.n (.n (.l 4386) (.l 2094) (.l 2672)) (.n (.l 3047) (.l 1456) (.l 8295)) (.n (.l 5605) (.l 1071) (.l 10662))))
private def kl9_3m_w4_24 : KLTree :=
  .n (.n (.n (.n (.l 4973) (.l 2123) (.l 3794)) (.n (.l 3539) (.l 1545) (.l 4248)) (.n (.l 5944) (.l 1215) (.l 6105))) (.n (.n (.l 3994) (.l 1459) (.l 2002)) (.n (.l 3909) (.l 1576) (.l 4361)) (.n (.l 4830) (.l 1261) (.l 2844))) (.n (.n (.l 4127) (.l 2452) (.l 3648)) (.n (.l 3547) (.l 1187) (.l 6029)) (.n (.l 4338) (.l 1376) (.l 4762)))) (.n (.n (.n (.l 3832) (.l 2228) (.l 4454)) (.n (.l 3718) (.l 2892) (.l 4878)) (.n (.l 5380) (.l 1341) (.l 7622))) (.n (.n (.l 3303) (.l 1936) (.l 2182)) (.n (.l 2783) (.l 1630) (.l 4638)) (.n (.l 3967) (.l 2051) (.l 3612))) (.n (.n (.l 6255) (.l 1661) (.l 3027)) (.n (.l 2832) (.l 1379) (.l 7859)) (.n (.l 6216) (.l 1132) (.l 8915)))) (.n (.n (.n (.l 4222) (.l 3396) (.l 3476)) (.n (.l 3436) (.l 1813) (.l 5640)) (.n (.l 11203) (.l 1143) (.l 7510))) (.n (.n (.l 3108) (.l 1812) (.l 2549)) (.n (.l 3334) (.l 1325) (.l 8831)) (.n (.l 4637) (.l 1073) (.l 4651))) (.n (.n (.l 4786) (.l 2582) (.l 2661)) (.n (.l 3260) (.l 1160) (.l 6012)) (.n (.l 6392) (.l 1545) (.l 8419))))
private def kl9_3m_w4_25 : KLTree :=
  .n (.n (.n (.n (.l 4214) (.l 2635) (.l 4650)) (.n (.l 3448) (.l 1681) (.l 4633)) (.n (.l 7782) (.l 1177) (.l 7056))) (.n (.n (.l 2913) (.l 1734) (.l 2161)) (.n (.l 5571) (.l 2141) (.l 4316)) (.n (.l 4396) (.l 1335) (.l 3555))) (.n (.n (.l 5468) (.l 3097) (.l 2351)) (.n (.l 4104) (.l 1160) (.l 6942)) (.n (.l 4837) (.l 1169) (.l 4799)))) (.n (.n (.n (.l 3290) (.l 2182) (.l 2910)) (.n (.l 3168) (.l 1903) (.l 4149)) (.n (.l 6092) (.l 1242) (.l 7047))) (.n (.n (.l 3354) (.l 2453) (.l 2315)) (.n (.l 4301) (.l 1526) (.l 5893)) (.n (.l 5779) (.l 1386) (.l 4268))) (.n (.n (.l 7016) (.l 1733) (.l 3240)) (.n (.l 3075) (.l 1164) (.l 7872)) (.n (.l 4567) (.l 1010) (.l 6501)))) (.n (.n (.n (.l 5117) (.l 3456) (.l 2515)) (.n (.l 3691) (.l 1785) (.l 6982)) (.n (.l 7746) (.l 1436) (.l 6082))) (.n (.n (.l 3096) (.l 1681) (.l 2526)) (.n (.l 3524) (.l 1235) (.l 7793)) (.n (.l 5173) (.l 1375) (.l 3568))) (.n (.n (.l 4766) (.l 1964) (.l 3218)) (.n (.l 3081) (.l 1246) (.l 5733)) (.n (.l 7734) (.l 1353) (.l 6270))))
private def kl9_3m_w4_26 : KLTree :=
  .n (.n (.n (.n (.l 4479) (.l 2928) (.l 3138)) (.n (.l 2971) (.l 1924) (.l 4416)) (.n (.l 6368) (.l 1204) (.l 5238))) (.n (.n (.l 3475) (.l 1606) (.l 2077)) (.n (.l 6336) (.l 1860) (.l 4578)) (.n (.l 5947) (.l 1092) (.l 3288))) (.n (.n (.l 6393) (.l 2100) (.l 2722)) (.n (.l 3656) (.l 1497) (.l 5730)) (.n (.l 4334) (.l 1329) (.l 4812)))) (.n (.n (.n (.l 4154) (.l 2016) (.l 2567)) (.n (.l 3169) (.l 2344) (.l 3907)) (.n (.l 5662) (.l 1288) (.l 11754))) (.n (.n (.l 3568) (.l 1737) (.l 2250)) (.n (.l 3158) (.l 1579) (.l 6389)) (.n (.l 4928) (.l 2088) (.l 3852))) (.n (.n (.l 5118) (.l 1812) (.l 2816)) (.n (.l 2785) (.l 1257) (.l 10007)) (.n (.l 6362) (.l 1152) (.l 9759)))) (.n (.n (.n (.l 4748) (.l 2902) (.l 3082)) (.n (.l 4018) (.l 1786) (.l 3991)) (.n (.l 9498) (.l 1113) (.l 8078))) (.n (.n (.l 3409) (.l 2228) (.l 2229)) (.n (.l 2972) (.l 1557) (.l 6754)) (.n (.l 6326) (.l 1183) (.l 3843))) (.n (.n (.l 5487) (.l 2384) (.l 2481)) (.n (.l 3146) (.l 1277) (.l 9031)) (.n (.l 6949) (.l 1179) (.l 10990))))
private def kl9_3m_wt : KLTree :=
  .n (.n (.n kl9_3m_w4_0 kl9_3m_w4_1 kl9_3m_w4_2) (.n kl9_3m_w4_3 kl9_3m_w4_4 kl9_3m_w4_5) (.n kl9_3m_w4_6 kl9_3m_w4_7 kl9_3m_w4_8)) (.n (.n kl9_3m_w4_9 kl9_3m_w4_10 kl9_3m_w4_11) (.n kl9_3m_w4_12 kl9_3m_w4_13 kl9_3m_w4_14) (.n kl9_3m_w4_15 kl9_3m_w4_16 kl9_3m_w4_17)) (.n (.n kl9_3m_w4_18 kl9_3m_w4_19 kl9_3m_w4_20) (.n kl9_3m_w4_21 kl9_3m_w4_22 kl9_3m_w4_23) (.n kl9_3m_w4_24 kl9_3m_w4_25 kl9_3m_w4_26))
private theorem k9_3m_zip4_0 : KLTree.checkZip 4 kl9_3m_c4_0 kl9_3m_c4_27 kl9_3m_c4_54 kl9_3m_w4_0 = true := by rfl
private theorem k9_3m_zip4_1 : KLTree.checkZip 4 kl9_3m_c4_1 kl9_3m_c4_28 kl9_3m_c4_55 kl9_3m_w4_1 = true := by rfl
private theorem k9_3m_zip4_2 : KLTree.checkZip 4 kl9_3m_c4_2 kl9_3m_c4_29 kl9_3m_c4_56 kl9_3m_w4_2 = true := by rfl
private theorem k9_3m_zip4_3 : KLTree.checkZip 4 kl9_3m_c4_3 kl9_3m_c4_30 kl9_3m_c4_57 kl9_3m_w4_3 = true := by rfl
private theorem k9_3m_zip4_4 : KLTree.checkZip 4 kl9_3m_c4_4 kl9_3m_c4_31 kl9_3m_c4_58 kl9_3m_w4_4 = true := by rfl
private theorem k9_3m_zip4_5 : KLTree.checkZip 4 kl9_3m_c4_5 kl9_3m_c4_32 kl9_3m_c4_59 kl9_3m_w4_5 = true := by rfl
private theorem k9_3m_zip4_6 : KLTree.checkZip 4 kl9_3m_c4_6 kl9_3m_c4_33 kl9_3m_c4_60 kl9_3m_w4_6 = true := by rfl
private theorem k9_3m_zip4_7 : KLTree.checkZip 4 kl9_3m_c4_7 kl9_3m_c4_34 kl9_3m_c4_61 kl9_3m_w4_7 = true := by rfl
private theorem k9_3m_zip4_8 : KLTree.checkZip 4 kl9_3m_c4_8 kl9_3m_c4_35 kl9_3m_c4_62 kl9_3m_w4_8 = true := by rfl
private theorem k9_3m_zip4_9 : KLTree.checkZip 4 kl9_3m_c4_9 kl9_3m_c4_36 kl9_3m_c4_63 kl9_3m_w4_9 = true := by rfl
private theorem k9_3m_zip4_10 : KLTree.checkZip 4 kl9_3m_c4_10 kl9_3m_c4_37 kl9_3m_c4_64 kl9_3m_w4_10 = true := by rfl
private theorem k9_3m_zip4_11 : KLTree.checkZip 4 kl9_3m_c4_11 kl9_3m_c4_38 kl9_3m_c4_65 kl9_3m_w4_11 = true := by rfl
private theorem k9_3m_zip4_12 : KLTree.checkZip 4 kl9_3m_c4_12 kl9_3m_c4_39 kl9_3m_c4_66 kl9_3m_w4_12 = true := by rfl
private theorem k9_3m_zip4_13 : KLTree.checkZip 4 kl9_3m_c4_13 kl9_3m_c4_40 kl9_3m_c4_67 kl9_3m_w4_13 = true := by rfl
private theorem k9_3m_zip4_14 : KLTree.checkZip 4 kl9_3m_c4_14 kl9_3m_c4_41 kl9_3m_c4_68 kl9_3m_w4_14 = true := by rfl
private theorem k9_3m_zip4_15 : KLTree.checkZip 4 kl9_3m_c4_15 kl9_3m_c4_42 kl9_3m_c4_69 kl9_3m_w4_15 = true := by rfl
private theorem k9_3m_zip4_16 : KLTree.checkZip 4 kl9_3m_c4_16 kl9_3m_c4_43 kl9_3m_c4_70 kl9_3m_w4_16 = true := by rfl
private theorem k9_3m_zip4_17 : KLTree.checkZip 4 kl9_3m_c4_17 kl9_3m_c4_44 kl9_3m_c4_71 kl9_3m_w4_17 = true := by rfl
private theorem k9_3m_zip4_18 : KLTree.checkZip 4 kl9_3m_c4_18 kl9_3m_c4_45 kl9_3m_c4_72 kl9_3m_w4_18 = true := by rfl
private theorem k9_3m_zip4_19 : KLTree.checkZip 4 kl9_3m_c4_19 kl9_3m_c4_46 kl9_3m_c4_73 kl9_3m_w4_19 = true := by rfl
private theorem k9_3m_zip4_20 : KLTree.checkZip 4 kl9_3m_c4_20 kl9_3m_c4_47 kl9_3m_c4_74 kl9_3m_w4_20 = true := by rfl
private theorem k9_3m_zip4_21 : KLTree.checkZip 4 kl9_3m_c4_21 kl9_3m_c4_48 kl9_3m_c4_75 kl9_3m_w4_21 = true := by rfl
private theorem k9_3m_zip4_22 : KLTree.checkZip 4 kl9_3m_c4_22 kl9_3m_c4_49 kl9_3m_c4_76 kl9_3m_w4_22 = true := by rfl
private theorem k9_3m_zip4_23 : KLTree.checkZip 4 kl9_3m_c4_23 kl9_3m_c4_50 kl9_3m_c4_77 kl9_3m_w4_23 = true := by rfl
private theorem k9_3m_zip4_24 : KLTree.checkZip 4 kl9_3m_c4_24 kl9_3m_c4_51 kl9_3m_c4_78 kl9_3m_w4_24 = true := by rfl
private theorem k9_3m_zip4_25 : KLTree.checkZip 4 kl9_3m_c4_25 kl9_3m_c4_52 kl9_3m_c4_79 kl9_3m_w4_25 = true := by rfl
private theorem k9_3m_zip4_26 : KLTree.checkZip 4 kl9_3m_c4_26 kl9_3m_c4_53 kl9_3m_c4_80 kl9_3m_w4_26 = true := by rfl
private theorem k9_3m_zip5_0 : KLTree.checkZip 5 (.n kl9_3m_c4_0 kl9_3m_c4_1 kl9_3m_c4_2) (.n kl9_3m_c4_27 kl9_3m_c4_28 kl9_3m_c4_29) (.n kl9_3m_c4_54 kl9_3m_c4_55 kl9_3m_c4_56) (.n kl9_3m_w4_0 kl9_3m_w4_1 kl9_3m_w4_2) = true :=
  klTree_checkZip_node k9_3m_zip4_0 k9_3m_zip4_1 k9_3m_zip4_2
private theorem k9_3m_zip5_1 : KLTree.checkZip 5 (.n kl9_3m_c4_3 kl9_3m_c4_4 kl9_3m_c4_5) (.n kl9_3m_c4_30 kl9_3m_c4_31 kl9_3m_c4_32) (.n kl9_3m_c4_57 kl9_3m_c4_58 kl9_3m_c4_59) (.n kl9_3m_w4_3 kl9_3m_w4_4 kl9_3m_w4_5) = true :=
  klTree_checkZip_node k9_3m_zip4_3 k9_3m_zip4_4 k9_3m_zip4_5
private theorem k9_3m_zip5_2 : KLTree.checkZip 5 (.n kl9_3m_c4_6 kl9_3m_c4_7 kl9_3m_c4_8) (.n kl9_3m_c4_33 kl9_3m_c4_34 kl9_3m_c4_35) (.n kl9_3m_c4_60 kl9_3m_c4_61 kl9_3m_c4_62) (.n kl9_3m_w4_6 kl9_3m_w4_7 kl9_3m_w4_8) = true :=
  klTree_checkZip_node k9_3m_zip4_6 k9_3m_zip4_7 k9_3m_zip4_8
private theorem k9_3m_zip5_3 : KLTree.checkZip 5 (.n kl9_3m_c4_9 kl9_3m_c4_10 kl9_3m_c4_11) (.n kl9_3m_c4_36 kl9_3m_c4_37 kl9_3m_c4_38) (.n kl9_3m_c4_63 kl9_3m_c4_64 kl9_3m_c4_65) (.n kl9_3m_w4_9 kl9_3m_w4_10 kl9_3m_w4_11) = true :=
  klTree_checkZip_node k9_3m_zip4_9 k9_3m_zip4_10 k9_3m_zip4_11
private theorem k9_3m_zip5_4 : KLTree.checkZip 5 (.n kl9_3m_c4_12 kl9_3m_c4_13 kl9_3m_c4_14) (.n kl9_3m_c4_39 kl9_3m_c4_40 kl9_3m_c4_41) (.n kl9_3m_c4_66 kl9_3m_c4_67 kl9_3m_c4_68) (.n kl9_3m_w4_12 kl9_3m_w4_13 kl9_3m_w4_14) = true :=
  klTree_checkZip_node k9_3m_zip4_12 k9_3m_zip4_13 k9_3m_zip4_14
private theorem k9_3m_zip5_5 : KLTree.checkZip 5 (.n kl9_3m_c4_15 kl9_3m_c4_16 kl9_3m_c4_17) (.n kl9_3m_c4_42 kl9_3m_c4_43 kl9_3m_c4_44) (.n kl9_3m_c4_69 kl9_3m_c4_70 kl9_3m_c4_71) (.n kl9_3m_w4_15 kl9_3m_w4_16 kl9_3m_w4_17) = true :=
  klTree_checkZip_node k9_3m_zip4_15 k9_3m_zip4_16 k9_3m_zip4_17
private theorem k9_3m_zip5_6 : KLTree.checkZip 5 (.n kl9_3m_c4_18 kl9_3m_c4_19 kl9_3m_c4_20) (.n kl9_3m_c4_45 kl9_3m_c4_46 kl9_3m_c4_47) (.n kl9_3m_c4_72 kl9_3m_c4_73 kl9_3m_c4_74) (.n kl9_3m_w4_18 kl9_3m_w4_19 kl9_3m_w4_20) = true :=
  klTree_checkZip_node k9_3m_zip4_18 k9_3m_zip4_19 k9_3m_zip4_20
private theorem k9_3m_zip5_7 : KLTree.checkZip 5 (.n kl9_3m_c4_21 kl9_3m_c4_22 kl9_3m_c4_23) (.n kl9_3m_c4_48 kl9_3m_c4_49 kl9_3m_c4_50) (.n kl9_3m_c4_75 kl9_3m_c4_76 kl9_3m_c4_77) (.n kl9_3m_w4_21 kl9_3m_w4_22 kl9_3m_w4_23) = true :=
  klTree_checkZip_node k9_3m_zip4_21 k9_3m_zip4_22 k9_3m_zip4_23
private theorem k9_3m_zip5_8 : KLTree.checkZip 5 (.n kl9_3m_c4_24 kl9_3m_c4_25 kl9_3m_c4_26) (.n kl9_3m_c4_51 kl9_3m_c4_52 kl9_3m_c4_53) (.n kl9_3m_c4_78 kl9_3m_c4_79 kl9_3m_c4_80) (.n kl9_3m_w4_24 kl9_3m_w4_25 kl9_3m_w4_26) = true :=
  klTree_checkZip_node k9_3m_zip4_24 k9_3m_zip4_25 k9_3m_zip4_26
private theorem k9_3m_zip6_0 : KLTree.checkZip 6 (.n (.n kl9_3m_c4_0 kl9_3m_c4_1 kl9_3m_c4_2) (.n kl9_3m_c4_3 kl9_3m_c4_4 kl9_3m_c4_5) (.n kl9_3m_c4_6 kl9_3m_c4_7 kl9_3m_c4_8)) (.n (.n kl9_3m_c4_27 kl9_3m_c4_28 kl9_3m_c4_29) (.n kl9_3m_c4_30 kl9_3m_c4_31 kl9_3m_c4_32) (.n kl9_3m_c4_33 kl9_3m_c4_34 kl9_3m_c4_35)) (.n (.n kl9_3m_c4_54 kl9_3m_c4_55 kl9_3m_c4_56) (.n kl9_3m_c4_57 kl9_3m_c4_58 kl9_3m_c4_59) (.n kl9_3m_c4_60 kl9_3m_c4_61 kl9_3m_c4_62)) (.n (.n kl9_3m_w4_0 kl9_3m_w4_1 kl9_3m_w4_2) (.n kl9_3m_w4_3 kl9_3m_w4_4 kl9_3m_w4_5) (.n kl9_3m_w4_6 kl9_3m_w4_7 kl9_3m_w4_8)) = true :=
  klTree_checkZip_node k9_3m_zip5_0 k9_3m_zip5_1 k9_3m_zip5_2
private theorem k9_3m_zip6_1 : KLTree.checkZip 6 (.n (.n kl9_3m_c4_9 kl9_3m_c4_10 kl9_3m_c4_11) (.n kl9_3m_c4_12 kl9_3m_c4_13 kl9_3m_c4_14) (.n kl9_3m_c4_15 kl9_3m_c4_16 kl9_3m_c4_17)) (.n (.n kl9_3m_c4_36 kl9_3m_c4_37 kl9_3m_c4_38) (.n kl9_3m_c4_39 kl9_3m_c4_40 kl9_3m_c4_41) (.n kl9_3m_c4_42 kl9_3m_c4_43 kl9_3m_c4_44)) (.n (.n kl9_3m_c4_63 kl9_3m_c4_64 kl9_3m_c4_65) (.n kl9_3m_c4_66 kl9_3m_c4_67 kl9_3m_c4_68) (.n kl9_3m_c4_69 kl9_3m_c4_70 kl9_3m_c4_71)) (.n (.n kl9_3m_w4_9 kl9_3m_w4_10 kl9_3m_w4_11) (.n kl9_3m_w4_12 kl9_3m_w4_13 kl9_3m_w4_14) (.n kl9_3m_w4_15 kl9_3m_w4_16 kl9_3m_w4_17)) = true :=
  klTree_checkZip_node k9_3m_zip5_3 k9_3m_zip5_4 k9_3m_zip5_5
private theorem k9_3m_zip6_2 : KLTree.checkZip 6 (.n (.n kl9_3m_c4_18 kl9_3m_c4_19 kl9_3m_c4_20) (.n kl9_3m_c4_21 kl9_3m_c4_22 kl9_3m_c4_23) (.n kl9_3m_c4_24 kl9_3m_c4_25 kl9_3m_c4_26)) (.n (.n kl9_3m_c4_45 kl9_3m_c4_46 kl9_3m_c4_47) (.n kl9_3m_c4_48 kl9_3m_c4_49 kl9_3m_c4_50) (.n kl9_3m_c4_51 kl9_3m_c4_52 kl9_3m_c4_53)) (.n (.n kl9_3m_c4_72 kl9_3m_c4_73 kl9_3m_c4_74) (.n kl9_3m_c4_75 kl9_3m_c4_76 kl9_3m_c4_77) (.n kl9_3m_c4_78 kl9_3m_c4_79 kl9_3m_c4_80)) (.n (.n kl9_3m_w4_18 kl9_3m_w4_19 kl9_3m_w4_20) (.n kl9_3m_w4_21 kl9_3m_w4_22 kl9_3m_w4_23) (.n kl9_3m_w4_24 kl9_3m_w4_25 kl9_3m_w4_26)) = true :=
  klTree_checkZip_node k9_3m_zip5_6 k9_3m_zip5_7 k9_3m_zip5_8
private theorem kl9_3m_zip_ok : KLTree.checkZip 7 kl9_3m_sub0 kl9_3m_sub1 kl9_3m_sub2 kl9_3m_wt = true :=
  klTree_checkZip_node k9_3m_zip6_0 k9_3m_zip6_1 k9_3m_zip6_2
private theorem k9_3m_chk4_0 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 0 kl9_3m_c4_0 = true := by rfl
private theorem k9_3m_chk4_1 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 81 kl9_3m_c4_1 = true := by rfl
private theorem k9_3m_chk4_2 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 162 kl9_3m_c4_2 = true := by rfl
private theorem k9_3m_chk4_3 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 243 kl9_3m_c4_3 = true := by rfl
private theorem k9_3m_chk4_4 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 324 kl9_3m_c4_4 = true := by rfl
private theorem k9_3m_chk4_5 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 405 kl9_3m_c4_5 = true := by rfl
private theorem k9_3m_chk4_6 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 486 kl9_3m_c4_6 = true := by rfl
private theorem k9_3m_chk4_7 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 567 kl9_3m_c4_7 = true := by rfl
private theorem k9_3m_chk4_8 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 648 kl9_3m_c4_8 = true := by rfl
private theorem k9_3m_chk4_9 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 729 kl9_3m_c4_9 = true := by rfl
private theorem k9_3m_chk4_10 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 810 kl9_3m_c4_10 = true := by rfl
private theorem k9_3m_chk4_11 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 891 kl9_3m_c4_11 = true := by rfl
private theorem k9_3m_chk4_12 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 972 kl9_3m_c4_12 = true := by rfl
private theorem k9_3m_chk4_13 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1053 kl9_3m_c4_13 = true := by rfl
private theorem k9_3m_chk4_14 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1134 kl9_3m_c4_14 = true := by rfl
private theorem k9_3m_chk4_15 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1215 kl9_3m_c4_15 = true := by rfl
private theorem k9_3m_chk4_16 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1296 kl9_3m_c4_16 = true := by rfl
private theorem k9_3m_chk4_17 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1377 kl9_3m_c4_17 = true := by rfl
private theorem k9_3m_chk4_18 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1458 kl9_3m_c4_18 = true := by rfl
private theorem k9_3m_chk4_19 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1539 kl9_3m_c4_19 = true := by rfl
private theorem k9_3m_chk4_20 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1620 kl9_3m_c4_20 = true := by rfl
private theorem k9_3m_chk4_21 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1701 kl9_3m_c4_21 = true := by rfl
private theorem k9_3m_chk4_22 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1782 kl9_3m_c4_22 = true := by rfl
private theorem k9_3m_chk4_23 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1863 kl9_3m_c4_23 = true := by rfl
private theorem k9_3m_chk4_24 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 1944 kl9_3m_c4_24 = true := by rfl
private theorem k9_3m_chk4_25 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2025 kl9_3m_c4_25 = true := by rfl
private theorem k9_3m_chk4_26 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2106 kl9_3m_c4_26 = true := by rfl
private theorem k9_3m_chk4_27 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2187 kl9_3m_c4_27 = true := by rfl
private theorem k9_3m_chk4_28 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2268 kl9_3m_c4_28 = true := by rfl
private theorem k9_3m_chk4_29 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2349 kl9_3m_c4_29 = true := by rfl
private theorem k9_3m_chk4_30 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2430 kl9_3m_c4_30 = true := by rfl
private theorem k9_3m_chk4_31 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2511 kl9_3m_c4_31 = true := by rfl
private theorem k9_3m_chk4_32 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2592 kl9_3m_c4_32 = true := by rfl
private theorem k9_3m_chk4_33 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2673 kl9_3m_c4_33 = true := by rfl
private theorem k9_3m_chk4_34 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2754 kl9_3m_c4_34 = true := by rfl
private theorem k9_3m_chk4_35 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2835 kl9_3m_c4_35 = true := by rfl
private theorem k9_3m_chk4_36 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2916 kl9_3m_c4_36 = true := by rfl
private theorem k9_3m_chk4_37 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 2997 kl9_3m_c4_37 = true := by rfl
private theorem k9_3m_chk4_38 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3078 kl9_3m_c4_38 = true := by rfl
private theorem k9_3m_chk4_39 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3159 kl9_3m_c4_39 = true := by rfl
private theorem k9_3m_chk4_40 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3240 kl9_3m_c4_40 = true := by rfl
private theorem k9_3m_chk4_41 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3321 kl9_3m_c4_41 = true := by rfl
private theorem k9_3m_chk4_42 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3402 kl9_3m_c4_42 = true := by rfl
private theorem k9_3m_chk4_43 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3483 kl9_3m_c4_43 = true := by rfl
private theorem k9_3m_chk4_44 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3564 kl9_3m_c4_44 = true := by rfl
private theorem k9_3m_chk4_45 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3645 kl9_3m_c4_45 = true := by rfl
private theorem k9_3m_chk4_46 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3726 kl9_3m_c4_46 = true := by rfl
private theorem k9_3m_chk4_47 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3807 kl9_3m_c4_47 = true := by rfl
private theorem k9_3m_chk4_48 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3888 kl9_3m_c4_48 = true := by rfl
private theorem k9_3m_chk4_49 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 3969 kl9_3m_c4_49 = true := by rfl
private theorem k9_3m_chk4_50 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4050 kl9_3m_c4_50 = true := by rfl
private theorem k9_3m_chk4_51 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4131 kl9_3m_c4_51 = true := by rfl
private theorem k9_3m_chk4_52 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4212 kl9_3m_c4_52 = true := by rfl
private theorem k9_3m_chk4_53 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4293 kl9_3m_c4_53 = true := by rfl
private theorem k9_3m_chk4_54 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4374 kl9_3m_c4_54 = true := by rfl
private theorem k9_3m_chk4_55 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4455 kl9_3m_c4_55 = true := by rfl
private theorem k9_3m_chk4_56 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4536 kl9_3m_c4_56 = true := by rfl
private theorem k9_3m_chk4_57 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4617 kl9_3m_c4_57 = true := by rfl
private theorem k9_3m_chk4_58 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4698 kl9_3m_c4_58 = true := by rfl
private theorem k9_3m_chk4_59 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4779 kl9_3m_c4_59 = true := by rfl
private theorem k9_3m_chk4_60 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4860 kl9_3m_c4_60 = true := by rfl
private theorem k9_3m_chk4_61 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 4941 kl9_3m_c4_61 = true := by rfl
private theorem k9_3m_chk4_62 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5022 kl9_3m_c4_62 = true := by rfl
private theorem k9_3m_chk4_63 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5103 kl9_3m_c4_63 = true := by rfl
private theorem k9_3m_chk4_64 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5184 kl9_3m_c4_64 = true := by rfl
private theorem k9_3m_chk4_65 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5265 kl9_3m_c4_65 = true := by rfl
private theorem k9_3m_chk4_66 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5346 kl9_3m_c4_66 = true := by rfl
private theorem k9_3m_chk4_67 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5427 kl9_3m_c4_67 = true := by rfl
private theorem k9_3m_chk4_68 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5508 kl9_3m_c4_68 = true := by rfl
private theorem k9_3m_chk4_69 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5589 kl9_3m_c4_69 = true := by rfl
private theorem k9_3m_chk4_70 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5670 kl9_3m_c4_70 = true := by rfl
private theorem k9_3m_chk4_71 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5751 kl9_3m_c4_71 = true := by rfl
private theorem k9_3m_chk4_72 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5832 kl9_3m_c4_72 = true := by rfl
private theorem k9_3m_chk4_73 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5913 kl9_3m_c4_73 = true := by rfl
private theorem k9_3m_chk4_74 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 5994 kl9_3m_c4_74 = true := by rfl
private theorem k9_3m_chk4_75 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 6075 kl9_3m_c4_75 = true := by rfl
private theorem k9_3m_chk4_76 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 6156 kl9_3m_c4_76 = true := by rfl
private theorem k9_3m_chk4_77 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 6237 kl9_3m_c4_77 = true := by rfl
private theorem k9_3m_chk4_78 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 6318 kl9_3m_c4_78 = true := by rfl
private theorem k9_3m_chk4_79 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 6399 kl9_3m_c4_79 = true := by rfl
private theorem k9_3m_chk4_80 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 4 6480 kl9_3m_c4_80 = true := by rfl
private theorem k9_3m_chk5_0 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 0 (.n kl9_3m_c4_0 kl9_3m_c4_1 kl9_3m_c4_2) = true :=
  klFastCheck_node k9_3m_chk4_0 k9_3m_chk4_1 k9_3m_chk4_2
private theorem k9_3m_chk5_1 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 243 (.n kl9_3m_c4_3 kl9_3m_c4_4 kl9_3m_c4_5) = true :=
  klFastCheck_node k9_3m_chk4_3 k9_3m_chk4_4 k9_3m_chk4_5
private theorem k9_3m_chk5_2 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 486 (.n kl9_3m_c4_6 kl9_3m_c4_7 kl9_3m_c4_8) = true :=
  klFastCheck_node k9_3m_chk4_6 k9_3m_chk4_7 k9_3m_chk4_8
private theorem k9_3m_chk5_3 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 729 (.n kl9_3m_c4_9 kl9_3m_c4_10 kl9_3m_c4_11) = true :=
  klFastCheck_node k9_3m_chk4_9 k9_3m_chk4_10 k9_3m_chk4_11
private theorem k9_3m_chk5_4 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 972 (.n kl9_3m_c4_12 kl9_3m_c4_13 kl9_3m_c4_14) = true :=
  klFastCheck_node k9_3m_chk4_12 k9_3m_chk4_13 k9_3m_chk4_14
private theorem k9_3m_chk5_5 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 1215 (.n kl9_3m_c4_15 kl9_3m_c4_16 kl9_3m_c4_17) = true :=
  klFastCheck_node k9_3m_chk4_15 k9_3m_chk4_16 k9_3m_chk4_17
private theorem k9_3m_chk5_6 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 1458 (.n kl9_3m_c4_18 kl9_3m_c4_19 kl9_3m_c4_20) = true :=
  klFastCheck_node k9_3m_chk4_18 k9_3m_chk4_19 k9_3m_chk4_20
private theorem k9_3m_chk5_7 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 1701 (.n kl9_3m_c4_21 kl9_3m_c4_22 kl9_3m_c4_23) = true :=
  klFastCheck_node k9_3m_chk4_21 k9_3m_chk4_22 k9_3m_chk4_23
private theorem k9_3m_chk5_8 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 1944 (.n kl9_3m_c4_24 kl9_3m_c4_25 kl9_3m_c4_26) = true :=
  klFastCheck_node k9_3m_chk4_24 k9_3m_chk4_25 k9_3m_chk4_26
private theorem k9_3m_chk5_9 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 2187 (.n kl9_3m_c4_27 kl9_3m_c4_28 kl9_3m_c4_29) = true :=
  klFastCheck_node k9_3m_chk4_27 k9_3m_chk4_28 k9_3m_chk4_29
private theorem k9_3m_chk5_10 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 2430 (.n kl9_3m_c4_30 kl9_3m_c4_31 kl9_3m_c4_32) = true :=
  klFastCheck_node k9_3m_chk4_30 k9_3m_chk4_31 k9_3m_chk4_32
private theorem k9_3m_chk5_11 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 2673 (.n kl9_3m_c4_33 kl9_3m_c4_34 kl9_3m_c4_35) = true :=
  klFastCheck_node k9_3m_chk4_33 k9_3m_chk4_34 k9_3m_chk4_35
private theorem k9_3m_chk5_12 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 2916 (.n kl9_3m_c4_36 kl9_3m_c4_37 kl9_3m_c4_38) = true :=
  klFastCheck_node k9_3m_chk4_36 k9_3m_chk4_37 k9_3m_chk4_38
private theorem k9_3m_chk5_13 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 3159 (.n kl9_3m_c4_39 kl9_3m_c4_40 kl9_3m_c4_41) = true :=
  klFastCheck_node k9_3m_chk4_39 k9_3m_chk4_40 k9_3m_chk4_41
private theorem k9_3m_chk5_14 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 3402 (.n kl9_3m_c4_42 kl9_3m_c4_43 kl9_3m_c4_44) = true :=
  klFastCheck_node k9_3m_chk4_42 k9_3m_chk4_43 k9_3m_chk4_44
private theorem k9_3m_chk5_15 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 3645 (.n kl9_3m_c4_45 kl9_3m_c4_46 kl9_3m_c4_47) = true :=
  klFastCheck_node k9_3m_chk4_45 k9_3m_chk4_46 k9_3m_chk4_47
private theorem k9_3m_chk5_16 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 3888 (.n kl9_3m_c4_48 kl9_3m_c4_49 kl9_3m_c4_50) = true :=
  klFastCheck_node k9_3m_chk4_48 k9_3m_chk4_49 k9_3m_chk4_50
private theorem k9_3m_chk5_17 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 4131 (.n kl9_3m_c4_51 kl9_3m_c4_52 kl9_3m_c4_53) = true :=
  klFastCheck_node k9_3m_chk4_51 k9_3m_chk4_52 k9_3m_chk4_53
private theorem k9_3m_chk5_18 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 4374 (.n kl9_3m_c4_54 kl9_3m_c4_55 kl9_3m_c4_56) = true :=
  klFastCheck_node k9_3m_chk4_54 k9_3m_chk4_55 k9_3m_chk4_56
private theorem k9_3m_chk5_19 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 4617 (.n kl9_3m_c4_57 kl9_3m_c4_58 kl9_3m_c4_59) = true :=
  klFastCheck_node k9_3m_chk4_57 k9_3m_chk4_58 k9_3m_chk4_59
private theorem k9_3m_chk5_20 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 4860 (.n kl9_3m_c4_60 kl9_3m_c4_61 kl9_3m_c4_62) = true :=
  klFastCheck_node k9_3m_chk4_60 k9_3m_chk4_61 k9_3m_chk4_62
private theorem k9_3m_chk5_21 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 5103 (.n kl9_3m_c4_63 kl9_3m_c4_64 kl9_3m_c4_65) = true :=
  klFastCheck_node k9_3m_chk4_63 k9_3m_chk4_64 k9_3m_chk4_65
private theorem k9_3m_chk5_22 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 5346 (.n kl9_3m_c4_66 kl9_3m_c4_67 kl9_3m_c4_68) = true :=
  klFastCheck_node k9_3m_chk4_66 k9_3m_chk4_67 k9_3m_chk4_68
private theorem k9_3m_chk5_23 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 5589 (.n kl9_3m_c4_69 kl9_3m_c4_70 kl9_3m_c4_71) = true :=
  klFastCheck_node k9_3m_chk4_69 k9_3m_chk4_70 k9_3m_chk4_71
private theorem k9_3m_chk5_24 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 5832 (.n kl9_3m_c4_72 kl9_3m_c4_73 kl9_3m_c4_74) = true :=
  klFastCheck_node k9_3m_chk4_72 k9_3m_chk4_73 k9_3m_chk4_74
private theorem k9_3m_chk5_25 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 6075 (.n kl9_3m_c4_75 kl9_3m_c4_76 kl9_3m_c4_77) = true :=
  klFastCheck_node k9_3m_chk4_75 k9_3m_chk4_76 k9_3m_chk4_77
private theorem k9_3m_chk5_26 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 5 6318 (.n kl9_3m_c4_78 kl9_3m_c4_79 kl9_3m_c4_80) = true :=
  klFastCheck_node k9_3m_chk4_78 k9_3m_chk4_79 k9_3m_chk4_80
private theorem k9_3m_chk6_0 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 0 (.n (.n kl9_3m_c4_0 kl9_3m_c4_1 kl9_3m_c4_2) (.n kl9_3m_c4_3 kl9_3m_c4_4 kl9_3m_c4_5) (.n kl9_3m_c4_6 kl9_3m_c4_7 kl9_3m_c4_8)) = true :=
  klFastCheck_node k9_3m_chk5_0 k9_3m_chk5_1 k9_3m_chk5_2
private theorem k9_3m_chk6_1 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 729 (.n (.n kl9_3m_c4_9 kl9_3m_c4_10 kl9_3m_c4_11) (.n kl9_3m_c4_12 kl9_3m_c4_13 kl9_3m_c4_14) (.n kl9_3m_c4_15 kl9_3m_c4_16 kl9_3m_c4_17)) = true :=
  klFastCheck_node k9_3m_chk5_3 k9_3m_chk5_4 k9_3m_chk5_5
private theorem k9_3m_chk6_2 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 1458 (.n (.n kl9_3m_c4_18 kl9_3m_c4_19 kl9_3m_c4_20) (.n kl9_3m_c4_21 kl9_3m_c4_22 kl9_3m_c4_23) (.n kl9_3m_c4_24 kl9_3m_c4_25 kl9_3m_c4_26)) = true :=
  klFastCheck_node k9_3m_chk5_6 k9_3m_chk5_7 k9_3m_chk5_8
private theorem k9_3m_chk6_3 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 2187 (.n (.n kl9_3m_c4_27 kl9_3m_c4_28 kl9_3m_c4_29) (.n kl9_3m_c4_30 kl9_3m_c4_31 kl9_3m_c4_32) (.n kl9_3m_c4_33 kl9_3m_c4_34 kl9_3m_c4_35)) = true :=
  klFastCheck_node k9_3m_chk5_9 k9_3m_chk5_10 k9_3m_chk5_11
private theorem k9_3m_chk6_4 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 2916 (.n (.n kl9_3m_c4_36 kl9_3m_c4_37 kl9_3m_c4_38) (.n kl9_3m_c4_39 kl9_3m_c4_40 kl9_3m_c4_41) (.n kl9_3m_c4_42 kl9_3m_c4_43 kl9_3m_c4_44)) = true :=
  klFastCheck_node k9_3m_chk5_12 k9_3m_chk5_13 k9_3m_chk5_14
private theorem k9_3m_chk6_5 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 3645 (.n (.n kl9_3m_c4_45 kl9_3m_c4_46 kl9_3m_c4_47) (.n kl9_3m_c4_48 kl9_3m_c4_49 kl9_3m_c4_50) (.n kl9_3m_c4_51 kl9_3m_c4_52 kl9_3m_c4_53)) = true :=
  klFastCheck_node k9_3m_chk5_15 k9_3m_chk5_16 k9_3m_chk5_17
private theorem k9_3m_chk6_6 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 4374 (.n (.n kl9_3m_c4_54 kl9_3m_c4_55 kl9_3m_c4_56) (.n kl9_3m_c4_57 kl9_3m_c4_58 kl9_3m_c4_59) (.n kl9_3m_c4_60 kl9_3m_c4_61 kl9_3m_c4_62)) = true :=
  klFastCheck_node k9_3m_chk5_18 k9_3m_chk5_19 k9_3m_chk5_20
private theorem k9_3m_chk6_7 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 5103 (.n (.n kl9_3m_c4_63 kl9_3m_c4_64 kl9_3m_c4_65) (.n kl9_3m_c4_66 kl9_3m_c4_67 kl9_3m_c4_68) (.n kl9_3m_c4_69 kl9_3m_c4_70 kl9_3m_c4_71)) = true :=
  klFastCheck_node k9_3m_chk5_21 k9_3m_chk5_22 k9_3m_chk5_23
private theorem k9_3m_chk6_8 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 6 5832 (.n (.n kl9_3m_c4_72 kl9_3m_c4_73 kl9_3m_c4_74) (.n kl9_3m_c4_75 kl9_3m_c4_76 kl9_3m_c4_77) (.n kl9_3m_c4_78 kl9_3m_c4_79 kl9_3m_c4_80)) = true :=
  klFastCheck_node k9_3m_chk5_24 k9_3m_chk5_25 k9_3m_chk5_26
private theorem k9_3m_chk7_0 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 7 0 (.n (.n (.n kl9_3m_c4_0 kl9_3m_c4_1 kl9_3m_c4_2) (.n kl9_3m_c4_3 kl9_3m_c4_4 kl9_3m_c4_5) (.n kl9_3m_c4_6 kl9_3m_c4_7 kl9_3m_c4_8)) (.n (.n kl9_3m_c4_9 kl9_3m_c4_10 kl9_3m_c4_11) (.n kl9_3m_c4_12 kl9_3m_c4_13 kl9_3m_c4_14) (.n kl9_3m_c4_15 kl9_3m_c4_16 kl9_3m_c4_17)) (.n (.n kl9_3m_c4_18 kl9_3m_c4_19 kl9_3m_c4_20) (.n kl9_3m_c4_21 kl9_3m_c4_22 kl9_3m_c4_23) (.n kl9_3m_c4_24 kl9_3m_c4_25 kl9_3m_c4_26))) = true :=
  klFastCheck_node k9_3m_chk6_0 k9_3m_chk6_1 k9_3m_chk6_2
private theorem k9_3m_chk7_1 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 7 2187 (.n (.n (.n kl9_3m_c4_27 kl9_3m_c4_28 kl9_3m_c4_29) (.n kl9_3m_c4_30 kl9_3m_c4_31 kl9_3m_c4_32) (.n kl9_3m_c4_33 kl9_3m_c4_34 kl9_3m_c4_35)) (.n (.n kl9_3m_c4_36 kl9_3m_c4_37 kl9_3m_c4_38) (.n kl9_3m_c4_39 kl9_3m_c4_40 kl9_3m_c4_41) (.n kl9_3m_c4_42 kl9_3m_c4_43 kl9_3m_c4_44)) (.n (.n kl9_3m_c4_45 kl9_3m_c4_46 kl9_3m_c4_47) (.n kl9_3m_c4_48 kl9_3m_c4_49 kl9_3m_c4_50) (.n kl9_3m_c4_51 kl9_3m_c4_52 kl9_3m_c4_53))) = true :=
  klFastCheck_node k9_3m_chk6_3 k9_3m_chk6_4 k9_3m_chk6_5
private theorem k9_3m_chk7_2 : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 7 4374 (.n (.n (.n kl9_3m_c4_54 kl9_3m_c4_55 kl9_3m_c4_56) (.n kl9_3m_c4_57 kl9_3m_c4_58 kl9_3m_c4_59) (.n kl9_3m_c4_60 kl9_3m_c4_61 kl9_3m_c4_62)) (.n (.n kl9_3m_c4_63 kl9_3m_c4_64 kl9_3m_c4_65) (.n kl9_3m_c4_66 kl9_3m_c4_67 kl9_3m_c4_68) (.n kl9_3m_c4_69 kl9_3m_c4_70 kl9_3m_c4_71)) (.n (.n kl9_3m_c4_72 kl9_3m_c4_73 kl9_3m_c4_74) (.n kl9_3m_c4_75 kl9_3m_c4_76 kl9_3m_c4_77) (.n kl9_3m_c4_78 kl9_3m_c4_79 kl9_3m_c4_80))) = true :=
  klFastCheck_node k9_3m_chk6_6 k9_3m_chk6_7 k9_3m_chk6_8
private theorem kl9_3m_chk_ok : klFastCheck 2187 6561 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 8 7 8 0 kl9_3m_ct = true :=
  klFastCheck_node k9_3m_chk7_0 k9_3m_chk7_1 k9_3m_chk7_2

private theorem reaches3m_1_cyc : Reaches3m 1 (collatz3m 1) := ⟨0, rfl⟩
private theorem reaches3m_5_cyc : Reaches3m 5 (collatz3m 5) := ⟨2, rfl⟩
private theorem reaches3m_17_cyc : Reaches3m 17 (collatz3m 17) := ⟨10, rfl⟩

private theorem reaches3m_1_seed4 : Reaches3m 1 4 := ⟨2, rfl⟩
private theorem reaches3m_5_seed7 : Reaches3m 5 7 := ⟨2, rfl⟩
private theorem reaches3m_17_seed25 : Reaches3m 17 25 := ⟨10, rfl⟩

private def cyc1List : List ℕ := [1]
private def cyc5List : List ℕ := [5, 7, 10]
private def cyc17List : List ℕ := [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]

private theorem cyc_closed_iter {L : List ℕ} (hinv : ∀ x ∈ L, collatz3m x ∈ L)
    {x : ℕ} (hx : x ∈ L) (k : ℕ) : (collatz3m^[k]) x ∈ L := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => simp only [Function.iterate_succ_apply]; exact ih (hinv x hx)

private theorem cyc1List_inv : ∀ x ∈ cyc1List, collatz3m x ∈ cyc1List := by decide
private theorem cyc5List_inv : ∀ x ∈ cyc5List, collatz3m x ∈ cyc5List := by decide
private theorem cyc17List_inv : ∀ x ∈ cyc17List, collatz3m x ∈ cyc17List := by decide

/-- Pairwise disjointness of the three negative-Collatz cycle basins `{1}`, `{5, 7, 10}`, and `{17..136}`. -/
theorem reaches3m_disjoint_1_5_17 (n : ℕ) :
    ¬ (Reaches3m 1 n ∧ Reaches3m 5 n) ∧
    ¬ (Reaches3m 1 n ∧ Reaches3m 17 n) ∧
    ¬ (Reaches3m 5 n ∧ Reaches3m 17 n) := by
  have hconf : ∀ {t₁ t₂ m : ℕ} (L₁ L₂ : List ℕ),
      (∀ x ∈ L₁, collatz3m x ∈ L₁) → (∀ x ∈ L₂, collatz3m x ∈ L₂) →
      t₁ ∈ L₁ → t₂ ∈ L₂ → (∀ x ∈ L₁, x ∉ L₂) → ¬ (Reaches3m t₁ m ∧ Reaches3m t₂ m) := by
    intro t₁ t₂ m L₁ L₂ h1 h2 ht1 ht2 hdisj ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    by_cases hle : k₁ ≤ k₂
    · have heq : (collatz3m^[k₂ - k₁]) t₁ = t₂ := by
        rw [← hk₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact hk₂
      exact hdisj t₂ (heq ▸ cyc_closed_iter h1 ht1 (k₂ - k₁)) ht2
    · have heq : (collatz3m^[k₁ - k₂]) t₂ = t₁ := by
        rw [← hk₂, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hk₁
      exact hdisj t₁ ht1 (heq ▸ cyc_closed_iter h2 ht2 (k₁ - k₂))
  refine ⟨hconf cyc1List cyc5List cyc1List_inv cyc5List_inv (by decide) (by decide) (by decide),
    hconf cyc1List cyc17List cyc1List_inv cyc17List_inv (by decide) (by decide) (by decide),
    hconf cyc5List cyc17List cyc5List_inv cyc17List_inv (by decide) (by decide) (by decide)⟩

private theorem klTree13_sub_pred_all :
    ∀ i, i < 3 ^ (klParams13.k - 1) →
      1 ≤ KLTree.get (klParams13.k - 1) klTree13 i ∧
      KLTree.get (klParams13.k - 1) klTree13 i ≤ klParams13.cmx ∧
      klParams13.wl * KLTree.get (klParams13.k - 1) klTree13 i + 1 ≤
        klParams13.w4 * KLTree.get (klParams13.k - 1) klTree13 ((4 * i + 2) % 3 ^ (klParams13.k - 1)) +
        (if i % 3 = 0 then klParams13.w34 * KLTree.get (klParams13.k - 2) klWt13 ((4 * (i / 3)) % 3 ^ (klParams13.k - 2))
         else if i % 3 = 2 then klParams13.w32 * KLTree.get (klParams13.k - 2) klWt13 ((2 * (i / 3) + 1) % 3 ^ (klParams13.k - 2))
         else 0) := by
  intro i hi
  have hraw := klCheckSub_sound 177147 100000 30341 78058 141711 218043 klTree13 klWt13 13 12 12 0 klTree13
    (le_refl 12) (by decide) (fun _ _ => by simp only [Nat.zero_add]) ?_ i (Nat.zero_le i) (by simpa [klParams13] using hi)
  · exact hraw
  · rw [← klFastCheck_eq_klCheckSub 177147 100000 30341 78058 141711 218043 klTree13 klWt13 13 12 11 rfl]
    exact klTree13_check

/-- Exact `r ↦ 3^{13} - r (mod 3^{13})` sign-flip `2`-step `3x - 1` transfer of Wave 4C's `K = 13`
(`531,441` states, `γ = 43/50 = 0.860`) certificate for all `y ≥ 2,606` (with zero extra `531k` checks),
paired with the `klTree13` weight inequality. -/
theorem klTree13_three_x_minus_one_sign_flip_large_y {target : ℕ} (ht_odd : target % 2 = 1)
    (ht_cyc : Reaches3m target (collatz3m target)) {y : ℚ} (hy : 2606 ≤ y) :
    (∑ i ∈ Finset.range (3 ^ 12),
        KLTree.get 12 klTree13 (next4Idx 13 i) *
          piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊y / ((377 : ℚ) / 373) ^ 130⌋₊
    + ∑ i ∈ Finset.range (3 ^ 12),
        (if i % 3 = 0 then
           KLTree.get 11 klWt13 (r1Idx 13 i) *
             piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊y / ((377 : ℚ) / 373) ^ 27⌋₊
         else 0)
    + ∑ i ∈ Finset.range (3 ^ 12),
        (if i % 3 = 2 then
           KLTree.get 11 klWt13 (r3Idx 13 i) *
             piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊((377 : ℚ) / 373) ^ 38 * y⌋₊
         else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ 12),
        KLTree.get 12 klTree13 i *
          piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊y⌋₊) ∧
    (∀ i < 3 ^ 12,
      100000 * KLTree.get 12 klTree13 i + 1 ≤
        30341 * KLTree.get 12 klTree13 (next4Idx 13 i) +
        (if i % 3 = 0 then 78058 * KLTree.get 11 klWt13 (r1Idx 13 i)
         else if i % 3 = 2 then 141711 * KLTree.get 11 klWt13 (r3Idx 13 i) else 0)) := by
  have hd4_ge : (4 : ℚ) ≤ ((377 : ℚ) / 373) ^ 130 := by
    have h65 : (2 : ℚ) ≤ ((377 : ℚ) / 373) ^ 65 := by
      have hnat : 2 * 373 ^ 65 ≤ 377 ^ 65 := by decide
      rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast hnat
    rw [show (130 : ℕ) = 65 + 65 by decide, pow_add]; nlinarith
  have hy4 : y / ((377 : ℚ) / 373) ^ 130 ≤ y / 4 := by
    rw [div_le_div_iff₀ (pow_pos (by positivity) _) (by positivity)]
    nlinarith
  have hd34_gap : y / ((377 : ℚ) / 373) ^ 27 ≤ (3 * (y / 2) - 1) / 2 := by
    have hnat : 2 * 377 ^ 27 ≤ 2606 * (3 * 377 ^ 27 - 4 * 373 ^ 27) := by decide
    have h3 : 4 * 373 ^ 27 ≤ 3 * 377 ^ 27 := by decide
    have hq : (1 : ℚ) / 2 ≤ ((3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27) * 2606 := by
      have hz : (2 : ℚ) * (377 : ℚ) ^ 27 ≤ 2606 * (3 * (377 : ℚ) ^ 27 - 4 * (373 : ℚ) ^ 27) := by
        have : (2 : ℤ) * (377 : ℤ) ^ 27 ≤ 2606 * (3 * (377 : ℤ) ^ 27 - 4 * (373 : ℤ) ^ 27) := by
          zify [h3] at hnat ⊢; exact hnat
        exact_mod_cast this
      have hp : (0 : ℚ) < 377 ^ 27 := by positivity
      have hcalc : (((3 / 4 : ℚ) - (373 : ℚ) ^ 27 / (377 : ℚ) ^ 27) * 2606) * (377 : ℚ) ^ 27 =
          (2606 * (3 * (377 : ℚ) ^ 27 - 4 * (373 : ℚ) ^ 27)) / 4 := by
        field_simp
      have hmain : (1 : ℚ) / 2 * (377 : ℚ) ^ 27 ≤ (((3 / 4 : ℚ) - (373 : ℚ) ^ 27 / (377 : ℚ) ^ 27) * 2606) * (377 : ℚ) ^ 27 := by
        rw [hcalc]; linarith only [hz]
      rw [div_pow]
      exact le_of_mul_le_mul_right hmain hp
    have hinv_eq : y / ((377 : ℚ) / 373) ^ 27 = ((373 : ℚ) / 377) ^ 27 * y := by
      rw [div_pow, div_eq_mul_inv, inv_div, div_pow, mul_comm]
    rw [hinv_eq]
    have hdiff_nn : 0 ≤ (3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27 := by
      have h3q : (4 : ℚ) * 373 ^ 27 ≤ 3 * 377 ^ 27 := by exact_mod_cast h3
      have hle : (373 : ℚ) ^ 27 / 377 ^ 27 ≤ 3 / 4 :=
        (div_le_div_iff₀ (by positivity : (0 : ℚ) < 377 ^ 27) (by positivity : (0 : ℚ) < 4)).mpr (by linarith only [h3q])
      rw [div_pow]; linarith only [hle]
    have hmul : ((3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27) * 2606 ≤ ((3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27) * y :=
      mul_le_mul_of_nonneg_left hy hdiff_nn
    linarith
  have hd32_gap : ((377 : ℚ) / 373) ^ 38 * y ≤ (3 * y - 1) / 2 := by
    have hnat : 373 ^ 38 ≤ 2606 * (3 * 373 ^ 38 - 2 * 377 ^ 38) := by decide
    have h3 : 2 * 377 ^ 38 ≤ 3 * 373 ^ 38 := by decide
    have hz : ((373 : ℚ) ^ 38) ≤ 2606 * (3 * (373 : ℚ) ^ 38 - 2 * (377 : ℚ) ^ 38) := by
      have : (373 ^ 38 : ℤ) ≤ 2606 * (3 * (373 ^ 38 : ℤ) - 2 * (377 ^ 38 : ℤ)) := by
        zify [h3] at hnat ⊢; exact hnat
      exact_mod_cast this
    have hp : (0 : ℚ) < 373 ^ 38 := by positivity
    have hq : (1 : ℚ) / 2 ≤ ((3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38) * 2606 := by
      have hcalc : (((3 / 2 : ℚ) - (377 : ℚ) ^ 38 / (373 : ℚ) ^ 38) * 2606) * (373 : ℚ) ^ 38 =
          (2606 * (3 * (373 : ℚ) ^ 38 - 2 * (377 : ℚ) ^ 38)) / 2 := by
        field_simp
      have hmain : (1 : ℚ) / 2 * (373 : ℚ) ^ 38 ≤ (((3 / 2 : ℚ) - (377 : ℚ) ^ 38 / (373 : ℚ) ^ 38) * 2606) * (373 : ℚ) ^ 38 := by
        rw [hcalc]; linarith only [hz]
      rw [div_pow]
      exact le_of_mul_le_mul_right hmain hp
    have hdiff_nn : 0 ≤ (3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38 := by
      have h3q : (2 : ℚ) * 377 ^ 38 ≤ 3 * 373 ^ 38 := by exact_mod_cast h3
      have hle : (377 : ℚ) ^ 38 / 373 ^ 38 ≤ 3 / 2 :=
        (div_le_div_iff₀ (by positivity : (0 : ℚ) < 373 ^ 38) (by positivity : (0 : ℚ) < 2)).mpr (by linarith only [h3q])
      rw [div_pow]; linarith only [hle]
    have hmul : ((3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38) * 2606 ≤ ((3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38) * y :=
      mul_le_mul_of_nonneg_left hy hdiff_nn
    linarith
  have hzip : ∀ r < 3 ^ 11, KLTree.get 11 klWt13 r = min3Val (3 ^ 11) (KLTree.get 12 klTree13) r := by
    intro r hr
    have h0 := klTree_root_zipMin3 11 klTree13_sub0 klTree13_sub1 klTree13_sub2 klWt13 klTree13_zip_ok r hr
    exact h0
  have htwo := two_step_weighted_diff_ineq_3m_exact ht_odd ht_cyc 13 (by decide) (KLTree.get 12 klTree13) (q := y) (by linarith)
  constructor
  · have hzip_sum1 :
        ∑ i ∈ Finset.range (3 ^ 12), (if i % 3 = 0 then KLTree.get 11 klWt13 (r1Idx 13 i) * piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊y / ((377 : ℚ) / 373) ^ 27⌋₊ else 0) ≤
        ∑ i ∈ Finset.range (3 ^ 12), (if i % 3 = 0 then min3Val (3 ^ 11) (KLTree.get 12 klTree13) (r1Idx 13 i) * piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊(3 * (y / 2) - 1) / 2⌋₊ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_; split_ifs
      · rw [← hzip (r1Idx 13 i) (Nat.mod_lt _ (by decide))]
        exact Nat.mul_le_mul_left _ (piBasinModGt1_mono (Nat.floor_mono hd34_gap))
      · exact le_rfl
    have hzip_sum2 :
        ∑ i ∈ Finset.range (3 ^ 12), (if i % 3 = 2 then KLTree.get 11 klWt13 (r3Idx 13 i) * piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊((377 : ℚ) / 373) ^ 38 * y⌋₊ else 0) ≤
        ∑ i ∈ Finset.range (3 ^ 12), (if i % 3 = 2 then min3Val (3 ^ 11) (KLTree.get 12 klTree13) (r3Idx 13 i) * piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊(3 * y - 1) / 2⌋₊ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_; split_ifs
      · rw [← hzip (r3Idx 13 i) (Nat.mod_lt _ (by decide))]
        exact Nat.mul_le_mul_left _ (piBasinModGt1_mono (Nat.floor_mono hd32_gap))
      · exact le_rfl
    have hfour_sum :
        ∑ i ∈ Finset.range (3 ^ 12), KLTree.get 12 klTree13 (next4Idx 13 i) * piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊y / ((377 : ℚ) / 373) ^ 130⌋₊ ≤
        ∑ i ∈ Finset.range (3 ^ 12), KLTree.get 12 klTree13 (next4Idx 13 i) * piBasinModGt1 target (3 ^ 13) (negR 13 i) ⌊y / 4⌋₊ :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (piBasinModGt1_mono (Nat.floor_mono hy4))
    exact le_trans (Nat.add_le_add (Nat.add_le_add hfour_sum hzip_sum1) hzip_sum2) htwo
  · intro i hi
    simpa [klParams13, next4Idx, r1Idx, r3Idx] using (klTree13_sub_pred_all i hi).2.2

private theorem kl9_3m_sub_pred_all :
    ∀ i, i < 3 ^ (klParams9_3m.k - 1) →
      1 ≤ KLTree.get (klParams9_3m.k - 1) kl9_3m_ct i ∧
      KLTree.get (klParams9_3m.k - 1) kl9_3m_ct i ≤ klParams9_3m.cmx ∧
      klParams9_3m.wl * KLTree.get (klParams9_3m.k - 1) kl9_3m_ct i + 1 ≤
        klParams9_3m.w4 * KLTree.get (klParams9_3m.k - 1) kl9_3m_ct ((4 * i + 2) % 3 ^ (klParams9_3m.k - 1)) +
        (if i % 3 = 0 then klParams9_3m.w34 * KLTree.get (klParams9_3m.k - 2) kl9_3m_wt ((4 * (i / 3)) % 3 ^ (klParams9_3m.k - 2))
         else if i % 3 = 2 then klParams9_3m.w32 * KLTree.get (klParams9_3m.k - 2) kl9_3m_wt ((2 * (i / 3) + 1) % 3 ^ (klParams9_3m.k - 2))
         else 0) := by
  intro i hi
  have hraw := klCheckSub_sound 2187 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 9 8 8 0 kl9_3m_ct
    (le_refl 8) (by decide) (fun _ _ => by simp only [Nat.zero_add]) ?_ i (Nat.zero_le i) (by simpa [klParams9_3m] using hi)
  · exact hraw
  · rw [← klFastCheck_eq_klCheckSub 2187 100000 37773 75147 122269 17649 kl9_3m_ct kl9_3m_wt 9 8 7 rfl]
    exact kl9_3m_chk_ok

private theorem hzd34_k9 : 3 * klParams9_3m.rhoD ^ klParams9_3m.d34 ≤ 2 * klParams9_3m.rhoN ^ klParams9_3m.d34 := by decide
private theorem hzd32_k9 : 3 * klParams9_3m.rhoN ^ klParams9_3m.d32 ≤ 4 * klParams9_3m.rhoD ^ klParams9_3m.d32 := by decide

/-- Exposed verified `3x - 1` zero-discrepancy `K = 9` (`6,561`-state, `γ = 7/10`) certificate witness for downstream reuse. -/
theorem kl9_3m_cert_witness :
    ∃ ct wt : KLTree,
      klParams9_3m.ok = true ∧
      (∀ r, r < 3 ^ (klParams9_3m.k - 2) →
        KLTree.get (klParams9_3m.k - 2) wt r =
          min (KLTree.get (klParams9_3m.k - 1) ct r)
            (min (KLTree.get (klParams9_3m.k - 1) ct (r + 3 ^ (klParams9_3m.k - 2)))
                 (KLTree.get (klParams9_3m.k - 1) ct (r + 2 * 3 ^ (klParams9_3m.k - 2))))) ∧
      (∀ i, i < 3 ^ (klParams9_3m.k - 1) →
        1 ≤ KLTree.get (klParams9_3m.k - 1) ct i ∧
        KLTree.get (klParams9_3m.k - 1) ct i ≤ klParams9_3m.cmx ∧
        klParams9_3m.wl * KLTree.get (klParams9_3m.k - 1) ct i + 1 ≤
          klParams9_3m.w4 * KLTree.get (klParams9_3m.k - 1) ct ((4 * i + 2) % 3 ^ (klParams9_3m.k - 1)) +
          (if i % 3 = 0 then klParams9_3m.w34 * KLTree.get (klParams9_3m.k - 2) wt ((4 * (i / 3)) % 3 ^ (klParams9_3m.k - 2))
           else if i % 3 = 2 then klParams9_3m.w32 * KLTree.get (klParams9_3m.k - 2) wt ((2 * (i / 3) + 1) % 3 ^ (klParams9_3m.k - 2))
           else 0)) ∧
      3 * klParams9_3m.rhoD ^ klParams9_3m.d34 ≤ 2 * klParams9_3m.rhoN ^ klParams9_3m.d34 ∧
      3 * klParams9_3m.rhoN ^ klParams9_3m.d32 ≤ 4 * klParams9_3m.rhoD ^ klParams9_3m.d32 :=
  ⟨kl9_3m_ct, kl9_3m_wt, klParams9_3m_valid,
    klTree_root_zipMin3 7 kl9_3m_sub0 kl9_3m_sub1 kl9_3m_sub2 kl9_3m_wt kl9_3m_zip_ok,
    kl9_3m_sub_pred_all, hzd34_k9, hzd32_k9⟩

private theorem rho9_pow_92_bounds :
    (4 : ℚ) ≤ ((200 : ℚ) / 197) ^ 92 ∧ ((200 : ℚ) / 197) ^ 92 < (5 : ℚ) := by
  have h1 : 4 * 197 ^ 92 ≤ 200 ^ 92 := by decide
  have h2 : 200 ^ 92 < 5 * 197 ^ 92 := by decide
  constructor
  · rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h1
  · rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h2

private theorem rho9_pow_129_bounds :
    (7 : ℚ) ≤ ((200 : ℚ) / 197) ^ 129 ∧ ((200 : ℚ) / 197) ^ 129 < (8 : ℚ) := by
  have h1 : 7 * 197 ^ 129 ≤ 200 ^ 129 := by decide
  have h2 : 200 ^ 129 < 8 * 197 ^ 129 := by decide
  constructor
  · rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h1
  · rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h2

private theorem rho9_pow_106_bounds :
    (4963 : ℚ) / 1000 ≤ ((200 : ℚ) / 197) ^ 106 ∧ ((200 : ℚ) / 197) ^ 106 ≤ (5 : ℚ) := by
  have h1' : (4963 : ℚ) * 197 ^ 106 ≤ 1000 * 200 ^ 106 := by
    have : 4963 * 197 ^ 106 ≤ 1000 * 200 ^ 106 := by decide
    exact_mod_cast this
  have h2 : 200 ^ 106 ≤ 5 * 197 ^ 106 := by decide
  constructor
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h1']
  · rw [div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast h2

private theorem rho9_pow_213_bounds :
    (25 : ℚ) ≤ ((200 : ℚ) / 197) ^ (106 + 107) ∧ ((200 : ℚ) / 197) ^ (106 + 107) < (30 : ℚ) := by
  have h107_lo : (5038 : ℚ) / 1000 ≤ ((200 : ℚ) / 197) ^ 107 := by
    have hnat : 5038 * 197 ^ 107 ≤ 1000 * 200 ^ 107 := by decide
    have hq : (5038 : ℚ) * 197 ^ 107 ≤ 1000 * 200 ^ 107 := by exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq]
  have h107_hi : ((200 : ℚ) / 197) ^ 107 ≤ (51 : ℚ) / 10 := by
    have hnat : 10 * 200 ^ 107 ≤ 51 * 197 ^ 107 := by decide
    have hq : (10 : ℚ) * 200 ^ 107 ≤ 51 * 197 ^ 107 := by exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq]
  rcases rho9_pow_106_bounds with ⟨hlo, hhi⟩
  rw [pow_add]
  constructor <;> nlinarith

/-- Unconditional `3x - 1` `{1}`-basin `γ = 7/10 = 0.700` polynomial lower bound (`K = 9`, `6,561` states, zero loss). -/
theorem piBasin3m_one_seven_tenths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 7 ≤ C * (piBasin3m 1 X) ^ 10 :=
  piBasin3m_pow_lower_bound_zero_disc klParams9_3m kl9_3m_ct kl9_3m_wt klParams9_3m_valid
    (klTree_root_zipMin3 7 kl9_3m_sub0 kl9_3m_sub1 kl9_3m_sub2 kl9_3m_wt kl9_3m_zip_ok)
    kl9_3m_sub_pred_all hzd34_k9 hzd32_k9 (target := 1) (n0 := 4) (tSeed := 92) (Xcut := 30)
    (by decide) (by decide) reaches3m_1_cyc (by decide) (by decide) (by decide) reaches3m_1_seed4
    (by decide) (by decide) (by decide) (by simpa [klParams9_3m] using rho9_pow_92_bounds.1)
    (by simpa [klParams9_3m] using lt_trans rho9_pow_92_bounds.2 (by norm_num))

/-- Unconditional `3x - 1` `{1}`-basin `Real.rpow` asymptotic lower bound (`γ = 7/10 = 0.700`). -/
theorem piBasin3m_one_seven_tenths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m 1 X : ℝ) := by
  rcases piBasin3m_one_seven_tenths_nat with ⟨C, hC, h⟩
  simpa [show ((7 : ℝ) / (10 : ℕ)) = (7 / 10 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasin3m 1) (by decide) hC h

/-- Unconditional `3x - 1` `{5, 7}`-basin `γ = 7/10 = 0.700` polynomial lower bound (`K = 9`, `6,561` states, zero loss). -/
theorem piBasin3m_five_seven_tenths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 5 ≤ X → X ^ 7 ≤ C * (piBasin3m 5 X) ^ 10 :=
  piBasin3m_pow_lower_bound_zero_disc klParams9_3m kl9_3m_ct kl9_3m_wt klParams9_3m_valid
    (klTree_root_zipMin3 7 kl9_3m_sub0 kl9_3m_sub1 kl9_3m_sub2 kl9_3m_wt kl9_3m_zip_ok)
    kl9_3m_sub_pred_all hzd34_k9 hzd32_k9 (target := 5) (n0 := 7) (tSeed := 129) (Xcut := 30)
    (by decide) (by decide) reaches3m_5_cyc (by decide) (by decide) (by decide) reaches3m_5_seed7
    (by decide) (by decide) (by decide) (by simpa [klParams9_3m] using rho9_pow_129_bounds.1)
    (by simpa [klParams9_3m] using lt_trans rho9_pow_129_bounds.2 (by norm_num))

/-- Unconditional `3x - 1` `{5, 7}`-basin `Real.rpow` asymptotic lower bound (`γ = 7/10 = 0.700`). -/
theorem piBasin3m_five_seven_tenths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 5 ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m 5 X : ℝ) := by
  rcases piBasin3m_five_seven_tenths_nat with ⟨C, hC, h⟩
  simpa [show ((7 : ℝ) / (10 : ℕ)) = (7 / 10 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasin3m 5) (by decide) hC h

/-- Unconditional `3x - 1` `{17..136}`-basin `γ = 7/10 = 0.700` polynomial lower bound (`K = 9`, `6,561` states, zero loss). -/
theorem piBasin3m_seventeen_seven_tenths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 17 ≤ X → X ^ 7 ≤ C * (piBasin3m 17 X) ^ 10 :=
  piBasin3m_pow_lower_bound_zero_disc klParams9_3m kl9_3m_ct kl9_3m_wt klParams9_3m_valid
    (klTree_root_zipMin3 7 kl9_3m_sub0 kl9_3m_sub1 kl9_3m_sub2 kl9_3m_wt kl9_3m_zip_ok)
    kl9_3m_sub_pred_all hzd34_k9 hzd32_k9 (target := 17) (n0 := 25) (tSeed := 106 + 107) (Xcut := 30)
    (by decide) (by decide) reaches3m_17_cyc (by decide) (by decide) (by decide) reaches3m_17_seed25
    (by decide) (by decide) (by decide) (by simpa [klParams9_3m] using rho9_pow_213_bounds.1)
    (by simpa [klParams9_3m] using rho9_pow_213_bounds.2)

/-- Unconditional `3x - 1` `{17..136}`-basin `Real.rpow` asymptotic lower bound (`γ = 7/10 = 0.700`). -/
theorem piBasin3m_seventeen_seven_tenths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 17 ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m 17 X : ℝ) := by
  rcases piBasin3m_seventeen_seven_tenths_nat with ⟨C, hC, h⟩
  simpa [show ((7 : ℝ) / (10 : ℕ)) = (7 / 10 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasin3m 17) (by decide) hC h

end ThreeXMinusOneCertificates

/-!
## 4. Master Capstone (`5x + 1` `3/8`, `7x + 1` `1/5`, and `3x - 1` Multi-Basin Bounds)
-/

/-- **Master Capstone (Supercritical Fractal Basins & Negative-Collatz Multi-Basin Bounds)**:
Unconditionally proves in pure `ℕ`/`ℚ` (`+ Real.rpow` corollaries):
1. `3x + 1` basin of `{1}` (`π₁(x) ≥ c · x^{43/50}`, `0.860`),
2. Supercritical `5x + 1` basin of `{1}` (`π₁^{(5x+1)}(x) ≥ c · x^{1/4}` and `≥ c · x^{3/8}`),
3. Supercritical `7x + 1` basin of `{1}` (`π₁^{(7x+1)}(x) ≥ c · x^{1/5}`), and
4. All three pairwise-disjoint negative-Collatz (`3x - 1`) cycle basins `{1}`, `{5, 7}`, `{17..136}`:
   exact `r ↦ 3^{13} - r` `0.860` sign-flip `2`-step transfer above `y ≥ 2,606` (`klTree13_check`),
   plus unconditional zero-loss `K = 9` (`6,561` states, `γ = 7/10 = 0.700`) polynomial and
   `Real.rpow` lower bounds simultaneously for `target ∈ {1, 5, 17}`. -/
theorem five_x_seven_x_fractal_basin_and_three_x_minus_one_multibasin_master :
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 43 ≤ C * (piOne X) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (43 / 50 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ≤ C * (piOne5 X) ^ 4) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (piOne5 X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 3 ≤ C * (piOne5 X) ^ 8) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piOne5 X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ≤ C * (piOne7 X) ^ 5) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (piOne7 X : ℝ)) ∧
    (∀ n : ℕ,
      ¬ (Reaches3m 1 n ∧ Reaches3m 5 n) ∧
      ¬ (Reaches3m 1 n ∧ Reaches3m 17 n) ∧
      ¬ (Reaches3m 5 n ∧ Reaches3m 17 n)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 7 ≤ C * (piBasin3m 1 X) ^ 10) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m 1 X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 5 ≤ X → X ^ 7 ≤ C * (piBasin3m 5 X) ^ 10) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 5 ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m 5 X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 17 ≤ X → X ^ 7 ≤ C * (piBasin3m 17 X) ^ 10) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 17 ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m 17 X : ℝ)) :=
  ⟨piOne_lower_bound_eighty_six_hundredths_nat,
    piOne_lower_bound_eighty_six_hundredths_real,
    piOne5_lower_bound_one_fourth_nat,
    piOne5_lower_bound_one_fourth_real,
    piOne5_lower_bound_three_eighths_nat,
    piOne5_lower_bound_three_eighths_real,
    piOne7_lower_bound_one_fifth_nat,
    piOne7_lower_bound_one_fifth_real,
    reaches3m_disjoint_1_5_17,
    piBasin3m_one_seven_tenths_nat,
    piBasin3m_one_seven_tenths_real,
    piBasin3m_five_seven_tenths_nat,
    piBasin3m_five_seven_tenths_real,
    piBasin3m_seventeen_seven_tenths_nat,
    piBasin3m_seventeen_seven_tenths_real⟩

end
