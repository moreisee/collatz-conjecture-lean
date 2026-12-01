module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Density
public import Collatz.LogDensity
public import Collatz.StoppingTimePowerSaving
public import Collatz.GarnerAndKorecPowerSaving
public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert13
public import Collatz.NegativeCollatzMCycles
public import Collatz.ThreeBasinNegativeKrasikovLagarias
public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scaled Krasikov–Lagarias `n^θ` Drop Theorems, Binomial Korec–Sanov Envelope,
# Barrier 21 (`γ = 1` Harmonic No-Go), and Supercritical `5x ± 1` / `7x ± 1` Basins

This standalone module formalizes four unconditional pillars across subcritical (`3x ± 1`) and
supercritical (`5x ± 1`, `7x ± 1`) Collatz-type maps using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), zero new large LP certificates, and default
compiler limits:

1. **Part 1 — Scaled `3x ± 1` Krasikov–Lagarias `n^θ` Drop Theorems (`γ = 43/50`, Reusing
   Committed `KrasikovCert13` Verbatim)**:
   - Unified abstract `2`-step `mod 3^k` transfer inequality covering positive `3x + 1` counting,
     reflected `3x - 1` counting, and `1/n`-weighted harmonic sums simultaneously.
   - Exact odd-part dyadic-shell bijection `|S ∩ [1, X]| ≤ (Nat.log 2 X + 1) * |S ∩ (X/2, X]|`.
   - Crisp positive `3x + 1` scaled count `|E_+(Y) ∩ [1, X]| ≥ (1 / 2^49) * X^{43/50} * Y^{7/50}`
     and `n^θ` drop theorem `≥ c_+ * X^{θ + (43/50)(1 - θ)} / (Nat.log 2 X + 1)` (`√n` drop: `93/100`).
   - Reflected `3x - 1` (and negative `3x + 1` on `ℤ_{< 0}`) scaled count and `n^θ` drop theorems
     with `t_min = 795` (`x_min = 16922`) boundary-error absorption, matching `X^{θ + (43/50)(1 - θ)} / (Nat.log 2 X + 1)`.
2. **Part 2 — Elementary Binomial Korec–Sanov Envelope & Barrier 21 (`γ = 1` Harmonic No-Go)**.
3. **Part 3 — Supercritical `5x ± 1` (`γ = 1/4`) & `7x ± 1` (`γ = 7/50`) Polynomial Basins,
   `7x - 1` Coset Witness Trap, & Scaled `n^θ` Drop Theorems**.
4. **Part 4 — Master Capstone**: `scaled_krasikov_and_korec_drop_exponents_master`.
-/

@[expose] public section

namespace ScaledKrasikovAndKorecDropExponents

open scoped BigOperators Classical
open ThreeBasinNegativeKrasikovLagarias
open FiveAndSevenXOneTwoAndThreeCycles (sevenStepPM_iter_eq_compIterPM)

/-!
===============================================================================
PART 1: SCALED `3x ± 1` KRASIKOV–LAGARIAS `n^θ` DROP THEOREMS (`γ = 43/50`)
===============================================================================
-/

section Part1ScaledKrasikov3x

/-!
### 1.1 Target Predicates, Backward Closure, & Exact Odd-Part Dyadic-Shell Bijection
-/

/-- Positive `3x + 1` scaled target set `E_+(Y) = {n : ∃ k, compIter k n ≤ Y}`. -/
def dropTargetPlus (Y n : ℕ) : Prop :=
  ∃ k : ℕ, compIter k n ≤ Y

/-- Reflected `3x - 1` scaled target set `E_-(Y) = {n : ∃ k, negCompIter k n ≤ Y}`. -/
def dropTargetMinus (Y n : ℕ) : Prop :=
  ∃ k : ℕ, negCompIter k n ≤ Y

/-- Integer negative `3x + 1` scaled target set on `ℤ_{< 0}` via `compIterInt`. -/
def dropTargetIntNeg (Y n : ℕ) : Prop :=
  ∃ k : ℕ, -(Y : ℤ) ≤ compIterInt k (-(n : ℤ))

/-- Positive `3x + 1` backward-closure hypotheses for the Krasikov–Lagarias grid engine. -/
def PosBackwardClosed (S : ℕ → Prop) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n)) ∧
  (∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S ((3 * m + 1) / 2) → S m)

/-- Reflected `3x - 1` backward-closure hypotheses for the reflected grid engine. -/
def NegBackwardClosed (S : ℕ → Prop) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n)) ∧
  (∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S ((3 * m - 1) / 2) → S m)

/-- Exact equivalence between `dropTargetMinus Y n` and `dropTargetIntNeg Y n`. -/
theorem dropTargetMinus_iff_dropTargetIntNeg (Y n : ℕ) :
    dropTargetMinus Y n ↔ dropTargetIntNeg Y n := by
  unfold dropTargetMinus dropTargetIntNeg
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [compIterInt_neg_ofNat]; omega
  · rw [compIterInt_neg_ofNat] at hk; omega

/-- Every `n ≤ Y` belongs to `dropTargetPlus Y` (at `k = 0`). -/
theorem dropTargetPlus_of_le {Y n : ℕ} (hn : n ≤ Y) : dropTargetPlus Y n :=
  ⟨0, by simpa [compIter_zero] using hn⟩

/-- Every `n ≤ Y` belongs to `dropTargetMinus Y` (at `k = 0`). -/
theorem dropTargetMinus_of_le {Y n : ℕ} (hn : n ≤ Y) : dropTargetMinus Y n :=
  ⟨0, by simpa [negCompIter_zero] using hn⟩

/-- Exact backward closure of `dropTargetPlus Y` under `3x + 1`. -/
theorem dropTargetPlus_posBackwardClosed (Y : ℕ) : PosBackwardClosed (dropTargetPlus Y) := by
  refine ⟨fun n _ => ?_, fun m _ hm ⟨k, hk⟩ => ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        simp only [compIter_zero] at hk
        exact ⟨0, by simp [compIter_zero]; omega⟩
      | succ k' =>
        rw [compIter_succ, compStep_even (by omega), Nat.mul_div_cancel_left _ (by decide)] at hk
        exact ⟨k', hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [compIter_succ, compStep_even (by omega), Nat.mul_div_cancel_left _ (by decide)]
      exact hk
  · refine ⟨k + 1, ?_⟩
    rw [compIter_succ, compStep_odd hm]
    exact hk

/-- Exact backward closure of `dropTargetMinus Y` under `3x - 1`. -/
theorem dropTargetMinus_negBackwardClosed (Y : ℕ) : NegBackwardClosed (dropTargetMinus Y) := by
  refine ⟨fun n _ => ?_, fun m _ hm ⟨k, hk⟩ => ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        simp only [negCompIter_zero] at hk
        exact ⟨0, by simp [negCompIter_zero]; omega⟩
      | succ k' =>
        rw [negCompIter_succ, negCompStep_two_mul] at hk
        exact ⟨k', hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [negCompIter_succ, negCompStep_two_mul]
      exact hk
  · refine ⟨k + 1, ?_⟩
    rw [negCompIter_succ, negCompStep_odd hm]
    exact hk

/-- For every `Y ≥ 1` and `n ≥ 1`, `ReachesOne n → dropTargetPlus Y n`. -/
theorem dropTargetPlus_of_reachesOne {Y n : ℕ} (hY : 1 ≤ Y) (hn : 1 ≤ n) (h : ReachesOne n) :
    dropTargetPlus Y n := by
  rcases (reachesOne_iff_compReachesOne (by omega)).mp h with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-- For every `Y ≥ 1`, `NegBasin 1 n → dropTargetMinus Y n`. -/
theorem dropTargetMinus_of_negBasin_one {Y n : ℕ} (hY : 1 ≤ Y) (h : NegBasin 1 n) :
    dropTargetMinus Y n := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-- **Exact Odd-Part Dyadic-Shell Bijection Bound**:
for ANY predicate `S : ℕ → Prop` satisfying `∀ n ≥ 1, S (2 * n) ↔ S n`, and every `X ≥ 1`,
`|S ∩ [1, X]| ≤ (Nat.log 2 X + 1) * |S ∩ (X / 2, X]|`. -/
theorem card_Icc_le_log_mul_dyadic_shell {S : ℕ → Prop}
    (h2 : ∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n)) {X : ℕ} (_hX : 1 ≤ X) :
    ((Finset.Icc 1 X).filter S).card ≤
      (Nat.log 2 X + 1) * ((Finset.Icc (X / 2 + 1) X).filter S).card := by
  have hpow2 : ∀ (e m : ℕ), 1 ≤ m → (S (2 ^ e * m) ↔ S m) := by
    intro e
    induction e with
    | zero => intro m _; simp
    | succ e ih =>
      intro m hm
      rw [pow_succ', mul_assoc, h2 (2 ^ e * m) (Nat.mul_pos (Nat.two_pow_pos e) hm), ih m hm]
  let A := (Finset.Icc 1 X).filter S
  let B := (Finset.Icc (X / 2 + 1) X).filter S
  let f : ℕ → ℕ × ℕ := fun n =>
    (Nat.log 2 (X / n), n * 2 ^ (Nat.log 2 (X / n)))
  have hmaps : ∀ n ∈ A, f n ∈ (Finset.range (Nat.log 2 X + 1)) ×ˢ B := by
    intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hSn⟩
    have hdiv_pos : 1 ≤ X / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hdiv_le : X / n ≤ X := Nat.div_le_self X n
    have hlog_le : Nat.log 2 (X / n) ≤ Nat.log 2 X := Nat.log_mono_right hdiv_le
    set e := Nat.log 2 (X / n)
    have h2e_le : 2 ^ e ≤ X / n := Nat.pow_log_le_self 2 (by omega)
    have hlt_2e1 : X / n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) (X / n)
    have hmul_le : n * 2 ^ e ≤ X := by
      have h1 : 2 ^ e * n ≤ X := (Nat.le_div_iff_mul_le (by omega)).mp h2e_le
      linarith
    have hmul_gt : X / 2 < n * 2 ^ e := by
      have h1 : X < n * 2 ^ (e + 1) := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp hlt_2e1
        linarith
      have h2' : n * 2 ^ (e + 1) = 2 * (n * 2 ^ e) := by rw [pow_succ]; ring
      omega
    have hS_lift : S (n * 2 ^ e) := by
      rw [mul_comm]
      exact (hpow2 e n hn1).mpr hSn
    simp only [Finset.mem_product, Finset.mem_range, B, Finset.mem_filter, Finset.mem_Icc, f]
    exact ⟨Nat.lt_succ_of_le hlog_le, ⟨Nat.succ_le_of_lt hmul_gt, hmul_le⟩, hS_lift⟩
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro n₁ _ n₂ _ hEq
    have h1 : Nat.log 2 (X / n₁) = Nat.log 2 (X / n₂) := congrArg Prod.fst hEq
    have h2' : n₁ * 2 ^ Nat.log 2 (X / n₁) = n₂ * 2 ^ Nat.log 2 (X / n₂) := congrArg Prod.snd hEq
    rw [h1] at h2'
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h2'
  have hcard := Finset.card_le_card_of_injOn f (fun n hn => hmaps n hn) hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard

/-!
### 1.2 Unified Abstract `2`-Step `mod 3^k` Weighted Transfer Inequality
-/

/-- **Unified Abstract `2`-Step `mod 3^k` Transfer Inequality**:
simultaneously drives positive `3x + 1` counting (`α_e = α_o = 1`), reflected `3x - 1` counting
(`α_e = α_o = 1`), and Barrier 21's `1/n`-weighted harmonic operator (`α_e = 1/2, α_o = 3/2`)! -/
theorem abstract_two_step_weighted_ineq {k : ℕ} (hk : 2 ≤ k)
    (P PE PO : ℕ → ℝ → ℝ) (α_e α_o : ℝ) (hα_e : 0 ≤ α_e) (_hα_o : 0 ≤ α_o)
    (y1 y2 : ℝ) (x : ℝ)
    (hPO_nn : ∀ r z, 0 ≤ PO r z)
    (hsplit : ∀ r z, r < 3 ^ k → P r z = PE r z + PO r z)
    (heven : ∀ r z, r < 3 ^ k → PE r z = α_e * P (inv2Mod3Pow k r) (z / 2))
    (hodd1 : ∀ u, u < 3 ^ (k - 1) →
      α_o * P (oddTargetMod3Pow k u) y1 ≤
        ∑ j : Fin 3, PO (u + j.val * 3 ^ (k - 1)) (x / 2))
    (hodd2 : ∀ u, u < 3 ^ (k - 1) →
      α_o * P (oddTargetMod3Pow k u) y2 ≤
        ∑ j : Fin 3, PO (u + j.val * 3 ^ (k - 1)) x)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (α_e * α_e) *
      (∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ * P (3 * i.val + 2) (x / 4)) +
    (α_e * α_o) *
      (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * P (3 * i.val + 2) y1
        else 0) +
    α_o *
      (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * P (3 * i.val + 2) y2
        else 0) ≤
    ∑ i : Fin (3 ^ (k - 1)), c i * P (3 * i.val + 2) x := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have h2step : ∀ i : Fin (3 ^ (k - 1)),
      P (3 * i.val + 2) x =
        (α_e * α_e) * P (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) +
        α_e * PO (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) +
        PO (3 * i.val + 2) x := by
    intro i
    have hs_lt : 3 * i.val + 2 < 3 ^ k := by have := i.isLt; omega
    have h1 := hsplit (3 * i.val + 2) x hs_lt
    have h1e := heven (3 * i.val + 2) x hs_lt
    have hinv_lt : inv2Mod3Pow k (3 * i.val + 2) < 3 ^ k := inv2Mod3Pow_lt hs_lt
    have h2 := hsplit (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) hinv_lt
    have h2e := heven (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) hinv_lt
    rw [show (x / 2) / 2 = x / 4 by ring] at h2e
    rw [h1, h1e, h2, h2e]; ring
  have hrhs_decomp :
      ∑ i : Fin (3 ^ (k - 1)), c i * P (3 * i.val + 2) x =
      (α_e * α_e) * (∑ i : Fin (3 ^ (k - 1)),
        c i * P (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4)) +
      α_e * (∑ i : Fin (3 ^ (k - 1)),
        c i * PO (inv2Mod3Pow k (3 * i.val + 2)) (x / 2)) +
      (∑ i : Fin (3 ^ (k - 1)), c i * PO (3 * i.val + 2) x) := by
    simp_rw [h2step, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrhs_decomp]
  -- Term 1: Re-index via `next4`
  have hterm1 :
      ∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ * P (3 * i.val + 2) (x / 4) =
      ∑ i : Fin (3 ^ (k - 1)), c i * P (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) := by
    let e4 : Fin (3 ^ (k - 1)) ≃ Fin (3 ^ (k - 1)) :=
      Equiv.ofBijective (fun i => ⟨next4 k i.val, next4_lt k i.val⟩) (next4_bijective hk1)
    rw [← Fintype.sum_equiv e4 _ (fun i =>
      c i * P (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4))]
    intro i
    dsimp only [e4, Equiv.ofBijective_apply]
    rw [inv2_inv2_three_mul_next4_add_two hk1 i.isLt]
  -- Equivalences `eLift` and `eMod3`
  let eLift : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (k - 2), by
        have hj2 : p.2.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) :=
          Nat.mul_le_mul_right _ (by have := p.2.isLt; omega)
        have := p.1.isLt; omega⟩
      invFun := fun i =>
        (⟨i.val % 3 ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
         ⟨i.val / 3 ^ (k - 2), Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)
      left_inv := fun ⟨r, j⟩ => by
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · dsimp only
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt r.isLt, zero_add]
      right_inv := fun i => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
  let eMod3 : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, j⟩ => by ext <;> (dsimp only; have := j.isLt; omega)
      right_inv := fun i => by ext; dsimp only; omega }
  -- Term 2: `i % 3 = 0`
  have hterm2 :
      α_o * (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * P (3 * i.val + 2) y1
        else 0) ≤
      ∑ i : Fin (3 ^ (k - 1)), c i * PO (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) := by
    have hlhs_q :
        (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * P (3 * i.val + 2) y1
          else 0) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ * P (3 * (3 * q.val) + 2) y1 := by
      rw [← Fintype.sum_equiv eMod3 _ (fun i =>
        if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * P (3 * i.val + 2) y1
        else 0) (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.sum_univ_three]
      dsimp only [eMod3, Equiv.coe_fn_mk]
      have h0 : (3 * q.val) % 3 = 0 := by omega
      have h1 : ¬ ((3 * q.val + 1) % 3 = 0) := by omega
      have h2 : ¬ ((3 * q.val + 2) % 3 = 0) := by omega
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, h0, h1, h2, ↓reduceIte]
    have hrhs_r :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3, PO (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) ≤
        ∑ i : Fin (3 ^ (k - 1)), c i * PO (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) := by
      rw [← Fintype.sum_equiv eLift _ (fun i =>
        c i * PO (inv2Mod3Pow k (3 * i.val + 2)) (x / 2)) (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (liftMin3_le hk c r j) (hPO_nn _ _)
    have hfib_le : ∀ r : Fin (3 ^ (k - 2)),
        α_o * P (oddTargetMod3Pow k (inv2Mod3Pow (k - 1) (3 * r.val + 2))) y1 ≤
        ∑ j : Fin 3, PO (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) := by
      intro r
      have h3r_lt : 3 * r.val + 2 < 3 ^ (k - 1) := by have := r.isLt; omega
      let u := inv2Mod3Pow (k - 1) (3 * r.val + 2)
      have hu_lt : u < 3 ^ (k - 1) := inv2Mod3Pow_lt h3r_lt
      have hmod_u : ∀ j : Fin 3,
          inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) % 3 ^ (k - 1) = u := by
        intro j
        have hj2 : j.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) :=
          Nat.mul_le_mul_right _ (by have := j.isLt; omega)
        have hlt_a : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by have := r.isLt; omega
        have h2a : (2 * inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) % 3 ^ k =
            3 * (r.val + j.val * 3 ^ (k - 2)) + 2 := by
          simpa [mul2Mod3Pow] using mul2_inv2Mod3Pow hlt_a
        have h2mod : (2 * (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) % 3 ^ (k - 1))) %
            3 ^ (k - 1) = 3 * r.val + 2 := by
          have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mod_mod_of_dvd _ hdvd, h2a]
          have hrew : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 = (3 * r.val + 2) + j.val * 3 ^ (k - 1) := by
            have : 3 * (j.val * 3 ^ (k - 2)) = j.val * (3 * 3 ^ (k - 2)) := by ring
            rw [mul_add, this, hpow2]; ring
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3r_lt]
        have hinv := congrArg (inv2Mod3Pow (k - 1)) (show mul2Mod3Pow (k - 1)
          (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) % 3 ^ (k - 1)) = 3 * r.val + 2 from h2mod)
        rw [inv2_mul2Mod3Pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at hinv
        exact hinv
      let perm_f : Fin 3 → Fin 3 := fun j =>
        ⟨inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) / 3 ^ (k - 1), by
          have hj2 : j.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) :=
            Nat.mul_le_mul_right _ (by have := j.isLt; omega)
          have hlt_a : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by have := r.isLt; omega
          have := inv2Mod3Pow_lt hlt_a
          exact Nat.div_lt_of_lt_mul (by omega)⟩
      have hperm_eq : ∀ j : Fin 3,
          inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) =
            u + (perm_f j).val * 3 ^ (k - 1) := by
        intro j
        have hdm := (Nat.div_add_mod (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2))
          (3 ^ (k - 1))).symm
        rw [hmod_u j] at hdm
        dsimp only [perm_f]; linarith
      have hperm_bij : Function.Bijective perm_f := by
        apply Finite.injective_iff_bijective.mp
        intro j1 j2 hj
        have hval : (perm_f j1).val = (perm_f j2).val := congrArg Fin.val hj
        have heq_inv : inv2Mod3Pow k (3 * (r.val + j1.val * 3 ^ (k - 2)) + 2) =
            inv2Mod3Pow k (3 * (r.val + j2.val * 3 ^ (k - 2)) + 2) := by
          rw [hperm_eq j1, hperm_eq j2, hval]
        have hj1 : j1.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) :=
          Nat.mul_le_mul_right _ (by have := j1.isLt; omega)
        have hj2 : j2.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) :=
          Nat.mul_le_mul_right _ (by have := j2.isLt; omega)
        have hlt1 : 3 * (r.val + j1.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by have := r.isLt; omega
        have hlt2 : 3 * (r.val + j2.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by have := r.isLt; omega
        have hmul := congrArg (mul2Mod3Pow k) heq_inv
        rw [mul2_inv2Mod3Pow hlt1, mul2_inv2Mod3Pow hlt2] at hmul
        have hjeq : j1.val = j2.val :=
          Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := k - 2)) (by omega)
        exact Fin.ext hjeq
      let eP : Fin 3 ≃ Fin 3 := Equiv.ofBijective perm_f hperm_bij
      have hsum_eq :
          ∑ j : Fin 3, PO (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) =
          ∑ j : Fin 3, PO (u + j.val * 3 ^ (k - 1)) (x / 2) := by
        rw [← Fintype.sum_equiv eP _ (fun j : Fin 3 => PO (u + j.val * 3 ^ (k - 1)) (x / 2))]
        intro j; dsimp only [eP, Equiv.ofBijective_apply]; rw [hperm_eq j]
      rw [hsum_eq]
      exact hodd1 u hu_lt
    rw [hlhs_q, Finset.mul_sum]
    refine le_trans ?_ hrhs_r
    let eR1 : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
      Equiv.ofBijective (fun q => ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩) (r1_three_mul_bijective k)
    have hreidx :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3, PO (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ *
            ∑ j : Fin 3,
              PO (inv2Mod3Pow k (3 * (r1 k (3 * q.val) + j.val * 3 ^ (k - 2)) + 2)) (x / 2) :=
      (Fintype.sum_equiv eR1 _ _ (fun _ => rfl)).symm
    rw [hreidx]
    refine Finset.sum_le_sum fun q _ => ?_
    have hfib := hfib_le ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩
    rw [oddTargetMod3Pow_inv2_r1 hk q.isLt] at hfib
    calc α_o * (liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ * P (3 * (3 * q.val) + 2) y1)
        = liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ * (α_o * P (3 * (3 * q.val) + 2) y1) := by ring
      _ ≤ liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ *
            ∑ j : Fin 3, PO (inv2Mod3Pow k (3 * (r1 k (3 * q.val) + j.val * 3 ^ (k - 2)) + 2)) (x / 2) :=
          mul_le_mul_of_nonneg_left hfib (liftMin3_nonneg hk hc _)
  -- Term 3: `i % 3 = 2`
  have hterm3 :
      α_o * (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * P (3 * i.val + 2) y2
        else 0) ≤
      ∑ i : Fin (3 ^ (k - 1)), c i * PO (3 * i.val + 2) x := by
    have hlhs_q :
        (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * P (3 * i.val + 2) y2
          else 0) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ * P (3 * (3 * q.val + 2) + 2) y2 := by
      rw [← Fintype.sum_equiv eMod3 _ (fun i =>
        if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * P (3 * i.val + 2) y2
        else 0) (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.sum_univ_three]
      dsimp only [eMod3, Equiv.coe_fn_mk]
      have h0 : ¬ ((3 * q.val + 0) % 3 = 2) := by omega
      have h1 : ¬ ((3 * q.val + 1) % 3 = 2) := by omega
      have h2 : (3 * q.val + 2) % 3 = 2 := by omega
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2, ↓reduceIte, zero_add]
    have hrhs_r :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3, PO (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) x ≤
        ∑ i : Fin (3 ^ (k - 1)), c i * PO (3 * i.val + 2) x := by
      rw [← Fintype.sum_equiv eLift _ (fun i => c i * PO (3 * i.val + 2) x) (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (liftMin3_le hk c r j) (hPO_nn _ _)
    rw [hlhs_q, Finset.mul_sum]
    refine le_trans ?_ hrhs_r
    let eR3 : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
      Equiv.ofBijective (fun q => ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩)
        (r3_three_mul_add_two_bijective k)
    have hreidx :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r * ∑ j : Fin 3, PO (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) x =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ *
            ∑ j : Fin 3, PO (3 * (r3 k (3 * q.val + 2) + j.val * 3 ^ (k - 2)) + 2) x :=
      (Fintype.sum_equiv eR3 _ _ (fun _ => rfl)).symm
    rw [hreidx]
    refine Finset.sum_le_sum fun q _ => ?_
    have h3r_lt : 3 * r3 k (3 * q.val + 2) + 2 < 3 ^ (k - 1) := by
      have := r3_lt k (3 * q.val + 2); omega
    have hfib := hodd2 (3 * r3 k (3 * q.val + 2) + 2) h3r_lt
    rw [oddTargetMod3Pow_r3 hk q.isLt] at hfib
    have hsum_eq :
        ∑ j : Fin 3, PO (3 * r3 k (3 * q.val + 2) + 2 + j.val * 3 ^ (k - 1)) x =
        ∑ j : Fin 3, PO (3 * (r3 k (3 * q.val + 2) + j.val * 3 ^ (k - 2)) + 2) x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have : 3 * (j.val * 3 ^ (k - 2)) = j.val * (3 * 3 ^ (k - 2)) := by ring
      rw [mul_add, this, hpow2]; ring
    rw [hsum_eq] at hfib
    calc α_o * (liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ *
            P (3 * (3 * q.val + 2) + 2) y2)
        = liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ *
            (α_o * P (3 * (3 * q.val + 2) + 2) y2) := by ring
      _ ≤ liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ *
            ∑ j : Fin 3, PO (3 * (r3 k (3 * q.val + 2) + j.val * 3 ^ (k - 2)) + 2) x :=
          mul_le_mul_of_nonneg_left hfib (liftMin3_nonneg hk hc _)
  have hterm2_scaled :
      (α_e * α_o) * (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * P (3 * i.val + 2) y1
        else 0) ≤
      α_e * (∑ i : Fin (3 ^ (k - 1)), c i * PO (inv2Mod3Pow k (3 * i.val + 2)) (x / 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hterm2 hα_e
  rw [hterm1]
  linarith

/-!
### 1.3 Generic `predModCount` Instantiations (`3x + 1` and Reflected `3x - 1`)
-/

/-- Generic mod-`M` counting function `π_S(M, r, x) = |{n ∈ [1, ⌊x⌋₊] : n % M = r ∧ S n}|`. -/
noncomputable def predModCount (S : ℕ → Prop) (M r : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ S n)).card

/-- Generic even-element mod-`M` counting function. -/
noncomputable def predEvenModCount (S : ℕ → Prop) (M r : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ S n)).card

/-- Generic odd-element mod-`M` counting function. -/
noncomputable def predOddModCount (S : ℕ → Prop) (M r : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ S n)).card

private theorem predModCount_mono {S : ℕ → Prop} {M r : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    predModCount S M r x ≤ predModCount S M r y := by
  unfold predModCount
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.floor_mono hxy)⟩, hn.2⟩

private theorem predModCount_eq_even_add_odd (S : ℕ → Prop) (M r : ℕ) (x : ℝ) :
    predModCount S M r x = predEvenModCount S M r x + predOddModCount S M r x := by
  unfold predModCount predEvenModCount predOddModCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2, h3⟩
      rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · exact Or.inl ⟨h1, h2, he, h3⟩
      · exact Or.inr ⟨h1, h2, ho, h3⟩
    · rintro (⟨h1, h2, _, h3⟩ | ⟨h1, h2, _, h3⟩) <;> exact ⟨h1, h2, h3⟩
  · rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

private theorem predModCount_zero_of_lt {S : ℕ → Prop} {M r : ℕ} {x : ℝ}
    (hx : x < (r : ℝ)) (_hr : 0 < r) (hrM : r < M) :
    predModCount S M r x = 0 := by
  unfold predModCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn ⟨hmod, _⟩
  simp only [Finset.mem_Icc] at hn
  have hn_lt : n < r := by
    by_contra hge
    have hr_le : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hx0 : 0 ≤ x := by
      by_contra hxneg
      have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hfl : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hn.2) (Nat.floor_le hx0)
    linarith
  have : n % M = n := Nat.mod_eq_of_lt (lt_trans hn_lt hrM)
  omega

private theorem predEvenModCount_eq_inv2 {S : ℕ → Prop}
    (h2 : ∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n)) (k r : ℕ) (hr : r < 3 ^ k) (x : ℝ) :
    predEvenModCount S (3 ^ k) r x = predModCount S (3 ^ k) (inv2Mod3Pow k r) (x / 2) := by
  unfold predEvenModCount predModCount
  let A := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 3 ^ k = r ∧ n % 2 = 0 ∧ S n)
  let B := (Finset.Icc 1 ⌊x / 2⌋₊).filter (fun m => m % 3 ^ k = inv2Mod3Pow k r ∧ S m)
  change A.card = B.card
  refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
  · intro n hn
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, heven, hSn⟩
    have hn_eq : 2 * (n / 2) = n := by omega
    have hdiv_ge : 1 ≤ n / 2 := by omega
    have hx_nn : 0 ≤ x := by
      by_contra hneg
      have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hdiv_fl : n / 2 ≤ ⌊x / 2⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hx_nn)
      have h2' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      linarith
    have hmod_half : (n / 2) % 3 ^ k = inv2Mod3Pow k r := by
      have hmul : mul2Mod3Pow k ((n / 2) % 3 ^ k) = r := by
        unfold mul2Mod3Pow
        rw [Nat.mul_mod_mod, hn_eq, hmod]
      have hlt : (n / 2) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have h1 := inv2_mul2Mod3Pow hlt
      rw [hmul] at h1
      exact h1.symm
    exact ⟨⟨hdiv_ge, hdiv_fl⟩, hmod_half, (h2 (n / 2) hdiv_ge).mp (hn_eq.symm ▸ hSn)⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    simp only [A, Finset.mem_filter] at hn₁ hn₂
    omega
  · intro m hm
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmfl⟩, hmod, hSm⟩
    have hx2_nn : 0 ≤ x / 2 := by
      by_contra hneg
      have : ⌊x / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have h2m_fl : 2 * m ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (m : ℝ) ≤ x / 2 := le_trans (Nat.cast_le.mpr hmfl) (Nat.floor_le hx2_nn)
      push_cast; linarith
    have h2m_mod : (2 * m) % 3 ^ k = r := by
      rw [← Nat.mul_mod_mod 2 m (3 ^ k), hmod]
      exact mul2_inv2Mod3Pow hr
    refine ⟨2 * m, ⟨⟨by omega, h2m_fl⟩, h2m_mod, by omega, (h2 m hm1).mpr hSm⟩, by omega⟩

private theorem sum_predOddModCount_pos_fiber {S : ℕ → Prop}
    (hodd_pull : ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S ((3 * m + 1) / 2) → S m)
    {k : ℕ} (hk : 1 ≤ k) (c : ℕ) (hc : c < 3 ^ (k - 1)) (x : ℝ) :
    predModCount S (3 ^ k) (oddTargetMod3Pow k c) (3 * x / 2) ≤
      ∑ j : Fin 3, predOddModCount S (3 ^ k) (c + j.val * 3 ^ (k - 1)) x := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  let T := (Finset.Icc 1 ⌊3 * x / 2⌋₊).filter (fun n => n % 3 ^ k = oddTargetMod3Pow k c ∧ S n)
  let F : Fin 3 → Finset ℕ := fun j =>
    (Finset.Icc 1 ⌊x⌋₊).filter (fun m => m % 3 ^ k = c + j.val * 3 ^ (k - 1) ∧ m % 2 = 1 ∧ S m)
  change T.card ≤ ∑ j : Fin 3, (F j).card
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) F := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [F, Finset.mem_filter] at hm1 hm2
    have heq : j₁.val * 3 ^ (k - 1) = j₂.val * 3 ^ (k - 1) := by omega
    have hval := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := k - 1)) heq
    exact hne (Fin.ext hval)
  rw [← Finset.card_biUnion hdisj]
  have h2n_mod_lemma : ∀ n, n % 3 ^ k = oddTargetMod3Pow k c → (2 * n) % 3 ^ k = 3 * c + 1 := by
    intro n hmod
    have hlt : 3 * c + 1 < 3 ^ k := by omega
    calc (2 * n) % 3 ^ k = (2 * (n % 3 ^ k)) % 3 ^ k := (Nat.mul_mod_mod 2 n (3 ^ k)).symm
      _ = (2 * oddTargetMod3Pow k c) % 3 ^ k := by rw [hmod]
      _ = 3 * c + 1 := by
          unfold oddTargetMod3Pow
          simpa [mul2Mod3Pow, Nat.mod_eq_of_lt hlt] using mul2_inv2Mod3Pow (k := k) hlt
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  refine Finset.card_le_card_of_injOn (fun n => (2 * n - 1) / 3) ?_ ?_
  · intro n hn
    rw [Finset.mem_coe] at hn ⊢
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, hSn⟩
    have h2n := h2n_mod_lemma n hmod
    have h2n_mod3 : (2 * n) % 3 = 1 := by
      have h1 := congrArg (· % 3) h2n
      rw [Nat.mod_mod_of_dvd _ h3dvd] at h1
      omega
    set m := (2 * n - 1) / 3
    have hm_eq : 3 * m + 1 = 2 * n := by dsimp only [m]; omega
    have hm_ge1 : 1 ≤ m := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_img : (3 * m + 1) / 2 = n := by omega
    have hSm : S m := hodd_pull m hm_ge1 hm_odd (hm_img.symm ▸ hSn)
    have hx_nn : 0 ≤ 3 * x / 2 := by
      by_contra hneg; have : ⌊3 * x / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hm_fl : m ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ 3 * x / 2 := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hx_nn)
      have h2' : (3 : ℝ) * (m : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hm_eq
      linarith
    have hm_mod_prev : m % 3 ^ (k - 1) = c := by
      have h3m_mod : (3 * m + 1) % 3 ^ k = 3 * c + 1 := by rw [hm_eq, h2n]
      have hlt : 3 * c + 1 < 3 ^ k := by omega
      have h1 : (3 * m) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 3 ^ k)] at h3m_mod
      have h3m_eq : (3 * m) % 3 ^ k = 3 * c := by
        by_cases htop : (3 * m) % 3 ^ k + 1 < 3 ^ k
        · rw [Nat.mod_eq_of_lt htop] at h3m_mod; omega
        · have heq' : (3 * m) % 3 ^ k + 1 = 3 ^ k := by omega
          rw [heq', Nat.mod_self] at h3m_mod; omega
      have hmul_mod : 3 * (m % 3 ^ (k - 1)) = (3 * m) % 3 ^ k := by
        rw [← hpow, Nat.mul_mod_mul_left]
      omega
    let j : Fin 3 := ⟨(m % 3 ^ k) / 3 ^ (k - 1),
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
    have hm_mod_k : m % 3 ^ k = c + j.val * 3 ^ (k - 1) := by
      have hdiv_mod := (Nat.mod_add_div (m % 3 ^ k) (3 ^ (k - 1))).symm
      rw [Nat.mod_mod_of_dvd _ (⟨3, by omega⟩ : 3 ^ (k - 1) ∣ 3 ^ k), hm_mod_prev] at hdiv_mod
      dsimp only [j]; linarith
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_ge1, hm_fl⟩, hm_mod_k, hm_odd, hSm⟩⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe] at hn₁ hn₂
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have h1 := congrArg (· % 3) (h2n_mod_lemma n₁ hn₁.2.1)
    have h2' := congrArg (· % 3) (h2n_mod_lemma n₂ hn₂.2.1)
    rw [Nat.mod_mod_of_dvd _ h3dvd] at h1 h2'
    have h1' : (2 * n₁) % 3 = 1 := by omega
    have h2'' : (2 * n₂) % 3 = 1 := by omega
    have hn1_ge : 1 ≤ n₁ := hn₁.1.1
    have hn2_ge : 1 ≤ n₂ := hn₂.1.1
    omega

/-- **Generic `2`-Step Weighted Inequality for Positive `3x + 1` Backward-Closed Predicates**. -/
theorem pred_two_step_weighted_ineq_pos {S : ℕ → Prop} (hS : PosBackwardClosed S)
    {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) (hc : ∀ i, 0 ≤ c i) (x : ℝ) :
    (∑ i : Fin (3 ^ (k - 1)),
      c ⟨next4 k i.val, next4_lt k i.val⟩ * (predModCount S (3 ^ k) (3 * i.val + 2) (x / 4) : ℝ)) +
    (∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 0 then
        liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
          (predModCount S (3 ^ k) (3 * i.val + 2) (3 * x / 4) : ℝ)
      else 0) +
    (∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 2 then
        liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
          (predModCount S (3 ^ k) (3 * i.val + 2) (3 * x / 2) : ℝ)
      else 0) ≤
    ∑ i : Fin (3 ^ (k - 1)),
      c i * (predModCount S (3 ^ k) (3 * i.val + 2) x : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have h := abstract_two_step_weighted_ineq hk
    (fun r z => (predModCount S (3 ^ k) r z : ℝ))
    (fun r z => (predEvenModCount S (3 ^ k) r z : ℝ))
    (fun r z => (predOddModCount S (3 ^ k) r z : ℝ))
    1 1 (by norm_num) (by norm_num) (3 * x / 4) (3 * x / 2) x
    (fun _ _ => Nat.cast_nonneg _)
    (fun r z _ => by exact_mod_cast predModCount_eq_even_add_odd S (3 ^ k) r z)
    (fun r z hr => by rw [one_mul]; exact_mod_cast predEvenModCount_eq_inv2 hS.1 k r hr z)
    (fun u hu => by
      rw [one_mul, show 3 * x / 4 = 3 * (x / 2) / 2 by ring]
      exact_mod_cast sum_predOddModCount_pos_fiber hS.2 hk1 u hu (x / 2))
    (fun u hu => by
      rw [one_mul]
      exact_mod_cast sum_predOddModCount_pos_fiber hS.2 hk1 u hu x)
    c hc
  simpa using h

/-- Reflected residue `refMod M r := if r = 0 then 0 else M - r`. -/
def refMod (M r : ℕ) : ℕ :=
  if r = 0 then 0 else M - r

private theorem refMod_inv2Mod3Pow {k r : ℕ} (hr : r < 3 ^ k) :
    inv2Mod3Pow k (refMod (3 ^ k) r) = refMod (3 ^ k) (inv2Mod3Pow k r) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [refMod, inv2Mod3Pow]
  · have hpos : 0 < inv2Mod3Pow k r := by
      by_contra h0
      have hi0 : inv2Mod3Pow k r = 0 := by omega
      have hm := mul2_inv2Mod3Pow hr
      rw [hi0] at hm; simp [mul2Mod3Pow] at hm; omega
    have hlt := inv2Mod3Pow_lt hr
    have href_lt : 3 ^ k - r < 3 ^ k := by omega
    have hinv_ref_lt : 3 ^ k - inv2Mod3Pow k r < 3 ^ k := by omega
    have hmul : mul2Mod3Pow k (3 ^ k - inv2Mod3Pow k r) = 3 ^ k - r := by
      unfold mul2Mod3Pow
      have h2 := mul2_inv2Mod3Pow hr
      unfold mul2Mod3Pow at h2
      have h2lt : 2 * inv2Mod3Pow k r < 2 * 3 ^ k := by omega
      have hrew : 2 * (3 ^ k - inv2Mod3Pow k r) = 2 * 3 ^ k - 2 * inv2Mod3Pow k r := by omega
      rw [hrew]
      by_cases hbig : 2 * inv2Mod3Pow k r < 3 ^ k
      · rw [Nat.mod_eq_of_lt hbig] at h2
        have : 2 * 3 ^ k - 2 * inv2Mod3Pow k r = (3 ^ k - r) + 1 * 3 ^ k := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt href_lt]
      · have hmod : 2 * inv2Mod3Pow k r - 3 ^ k = r := by
          have : 2 * inv2Mod3Pow k r = (2 * inv2Mod3Pow k r - 3 ^ k) + 1 * 3 ^ k := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
          exact h2
        have : 2 * 3 ^ k - 2 * inv2Mod3Pow k r = 3 ^ k - r := by omega
        rw [this, Nat.mod_eq_of_lt href_lt]
    have hres := congrArg (inv2Mod3Pow k) hmul
    rw [inv2_mul2Mod3Pow hinv_ref_lt] at hres
    simp only [refMod, hr0, ↓reduceIte, show ¬ (inv2Mod3Pow k r = 0) by omega]
    exact hres.symm

private theorem sum_predOddModCount_neg_fiber {S : ℕ → Prop}
    (hodd_pull : ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S ((3 * m - 1) / 2) → S m)
    {k : ℕ} (hk : 1 ≤ k) (c : ℕ) (hc : c < 3 ^ (k - 1)) {x y : ℝ}
    (hxy : 2 * y + 1 ≤ 3 * x) :
    predModCount S (3 ^ k) (refMod (3 ^ k) (oddTargetMod3Pow k c)) y ≤
      ∑ j : Fin 3, predOddModCount S (3 ^ k) (refMod (3 ^ k) (c + j.val * 3 ^ (k - 1))) x := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  have hodd_pos : 0 < oddTargetMod3Pow k c := by
    by_contra h0
    have hz : oddTargetMod3Pow k c = 0 := by omega
    have hlt : 3 * c + 1 < 3 ^ k := by omega
    have hm := mul2_inv2Mod3Pow (k := k) hlt
    unfold oddTargetMod3Pow at hz
    rw [Nat.mod_eq_of_lt hlt] at hz
    rw [hz] at hm; simp [mul2Mod3Pow] at hm
  have hodd_lt : oddTargetMod3Pow k c < 3 ^ k := by
    unfold oddTargetMod3Pow
    exact inv2Mod3Pow_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have href_odd : refMod (3 ^ k) (oddTargetMod3Pow k c) = 3 ^ k - oddTargetMod3Pow k c := by
    simp [refMod, show ¬ (oddTargetMod3Pow k c = 0) by omega]
  let T := (Finset.Icc 1 ⌊y⌋₊).filter
    (fun n => n % 3 ^ k = refMod (3 ^ k) (oddTargetMod3Pow k c) ∧ S n)
  let F : Fin 3 → Finset ℕ := fun j =>
    (Finset.Icc 1 ⌊x⌋₊).filter
      (fun m => m % 3 ^ k = refMod (3 ^ k) (c + j.val * 3 ^ (k - 1)) ∧ m % 2 = 1 ∧ S m)
  change T.card ≤ ∑ j : Fin 3, (F j).card
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) F := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [F, Finset.mem_filter] at hm1 hm2
    have hj1 : c + j₁.val * 3 ^ (k - 1) < 3 ^ k := by
      have : j₁.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) :=
        Nat.mul_le_mul_right _ (by have := j₁.isLt; omega)
      omega
    have hj2 : c + j₂.val * 3 ^ (k - 1) < 3 ^ k := by
      have : j₂.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) :=
        Nat.mul_le_mul_right _ (by have := j₂.isLt; omega)
      omega
    have heq : c + j₁.val * 3 ^ (k - 1) = c + j₂.val * 3 ^ (k - 1) := by
      have h1 := hm1.2.1.symm.trans hm2.2.1
      unfold refMod at h1
      split_ifs at h1 <;> omega
    have heq_mul : j₁.val * 3 ^ (k - 1) = j₂.val * 3 ^ (k - 1) := by omega
    have hval := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := k - 1)) heq_mul
    exact hne (Fin.ext hval)
  rw [← Finset.card_biUnion hdisj]
  have h2n_mod_lemma : ∀ n, n % 3 ^ k = 3 ^ k - oddTargetMod3Pow k c →
      (2 * n + 1) % 3 ^ k = (3 ^ k - 3 * c) % 3 ^ k := by
    intro n hmod
    have hlt : 3 * c + 1 < 3 ^ k := by omega
    have h2o : (2 * oddTargetMod3Pow k c) % 3 ^ k = 3 * c + 1 := by
      unfold oddTargetMod3Pow
      simpa [mul2Mod3Pow, Nat.mod_eq_of_lt hlt] using mul2_inv2Mod3Pow (k := k) hlt
    have h2n : (2 * n) % 3 ^ k = 3 ^ k - (3 * c + 1) := by
      calc (2 * n) % 3 ^ k = (2 * (n % 3 ^ k)) % 3 ^ k := (Nat.mul_mod_mod 2 n (3 ^ k)).symm
        _ = (2 * (3 ^ k - oddTargetMod3Pow k c)) % 3 ^ k := by rw [hmod]
        _ = (2 * 3 ^ k - 2 * oddTargetMod3Pow k c) % 3 ^ k := by
            congr 1; omega
        _ = 3 ^ k - (3 * c + 1) := by
            by_cases hbig : 2 * oddTargetMod3Pow k c < 3 ^ k
            · rw [Nat.mod_eq_of_lt hbig] at h2o
              have : 2 * 3 ^ k - 2 * oddTargetMod3Pow k c = (3 ^ k - (3 * c + 1)) + 1 * 3 ^ k := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            · have hsub : 2 * oddTargetMod3Pow k c - 3 ^ k = 3 * c + 1 := by
                have : 2 * oddTargetMod3Pow k c = (2 * oddTargetMod3Pow k c - 3 ^ k) + 1 * 3 ^ k := by omega
                rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2o
                exact h2o
              have : 2 * 3 ^ k - 2 * oddTargetMod3Pow k c = 3 ^ k - (3 * c + 1) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mod, h2n, Nat.mod_eq_of_lt (by omega : 1 < 3 ^ k)]
    congr 1; omega
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  refine Finset.card_le_card_of_injOn (fun n => (2 * n + 1) / 3) ?_ ?_
  · intro n hn
    rw [Finset.mem_coe] at hn ⊢
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, hSn⟩
    rw [href_odd] at hmod
    have h2n1 := h2n_mod_lemma n hmod
    have h2n1_mod3 : (2 * n + 1) % 3 = 0 := by
      have h1 := congrArg (· % 3) h2n1
      rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.mod_mod_of_dvd _ h3dvd] at h1
      have : (3 ^ k - 3 * c) % 3 = 0 := by
        have hrew : 3 ^ k - 3 * c = 3 * (3 ^ (k - 1) - c) := by omega
        rw [hrew]; omega
      omega
    set m := (2 * n + 1) / 3
    have hm_eq : 3 * m = 2 * n + 1 := by dsimp only [m]; omega
    have hm_ge1 : 1 ≤ m := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hSm : S m := hodd_pull m hm_ge1 hm_odd (show (3 * m - 1) / 2 = n by omega ▸ hSn)
    have hy_nn : 0 ≤ y := by
      by_contra hneg; have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hm_fl : m ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ y := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hy_nn)
      have h2' : (3 : ℝ) * (m : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hm_eq
      linarith
    have hm_mod_prev : m % 3 ^ (k - 1) = refMod (3 ^ (k - 1)) c := by
      have h3m_mod : (3 * m) % 3 ^ k = (3 ^ k - 3 * c) % 3 ^ k := by rw [hm_eq, h2n1]
      have hmul_mod : 3 * (m % 3 ^ (k - 1)) = (3 * m) % 3 ^ k := by
        rw [← hpow, Nat.mul_mod_mul_left]
      by_cases hc0 : c = 0
      · subst hc0
        simp only [mul_zero, Nat.sub_zero, Nat.mod_self] at h3m_mod
        simp only [refMod, ↓reduceIte]; omega
      · have hlt : 3 ^ k - 3 * c < 3 ^ k := by omega
        rw [Nat.mod_eq_of_lt hlt] at h3m_mod
        simp only [refMod, hc0, ↓reduceIte]; omega
    -- Identify `j : Fin 3` such that `m % 3^k = refMod (3^k) (c + j * 3^(k-1))`
    let u := refMod (3 ^ k) (m % 3 ^ k)
    have hu_lt : u < 3 ^ k := by
      dsimp only [u, refMod]
      split_ifs with h0
      · exact Nat.pow_pos (by decide)
      · have := Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 3) (n := k)); omega
    have hu_mod : u % 3 ^ (k - 1) = c := by
      dsimp only [u, refMod]
      by_cases h0 : m % 3 ^ k = 0
      · simp only [h0, ↓reduceIte, Nat.zero_mod]
        have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
        have hm0 : m % 3 ^ (k - 1) = 0 := by rw [← Nat.mod_mod_of_dvd _ hdvd, h0, Nat.zero_mod]
        rw [hm0] at hm_mod_prev
        unfold refMod at hm_mod_prev
        by_cases hc0 : c = 0
        · exact hc0.symm
        · simp [hc0] at hm_mod_prev; omega
      · simp only [h0, ↓reduceIte]
        have hm_rem := Nat.div_add_mod (m % 3 ^ k) (3 ^ (k - 1))
        have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
        rw [Nat.mod_mod_of_dvd _ hdvd, hm_mod_prev] at hm_rem
        by_cases hc0 : c = 0
        · subst hc0
          simp only [refMod, ↓reduceIte, add_zero] at hm_rem
          have hsub : 3 ^ k - m % 3 ^ k = 3 ^ (k - 1) * (3 - (m % 3 ^ k) / 3 ^ (k - 1)) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [hsub, Nat.mul_mod_right]
        · simp only [refMod, hc0, ↓reduceIte] at hm_rem
          have hq_le : (m % 3 ^ k) / 3 ^ (k - 1) ≤ 2 := by
            have hlt_m := Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 3) (n := k))
            have hlt_q : (m % 3 ^ k) / 3 ^ (k - 1) < 3 :=
              Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact hlt_m)
            omega
          have hsub : 3 ^ k - m % 3 ^ k = c + (2 - (m % 3 ^ k) / 3 ^ (k - 1)) * 3 ^ (k - 1) := by
            have h1 : ((m % 3 ^ k) / 3 ^ (k - 1)) * 3 ^ (k - 1) + (3 ^ (k - 1) - c) = m % 3 ^ k := by
              rw [mul_comm]; exact hm_rem
            have h2 : (2 - (m % 3 ^ k) / 3 ^ (k - 1)) * 3 ^ (k - 1) =
                2 * 3 ^ (k - 1) - ((m % 3 ^ k) / 3 ^ (k - 1)) * 3 ^ (k - 1) :=
              Nat.sub_mul 2 _ _
            have hle_mul : ((m % 3 ^ k) / 3 ^ (k - 1)) * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) :=
              Nat.mul_le_mul_right _ hq_le
            rw [h2]; omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    let j : Fin 3 := ⟨u / 3 ^ (k - 1), Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact hu_lt)⟩
    have hu_eq : c + j.val * 3 ^ (k - 1) = u := by
      have hdm := Nat.mod_add_div u (3 ^ (k - 1))
      rw [hu_mod] at hdm; dsimp only [j]; linarith
    have href_u : refMod (3 ^ k) u = m % 3 ^ k := by
      dsimp only [u, refMod]
      by_cases h0 : m % 3 ^ k = 0
      · simp [h0]
      · have hlt := Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 3) (n := k))
        simp only [h0, ↓reduceIte, show ¬ (3 ^ k - m % 3 ^ k = 0) by omega]
        omega
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_ge1, hm_fl⟩, by rw [hu_eq, href_u], hm_odd, hSm⟩⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe] at hn₁ hn₂
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    rw [href_odd] at hn₁ hn₂
    have h1 := congrArg (· % 3) (h2n_mod_lemma n₁ hn₁.2.1)
    have h2' := congrArg (· % 3) (h2n_mod_lemma n₂ hn₂.2.1)
    rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.mod_mod_of_dvd _ h3dvd] at h1 h2'
    have hsub3 : (3 ^ k - 3 * c) % 3 = 0 := by
      have hrew : 3 ^ k - 3 * c = 3 * (3 ^ (k - 1) - c) := by omega
      rw [hrew]; omega
    have h1' : (2 * n₁ + 1) % 3 = 0 := by omega
    have h2'' : (2 * n₂ + 1) % 3 = 0 := by omega
    omega

/-- **Generic `2`-Step Weighted Inequality for Reflected `3x - 1` Backward-Closed Predicates**
(using the EXACT SAME `next4`, `r1`, `r3`, `liftMin3`, and weights `c` as positive `3x + 1`!). -/
theorem pred_two_step_weighted_ineq_neg {S : ℕ → Prop} (hS : NegBackwardClosed S)
    {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) (hc : ∀ i, 0 ≤ c i)
    {x y1 y2 : ℝ} (hy1 : 4 * y1 + 2 ≤ 3 * x) (hy2 : 2 * y2 + 1 ≤ 3 * x) :
    (∑ i : Fin (3 ^ (k - 1)),
      c ⟨next4 k i.val, next4_lt k i.val⟩ *
        (predModCount S (3 ^ k) (refMod (3 ^ k) (3 * i.val + 2)) (x / 4) : ℝ)) +
    (∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 0 then
        liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
          (predModCount S (3 ^ k) (refMod (3 ^ k) (3 * i.val + 2)) y1 : ℝ)
      else 0) +
    (∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 2 then
        liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
          (predModCount S (3 ^ k) (refMod (3 ^ k) (3 * i.val + 2)) y2 : ℝ)
      else 0) ≤
    ∑ i : Fin (3 ^ (k - 1)),
      c i * (predModCount S (3 ^ k) (refMod (3 ^ k) (3 * i.val + 2)) x : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have h := abstract_two_step_weighted_ineq hk
    (fun r z => (predModCount S (3 ^ k) (refMod (3 ^ k) r) z : ℝ))
    (fun r z => (predEvenModCount S (3 ^ k) (refMod (3 ^ k) r) z : ℝ))
    (fun r z => (predOddModCount S (3 ^ k) (refMod (3 ^ k) r) z : ℝ))
    1 1 (by norm_num) (by norm_num) y1 y2 x
    (fun _ _ => Nat.cast_nonneg _)
    (fun r z _ => by exact_mod_cast predModCount_eq_even_add_odd S (3 ^ k) (refMod (3 ^ k) r) z)
    (fun r z hr => by
      rw [one_mul]
      have href_lt : refMod (3 ^ k) r < 3 ^ k := by
        unfold refMod; split_ifs with h0
        · exact Nat.pow_pos (by decide)
        · omega
      have h1 := predEvenModCount_eq_inv2 hS.1 k (refMod (3 ^ k) r) href_lt z
      rw [refMod_inv2Mod3Pow hr] at h1
      exact_mod_cast h1)
    (fun u hu => by
      rw [one_mul]
      exact_mod_cast sum_predOddModCount_neg_fiber hS.2 hk1 u hu (by linarith))
    (fun u hu => by
      rw [one_mul]
      exact_mod_cast sum_predOddModCount_neg_fiber hS.2 hk1 u hu hy2)
    c hc
  simpa using h

/-!
### 1.4 Reusing `cert13` Verbatim for Scaled `3x + 1` & `3x - 1` (`γ = 43/50 = 0.86`)
-/

/-- Pure-kernel reuse of committed `cert13` across all `531,441 = 3^12` compressed classes. -/
theorem cert13_checkIdx_all : ∀ i < 3 ^ (cert13.k - 1), checkIdx cert13 i = true :=
  checkIdx_forall_of_checkSubW cert13 (by decide) t13_0 t13_1 t13_2 cTree13 wTree13
    rfl rfl cert13_checkZip cert13_checkSubW

/-- Extracted integer inequalities for `cert13` (`k = 13`, `γ = 43/50`, `lam = 265/146`, `q = 53, p = 84`). -/
private theorem cert13_row_ineqs :
    ∀ i : Fin (3 ^ 12),
      1000 ≤ TriTree.get 12 cTree13 i.val ∧
      TriTree.get 12 cTree13 i.val ≤ 217621 ∧
      TriTree.get 12 cTree13 i.val * 100000 + 1 ≤
        TriTree.get 12 cTree13 (next4 13 i.val) * 30353 +
        (if i.val % 3 = 0 then TriTree.min3 12 cTree13 (r1 13 i.val) * 78079 else 0) +
        (if i.val % 3 = 2 then TriTree.min3 12 cTree13 (r3 13 i.val) * 141718 else 0) := by
  intro i
  have h := cert13_checkIdx_all i.val i.isLt
  unfold checkIdx at h
  dsimp only [cert13] at h
  cases hmin : Nat.ble 1000 (TriTree.get 12 cTree13 i.val) <;>
    cases hmax : Nat.ble (TriTree.get 12 cTree13 i.val) 217621
  · simp [hmin, hmax] at h
  · simp [hmin, hmax] at h
  · simp [hmin, hmax] at h
  · simp only [hmin, hmax] at h
    have hge : 1000 ≤ TriTree.get 12 cTree13 i.val := Nat.ble_eq.mp hmin
    have hle : TriTree.get 12 cTree13 i.val ≤ 217621 := Nat.ble_eq.mp hmax
    have hlt : TriTree.get 12 cTree13 i.val * 100000 <
        (TriTree.get 12 cTree13 (next4 13 i.val) * 30353 +
          if i.val % 3 = 0 then TriTree.min3 12 cTree13 (r1 13 i.val) * 78079
          else if i.val % 3 = 2 then TriTree.min3 12 cTree13 (r3 13 i.val) * 141718 else 0) := by
      have hb := Nat.blt_eq.mp h
      by_cases h0 : i.val % 3 = 0
      · simpa [h0] using hb
      · by_cases h2 : i.val % 3 = 2
        · simpa [h0, h2] using hb
        · have h1 : i.val % 3 = 1 := by omega
          simpa [h0, h2, h1] using hb
    refine ⟨hge, hle, ?_⟩
    by_cases h0 : i.val % 3 = 0
    · simp only [h0, ↓reduceIte] at hlt
      simp only [h0, show ¬ (0 = 2) by decide, ↓reduceIte, add_zero]
      omega
    · by_cases h2 : i.val % 3 = 2
      · simp only [h2, show ¬ (2 = 0) by decide, ↓reduceIte] at hlt
        simp only [h2, show ¬ (2 = 0) by decide, ↓reduceIte, add_zero]
        omega
      · simp only [h0, h2, ↓reduceIte, add_zero] at hlt ⊢
        omega

/-- Generic helper matching `TriTree.min3 (k - 1) (TriTree.node t0 t1 t2) r` with `liftMin3`
without ever unfolding a concrete large `TriTree`! -/
private theorem triTree_min3_eq_liftMin3 {k : ℕ} (hk : 2 ≤ k) (t0 t1 t2 : TriTree)
    (r : Fin (3 ^ (k - 2))) :
    (TriTree.min3 (k - 1) (TriTree.node t0 t1 t2) r.val : ℝ) =
      liftMin3 hk (fun i => (TriTree.get (k - 1) (TriTree.node t0 t1 t2) i.val : ℝ)) r := by
  have hk_eq : k - 2 + 1 = k - 1 := by omega
  let d := k - 2
  have hget0 : TriTree.get (d + 1) (TriTree.node t0 t1 t2) r.val = TriTree.get d t0 r.val := by
    rw [TriTree.get_succ_node]; simp [d, r.isLt]
  have hget1 : TriTree.get (d + 1) (TriTree.node t0 t1 t2) (r.val + 3 ^ d) = TriTree.get d t1 r.val := by
    rw [TriTree.get_succ_node]
    have ha : ¬ (r.val + 3 ^ d < 3 ^ d) := by omega
    have hb : r.val + 3 ^ d < 2 * 3 ^ d := by have := r.isLt; dsimp only [d]; omega
    simp [ha, hb]
  have hget2 : TriTree.get (d + 1) (TriTree.node t0 t1 t2) (r.val + 2 * 3 ^ d) = TriTree.get d t2 r.val := by
    rw [TriTree.get_succ_node]
    have ha : ¬ (r.val + 2 * 3 ^ d < 3 ^ d) := by omega
    have hb : ¬ (r.val + 2 * 3 ^ d < 2 * 3 ^ d) := by omega
    simp [ha, hb]
  unfold liftMin3
  have hmin : TriTree.min3 (d + 1) (TriTree.node t0 t1 t2) r.val =
      min (TriTree.get d t0 r.val) (min (TriTree.get d t1 r.val) (TriTree.get d t2 r.val)) := by
    dsimp only [TriTree.min3, TriTree.get]
    rw [natMin_eq_min, natMin_eq_min]
  have hlhs : TriTree.min3 (k - 1) (TriTree.node t0 t1 t2) r.val =
      TriTree.min3 (d + 1) (TriTree.node t0 t1 t2) r.val := congrArg (fun m => TriTree.min3 m _ _) hk_eq.symm
  have hr0 : TriTree.get (k - 1) (TriTree.node t0 t1 t2) r.val = TriTree.get d t0 r.val := by
    rw [← hk_eq]; exact hget0
  have hr1 : TriTree.get (k - 1) (TriTree.node t0 t1 t2) (r.val + 3 ^ (k - 2)) = TriTree.get d t1 r.val := by
    rw [← hk_eq]; exact hget1
  have hr2 : TriTree.get (k - 1) (TriTree.node t0 t1 t2) (r.val + 2 * 3 ^ (k - 2)) = TriTree.get d t2 r.val := by
    rw [← hk_eq]; exact hget2
  dsimp only
  rw [hlhs, hmin, hr0, hr1, hr2]
  simp only [Nat.cast_min]

/-- Opaque specialization to `cTree13` (zero unfolding of `cTree13`!). -/
private theorem cert13_min3_eq_liftMin3 (r : Fin (3 ^ 11)) :
    (TriTree.min3 12 cTree13 r.val : ℝ) =
      liftMin3 (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ)) r := by
  change (TriTree.min3 (13 - 1) (TriTree.node t13_0 t13_1 t13_2) r.val : ℝ) =
    liftMin3 (k := 13) (by decide)
      (fun i => (TriTree.get (13 - 1) (TriTree.node t13_0 t13_1 t13_2) i.val : ℝ)) r
  exact triTree_min3_eq_liftMin3 (k := 13) (by decide) t13_0 t13_1 t13_2 r

/-- Parameter real-power inequalities for `cert13` (`lam = 265 / 146`, `q = 53`, `p = 84`, `γ = 43/50`). -/
private theorem cert13_param_bounds :
    let lam : ℝ := (265 : ℝ) / 146
    (2 : ℝ) ^ ((43 : ℝ) / 50) ≤ lam ∧
    (30353 : ℝ) / 100000 ≤ lam ^ (-2 : ℝ) ∧
    (78079 : ℝ) / 100000 ≤ lam ^ (-((22 : ℝ) / 53)) ∧
    (141718 : ℝ) / 100000 ≤ lam ^ ((31 : ℝ) / 53) ∧
    (2 : ℝ) ^ ((31 : ℝ) / 53) ≤ (3 : ℝ) / 2 := by
  intro lam
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hpow : (2 ^ 43 * 146 ^ 50 : ℕ) ≤ 265 ^ 50 := by decide
    have hR : ((2 : ℝ) ^ ((43 : ℝ) / 50)) ^ 50 ≤ lam ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((43 : ℝ) / 50) * (50 : ℕ) = (43 : ℕ) by norm_num, Real.rpow_natCast]
      dsimp only [lam]; rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast hpow
    exact le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) hlam_pos.le hR
  · have hpow : (30353 * 265 ^ 2 : ℕ) ≤ 100000 * 146 ^ 2 := by decide
    have hlam_m2 : lam ^ (-2 : ℝ) = (146 : ℝ) ^ 2 / (265 : ℝ) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]; rw [div_pow, inv_div]
    rw [hlam_m2, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast hpow
  · have hpow : (78079 ^ 53 * 265 ^ 22 : ℕ) ≤ 100000 ^ 53 * 146 ^ 22 := by decide
    have hR : ((78079 : ℝ) / 100000) ^ 53 ≤ (lam ^ (-((22 : ℝ) / 53))) ^ 53 := by
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        show -((22 : ℝ) / 53) * (53 : ℕ) = -((22 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]; rw [div_pow, div_pow, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hpow
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (by positivity) hR
  · have hpow : (141718 ^ 53 * 146 ^ 31 : ℕ) ≤ 100000 ^ 53 * 265 ^ 31 := by decide
    have hR : ((141718 : ℝ) / 100000) ^ 53 ≤ (lam ^ ((31 : ℝ) / 53)) ^ 53 := by
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        show ((31 : ℝ) / 53) * (53 : ℕ) = (31 : ℕ) by norm_num, Real.rpow_natCast]
      dsimp only [lam]; rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hpow
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (by positivity) hR
  · have hpow : (2 ^ 84 : ℕ) ≤ 3 ^ 53 := by decide
    have hR : ((2 : ℝ) ^ ((31 : ℝ) / 53)) ^ 53 ≤ ((3 : ℝ) / 2) ^ 53 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((31 : ℝ) / 53) * (53 : ℕ) = (31 : ℕ) by norm_num, Real.rpow_natCast,
        div_pow, le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 31 * (2 : ℝ) ^ 53 = (2 : ℝ) ^ 84 := by rw [← pow_add]
      rw [this]; exact_mod_cast hpow
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (by norm_num) hR

/-- Pure-kernel 53rd-power certificate for `3x - 1` at `x_min = 16922` (`t_min = 795`, `2^15 = 32768 ≥ 16922`):
`2 * 2^(31/53) * x + 2 ≤ 3 * x` for ALL `x ≥ 16922`, and `16922 ≤ 2^(795/53)`. -/
private theorem cert13_neg_cutoff_bounds :
    (∀ x : ℝ, (16922 : ℝ) ≤ x → 2 * (2 : ℝ) ^ ((31 : ℝ) / 53) * x + 2 ≤ 3 * x) ∧
    (16922 : ℝ) ≤ (2 : ℝ) ^ ((795 : ℝ) / 53) := by
  constructor
  · intro x hx
    have hbase : 2 ^ 31 * (2 * 16922) ^ 53 ≤ (3 * 16922 - 2) ^ 53 := by decide
    have hR : ((2 : ℝ) ^ ((31 : ℝ) / 53) * (2 * (16922 : ℝ))) ^ 53 ≤ (3 * (16922 : ℝ) - 2) ^ 53 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show ((31 : ℝ) / 53) * (53 : ℕ) = (31 : ℕ) by norm_num, Real.rpow_natCast]
      have hcast : (2 : ℝ) ^ 31 * (2 * (16922 : ℝ)) ^ 53 ≤ ((3 * 16922 - 2 : ℕ) : ℝ) ^ 53 := by
        exact_mod_cast hbase
      have hsub : ((3 * 16922 - 2 : ℕ) : ℝ) = 3 * (16922 : ℝ) - 2 := by norm_num
      rwa [hsub] at hcast
    have h16 : (2 : ℝ) ^ ((31 : ℝ) / 53) * (2 * (16922 : ℝ)) ≤ 3 * (16922 : ℝ) - 2 :=
      le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (by norm_num) hR
    have hdiff_le : 2 * (2 : ℝ) ^ ((31 : ℝ) / 53) - 3 ≤ 0 := by linarith
    have hmul : (2 * (2 : ℝ) ^ ((31 : ℝ) / 53) - 3) * x ≤
        (2 * (2 : ℝ) ^ ((31 : ℝ) / 53) - 3) * 16922 := by
      have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ -(2 * (2 : ℝ) ^ ((31 : ℝ) / 53) - 3) by linarith)
      linarith
    linarith
  · rw [show ((795 : ℝ) / 53) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

/-- Generic `cert13` telescoping inequality on `Icc t0 N` for any family `π : Fin (3^12) → ℕ → ℝ`
satisfying the `2`-step Mellin grid inequality for all `t ≥ t0`. -/
private theorem cert13_mellin_telescope
    (π : Fin (3 ^ 12) → ℕ → ℝ) (hπ_nn : ∀ i t, 0 ≤ π i t) (hπ_mono : ∀ i {t₁ t₂}, t₁ ≤ t₂ → π i t₁ ≤ π i t₂)
    (t0 N : ℕ) (ht0N : t0 + 106 ≤ N)
    (hstep : ∀ t : ℕ, t0 ≤ t →
      (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) *
        (if 106 ≤ t then π i (t - 106) else 0)) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
        (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * (if 22 ≤ t then π i (t - 22) else 0) else 0) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
        (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * π i (t + 31) else 0) ≤
      ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * π i t) :
    let lam : ℝ := (265 : ℝ) / 146
    let F : Fin (3 ^ 12) → ℕ → ℝ := fun i u => lam ^ (-(u : ℝ) / 53) * π i u
    ∑ u ∈ Finset.Icc t0 N, ∑ i : Fin (3 ^ 12), F i u ≤
      (∑ u ∈ Finset.Icc t0 (t0 + 30), ∑ i : Fin (3 ^ 12),
        if i.val % 3 = 2 then (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 * F i u else 0) +
      ((2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N)) := by
  intro lam F
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  have hlam_ge1 : (1 : ℝ) ≤ lam := by dsimp only [lam]; norm_num
  have hlam_le2 : lam ≤ 2 := by dsimp only [lam]; norm_num
  have hF_nn : ∀ i u, 0 ≤ F i u := fun i u => mul_nonneg (by positivity) (hπ_nn i u)
  rcases cert13_param_bounds with ⟨_, hW4, hW34, hW32, _⟩
  -- For each `t ∈ Icc t0 N`, multiply `hstep t` by `100000 * lam ^ (-t/53)` and bound weights!
  have hper_t : ∀ t ∈ Finset.Icc t0 N,
      (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 *
        (if 106 ≤ t then F i (t - 106) else 0)) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
        (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 *
          (if 22 ≤ t then F i (t - 22) else 0) else 0) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
        (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 * F i (t + 31) else 0) ≤
      ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * 100000 * F i t := by
    intro t ht
    have ht0 : t0 ≤ t := (Finset.mem_Icc.mp ht).1
    have hsc := mul_le_mul_of_nonneg_left (hstep t ht0)
      (by positivity : 0 ≤ (100000 : ℝ) * lam ^ (-(t : ℝ) / 53))
    have hmul_rhs : (100000 : ℝ) * lam ^ (-(t : ℝ) / 53) *
        (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * π i t) =
        ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * 100000 * F i t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [F]; ring
    rw [hmul_rhs, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hsc
    refine le_trans ?_ hsc
    have hA : ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 *
        (if 106 ≤ t then F i (t - 106) else 0) ≤
        ∑ i : Fin (3 ^ 12), (100000 : ℝ) * lam ^ (-(t : ℝ) / 53) *
          ((TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * (if 106 ≤ t then π i (t - 106) else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h106
      · dsimp only [F]
        have hsub : -(((t - 106 : ℕ) : ℝ)) / 53 = -(t : ℝ) / 53 + 2 := by
          rw [Nat.cast_sub h106]; push_cast; ring
        rw [hsub, Real.rpow_add hlam_pos]
        have hw : (30353 : ℝ) * lam ^ (2 : ℝ) ≤ 100000 := by
          have h1 : (30353 : ℝ) ≤ 100000 * lam ^ (-2 : ℝ) := by
            have h0 : (30353 : ℝ) ≤ lam ^ (-2 : ℝ) * 100000 :=
              (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000)).mp (by simpa [lam] using hW4)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ lam ^ (2 : ℝ))
          rw [mul_assoc, ← Real.rpow_add hlam_pos, show (-2 : ℝ) + 2 = 0 by norm_num,
            Real.rpow_zero, mul_one] at h2
          exact h2
        have hc_nn : (0 : ℝ) ≤ (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) := Nat.cast_nonneg _
        have hfac : (30353 : ℝ) * lam ^ (2 : ℝ) * (lam ^ (-(t : ℝ) / 53) * (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * π i (t - 106)) ≤
            100000 * (lam ^ (-(t : ℝ) / 53) * (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * π i (t - 106)) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg (by positivity) hc_nn) (hπ_nn _ _))
        linarith
      · simp
    have hB : ∑ i : Fin (3 ^ 12), (if i.val % 3 = 0 then
          (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 *
            (if 22 ≤ t then F i (t - 22) else 0) else 0) ≤
        ∑ i : Fin (3 ^ 12), (100000 : ℝ) * lam ^ (-(t : ℝ) / 53) *
          (if i.val % 3 = 0 then (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) *
            (if 22 ≤ t then π i (t - 22) else 0) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h0 h22
      · dsimp only [F]
        have hsub : -(((t - 22 : ℕ) : ℝ)) / 53 = -(t : ℝ) / 53 + (22 : ℝ) / 53 := by
          rw [Nat.cast_sub h22]; push_cast; ring
        rw [hsub, Real.rpow_add hlam_pos]
        have hw : (78079 : ℝ) * lam ^ ((22 : ℝ) / 53) ≤ 100000 := by
          have h1 : (78079 : ℝ) ≤ 100000 * lam ^ (-((22 : ℝ) / 53)) := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ lam ^ ((22 : ℝ) / 53))
          rw [mul_assoc, ← Real.rpow_add hlam_pos, show -((22 : ℝ) / 53) + (22 : ℝ) / 53 = 0 by ring,
            Real.rpow_zero, mul_one] at h2
          exact h2
        have hm_nn : (0 : ℝ) ≤ (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) := Nat.cast_nonneg _
        have hfac := mul_le_mul_of_nonneg_right hw
          (mul_nonneg (mul_nonneg (by positivity : 0 ≤ lam ^ (-(t : ℝ) / 53)) hm_nn) (hπ_nn i (t - 22)))
        linarith
      · simp
      · simp
    have hC : ∑ i : Fin (3 ^ 12), (if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 * F i (t + 31) else 0) ≤
        ∑ i : Fin (3 ^ 12), (100000 : ℝ) * lam ^ (-(t : ℝ) / 53) *
          (if i.val % 3 = 2 then (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * π i (t + 31) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h2
      · dsimp only [F]
        have hadd : -(((t + 31 : ℕ) : ℝ)) / 53 = -(t : ℝ) / 53 + (-((31 : ℝ) / 53)) := by
          push_cast; ring
        rw [hadd, Real.rpow_add hlam_pos]
        have hw : (141718 : ℝ) * lam ^ (-((31 : ℝ) / 53)) ≤ 100000 := by
          have h1 : (141718 : ℝ) ≤ 100000 * lam ^ ((31 : ℝ) / 53) := by linarith
          have h2' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ lam ^ (-((31 : ℝ) / 53)))
          rw [mul_assoc, ← Real.rpow_add hlam_pos, show (31 : ℝ) / 53 + (-((31 : ℝ) / 53)) = 0 by ring,
            Real.rpow_zero, mul_one] at h2'
          exact h2'
        have hm_nn : (0 : ℝ) ≤ (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) := Nat.cast_nonneg _
        have hfac := mul_le_mul_of_nonneg_right hw
          (mul_nonneg (mul_nonneg (by positivity : 0 ≤ lam ^ (-(t : ℝ) / 53)) hm_nn) (hπ_nn i (t + 31)))
        linarith
      · simp
    linarith
  -- Sum `hper_t` over `t ∈ Icc t0 N`!
  have hsum_all := Finset.sum_le_sum hper_t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  -- Re-index each of the 3 shifted sums on the LHS!
  -- Shifted sum helper: for `g : ℕ → ℝ` with `g ≥ 0` and `d ≤ N - t0`:
  -- `∑ t ∈ Icc t0 N, (if d ≤ t then g (t - d) else 0) ≥ ∑ u ∈ Icc t0 (N - d), g u`
  --   `= ∑ u ∈ Icc t0 N, g u - ∑ u ∈ Icc (N - d + 1) N, g u`!
  have hshift_back : ∀ (d : ℕ) (hd : 1 ≤ d) (hdN : t0 + d ≤ N) (g : ℕ → ℝ),
      (∀ u, 0 ≤ g u) →
      (∑ u ∈ Finset.Icc t0 N, g u) - (∑ u ∈ Finset.Icc (N - d + 1) N, g u) ≤
        ∑ t ∈ Finset.Icc t0 N, (if d ≤ t then g (t - d) else 0) := by
    intro d hd hdN g hg
    have hsplit_u : ∑ u ∈ Finset.Icc t0 N, g u =
        (∑ u ∈ Finset.Icc t0 (N - d), g u) + (∑ u ∈ Finset.Icc (N - d + 1) N, g u) := by
      rw [← Finset.sum_union]
      · congr 1; ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsub_t : ∑ u ∈ Finset.Icc t0 (N - d), g u ≤
        ∑ t ∈ Finset.Icc t0 N, (if d ≤ t then g (t - d) else 0) := by
      have hbi : ∑ u ∈ Finset.Icc t0 (N - d), g u =
          ∑ t ∈ Finset.Icc (t0 + d) N, (if d ≤ t then g (t - d) else 0) := by
        refine Finset.sum_bij (fun u _ => u + d) ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
        · intro _ _ _ _ h; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht
          exact ⟨t - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro u hu; simp only [show d ≤ u + d by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [hbi]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t _ _; split_ifs <;> [exact hg _; exact le_rfl]
    linarith
  have hshift_fwd : ∀ (g : ℕ → ℝ), (∀ u, 0 ≤ g u) →
      (∑ u ∈ Finset.Icc t0 N, g u) - (∑ u ∈ Finset.Icc t0 (t0 + 30), g u) ≤
        ∑ t ∈ Finset.Icc t0 N, g (t + 31) := by
    intro g hg
    have hsplit_u : ∑ u ∈ Finset.Icc t0 N, g u =
        (∑ u ∈ Finset.Icc t0 (t0 + 30), g u) + (∑ u ∈ Finset.Icc (t0 + 31) N, g u) := by
      rw [← Finset.sum_union]
      · congr 1; ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsub_t : ∑ u ∈ Finset.Icc (t0 + 31) N, g u ≤ ∑ t ∈ Finset.Icc t0 N, g (t + 31) := by
      have hbi : ∑ u ∈ Finset.Icc (t0 + 31) N, g u = ∑ t ∈ Finset.Icc t0 (N - 31), g (t + 31) := by
        refine Finset.sum_bij (fun u _ => u - 31) ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
        · intro u₁ hu₁ u₂ hu₂ h; simp only [Finset.mem_Icc] at hu₁ hu₂; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht
          exact ⟨t + 31, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro u hu; simp only [Finset.mem_Icc] at hu; congr 1; omega
      rw [hbi]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t _ _; exact hg _
    linarith
  let g1 : ℕ → ℝ := fun u =>
    ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 * F i u
  let g2 : ℕ → ℝ := fun u =>
    ∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
      (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 * F i u else 0
  let g3 : ℕ → ℝ := fun u =>
    ∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
      (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 * F i u else 0
  have hg1_nn : ∀ u, 0 ≤ g1 u := fun u =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (hF_nn i u)
  have hg2_nn : ∀ u, 0 ≤ g2 u := fun u =>
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (hF_nn i u)
      · exact le_rfl
  have hg3_nn : ∀ u, 0 ≤ g3 u := fun u =>
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (hF_nn i u)
      · exact le_rfl
  have h1_eq : ∑ t ∈ Finset.Icc t0 N,
      ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 *
        (if 106 ≤ t then F i (t - 106) else 0) =
      ∑ t ∈ Finset.Icc t0 N, (if 106 ≤ t then g1 (t - 106) else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [g1]
  have h2_eq : ∑ t ∈ Finset.Icc t0 N,
      ∑ i : Fin (3 ^ 12), (if i.val % 3 = 0 then
        (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 *
          (if 22 ≤ t then F i (t - 22) else 0) else 0) =
      ∑ t ∈ Finset.Icc t0 N, (if 22 ≤ t then g2 (t - 22) else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [g2]
  have h3_eq : ∑ t ∈ Finset.Icc t0 N,
      ∑ i : Fin (3 ^ 12), (if i.val % 3 = 2 then
        (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 * F i (t + 31) else 0) =
      ∑ t ∈ Finset.Icc t0 N, g3 (t + 31) := rfl
  rw [h1_eq, h2_eq, h3_eq] at hsum_all
  have hs1 := hshift_back 106 (by decide) ht0N g1 hg1_nn
  have hs2 := hshift_back 22 (by decide) (by omega) g2 hg2_nn
  have hs3 := hshift_fwd g3 hg3_nn
  -- Row margin: for each `u`, `g1 u + g2 u + g3 u - ∑ c_i * 100000 * F i u ≥ ∑ F i u`!
  have hmargin : ∀ u : ℕ,
      (∑ i : Fin (3 ^ 12), F i u) +
        (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * 100000 * F i u) ≤
      g1 u + g2 u + g3 u := by
    intro u
    dsimp only [g1, g2, g3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrow := (cert13_row_ineqs i).2.2
    have hrowR : (TriTree.get 12 cTree13 i.val : ℝ) * 100000 + 1 ≤
        (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 +
        (if i.val % 3 = 0 then (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 else 0) +
        (if i.val % 3 = 2 then (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 else 0) := by
      have hc' : ((TriTree.get 12 cTree13 i.val * 100000 + 1 : ℕ) : ℝ) ≤
          ((TriTree.get 12 cTree13 (next4 13 i.val) * 30353 +
            (if i.val % 3 = 0 then TriTree.min3 12 cTree13 (r1 13 i.val) * 78079 else 0) +
            (if i.val % 3 = 2 then TriTree.min3 12 cTree13 (r3 13 i.val) * 141718 else 0) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hrow
      split_ifs at hc' ⊢ <;> push_cast at hc' ⊢ <;> linarith
    have hmul := mul_le_mul_of_nonneg_right hrowR (hF_nn i u)
    split_ifs at hmul ⊢ <;> linarith
  have hmargin_sum :
      (∑ u ∈ Finset.Icc t0 N, ∑ i : Fin (3 ^ 12), F i u) +
        (∑ u ∈ Finset.Icc t0 N, ∑ i : Fin (3 ^ 12),
          (TriTree.get 12 cTree13 i.val : ℝ) * 100000 * F i u) ≤
      (∑ u ∈ Finset.Icc t0 N, g1 u) + (∑ u ∈ Finset.Icc t0 N, g2 u) +
        (∑ u ∈ Finset.Icc t0 N, g3 u) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => hmargin u
  -- Bound the two upper tails `∑_{N-105}^N g1 u` and `∑_{N-21}^N g2 u` by `2^43 * lam^(-N/53) * ∑ π i N`!
  have htail_lam : ∀ u ∈ Finset.Icc (N - 105) N,
      lam ^ (-(u : ℝ) / 53) ≤ 4 * lam ^ (-(N : ℝ) / 53) := by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hexp : -(u : ℝ) / 53 = -(N : ℝ) / 53 + ((N - u : ℕ) : ℝ) / 53 := by
      rw [Nat.cast_sub hu.2]; ring
    rw [hexp, Real.rpow_add hlam_pos]
    have hle2 : ((N - u : ℕ) : ℝ) / 53 ≤ 2 := by
      have : (N - u : ℕ) ≤ 105 := by omega
      have hR : ((N - u : ℕ) : ℝ) ≤ 105 := Nat.cast_le.mpr this
      linarith
    have hpow : lam ^ (((N - u : ℕ) : ℝ) / 53) ≤ 4 := by
      calc lam ^ (((N - u : ℕ) : ℝ) / 53)
          ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam_ge1 hle2
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hlam_pos.le hlam_le2 (by norm_num)
        _ = 4 := by norm_num
    nlinarith [Real.rpow_nonneg hlam_pos.le (-(N : ℝ) / 53)]
  have hmin3_le : ∀ r : Fin (3 ^ 11), (TriTree.min3 12 cTree13 r.val : ℝ) ≤ 217621 := by
    intro r
    rw [cert13_min3_eq_liftMin3 r]
    have h0 := liftMin3_le (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ)) r 0
    have hle := (cert13_row_ineqs ⟨r.val + 0 * 3 ^ 11, by have := r.isLt; omega⟩).2.1
    exact le_trans h0 (Nat.cast_le.mpr hle)
  have htail1 : ∑ u ∈ Finset.Icc (N - 106 + 1) N, g1 u ≤
      106 * (217621 * 30353 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by
    have hterm : ∀ u ∈ Finset.Icc (N - 106 + 1) N,
        g1 u ≤ (217621 * 30353 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by
      intro u hu
      have hu' : u ∈ Finset.Icc (N - 105) N := by
        simp only [Finset.mem_Icc] at hu ⊢; omega
      have huN : u ≤ N := (Finset.mem_Icc.mp hu).2
      dsimp only [g1]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [F]
      have hc_le : (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) ≤ 217621 :=
        Nat.cast_le.mpr (cert13_row_ineqs ⟨next4 13 i.val, next4_lt 13 i.val⟩).2.1
      have hlam_u := htail_lam u hu'
      have hπ_u := hπ_mono i huN
      have h1 : (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 ≤ 217621 * 30353 := by linarith
      have h2 : lam ^ (-(u : ℝ) / 53) * π i u ≤ (4 * lam ^ (-(N : ℝ) / 53)) * π i N :=
        mul_le_mul hlam_u hπ_u (hπ_nn i u) (by positivity)
      calc (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * 30353 * (lam ^ (-(u : ℝ) / 53) * π i u)
          ≤ (217621 * 30353) * ((4 * lam ^ (-(N : ℝ) / 53)) * π i N) :=
            mul_le_mul h1 h2 (mul_nonneg (by positivity) (hπ_nn i u)) (by norm_num)
        _ = 217621 * 30353 * 4 * lam ^ (-(N : ℝ) / 53) * π i N := by ring
    calc ∑ u ∈ Finset.Icc (N - 106 + 1) N, g1 u
        ≤ ∑ _u ∈ Finset.Icc (N - 106 + 1) N,
            (217621 * 30353 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (N - 106 + 1) N).card : ℝ) *
            ((217621 * 30353 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 106 * ((217621 * 30353 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hπ_nn i N))
          have hcard : (Finset.Icc (N - 106 + 1) N).card ≤ 106 := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = 106 * (217621 * 30353 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by ring
  have htail2 : ∑ u ∈ Finset.Icc (N - 22 + 1) N, g2 u ≤
      22 * (217621 * 78079 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by
    have hterm : ∀ u ∈ Finset.Icc (N - 22 + 1) N,
        g2 u ≤ (217621 * 78079 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by
      intro u hu
      have hu' : u ∈ Finset.Icc (N - 105) N := by
        simp only [Finset.mem_Icc] at hu ⊢; omega
      have huN : u ≤ N := (Finset.mem_Icc.mp hu).2
      dsimp only [g2]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h0
      · dsimp only [F]
        have hm_le := hmin3_le ⟨r1 13 i.val, r1_lt 13 i.val⟩
        have hlam_u := htail_lam u hu'
        have hπ_u := hπ_mono i huN
        have h1 : (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 ≤ 217621 * 78079 := by linarith
        have h2 : lam ^ (-(u : ℝ) / 53) * π i u ≤ (4 * lam ^ (-(N : ℝ) / 53)) * π i N :=
          mul_le_mul hlam_u hπ_u (hπ_nn i u) (by positivity)
        calc (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * 78079 * (lam ^ (-(u : ℝ) / 53) * π i u)
            ≤ (217621 * 78079) * ((4 * lam ^ (-(N : ℝ) / 53)) * π i N) :=
              mul_le_mul h1 h2 (mul_nonneg (by positivity) (hπ_nn i u)) (by norm_num)
          _ = 217621 * 78079 * 4 * lam ^ (-(N : ℝ) / 53) * π i N := by ring
      · exact mul_nonneg (by positivity) (hπ_nn i N)
    calc ∑ u ∈ Finset.Icc (N - 22 + 1) N, g2 u
        ≤ ∑ _u ∈ Finset.Icc (N - 22 + 1) N,
            (217621 * 78079 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (N - 22 + 1) N).card : ℝ) *
            ((217621 * 78079 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 22 * ((217621 * 78079 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hπ_nn i N))
          have hcard : (Finset.Icc (N - 22 + 1) N).card ≤ 22 := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = 22 * (217621 * 78079 * 4) * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by ring
  have hconst_le : (106 * (217621 * 30353 * 4) + 22 * (217621 * 78079 * 4) : ℝ) ≤ (2 : ℝ) ^ 43 := by
    norm_num
  have hsum_tail :
      (∑ u ∈ Finset.Icc (N - 106 + 1) N, g1 u) + (∑ u ∈ Finset.Icc (N - 22 + 1) N, g2 u) ≤
      (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) := by
    have hnn : 0 ≤ lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hπ_nn i N)
    nlinarith
  linarith

/-- Sum of `predModCount S (3^k) (3*i + 2) x` over all `i < 3^(k-1)` equals `|{n ≤ ⌊x⌋₊ : n % 3 = 2 ∧ S n}|`. -/
private theorem sum_predModCount_mod3_two (S : ℕ → Prop) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), predModCount S (3 ^ k) (3 * i.val + 2) x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 3 = 2 ∧ S n)).card := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  unfold predModCount
  rw [← Finset.card_biUnion]
  · congr 1; ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, hIcc, hmod, hSn⟩
      have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hm3 : n % 3 = 2 := by
        rw [← Nat.mod_mod_of_dvd n h3dvd, hmod]; omega
      exact ⟨hIcc, hm3, hSn⟩
    · rintro ⟨hIcc, hm3, hSn⟩
      have hlt : n % 3 ^ k < 3 ^ k := Nat.mod_lt n (Nat.pow_pos (by decide))
      have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hm3' : (n % 3 ^ k) % 3 = 2 := by rw [Nat.mod_mod_of_dvd n h3dvd]; exact hm3
      refine ⟨⟨(n % 3 ^ k) / 3, by omega⟩, hIcc, ?_, hSn⟩
      dsimp only; omega
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (Fin.ext (by omega))

/-- Sum of reflected `predModCount S (3^k) (refMod (3^k) (3*i + 2)) x` over all `i < 3^(k-1)`
equals `|{n ≤ ⌊x⌋₊ : n % 3 = 1 ∧ S n}|`. -/
private theorem sum_predModCount_refMod_mod3_one (S : ℕ → Prop) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), predModCount S (3 ^ k) (refMod (3 ^ k) (3 * i.val + 2)) x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 3 = 1 ∧ S n)).card := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  unfold predModCount
  rw [← Finset.card_biUnion]
  · congr 1; ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, hIcc, hmod, hSn⟩
      have hlt : 3 * i.val + 2 < 3 ^ k := by have := i.isLt; omega
      have href : refMod (3 ^ k) (3 * i.val + 2) = 3 ^ k - (3 * i.val + 2) := by simp [refMod]
      rw [href] at hmod
      have hm3 : n % 3 = 1 := by
        rw [← Nat.mod_mod_of_dvd n h3dvd, hmod]
        have hrew : 3 ^ k - (3 * i.val + 2) = 3 * (3 ^ (k - 1) - 1 - i.val) + 1 := by
          have := i.isLt; omega
        rw [hrew]; omega
      exact ⟨hIcc, hm3, hSn⟩
    · rintro ⟨hIcc, hm3, hSn⟩
      have hlt : n % 3 ^ k < 3 ^ k := Nat.mod_lt n (Nat.pow_pos (by decide))
      have hm3' : (n % 3 ^ k) % 3 = 1 := by rw [Nat.mod_mod_of_dvd n h3dvd]; exact hm3
      have hpos : 1 ≤ n % 3 ^ k := by omega
      let i : Fin (3 ^ (k - 1)) := ⟨3 ^ (k - 1) - 1 - (n % 3 ^ k) / 3, by omega⟩
      refine ⟨i, hIcc, ?_, hSn⟩
      have href : refMod (3 ^ k) (3 * i.val + 2) = 3 ^ k - (3 * i.val + 2) := by simp [refMod]
      rw [href]; dsimp only [i]; omega
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have hlt1 : 3 * i₁.val + 2 < 3 ^ k := by have := i₁.isLt; omega
    have hlt2 : 3 * i₂.val + 2 < 3 ^ k := by have := i₂.isLt; omega
    simp only [refMod, show ¬ (3 * i₁.val + 2 = 0) by omega,
      show ¬ (3 * i₂.val + 2 = 0) by omega, ↓reduceIte] at h1 h2
    exact hne (Fin.ext (by omega))

/-- Lower bound `|{n ∈ Icc 1 M : n % 3 = 2}| ≥ (M + 1) / 3` (hence `≥ M / 4` for `M ≥ 2`). -/
private theorem card_mod3_two_ge (M : ℕ) :
    (M + 1) / 3 ≤ ((Finset.Icc 1 M).filter (fun n => n % 3 = 2)).card := by
  let f : ℕ → ℕ := fun q => 3 * q + 2
  have hmaps : ∀ q ∈ Finset.range ((M + 1) / 3),
      f q ∈ (Finset.Icc 1 M).filter (fun n => n % 3 = 2) := by
    intro q hq
    simp only [Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_Icc, f]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn f (Finset.range ((M + 1) / 3) : Set ℕ) := by
    intro q₁ _ q₂ _ h; dsimp only [f] at h; omega
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using h

/-- Lower bound `|{n ∈ Icc 1 M : n % 3 = 1}| ≥ (M + 2) / 3` (hence `≥ M / 3`). -/
private theorem card_mod3_one_ge (M : ℕ) :
    (M + 2) / 3 ≤ ((Finset.Icc 1 M).filter (fun n => n % 3 = 1)).card := by
  let f : ℕ → ℕ := fun q => 3 * q + 1
  have hmaps : ∀ q ∈ Finset.range ((M + 2) / 3),
      f q ∈ (Finset.Icc 1 M).filter (fun n => n % 3 = 1) := by
    intro q hq
    simp only [Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_Icc, f]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn f (Finset.range ((M + 2) / 3) : Set ℕ) := by
    intro q₁ _ q₂ _ h; dsimp only [f] at h; omega
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using h

/-- **Crisp Positive `3x + 1` Scaled Krasikov–Lagarias Theorem (`γ = 43/50 = 0.86`)**:
for EVERY `1 ≤ Y ≤ X`,
`(1 / 2^49) * X^(43/50) * Y^(7/50) ≤ |{n ∈ [1, X] : ∃ k, compIter k n ≤ Y}|`. -/
theorem scaled_krasikov_pos_count_086 :
    ∀ X Y : ℕ, 1 ≤ Y → Y ≤ X →
      (1 : ℝ) / (2 : ℝ) ^ 49 * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by
  intro X Y hY1 hYX
  -- Case 1: `Y = 1` → directly from committed `reachesOneCount_crisp_lower_bound_086`!
  by_cases hY_eq1 : Y = 1
  · subst hY_eq1
    have hsub : ((Finset.Icc 1 X).filter ReachesOne).card ≤
        ((Finset.Icc 1 X).filter (dropTargetPlus 1)).card := by
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, dropTargetPlus_of_reachesOne le_rfl hn.1.1 hn.2⟩
    have h086 := reachesOneCount_crisp_lower_bound_086 X (by omega)
    have hcast : (reachesOneCount X : ℝ) ≤ (((Finset.Icc 1 X).filter (dropTargetPlus 1)).card : ℝ) :=
      Nat.cast_le.mpr hsub
    have hc : (1 : ℝ) / (2 : ℝ) ^ 49 ≤ (1000 : ℝ) / (32 * 217621) := by norm_num
    have hXnn : (0 : ℝ) ≤ (X : ℝ) ^ ((43 : ℝ) / 50) := by positivity
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    nlinarith
  -- Case 2: `Y ≥ 2` and `X < 4` → trivial since `|E_+(Y) ∩ [1, X]| ≥ Y ≥ 2`
  by_cases hX4 : X < 4
  · have hsub : (Finset.Icc 1 Y).card ≤ ((Finset.Icc 1 X).filter (dropTargetPlus Y)).card := by
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_Icc, Finset.mem_filter] at hn ⊢
      exact ⟨⟨hn.1, le_trans hn.2 hYX⟩, dropTargetPlus_of_le hn.2⟩
    have hcard_ge : (Y : ℝ) ≤ (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr hsub
    have hXle4 : (X : ℝ) ≤ 4 := by exact_mod_cast (by omega : X ≤ 4)
    have hYleX : (Y : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hYX
    have hprod : (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤ (X : ℝ) := by
      have h1 : (Y : ℝ) ^ ((7 : ℝ) / 50) ≤ (X : ℝ) ^ ((7 : ℝ) / 50) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Y) hYleX (by norm_num)
      calc (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)
          ≤ (X : ℝ) ^ ((43 : ℝ) / 50) * (X : ℝ) ^ ((7 : ℝ) / 50) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (X : ℝ) ^ (((43 : ℝ) / 50) + ((7 : ℝ) / 50)) :=
            (Real.rpow_add (Nat.cast_pos.mpr (by omega)) _ _).symm
        _ = (X : ℝ) := by norm_num
    have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 2 ≤ Y)
    have h4 : (1 : ℝ) / (2 : ℝ) ^ 49 * (X : ℝ) ≤ 2 := by linarith
    linarith
  -- Case 3: `2 ≤ Y ≤ X` and `4 ≤ X` → apply `cert13_mellin_telescope` with `t0 = 0`!
  have hY2 : 2 ≤ Y := by omega
  have hXge4 : 4 ≤ X := by omega
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 53)
  let lam : ℝ := (265 : ℝ) / 146
  have hρ_pos : 0 < ρ := by positivity
  have hρ_pow : ∀ u : ℕ, ρ ^ u = (2 : ℝ) ^ ((u : ℝ) / 53) := by
    intro u; dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  let m0 : ℕ := Nat.log 2 (Y ^ 53)
  let N : ℕ := Nat.log 2 (X ^ 53)
  have hm0_le : ρ ^ m0 ≤ (Y : ℝ) := by
    rw [hρ_pow]
    have hnat : 2 ^ m0 ≤ Y ^ 53 := Nat.pow_log_le_self 2 (by positivity)
    have hR : ((2 : ℝ) ^ ((m0 : ℝ) / 53)) ^ 53 ≤ (Y : ℝ) ^ 53 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((m0 : ℝ) / 53) * (53 : ℕ) = (m0 : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (Nat.cast_nonneg Y) hR
  have hY_lt : (Y : ℝ) < ρ ^ (m0 + 1) := by
    rw [hρ_pow]
    have hnat : Y ^ 53 < 2 ^ (m0 + 1) := Nat.lt_pow_succ_log_self (by decide) (Y ^ 53)
    have hR : (Y : ℝ) ^ 53 < ((2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / 53)) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show (((m0 + 1 : ℕ) : ℝ) / 53) * (53 : ℕ) = ((m0 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    by_contra hge
    have hle := pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) 53
    linarith
  have hN_le : ρ ^ N ≤ (X : ℝ) := by
    rw [hρ_pow]
    have hnat : 2 ^ N ≤ X ^ 53 := Nat.pow_log_le_self 2 (by positivity)
    have hR : ((2 : ℝ) ^ ((N : ℝ) / 53)) ^ 53 ≤ (X : ℝ) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show ((N : ℝ) / 53) * (53 : ℕ) = (N : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (Nat.cast_nonneg X) hR
  have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by
    rw [hρ_pow]
    have hnat : X ^ 53 < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) (X ^ 53)
    have hR : (X : ℝ) ^ 53 < ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 53)) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show (((N + 1 : ℕ) : ℝ) / 53) * (53 : ℕ) = ((N + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    by_contra hge
    have hle := pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) 53
    linarith
  have hm0_le_N : m0 ≤ N := Nat.log_mono_right (Nat.pow_le_pow_left hYX 53)
  have hN_ge_106 : 106 ≤ N := by
    have h4 : 2 ^ 106 ≤ X ^ 53 := by
      calc 2 ^ 106 = (2 ^ 2) ^ 53 := by rw [← pow_mul]
        _ = 4 ^ 53 := by norm_num
        _ ≤ X ^ 53 := Nat.pow_le_pow_left hXge4 53
    exact Nat.le_log_of_pow_le (by decide) h4
  have hm0_ge_53 : 53 ≤ m0 :=
    Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left hY2 53)
  let π : Fin (3 ^ 12) → ℕ → ℝ := fun i u =>
    (predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (ρ ^ u) : ℝ)
  have hρ_ge1 : (1 : ℝ) ≤ ρ := Real.one_le_rpow (by norm_num) (by norm_num)
  have hρ_le2 : ρ ≤ 2 := by
    calc ρ = (2 : ℝ) ^ ((1 : ℝ) / 53) := rfl
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hstep : ∀ t : ℕ, 0 ≤ t →
      (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) *
        (if 106 ≤ t then π i (t - 106) else 0)) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
        (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * (if 22 ≤ t then π i (t - 22) else 0) else 0) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
        (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * π i (t + 31) else 0) ≤
      ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * π i t := by
    intro t _
    have hineq := pred_two_step_weighted_ineq_pos (dropTargetPlus_posBackwardClosed Y)
      (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ))
      (fun i => Nat.cast_nonneg _) (ρ ^ t)
    rcases cert13_param_bounds with ⟨_, _, _, _, h31⟩
    refine le_trans ?_ hineq
    have hT1 : ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) *
        (if 106 ≤ t then π i (t - 106) else 0) ≤
        ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) *
          (predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (ρ ^ t / 4) : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      split_ifs with h106
      · dsimp only [π]
        have heq : ρ ^ (t - 106) = ρ ^ t / 4 := by
          rw [hρ_pow, hρ_pow, Nat.cast_sub h106]
          have hsub : ((t : ℝ) - (106 : ℕ)) / 53 = (t : ℝ) / 53 - 2 := by push_cast; ring
          rw [hsub, Real.rpow_sub (by norm_num)]; norm_num
        rw [heq]
      · exact Nat.cast_nonneg _
    have hT2 : ∑ i : Fin (3 ^ 12), (if i.val % 3 = 0 then
          (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * (if 22 ≤ t then π i (t - 22) else 0) else 0) ≤
        ∑ i : Fin (3 ^ 12), (if i.val % 3 = 0 then
          liftMin3 (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ))
            ⟨r1 13 i.val, r1_lt 13 i.val⟩ *
            (predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (3 * ρ ^ t / 4) : ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h0 h22
      · rw [cert13_min3_eq_liftMin3 ⟨r1 13 i.val, r1_lt 13 i.val⟩]
        apply mul_le_mul_of_nonneg_left _ (liftMin3_nonneg _ (fun _ => Nat.cast_nonneg _) _)
        dsimp only [π]
        apply Nat.cast_le.mpr (predModCount_mono _)
        rw [hρ_pow, hρ_pow, Nat.cast_sub h22]
        have hsub : ((t : ℝ) - (22 : ℕ)) / 53 = (t : ℝ) / 53 + (31 : ℝ) / 53 - 1 := by push_cast; ring
        rw [hsub, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
        have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((t : ℝ) / 53)
        nlinarith
      · rw [mul_zero]
        exact mul_nonneg (liftMin3_nonneg _ (fun _ => Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      · exact le_rfl
    have hT3 : ∑ i : Fin (3 ^ 12), (if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * π i (t + 31) else 0) ≤
        ∑ i : Fin (3 ^ 12), (if i.val % 3 = 2 then
          liftMin3 (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ))
            ⟨r3 13 i.val, r3_lt 13 i.val⟩ *
            (predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (3 * ρ ^ t / 2) : ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h2
      · rw [cert13_min3_eq_liftMin3 ⟨r3 13 i.val, r3_lt 13 i.val⟩]
        apply mul_le_mul_of_nonneg_left _ (liftMin3_nonneg _ (fun _ => Nat.cast_nonneg _) _)
        dsimp only [π]
        apply Nat.cast_le.mpr (predModCount_mono _)
        rw [hρ_pow, hρ_pow, Nat.cast_add, add_div, Real.rpow_add (by norm_num)]
        have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((t : ℝ) / 53)
        nlinarith
      · exact le_rfl
    linarith
  have htele := cert13_mellin_telescope π (fun _ _ => Nat.cast_nonneg _)
    (fun i _ _ hle => Nat.cast_le.mpr (predModCount_mono (pow_le_pow_right₀ hρ_ge1 hle)))
    0 N (by omega) hstep
  -- For `u ∈ [0, 30]`, `ρ^u < 2 ≤ 3 * i + 2`, so `π i u = 0` → `B_0 = 0`!
  have hB0_zero :
      ∑ u ∈ Finset.Icc (0 : ℕ) (0 + 30), ∑ i : Fin (3 ^ 12),
        (if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 *
            (lam ^ (-(u : ℝ) / 53) * π i u) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    apply Finset.sum_eq_zero; intro i _
    split_ifs with h2
    · have hu30 : u ≤ 30 := (Finset.mem_Icc.mp hu).2
      have hρu_lt2 : ρ ^ u < ((3 * i.val + 2 : ℕ) : ℝ) := by
        have h1 : ρ ^ u ≤ (3 : ℝ) / 2 := by
          calc ρ ^ u ≤ ρ ^ 31 := pow_le_pow_right₀ hρ_ge1 (by omega : u ≤ 31)
            _ = (2 : ℝ) ^ ((31 : ℝ) / 53) := hρ_pow 31
            _ ≤ (3 : ℝ) / 2 := cert13_param_bounds.2.2.2.2
        have h2' : (2 : ℝ) ≤ ((3 * i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 3 * i.val + 2)
        linarith
      have hπ0 : π i u = 0 := by
        dsimp only [π]
        rw [predModCount_zero_of_lt hρu_lt2 (by omega) (by have := i.isLt; omega)]
        simp
      rw [hπ0, mul_zero, mul_zero]
    · rfl
  dsimp only at htele
  rw [hB0_zero, zero_add] at htele
  -- Keep ONLY the single witness term `u = m0 ∈ Icc 0 N` on the LHS!
  have hm0_term :
      lam ^ (-(m0 : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i m0) ≤
        ∑ u ∈ Finset.Icc 0 N, ∑ i : Fin (3 ^ 12), lam ^ (-(u : ℝ) / 53) * π i u := by
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f := fun u : ℕ => ∑ i : Fin (3 ^ 12), lam ^ (-(u : ℝ) / 53) * π i u)
      (fun u _ => Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm0_le_N⟩)
  -- Lower bound `∑ i, π i m0 ≥ ρ^m0 / 8`!
  have hsum_m0 : ρ ^ m0 / 8 ≤ ∑ i : Fin (3 ^ 12), π i m0 := by
    have hnat_sum : ∑ i : Fin (3 ^ 12), predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (ρ ^ m0) =
        ((Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % 3 = 2 ∧ dropTargetPlus Y n)).card :=
      sum_predModCount_mod3_two (k := 13) (dropTargetPlus Y) (by decide) (ρ ^ m0)
    have hall : (Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % 3 = 2 ∧ dropTargetPlus Y n) =
        (Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % 3 = 2) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, dropTargetPlus_of_le ?_⟩⟩
      have hfl : ⌊ρ ^ m0⌋₊ ≤ Y := Nat.floor_le_of_le hm0_le
      omega
    have hfl_ge2 : 2 ≤ ⌊ρ ^ m0⌋₊ := by
      apply Nat.le_floor
      calc (2 : ℝ) = ρ ^ 53 := by rw [hρ_pow]; norm_num
        _ ≤ ρ ^ m0 := pow_le_pow_right₀ hρ_ge1 hm0_ge_53
    have hcard_ge : (⌊ρ ^ m0⌋₊ + 1) / 3 ≤
        ∑ i : Fin (3 ^ 12), predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (ρ ^ m0) := by
      rw [hnat_sum, hall]; exact card_mod3_two_ge ⌊ρ ^ m0⌋₊
    have hdiv_ge : (ρ ^ m0) / 8 ≤ (((⌊ρ ^ m0⌋₊ + 1) / 3 : ℕ) : ℝ) := by
      have hfl_lt : ρ ^ m0 < (⌊ρ ^ m0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hnat_mul : ⌊ρ ^ m0⌋₊ + 1 ≤ 3 * ((⌊ρ ^ m0⌋₊ + 1) / 3) + 2 := by omega
      have hnat_div : 1 ≤ (⌊ρ ^ m0⌋₊ + 1) / 3 := by omega
      have h4 : ⌊ρ ^ m0⌋₊ + 1 ≤ 8 * ((⌊ρ ^ m0⌋₊ + 1) / 3) := by omega
      have h4R : (⌊ρ ^ m0⌋₊ : ℝ) + 1 ≤ 8 * (((⌊ρ ^ m0⌋₊ + 1) / 3 : ℕ) : ℝ) := by exact_mod_cast h4
      linarith
    have hcast_sum : (((∑ i : Fin (3 ^ 12),
        predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (ρ ^ m0)) : ℕ) : ℝ) =
        ∑ i : Fin (3 ^ 12), π i m0 := by
      push_cast; rfl
    rw [← hcast_sum]
    exact le_trans hdiv_ge (Nat.cast_le.mpr hcard_ge)
  -- Upper bound `∑ i, π i N ≤ |(Icc 1 X).filter (dropTargetPlus Y)|`!
  have hsum_N : ∑ i : Fin (3 ^ 12), π i N ≤ (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by
    have hcast_sum : ∑ i : Fin (3 ^ 12), π i N =
        (((∑ i : Fin (3 ^ 12),
          predModCount (dropTargetPlus Y) (3 ^ 13) (3 * i.val + 2) (ρ ^ N)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast_sum, sum_predModCount_mod3_two (k := 13) (dropTargetPlus Y) (by decide) (ρ ^ N)]
    apply Nat.cast_le.mpr (Finset.card_le_card _)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hflX : ⌊ρ ^ N⌋₊ ≤ X := Nat.floor_le_of_le hN_le
    exact ⟨⟨hn.1.1, le_trans hn.1.2 hflX⟩, hn.2.2⟩
  -- Combine `hm0_term`, `htele`, `hsum_m0`, `hsum_N`!
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  have hcomb : lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8) ≤
      (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by
    have h1 : lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8) ≤ lam ^ (-(m0 : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i m0) :=
      mul_le_mul_of_nonneg_left hsum_m0 (by positivity)
    have h2 : (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) ≤
        (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_N (by positivity)
    linarith
  -- Multiply by `lam ^ (N / 53) / 2^43` and use `lam ^ ((N - m0) / 53) ≥ (2^(43/50)) ^ ((N - m0) / 53)`!
  have hmul_lam := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43)
  have hrhs_simp : lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 *
      ((2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ)) =
      (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by
    have hcan : lam ^ ((N : ℝ) / 53) * lam ^ (-(N : ℝ) / 53) = 1 := by
      rw [← Real.rpow_add hlam_pos]; ring_nf; exact Real.rpow_zero lam
    calc lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 *
          ((2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ))
        = (lam ^ ((N : ℝ) / 53) * lam ^ (-(N : ℝ) / 53)) *
            (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by ring
      _ = (((Finset.Icc 1 X).filter (dropTargetPlus Y)).card : ℝ) := by rw [hcan, one_mul]
  rw [hrhs_simp] at hmul_lam
  have hdiff_pow :
      (ρ ^ N) ^ ((43 : ℝ) / 50) * (ρ ^ m0) ^ ((7 : ℝ) / 50) ≤
        lam ^ ((N : ℝ) / 53) * lam ^ (-(m0 : ℝ) / 53) * ρ ^ m0 := by
    rw [← Real.rpow_add hlam_pos, show (N : ℝ) / 53 + -(m0 : ℝ) / 53 = ((N - m0 : ℕ) : ℝ) / 53 by
      rw [Nat.cast_sub hm0_le_N]; ring]
    have h2γ := cert13_param_bounds.1
    have hlam_ge : ((2 : ℝ) ^ ((43 : ℝ) / 50)) ^ (((N - m0 : ℕ) : ℝ) / 53) ≤
        lam ^ (((N - m0 : ℕ) : ℝ) / 53) :=
      Real.rpow_le_rpow (by positivity) h2γ (by positivity)
    have h2eq : ((2 : ℝ) ^ ((43 : ℝ) / 50)) ^ (((N - m0 : ℕ) : ℝ) / 53) * ρ ^ m0 =
        (ρ ^ N) ^ ((43 : ℝ) / 50) * (ρ ^ m0) ^ ((7 : ℝ) / 50) := by
      rw [hρ_pow N, hρ_pow m0, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      apply congrArg ((2 : ℝ) ^ ·)
      rw [Nat.cast_sub hm0_le_N]; ring
    rw [← h2eq]
    exact mul_le_mul_of_nonneg_right hlam_ge (by positivity)
  have hρN_ge : (X : ℝ) / 2 ≤ ρ ^ N := by
    have h1 : (X : ℝ) < ρ ^ N * ρ := by rwa [pow_succ] at hX_lt
    nlinarith [pow_nonneg hρ_pos.le N]
  have hρm0_ge : (Y : ℝ) / 2 ≤ ρ ^ m0 := by
    have h1 : (Y : ℝ) < ρ ^ m0 * ρ := by rwa [pow_succ] at hY_lt
    nlinarith [pow_nonneg hρ_pos.le m0]
  have hXY_prod : (1 : ℝ) / 2 * ((X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) ≤
      (ρ ^ N) ^ ((43 : ℝ) / 50) * (ρ ^ m0) ^ ((7 : ℝ) / 50) := by
    have h1 : ((X : ℝ) / 2) ^ ((43 : ℝ) / 50) ≤ (ρ ^ N) ^ ((43 : ℝ) / 50) :=
      Real.rpow_le_rpow (by positivity) hρN_ge (by norm_num)
    have h2 : ((Y : ℝ) / 2) ^ ((7 : ℝ) / 50) ≤ (ρ ^ m0) ^ ((7 : ℝ) / 50) :=
      Real.rpow_le_rpow (by positivity) hρm0_ge (by norm_num)
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num),
      Real.div_rpow (Nat.cast_nonneg Y) (by norm_num)] at hmul
    have hden : (2 : ℝ) ^ ((43 : ℝ) / 50) * (2 : ℝ) ^ ((7 : ℝ) / 50) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hrew : (X : ℝ) ^ ((43 : ℝ) / 50) / (2 : ℝ) ^ ((43 : ℝ) / 50) *
        ((Y : ℝ) ^ ((7 : ℝ) / 50) / (2 : ℝ) ^ ((7 : ℝ) / 50)) =
        (1 : ℝ) / 2 * ((X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) := by
      rw [div_mul_div_comm, hden]; ring
    rwa [hrew] at hmul
  have hlhs_chain :
      (1 : ℝ) / (2 : ℝ) ^ 49 * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤
        lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 * (lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8)) := by
    have hstep1 : (1 : ℝ) / (2 : ℝ) ^ 47 * ((X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) ≤
        lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 * (lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8)) := by
      have hrew : lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 * (lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8)) =
          (1 : ℝ) / (2 : ℝ) ^ 46 * (lam ^ ((N : ℝ) / 53) * lam ^ (-(m0 : ℝ) / 53) * ρ ^ m0) := by ring
      rw [hrew]
      have hcombined := le_trans hXY_prod hdiff_pow
      nlinarith
    have hnn : 0 ≤ (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) := by positivity
    have h49 : (1 : ℝ) / (2 : ℝ) ^ 49 ≤ (1 : ℝ) / (2 : ℝ) ^ 47 := by norm_num
    nlinarith
  exact le_trans hlhs_chain hmul_lam

private theorem drop_lower_bound_at_X {iter : ℕ → ℕ → ℕ} {c γ θ : ℝ} {X : ℕ}
    (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (h2 : ∀ Y n : ℕ, 1 ≤ n → ((∃ k, iter k (2 * n) ≤ Y) ↔ (∃ k, iter k n ≤ Y)))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hX : 4 ≤ X)
    (hscaled_at : ∀ Y : ℕ, 1 ≤ Y → Y ≤ X → Y = ⌊((X : ℝ) / 2) ^ θ⌋₊ →
      c * (X : ℝ) ^ γ * (Y : ℝ) ^ (1 - γ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ)) :
    (c / 4) * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  let Y : ℕ := ⌊((X : ℝ) / 2) ^ θ⌋₊
  have hX2_ge2 : (2 : ℝ) ≤ (X : ℝ) / 2 := by
    have : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ ((X : ℝ) / 2) ^ θ := Real.one_le_rpow (by linarith) hθ0.le
  have hY1 : 1 ≤ Y := Nat.le_floor (by simpa using hpow_ge1)
  have hY_le_real : (Y : ℝ) ≤ ((X : ℝ) / 2) ^ θ := Nat.floor_le (by positivity)
  have hY_ge_half : ((X : ℝ) / 2) ^ θ / 2 ≤ (Y : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((X : ℝ) / 2) ^ θ)
    have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := Nat.one_le_cast.mpr hY1
    linarith
  have hpow_le_X2 : ((X : ℝ) / 2) ^ θ ≤ (X : ℝ) / 2 := by
    calc ((X : ℝ) / 2) ^ θ ≤ ((X : ℝ) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      _ = (X : ℝ) / 2 := Real.rpow_one _
  have hYX : Y ≤ X := by
    have hR : (Y : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast hR
  -- Every `n ∈ (X/2, X] ∩ E(Y)` satisfies `∃ k, iter k n ≤ Y ≤ (X/2)^θ < n^θ`!
  have hshell_sub :
      (Finset.Icc (X / 2 + 1) X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y) ⊆
      (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn_lo, hn_hi⟩, k, hk⟩
    refine ⟨⟨by omega, hn_hi⟩, k, ?_⟩
    have hn_gt : (X : ℝ) / 2 < (n : ℝ) := by
      have : X < 2 * n := by omega
      have hR : (X : ℝ) < 2 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hlt := Real.rpow_lt_rpow (by positivity) hn_gt hθ0
    exact lt_of_le_of_lt (le_trans (Nat.cast_le.mpr hk) hY_le_real) hlt
  have hbij := card_Icc_le_log_mul_dyadic_shell (S := fun n => ∃ k : ℕ, iter k n ≤ Y) (h2 Y) (by omega : 1 ≤ X)
  have hshell_le :
      ((Finset.Icc (X / 2 + 1) X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card ≤
      ((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card :=
    Finset.card_le_card hshell_sub
  have hlog_pos : (0 : ℝ) < ((Nat.log 2 X + 1 : ℕ) : ℝ) := by positivity
  have hdiv_card :
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ) /
        ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    have h1 : (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ) ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) *
          (((Finset.Icc (X / 2 + 1) X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ) := by
      exact_mod_cast hbij
    have h2' : (((Finset.Icc (X / 2 + 1) X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
      Nat.cast_le.mpr hshell_le
    nlinarith
  have hY_pow :
      (1 : ℝ) / 4 * (X : ℝ) ^ (θ * (1 - γ)) ≤ (Y : ℝ) ^ (1 - γ) := by
    have h1 : (((X : ℝ) / 2) ^ θ / 2) ^ (1 - γ) ≤ (Y : ℝ) ^ (1 - γ) :=
      Real.rpow_le_rpow (by positivity) hY_ge_half (by linarith)
    have h2' : (((X : ℝ) / 2) ^ θ / 2) ^ (1 - γ) =
        (X : ℝ) ^ (θ * (1 - γ)) / ((2 : ℝ) ^ (θ + 1)) ^ (1 - γ) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.div_rpow (Nat.cast_nonneg X) (by norm_num),
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg X), ← Real.rpow_mul (by norm_num),
        div_div, ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have hden_le4 : ((2 : ℝ) ^ (θ + 1)) ^ (1 - γ) ≤ 4 := by
      rw [← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((θ + 1) * (1 - γ))
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = 4 := by norm_num
    have h3 : (1 : ℝ) / 4 * (X : ℝ) ^ (θ * (1 - γ)) ≤
        (X : ℝ) ^ (θ * (1 - γ)) / ((2 : ℝ) ^ (θ + 1)) ^ (1 - γ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le4
    linarith
  have hprod_eq : (X : ℝ) ^ γ * (X : ℝ) ^ (θ * (1 - γ)) = (X : ℝ) ^ (θ + γ * (1 - θ)) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    congr 1; ring
  have hnum : (c / 4) * (X : ℝ) ^ (θ + γ * (1 - θ)) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ) := by
    have hsc := hscaled_at Y hY1 hYX rfl
    have hmul : (c / 4) * (X : ℝ) ^ (θ + γ * (1 - θ)) ≤ c * (X : ℝ) ^ γ * (Y : ℝ) ^ (1 - γ) := by
      rw [← hprod_eq]
      have h1 := mul_le_mul_of_nonneg_left hY_pow (mul_nonneg hc.le (by positivity : 0 ≤ (X : ℝ) ^ γ))
      linarith
    exact le_trans hmul hsc
  exact le_trans (div_le_div_of_nonneg_right hnum hlog_pos.le) hdiv_card

/-- **Helper: Scaled `E(Y)` Lower Bound ⇒ `n^θ` Drop Theorem** via the odd-part dyadic-shell bijection.
Works uniformly for ANY `iter : ℕ → ℕ → ℕ` whose target predicate `E(Y) := {n | ∃ k, iter k n ≤ Y}`
satisfies `∀ n ≥ 1, E(Y) (2 * n) ↔ E(Y) n` and `|E(Y) ∩ [1, X]| ≥ c * X^γ * Y^(1 - γ)`. -/
theorem drop_lower_bound_of_scaled_count {iter : ℕ → ℕ → ℕ} {c γ : ℝ}
    (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (h2 : ∀ Y n : ℕ, 1 ≤ n → ((∃ k, iter k (2 * n) ≤ Y) ↔ (∃ k, iter k n ≤ Y)))
    (hscaled : ∀ X Y : ℕ, 1 ≤ Y → Y ≤ X →
      c * (X : ℝ) ^ γ * (Y : ℝ) ^ (1 - γ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {X : ℕ} (hX : 4 ≤ X) :
    (c / 4) * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  drop_lower_bound_at_X hc hγ0 hγ1 h2 hθ0 hθ1 hX (fun Y hY1 hYX _ => hscaled X Y hY1 hYX)

/-- **Positive `3x + 1` Scaled Krasikov–Lagarias `n^θ` Drop Theorem (`γ = 43/50`)**:
for EVERY `θ ∈ (0, 1]` and EVERY `X ≥ 4`,
`#{n ∈ [1, X] : ∃ k, (compIter k n : ℝ) < (n : ℝ)^θ} ≥ (1 / 2^51) * X^(θ + (43/50)*(1 - θ)) / (Nat.log 2 X + 1)`. -/
theorem scaled_krasikov_pos_drop_086 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {X : ℕ} (hX : 4 ≤ X) :
    (1 : ℝ) / (2 : ℝ) ^ 51 *
        (X : ℝ) ^ (θ + ((43 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have h := drop_lower_bound_of_scaled_count (iter := compIter)
    (c := (1 : ℝ) / (2 : ℝ) ^ 49) (γ := (43 : ℝ) / 50)
    (by norm_num) (by norm_num) (by norm_num)
    (fun Y n hn => (dropTargetPlus_posBackwardClosed Y).1 n hn)
    (fun X Y hY1 hYX => by
      rw [show (1 : ℝ) - (43 : ℝ) / 50 = (7 : ℝ) / 50 by norm_num]
      exact scaled_krasikov_pos_count_086 X Y hY1 hYX)
    hθ0 hθ1 hX
  have hc : ((1 : ℝ) / (2 : ℝ) ^ 49) / 4 = (1 : ℝ) / (2 : ℝ) ^ 51 := by norm_num
  rwa [hc] at h

/-- **Crisp Positive `3x + 1` Square-Root (`√n`) Drop Corollary (`X^{93/100}` / log)**:
beats Korec–Sanov (`0.8994`) unconditionally by `+0.0306`! -/
theorem scaled_krasikov_pos_sqrt_drop_093 {X : ℕ} (hX : 4 ≤ X) :
    (1 : ℝ) / (2 : ℝ) ^ 51 *
        (X : ℝ) ^ ((93 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < Real.sqrt (n : ℝ))).card : ℝ) := by
  have h := scaled_krasikov_pos_drop_086 (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num) hX
  have hexp : (1 : ℝ) / 2 + ((43 : ℝ) / 50) * (1 - (1 : ℝ) / 2) = (93 : ℝ) / 100 := by norm_num
  rw [hexp] at h
  have hset :
      (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2)) =
      (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < Real.sqrt (n : ℝ)) := by
    congr 1; ext n; simp [Real.sqrt_eq_rpow]
  rwa [← hset]

/-- **Positive `3x + 1` Quarter-Power (`n^{1/4}`) Drop Corollary (`X^{179/200}` / log)**:
beats Korec–Sanov (`0.7851`) unconditionally by `+0.1099`! -/
theorem scaled_krasikov_pos_quartic_drop_179 {X : ℕ} (hX : 4 ≤ X) :
    (1 : ℝ) / (2 : ℝ) ^ 51 *
        (X : ℝ) ^ ((179 : ℝ) / 200) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4))).card : ℝ) := by
  have h := scaled_krasikov_pos_drop_086 (θ := (1 : ℝ) / 4) (by norm_num) (by norm_num) hX
  have hexp : (1 : ℝ) / 4 + ((43 : ℝ) / 50) * (1 - (1 : ℝ) / 4) = (179 : ℝ) / 200 := by norm_num
  rwa [hexp] at h

/-- **Positive `3x + 1` Cube-Root (`n^{1/3}`) Drop Corollary (`X^{68/75}` / log)**:
beats Korec–Sanov (`0.8229`) unconditionally by `+0.0837`! -/
theorem scaled_krasikov_pos_cbrt_drop_68 {X : ℕ} (hX : 4 ≤ X) :
    (1 : ℝ) / (2 : ℝ) ^ 51 *
        (X : ℝ) ^ ((68 : ℝ) / 75) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3))).card : ℝ) := by
  have h := scaled_krasikov_pos_drop_086 (θ := (1 : ℝ) / 3) (by norm_num) (by norm_num) hX
  have hexp : (1 : ℝ) / 3 + ((43 : ℝ) / 50) * (1 - (1 : ℝ) / 3) = (68 : ℝ) / 75 := by norm_num
  rwa [hexp] at h

private lemma mul_pow_le_log2_pow {k e Y : ℕ} (h : 2 ^ k ≤ Y) : k * e ≤ Nat.log 2 (Y ^ e) := by
  have h1 : 2 ^ (k * e) ≤ Y ^ e := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h e
  exact Nat.le_log_of_pow_le (by decide) h1

/-- Helper for Case 3 (`Y ≥ Y0` and `4 * Y ≤ X`) of `scaled_krasikov_neg_count_086`,
factored out for fast kernel elaboration (`t0 = 795`, `B_0 ≤ 2^56`). -/
private theorem scaled_krasikov_neg_count_large {X Y K0 : ℕ}
    (hK0 : (2 : ℝ) ^ 61 < ((2 : ℝ) / ((265 : ℝ) / 146)) ^ K0)
    (hY15 : 2 ^ 15 ≤ Y) (hYK : 2 ^ K0 ≤ Y) (h4YX : 4 * Y ≤ X) :
    (1 : ℝ) / (2 : ℝ) ^ 50 * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤
      (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 53)
  let lam : ℝ := (265 : ℝ) / 146
  have hρ_pos : 0 < ρ := by positivity
  have hρ_ge1 : (1 : ℝ) ≤ ρ := Real.one_le_rpow (by norm_num) (by norm_num)
  have hρ_le2 : ρ ≤ 2 := by
    calc ρ = (2 : ℝ) ^ ((1 : ℝ) / 53) := rfl
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hρ_pow : ∀ u : ℕ, ρ ^ u = (2 : ℝ) ^ ((u : ℝ) / 53) := by
    intro u; dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  have hlam_ge1 : (1 : ℝ) ≤ lam := by dsimp only [lam]; norm_num
  have hratio_gt1 : (1 : ℝ) < 2 / lam := by dsimp only [lam]; norm_num
  have hY1 : 1 ≤ Y := le_trans (by decide) hY15
  let m0 : ℕ := Nat.log 2 (Y ^ 53)
  let N : ℕ := Nat.log 2 (X ^ 53)
  have hm0_le : ρ ^ m0 ≤ (Y : ℝ) := by
    rw [hρ_pow]
    have hnat : 2 ^ m0 ≤ Y ^ 53 := Nat.pow_log_le_self 2 (by positivity)
    have hR : ((2 : ℝ) ^ ((m0 : ℝ) / 53)) ^ 53 ≤ (Y : ℝ) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m0 : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show ((m0 : ℝ) / 53) * (53 : ℕ) = (m0 : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (Nat.cast_nonneg Y) hR
  have hY_lt : (Y : ℝ) < ρ ^ (m0 + 1) := by
    rw [hρ_pow]
    have hnat : Y ^ 53 < 2 ^ (m0 + 1) := Nat.lt_pow_succ_log_self (by decide) (Y ^ 53)
    have hR : (Y : ℝ) ^ 53 < ((2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / 53)) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show (((m0 + 1 : ℕ) : ℝ) / 53) * (53 : ℕ) = ((m0 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    by_contra hge; linarith [pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) 53]
  have hN_le : ρ ^ N ≤ (X : ℝ) := by
    rw [hρ_pow]
    have hnat : 2 ^ N ≤ X ^ 53 := Nat.pow_log_le_self 2 (Nat.ne_of_gt (pow_pos (by omega : 0 < X) 53))
    have hR : ((2 : ℝ) ^ ((N : ℝ) / 53)) ^ 53 ≤ (X : ℝ) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show ((N : ℝ) / 53) * (53 : ℕ) = (N : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (Nat.cast_nonneg X) hR
  have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by
    rw [hρ_pow]
    have hnat : X ^ 53 < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) (X ^ 53)
    have hR : (X : ℝ) ^ 53 < ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 53)) ^ 53 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 53)) 53, ← Real.rpow_mul (by norm_num),
        show (((N + 1 : ℕ) : ℝ) / 53) * (53 : ℕ) = ((N + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hnat
    by_contra hge; linarith [pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) 53]
  have hm0_ge_795 : 795 ≤ m0 :=
    le_trans (by decide : 795 ≤ 15 * 53) (mul_pow_le_log2_pow hY15)
  have hm0_ge_K : 53 * K0 ≤ m0 := by
    have hK : 2 ^ (53 * K0) ≤ Y ^ 53 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hYK 53
    exact Nat.le_log_of_pow_le (by decide) hK
  have hN_ge_m0_106 : m0 + 106 ≤ N := by
    have hpow : 2 ^ (m0 + 106) ≤ X ^ 53 := by
      calc 2 ^ (m0 + 106) = 2 ^ m0 * 2 ^ 106 := pow_add 2 m0 106
        _ = 2 ^ m0 * (4 ^ 53) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        _ ≤ Y ^ 53 * 4 ^ 53 := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by positivity))
        _ = (4 * Y) ^ 53 := by rw [mul_comm (Y ^ 53), ← mul_pow]
        _ ≤ X ^ 53 := Nat.pow_le_pow_left h4YX 53
    exact Nat.le_log_of_pow_le (by decide) hpow
  let π : Fin (3 ^ 12) → ℕ → ℝ := fun i u =>
    (predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ u) : ℝ)
  have hstep : ∀ t : ℕ, 795 ≤ t →
      (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) *
        (if 106 ≤ t then π i (t - 106) else 0)) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
        (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * (if 22 ≤ t then π i (t - 22) else 0) else 0) +
      (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
        (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * π i (t + 31) else 0) ≤
      ∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 i.val : ℝ) * π i t := by
    intro t ht
    have hρt_ge : (16922 : ℝ) ≤ ρ ^ t := by
      calc (16922 : ℝ) ≤ (2 : ℝ) ^ ((795 : ℝ) / 53) := cert13_neg_cutoff_bounds.2
        _ = ρ ^ 795 := (hρ_pow 795).symm
        _ ≤ ρ ^ t := pow_le_pow_right₀ hρ_ge1 ht
    have hcut := cert13_neg_cutoff_bounds.1 (ρ ^ t) hρt_ge
    have hρ31 : ρ ^ (t + 31) = (2 : ℝ) ^ ((31 : ℝ) / 53) * ρ ^ t := by
      rw [hρ_pow, hρ_pow, Nat.cast_add, add_div, Real.rpow_add (by norm_num)]
      push_cast; ring
    have hρm22 : 4 * ρ ^ (t - 22) = 2 * ρ ^ (t + 31) := by
      rw [hρ_pow, hρ_pow, Nat.cast_sub (by omega : 22 ≤ t), Nat.cast_add]
      have h1 : ((t : ℝ) - (22 : ℕ)) / 53 = ((t : ℝ) + (31 : ℕ)) / 53 - 1 := by push_cast; ring
      rw [h1, Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    have hineq := pred_two_step_weighted_ineq_neg (dropTargetMinus_negBackwardClosed Y)
      (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ))
      (fun i => Nat.cast_nonneg _)
      (x := ρ ^ t) (y1 := ρ ^ (t - 22)) (y2 := ρ ^ (t + 31))
      (by linarith) (by linarith)
    have h106 : 106 ≤ t := by omega
    have h22 : 22 ≤ t := by omega
    have hρ106 : ρ ^ (t - 106) = ρ ^ t / 4 := by
      rw [hρ_pow, hρ_pow, Nat.cast_sub h106]
      have hsub : ((t : ℝ) - (106 : ℕ)) / 53 = (t : ℝ) / 53 - 2 := by push_cast; ring
      rw [hsub, Real.rpow_sub (by norm_num)]; norm_num
    simp only [h106, h22, ↓reduceIte]
    have hT1 : (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) * π i (t - 106)) =
        (∑ i : Fin (3 ^ 12), (TriTree.get 12 cTree13 (next4 13 i.val) : ℝ) *
          (predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ t / 4) : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [π]; rw [hρ106]
    have hT2 : (∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
          (TriTree.min3 12 cTree13 (r1 13 i.val) : ℝ) * π i (t - 22) else 0) =
        (∑ i : Fin (3 ^ 12), if i.val % 3 = 0 then
          liftMin3 (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ))
            ⟨r1 13 i.val, r1_lt 13 i.val⟩ *
            (predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ (t - 22)) : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ => by
        split_ifs with h0
        · rw [cert13_min3_eq_liftMin3 ⟨r1 13 i.val, r1_lt 13 i.val⟩]
        · rfl
    have hT3 : (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * π i (t + 31) else 0) =
        (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
          liftMin3 (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ))
            ⟨r3 13 i.val, r3_lt 13 i.val⟩ *
            (predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ (t + 31)) : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ => by
        split_ifs with h2
        · rw [cert13_min3_eq_liftMin3 ⟨r3 13 i.val, r3_lt 13 i.val⟩]
        · rfl
    rw [hT1, hT2, hT3]
    exact hineq
  have htele := cert13_mellin_telescope π (fun _ _ => Nat.cast_nonneg _)
    (fun i _ _ hle => Nat.cast_le.mpr (predModCount_mono (pow_le_pow_right₀ hρ_ge1 hle)))
    795 N (by omega) hstep
  dsimp only at htele
  -- Uniform `O(1)` upper bound `B_0 ≤ 2^56` (independent of `X` and `Y`!)
  have hB0_le :
      (∑ u ∈ Finset.Icc (795 : ℕ) (795 + 30), ∑ i : Fin (3 ^ 12),
        if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 *
            (lam ^ (-(u : ℝ) / 53) * π i u) else 0) ≤ (2 : ℝ) ^ 56 := by
    have hmin3_le : ∀ r : Fin (3 ^ 11), (TriTree.min3 12 cTree13 r.val : ℝ) ≤ 217621 := by
      intro r
      rw [cert13_min3_eq_liftMin3 r]
      have h0 := liftMin3_le (k := 13) (by decide) (fun i => (TriTree.get 12 cTree13 i.val : ℝ)) r 0
      exact le_trans h0 (Nat.cast_le.mpr (cert13_row_ineqs ⟨r.val + 0 * 3 ^ 11, by have := r.isLt; omega⟩).2.1)
    have hterm_u : ∀ u ∈ Finset.Icc (795 : ℕ) (795 + 30),
        (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 *
            (lam ^ (-(u : ℝ) / 53) * π i u) else 0) ≤ 217621 * 141718 * (2 : ℝ) ^ 16 := by
      intro u hu
      have hu_le : u ≤ 825 := (Finset.mem_Icc.mp hu).2
      have hlam_le1 : lam ^ (-(u : ℝ) / 53) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlam_ge1 (by
          have : (0 : ℝ) ≤ (u : ℝ) / 53 := by positivity
          linarith)
      have hsum_pi_le : ∑ i : Fin (3 ^ 12), π i u ≤ (2 : ℝ) ^ 16 := by
        have hcast : ∑ i : Fin (3 ^ 12), π i u =
            (((∑ i : Fin (3 ^ 12),
              predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ u)) : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast, sum_predModCount_refMod_mod3_one (k := 13) (dropTargetMinus Y) (by decide) (ρ ^ u)]
        have hcard : ((Finset.Icc 1 ⌊ρ ^ u⌋₊).filter (fun n => n % 3 = 1 ∧ dropTargetMinus Y n)).card ≤
            ⌊ρ ^ u⌋₊ := by
          calc ((Finset.Icc 1 ⌊ρ ^ u⌋₊).filter _).card ≤ (Finset.Icc 1 ⌊ρ ^ u⌋₊).card := Finset.card_filter_le _ _
            _ = ⌊ρ ^ u⌋₊ := by simp
        have hfl_le : (⌊ρ ^ u⌋₊ : ℝ) ≤ ρ ^ u := Nat.floor_le (by positivity)
        have hρu_le : ρ ^ u ≤ (2 : ℝ) ^ 16 := by
          rw [hρ_pow]
          have h16 : ((u : ℝ) / 53) ≤ (16 : ℝ) := by
            have : (u : ℝ) ≤ 825 := Nat.cast_le.mpr hu_le; linarith
          calc (2 : ℝ) ^ ((u : ℝ) / 53) ≤ (2 : ℝ) ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h16
            _ = (2 : ℝ) ^ 16 := by norm_num
        exact le_trans (Nat.cast_le.mpr hcard) (le_trans hfl_le hρu_le)
      have h1 : (∑ i : Fin (3 ^ 12), if i.val % 3 = 2 then
          (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 *
            (lam ^ (-(u : ℝ) / 53) * π i u) else 0) ≤
          ∑ i : Fin (3 ^ 12), (217621 * 141718) * π i u := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h2
        · have hm := hmin3_le ⟨r3 13 i.val, r3_lt 13 i.val⟩
          have hpi_nn : 0 ≤ π i u := Nat.cast_nonneg _
          have hA : (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 ≤ 217621 * 141718 := by linarith
          have hB : lam ^ (-(u : ℝ) / 53) * π i u ≤ π i u := by nlinarith
          exact mul_le_mul hA hB (mul_nonneg (by positivity) hpi_nn) (by norm_num)
        · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      rw [← Finset.mul_sum] at h1
      nlinarith
    calc ∑ u ∈ Finset.Icc (795 : ℕ) (795 + 30),
          ∑ i : Fin (3 ^ 12), (if i.val % 3 = 2 then
            (TriTree.min3 12 cTree13 (r3 13 i.val) : ℝ) * 141718 *
              (lam ^ (-(u : ℝ) / 53) * π i u) else 0)
        ≤ ∑ _u ∈ Finset.Icc (795 : ℕ) (795 + 30), (217621 * 141718 * (2 : ℝ) ^ 16) :=
          Finset.sum_le_sum hterm_u
      _ = ((Finset.Icc (795 : ℕ) (795 + 30)).card : ℝ) * (217621 * 141718 * (2 : ℝ) ^ 16) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 56 := by
          have hcard : (Finset.Icc (795 : ℕ) (795 + 30)).card = 31 := by rw [Nat.card_Icc]
          rw [hcard]; norm_num
  have hm0_term :
      lam ^ (-(m0 : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i m0) ≤
        ∑ u ∈ Finset.Icc 795 N, ∑ i : Fin (3 ^ 12), lam ^ (-(u : ℝ) / 53) * π i u := by
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f := fun u : ℕ => ∑ i : Fin (3 ^ 12), lam ^ (-(u : ℝ) / 53) * π i u)
      (fun u _ => Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (Finset.mem_Icc.mpr ⟨hm0_ge_795, by omega⟩)
  have hsum_m0 : ρ ^ m0 / 8 ≤ ∑ i : Fin (3 ^ 12), π i m0 := by
    have hnat_sum := sum_predModCount_refMod_mod3_one (k := 13) (dropTargetMinus Y) (by decide) (ρ ^ m0)
    have hall : (Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % 3 = 1 ∧ dropTargetMinus Y n) =
        (Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % 3 = 1) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, dropTargetMinus_of_le ?_⟩⟩
      have hfl : ⌊ρ ^ m0⌋₊ ≤ Y := Nat.floor_le_of_le hm0_le
      omega
    have hcard_ge := card_mod3_one_ge ⌊ρ ^ m0⌋₊
    have hfl_ge1 : 1 ≤ ⌊ρ ^ m0⌋₊ := Nat.le_floor (by simpa using one_le_pow₀ hρ_ge1 (n := m0))
    have hdiv_ge : (ρ ^ m0) / 8 ≤ (((⌊ρ ^ m0⌋₊ + 2) / 3 : ℕ) : ℝ) := by
      have hfl_lt : ρ ^ m0 < (⌊ρ ^ m0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : ⌊ρ ^ m0⌋₊ + 1 ≤ 8 * ((⌊ρ ^ m0⌋₊ + 2) / 3) := by omega
      have h4R : (⌊ρ ^ m0⌋₊ : ℝ) + 1 ≤ 8 * (((⌊ρ ^ m0⌋₊ + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast h4
      linarith
    have hcast_sum : (((∑ i : Fin (3 ^ 12),
        predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ m0)) : ℕ) : ℝ) =
        ∑ i : Fin (3 ^ 12), π i m0 := by
      push_cast; rfl
    rw [← hcast_sum, hnat_sum, hall]
    exact le_trans hdiv_ge (Nat.cast_le.mpr hcard_ge)
  have hcrush : 2 * (2 : ℝ) ^ 56 ≤ lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8) := by
    have hcomb_eq : lam ^ (-(m0 : ℝ) / 53) * ρ ^ m0 = (2 / lam) ^ ((m0 : ℝ) / 53) := by
      rw [hρ_pow, Real.div_rpow (by norm_num) hlam_pos.le, neg_div,
        Real.rpow_neg hlam_pos.le, ← div_eq_inv_mul]
    have hgeK : (K0 : ℝ) ≤ (m0 : ℝ) / 53 := by
      have hR : (53 : ℝ) * (K0 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0_ge_K
      linarith
    have hpow_ge : (2 : ℝ) ^ 61 ≤ (2 / lam) ^ ((m0 : ℝ) / 53) := by
      calc (2 : ℝ) ^ 61 ≤ (2 / lam) ^ K0 := hK0.le
        _ = (2 / lam) ^ (K0 : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 / lam) ^ ((m0 : ℝ) / 53) := Real.rpow_le_rpow_of_exponent_le hratio_gt1.le hgeK
    have h1 : lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8) = (2 / lam) ^ ((m0 : ℝ) / 53) / 8 := by
      rw [← hcomb_eq]; ring
    rw [h1]; linarith [show (2 : ℝ) ^ 61 / 8 = (2 : ℝ) ^ 58 by norm_num,
      show 2 * (2 : ℝ) ^ 56 = (2 : ℝ) ^ 57 by norm_num,
      show (2 : ℝ) ^ 57 ≤ (2 : ℝ) ^ 58 by norm_num]
  have hsum_N : ∑ i : Fin (3 ^ 12), π i N ≤ (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by
    have hcast_sum : ∑ i : Fin (3 ^ 12), π i N =
        (((∑ i : Fin (3 ^ 12),
          predModCount (dropTargetMinus Y) (3 ^ 13) (refMod (3 ^ 13) (3 * i.val + 2)) (ρ ^ N)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast_sum, sum_predModCount_refMod_mod3_one (k := 13) (dropTargetMinus Y) (by decide) (ρ ^ N)]
    apply Nat.cast_le.mpr (Finset.card_le_card _)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.floor_le_of_le hN_le)⟩, hn.2.2⟩
  have hcomb : lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 16) ≤
      (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by
    have h1 : lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 8) ≤ lam ^ (-(m0 : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i m0) :=
      mul_le_mul_of_nonneg_left hsum_m0 (by positivity)
    have h2 : (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (∑ i : Fin (3 ^ 12), π i N) ≤
        (2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_N (by positivity)
    linarith
  have hmul_lam := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43)
  have hrhs_simp : lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 *
      ((2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ)) =
      (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by
    have hcan : lam ^ ((N : ℝ) / 53) * lam ^ (-(N : ℝ) / 53) = 1 := by
      rw [← Real.rpow_add hlam_pos]; ring_nf; exact Real.rpow_zero lam
    calc lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 *
          ((2 : ℝ) ^ 43 * lam ^ (-(N : ℝ) / 53) * (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ))
        = (lam ^ ((N : ℝ) / 53) * lam ^ (-(N : ℝ) / 53)) *
            (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by ring
      _ = (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by rw [hcan, one_mul]
  rw [hrhs_simp] at hmul_lam
  have hdiff_pow :
      (ρ ^ N) ^ ((43 : ℝ) / 50) * (ρ ^ m0) ^ ((7 : ℝ) / 50) ≤
        lam ^ ((N : ℝ) / 53) * lam ^ (-(m0 : ℝ) / 53) * ρ ^ m0 := by
    rw [← Real.rpow_add hlam_pos, show (N : ℝ) / 53 + -(m0 : ℝ) / 53 = ((N - m0 : ℕ) : ℝ) / 53 by
      rw [Nat.cast_sub (by omega : m0 ≤ N)]; ring]
    have hlam_ge : ((2 : ℝ) ^ ((43 : ℝ) / 50)) ^ (((N - m0 : ℕ) : ℝ) / 53) ≤
        lam ^ (((N - m0 : ℕ) : ℝ) / 53) :=
      Real.rpow_le_rpow (by positivity) cert13_param_bounds.1 (by positivity)
    have h2eq : ((2 : ℝ) ^ ((43 : ℝ) / 50)) ^ (((N - m0 : ℕ) : ℝ) / 53) * ρ ^ m0 =
        (ρ ^ N) ^ ((43 : ℝ) / 50) * (ρ ^ m0) ^ ((7 : ℝ) / 50) := by
      rw [hρ_pow N, hρ_pow m0, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      apply congrArg ((2 : ℝ) ^ ·)
      rw [Nat.cast_sub (by omega : m0 ≤ N)]; ring
    rw [← h2eq]
    exact mul_le_mul_of_nonneg_right hlam_ge (by positivity)
  have hρN_ge : (X : ℝ) / 2 ≤ ρ ^ N := by
    have h1 : (X : ℝ) < ρ ^ N * ρ := by rwa [pow_succ] at hX_lt
    nlinarith [pow_nonneg hρ_pos.le N]
  have hρm0_ge : (Y : ℝ) / 2 ≤ ρ ^ m0 := by
    have h1 : (Y : ℝ) < ρ ^ m0 * ρ := by rwa [pow_succ] at hY_lt
    nlinarith [pow_nonneg hρ_pos.le m0]
  have hXY_prod : (1 : ℝ) / 2 * ((X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) ≤
      (ρ ^ N) ^ ((43 : ℝ) / 50) * (ρ ^ m0) ^ ((7 : ℝ) / 50) := by
    have h1 : ((X : ℝ) / 2) ^ ((43 : ℝ) / 50) ≤ (ρ ^ N) ^ ((43 : ℝ) / 50) :=
      Real.rpow_le_rpow (by positivity) hρN_ge (by norm_num)
    have h2 : ((Y : ℝ) / 2) ^ ((7 : ℝ) / 50) ≤ (ρ ^ m0) ^ ((7 : ℝ) / 50) :=
      Real.rpow_le_rpow (by positivity) hρm0_ge (by norm_num)
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num),
      Real.div_rpow (Nat.cast_nonneg Y) (by norm_num)] at hmul
    have hden : (2 : ℝ) ^ ((43 : ℝ) / 50) * (2 : ℝ) ^ ((7 : ℝ) / 50) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hrew : (X : ℝ) ^ ((43 : ℝ) / 50) / (2 : ℝ) ^ ((43 : ℝ) / 50) *
        ((Y : ℝ) ^ ((7 : ℝ) / 50) / (2 : ℝ) ^ ((7 : ℝ) / 50)) =
        (1 : ℝ) / 2 * ((X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) := by
      rw [div_mul_div_comm, hden]; ring
    rwa [hrew] at hmul
  have hlhs_chain :
      (1 : ℝ) / (2 : ℝ) ^ 50 * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤
        lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 * (lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 16)) := by
    have hrew : lam ^ ((N : ℝ) / 53) / (2 : ℝ) ^ 43 * (lam ^ (-(m0 : ℝ) / 53) * (ρ ^ m0 / 16)) =
        (1 : ℝ) / (2 : ℝ) ^ 47 * (lam ^ ((N : ℝ) / 53) * lam ^ (-(m0 : ℝ) / 53) * ρ ^ m0) := by ring
    rw [hrew]
    have hcombined := le_trans hXY_prod hdiff_pow
    have h50 : (1 : ℝ) / (2 : ℝ) ^ 50 ≤ (1 : ℝ) / (2 : ℝ) ^ 48 := by norm_num
    have hnn : 0 ≤ (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) := by positivity
    nlinarith
  exact le_trans hlhs_chain hmul_lam

/-- **Reflected `3x - 1` Scaled Krasikov–Lagarias Theorem (`γ = 43/50 = 0.86`)**:
using committed `cert13` verbatim with `t_min = 795` (`x_min = 16922`) and fixed `O(1)` boundary
error `B_0 ≤ 2^56` absorbed by the `E_-(Y)` witness sum `(2 / lam)^(m_0 / 53) → ∞`,
`∃ c > 0, ∀ 1 ≤ Y ≤ X, c * X^(43/50) * Y^(7/50) ≤ |{n ∈ [1, X] : ∃ k, negCompIter k n ≤ Y}|`. -/
theorem scaled_krasikov_neg_count_086 :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y : ℕ, 1 ≤ Y → Y ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by
  let lam : ℝ := (265 : ℝ) / 146
  have hδ_pos : (0 : ℝ) < 2 / lam - 1 := by dsimp only [lam]; norm_num
  rcases exists_nat_gt ((2 : ℝ) ^ 61 / (2 / lam - 1)) with ⟨K0, hK0_nat⟩
  have hK0 : (2 : ℝ) ^ 61 < ((2 : ℝ) / ((265 : ℝ) / 146)) ^ K0 := by
    have h1 : (2 : ℝ) ^ 61 < (K0 : ℝ) * (2 / lam - 1) := (div_lt_iff₀ hδ_pos).mp hK0_nat
    have hbern : 1 + (K0 : ℝ) * (2 / lam - 1) ≤ (1 + (2 / lam - 1)) ^ K0 :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 2 / lam - 1) K0
    have hrew : (1 : ℝ) + (2 / lam - 1) = 2 / lam := by ring
    rw [hrew] at hbern
    dsimp only [lam] at hbern h1
    linarith
  let Y0 : ℕ := max (2 ^ 15) (2 ^ K0)
  have hY0_ge15 : 2 ^ 15 ≤ Y0 := le_max_left _ _
  have hY0_geK : 2 ^ K0 ≤ Y0 := le_max_right _ _
  have hY0_pos : 1 ≤ Y0 := le_trans (by decide) hY0_ge15
  let c_lo : ℝ := ((1000 : ℝ) / (262144 * 217621)) / (Y0 : ℝ) ^ ((7 : ℝ) / 50)
  let c : ℝ := min ((1 : ℝ) / (2 : ℝ) ^ 50) c_lo
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos (by norm_num) (by positivity))
  refine ⟨c, hc_pos, fun X Y hY1 hYX => ?_⟩
  by_cases hY_small : Y < Y0
  · have hsub : ((Finset.Icc 1 X).filter (NegBasin 1)).card ≤
        ((Finset.Icc 1 X).filter (dropTargetMinus Y)).card := by
      apply Finset.card_le_card
      intro n hn; simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, dropTargetMinus_of_negBasin_one hY1 hn.2⟩
    have hbas := negBasin_one_card_ge_pow_43_50 X (by omega)
    have hY_rpow : (Y : ℝ) ^ ((7 : ℝ) / 50) ≤ (Y0 : ℝ) ^ ((7 : ℝ) / 50) :=
      Real.rpow_le_rpow (Nat.cast_nonneg Y) (Nat.cast_le.mpr (by omega)) (by norm_num)
    have hc_le : c ≤ c_lo := min_le_right _ _
    have h1 : c * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤
        c_lo * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y0 : ℝ) ^ ((7 : ℝ) / 50) := by
      have hmul1 : c * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤ c_lo * (Y0 : ℝ) ^ ((7 : ℝ) / 50) :=
        mul_le_mul hc_le hY_rpow (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : 0 ≤ (X : ℝ) ^ ((43 : ℝ) / 50))
      linarith
    have h2 : c_lo * (X : ℝ) ^ ((43 : ℝ) / 50) * (Y0 : ℝ) ^ ((7 : ℝ) / 50) =
        (1000 : ℝ) / (262144 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) := by
      dsimp only [c_lo]
      have hne : (Y0 : ℝ) ^ ((7 : ℝ) / 50) ≠ 0 := ne_of_gt (by positivity)
      field_simp
    exact le_trans h1 (by rw [h2]; exact le_trans hbas (Nat.cast_le.mpr hsub))
  have hY_ge : Y0 ≤ Y := by omega
  by_cases hX_small : X < 4 * Y
  · have hsub : (Finset.Icc 1 Y).card ≤ ((Finset.Icc 1 X).filter (dropTargetMinus Y)).card := by
      apply Finset.card_le_card
      intro n hn; simp only [Finset.mem_Icc, Finset.mem_filter] at hn ⊢
      exact ⟨⟨hn.1, le_trans hn.2 hYX⟩, dropTargetMinus_of_le hn.2⟩
    have hcard_ge : (Y : ℝ) ≤ (((Finset.Icc 1 X).filter (dropTargetMinus Y)).card : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr hsub
    have hX_le4Y : (X : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast (by omega : X ≤ 4 * Y)
    have hprod : (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) ≤ 4 * (Y : ℝ) := by
      have h1 : (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (4 * (Y : ℝ)) ^ ((43 : ℝ) / 50) :=
        Real.rpow_le_rpow (Nat.cast_nonneg X) hX_le4Y (by norm_num)
      have h4le : (4 : ℝ) ^ ((43 : ℝ) / 50) ≤ 4 := by
        calc (4 : ℝ) ^ ((43 : ℝ) / 50) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
      calc (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)
          ≤ (4 * (Y : ℝ)) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (4 : ℝ) ^ ((43 : ℝ) / 50) * ((Y : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) := by
            rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg Y)]; ring
        _ = (4 : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; norm_num
        _ ≤ 4 * (Y : ℝ) := mul_le_mul_of_nonneg_right h4le (Nat.cast_nonneg Y)
    have hc_le : c ≤ (1 : ℝ) / 4 := le_trans (min_le_left _ _) (by norm_num)
    have h1 : c * ((X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50)) ≤ (1 : ℝ) / 4 * (4 * (Y : ℝ)) :=
      mul_le_mul hc_le hprod (by positivity) (by norm_num)
    linarith
  have hlarge := scaled_krasikov_neg_count_large (X := X) hK0 (le_trans hY0_ge15 hY_ge)
    (le_trans hY0_geK hY_ge) (by omega)
  have hc_le : c ≤ (1 : ℝ) / (2 : ℝ) ^ 50 := min_le_left _ _
  have hnn : 0 ≤ (X : ℝ) ^ ((43 : ℝ) / 50) * (Y : ℝ) ^ ((7 : ℝ) / 50) := by positivity
  nlinarith

/-- **Reflected `3x - 1` Scaled Krasikov–Lagarias `n^θ` Drop Theorem (`γ = 43/50`)**:
there exists a universal constant `c > 0` such that for EVERY `θ ∈ (0, 1]` and EVERY `X ≥ 4`,
`#{n ∈ [1, X] : ∃ k, (negCompIter k n : ℝ) < (n : ℝ)^θ} ≥ c * X^(θ + (43/50)*(1 - θ)) / (Nat.log 2 X + 1)`. -/
theorem scaled_krasikov_neg_drop_086 :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ (θ + ((43 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (negCompIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  rcases scaled_krasikov_neg_count_086 with ⟨c0, hc0, hscaled⟩
  refine ⟨c0 / 4, by linarith, fun {_θ} hθ0 hθ1 {_X} hX => ?_⟩
  exact drop_lower_bound_of_scaled_count (iter := negCompIter) (γ := (43 : ℝ) / 50)
    hc0 (by norm_num) (by norm_num)
    (fun Y n hn => (dropTargetMinus_negBackwardClosed Y).1 n hn)
    (fun X Y hY1 hYX => by
      rw [show (1 : ℝ) - (43 : ℝ) / 50 = (7 : ℝ) / 50 by norm_num]
      exact hscaled X Y hY1 hYX)
    hθ0 hθ1 hX

/-- **Direct Negative `3x + 1` (`compIterInt` on `ℤ_{< 0}`) `n^θ` Drop Theorem (`γ = 43/50`)**:
across ALL THREE negative basins `B(-1), B(-5), B(-17)` simultaneously, the count of negative
integers `-n ∈ [-X, -1]` whose `compIterInt` orbit reaches `|T^k(-n)| < |n|^θ` (equivalently
`compIterInt k (-n) > -n^θ`) is at least `c * X^(θ + (43/50)*(1 - θ)) / (Nat.log 2 X + 1)`
(giving `X^{93/100} / (Nat.log 2 X + 1)` at `θ = 1/2`)! -/
theorem scaled_krasikov_intNeg_drop_086 :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ (θ + ((43 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∃ k : ℕ, -((n : ℝ) ^ θ) < (compIterInt k (-(n : ℤ)) : ℝ))).card : ℝ) := by
  rcases scaled_krasikov_neg_drop_086 with ⟨c, hc, hdrop⟩
  refine ⟨c, hc, fun {θ} hθ0 hθ1 {X} hX => ?_⟩
  have h := hdrop hθ0 hθ1 hX
  have hset :
      (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (negCompIter k n : ℝ) < (n : ℝ) ^ θ) =
      (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, -((n : ℝ) ^ θ) < (compIterInt k (-(n : ℤ)) : ℝ)) := by
    congr 1; ext n
    simp only [compIterInt_neg_ofNat, Int.cast_neg, Int.cast_natCast, neg_lt_neg_iff]
  rwa [← hset]

/-- **Reflected `3x - 1` Square-Root (`√n`) Drop Corollary (`X^{93/100}` / log)**:
matches the positive `93/100` exponent on `negCompIter`! -/
theorem scaled_krasikov_neg_sqrt_drop_093 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((93 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (negCompIter k n : ℝ) < Real.sqrt (n : ℝ))).card : ℝ) := by
  rcases scaled_krasikov_neg_drop_086 with ⟨c, hc, hdrop⟩
  refine ⟨c, hc, fun {X} hX => ?_⟩
  have h := hdrop (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num) hX
  have hexp : (1 : ℝ) / 2 + ((43 : ℝ) / 50) * (1 - (1 : ℝ) / 2) = (93 : ℝ) / 100 := by norm_num
  rw [hexp] at h
  have hset :
      (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (negCompIter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2)) =
      (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (negCompIter k n : ℝ) < Real.sqrt (n : ℝ)) := by
    congr 1; ext n; simp [Real.sqrt_eq_rpow]
  rwa [← hset]

/-- **Negative `3x + 1` (`compIterInt` on `ℤ_{< 0}`) Square-Root (`√n`) Drop Corollary (`X^{93/100}` / log)**! -/
theorem scaled_krasikov_intNeg_sqrt_drop_093 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((93 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∃ k : ℕ, -Real.sqrt (n : ℝ) < (compIterInt k (-(n : ℤ)) : ℝ))).card : ℝ) := by
  rcases scaled_krasikov_intNeg_drop_086 with ⟨c, hc, hdrop⟩
  refine ⟨c, hc, fun {X} hX => ?_⟩
  have h := hdrop (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num) hX
  have hexp : (1 : ℝ) / 2 + ((43 : ℝ) / 50) * (1 - (1 : ℝ) / 2) = (93 : ℝ) / 100 := by norm_num
  rw [hexp] at h
  have hset :
      (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, -((n : ℝ) ^ ((1 : ℝ) / 2)) < (compIterInt k (-(n : ℤ)) : ℝ)) =
      (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, -Real.sqrt (n : ℝ) < (compIterInt k (-(n : ℤ)) : ℝ)) := by
    congr 1; ext n; simp [Real.sqrt_eq_rpow]
  rwa [← hset]

end Part1ScaledKrasikov3x

/-!
## Part 2: Pure-`ℕ` Binomial Korec–Sanov Envelope (`H₂(θ / log₂ 3)`), Unified `3x + 1` Envelope, and Barrier 21 (`γ = 1` Harmonic No-Go vs Terras `O(K²)` DP)
-/

section Part2KorecSanovAndBarrier21

/-! ### §2.1 Pure-`ℕ` Stirling-Free Binomial Lower Bound & Korec–Sanov `H₂(θ / log₂ 3)` Drop -/

private theorem binRate_symm_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binRate (1 - p) = binRate p := by
  unfold binRate
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have h1p1 : 1 - p < 1 := by linarith
  simp only [not_le.mpr h1p0, not_le.mpr h1p1, not_le.mpr hp0, not_le.mpr hp1, ↓reduceIte]
  rw [show 1 - (1 - p) = p by ring]
  ring

private theorem binEntropy2_symm_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntropy2 (1 - p) = binEntropy2 p := by
  unfold binEntropy2
  rw [binRate_symm_unit hp0 hp1]

private theorem one_sub_binEntropy2_unit {p : ℝ} :
    1 - binEntropy2 p = binRate p / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binEntropy2
  field_simp [hlog2.ne']
  ring

private theorem continuousAt_binEntropy2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt binEntropy2 p := by
  have heq : binEntropy2 =ᶠ[nhds p]
      (fun t : ℝ => -(t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
    exact binEntropy2_eq ht.1 ht.2
  refine ContinuousAt.congr ?_ heq.symm
  have ht0 : p ≠ 0 := hp0.ne'
  have h1t0 : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have h1 : ContinuousAt (fun t : ℝ => t * Real.log t) p :=
    continuousAt_id.mul (Real.continuousAt_log ht0)
  have h2 : ContinuousAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) p :=
    (continuousAt_const.sub continuousAt_id).mul
      ((Real.continuousAt_log h1t0).comp (continuousAt_const.sub continuousAt_id))
  exact ((h1.add h2).neg).div_const (Real.log 2)

/-- **Stirling-Free Pure-Algebraic Binomial Lower Bound**: for `0 < m < k`, the maximal term
`C(k, m) * (m/k)^m * ((k-m)/k)^(k-m)` in `((m/k) + (k-m)/k)^k = 1` is at least `1 / (k + 1)`. -/
private theorem choose_mul_rpow_ge_div_succ {k m : ℕ} (hm0 : 0 < m) (hmk : m < k) :
    1 / ((k : ℝ) + 1) ≤
      (Nat.choose k m : ℝ) * ((m : ℝ) / (k : ℝ)) ^ m * (((k - m : ℕ) : ℝ) / (k : ℝ)) ^ (k - m) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_trans hm0 hmk
  set p : ℝ := (m : ℝ) / (k : ℝ)
  set q : ℝ := ((k - m : ℕ) : ℝ) / (k : ℝ)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hm0) hk0
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmk)) hk0
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_cancel' hmk.le, div_self hk0.ne']
  let f : ℕ → ℝ := fun r => (Nat.choose k r : ℝ) * p ^ r * q ^ (k - r)
  have hstep_rec : ∀ r : ℕ, r < k →
      ((r : ℝ) + 1) * q * f (r + 1) = ((k - r : ℕ) : ℝ) * p * f r := by
    intro r hrk
    dsimp only [f]
    have hch : Nat.choose k (r + 1) * (r + 1) = Nat.choose k r * (k - r) :=
      Nat.choose_succ_right_eq k r
    have hchR : (Nat.choose k (r + 1) : ℝ) * ((r : ℝ) + 1) =
        (Nat.choose k r : ℝ) * ((k - r : ℕ) : ℝ) := by
      exact_mod_cast hch
    have hsub : k - r = (k - (r + 1)) + 1 := by omega
    have hq_succ : q ^ (k - r) = q ^ (k - (r + 1)) * q := by rw [hsub, pow_succ]
    rw [hq_succ, pow_succ p]
    calc ((r : ℝ) + 1) * q * ((Nat.choose k (r + 1) : ℝ) * (p ^ r * p) * q ^ (k - (r + 1)))
        = ((Nat.choose k (r + 1) : ℝ) * ((r : ℝ) + 1)) * p ^ r * p * (q ^ (k - (r + 1)) * q) := by ring
      _ = ((Nat.choose k r : ℝ) * ((k - r : ℕ) : ℝ)) * p ^ r * p * (q ^ (k - (r + 1)) * q) := by rw [hchR]
      _ = ((k - r : ℕ) : ℝ) * p * ((Nat.choose k r : ℝ) * p ^ r * (q ^ (k - (r + 1)) * q)) := by ring
  have hinc : ∀ r : ℕ, r < m → f r ≤ f (r + 1) := by
    intro r hrm
    have hrk : r < k := lt_trans hrm hmk
    have hden_pos : 0 < ((r : ℝ) + 1) * q := mul_pos (by positivity) hq_pos
    have hcmp_nat : (r + 1) * (k - m) ≤ (k - r) * m := by
      zify [hmk.le, hrk.le]
      nlinarith
    have hcmp : ((r : ℝ) + 1) * q ≤ ((k - r : ℕ) : ℝ) * p := by
      have hcmpR : ((r : ℝ) + 1) * ((k - m : ℕ) : ℝ) ≤ ((k - r : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hcmp_nat
      dsimp only [p, q]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcmpR hk0.le
    have hfr_nn : 0 ≤ f r := by dsimp only [f]; positivity
    have hprod : ((r : ℝ) + 1) * q * f r ≤ ((r : ℝ) + 1) * q * f (r + 1) := by
      rw [hstep_rec r hrk]
      exact mul_le_mul_of_nonneg_right hcmp hfr_nn
    exact le_of_mul_le_mul_left hprod hden_pos
  have hdec : ∀ r : ℕ, m ≤ r → r < k → f (r + 1) ≤ f r := by
    intro r hmr hrk
    have hden_pos : 0 < ((r : ℝ) + 1) * q := mul_pos (by positivity) hq_pos
    have hcmp_nat : (k - r) * m ≤ (r + 1) * (k - m) := by
      zify [hmk.le, hrk.le]
      nlinarith
    have hcmp : ((k - r : ℕ) : ℝ) * p ≤ ((r : ℝ) + 1) * q := by
      have hcmpR : ((k - r : ℕ) : ℝ) * (m : ℝ) ≤ ((r : ℝ) + 1) * ((k - m : ℕ) : ℝ) := by
        exact_mod_cast hcmp_nat
      dsimp only [p, q]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcmpR hk0.le
    have hfr_nn : 0 ≤ f r := by dsimp only [f]; positivity
    have hprod : ((r : ℝ) + 1) * q * f (r + 1) ≤ ((r : ℝ) + 1) * q * f r := by
      rw [hstep_rec r hrk]
      exact mul_le_mul_of_nonneg_right hcmp hfr_nn
    exact le_of_mul_le_mul_left hprod hden_pos
  have hle_m : ∀ r ∈ Finset.range (k + 1), f r ≤ f m := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrm : r ≤ m
    · have hd : ∀ d : ℕ, r + d ≤ m → f r ≤ f (r + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have h1 : f r ≤ f (r + d) := ih (by omega)
          have h2 : f (r + d) ≤ f (r + d + 1) := hinc (r + d) (by omega)
          exact le_trans h1 h2
      have h0 := hd (m - r) (by omega)
      rwa [Nat.add_sub_cancel' hrm] at h0
    · have hmr : m ≤ r := by omega
      have hd : ∀ d : ℕ, m + d ≤ k → f (m + d) ≤ f m := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have h1 : f (m + d) ≤ f m := ih (by omega)
          have h2 : f (m + d + 1) ≤ f (m + d) := hdec (m + d) (by omega) (by omega)
          exact le_trans h2 h1
      have h0 := hd (r - m) (by omega)
      rwa [Nat.add_sub_cancel' hmr] at h0
  have hsum_eq1 : ∑ r ∈ Finset.range (k + 1), f r = (1 : ℝ) := by
    have hbin := add_pow p q k
    rw [hpq, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [f]; ring
  have hsum_le : ∑ r ∈ Finset.range (k + 1), f r ≤ ((k : ℝ) + 1) * f m := by
    calc ∑ r ∈ Finset.range (k + 1), f r
        ≤ ∑ _r ∈ Finset.range (k + 1), f m := Finset.sum_le_sum hle_m
      _ = ((k : ℝ) + 1) * f m := by simp [Finset.card_range]
  rw [hsum_eq1] at hsum_le
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hk1_pos]
  dsimp only [f] at hsum_le
  linarith

/-- **Pure-`ℕ` Exact Binomial Entropy Lower Bound (Zero Stirling Prefactor)**:
for EVERY `k ≥ 1` and EVERY `m ≤ k`,
`2^(k * binEntropy2 (m / k)) / (k + 1) ≤ Nat.choose k m`. -/
theorem two_rpow_binEntropy2_div_le_choose {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) * binEntropy2 ((m : ℝ) / (k : ℝ))) / ((k : ℝ) + 1) ≤
      (Nat.choose k m : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hm0 : m = 0
  · subst hm0
    rw [Nat.cast_zero, zero_div, binEntropy2_zero, mul_zero, Real.rpow_zero, Nat.choose_zero_right,
      Nat.cast_one, div_le_one (by positivity)]
    linarith
  by_cases hmk_eq : m = k
  · subst hmk_eq
    rw [div_self hk0.ne', binEntropy2_one, mul_zero, Real.rpow_zero, Nat.choose_self,
      Nat.cast_one, div_le_one (by positivity)]
    linarith
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm_lt : m < k := lt_of_le_of_ne hmk hmk_eq
  set p : ℝ := (m : ℝ) / (k : ℝ)
  set q : ℝ := ((k - m : ℕ) : ℝ) / (k : ℝ)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hm_pos) hk0
  have hp_lt1 : p < 1 := (div_lt_one hk0).mpr (Nat.cast_lt.mpr hm_lt)
  have hq_eq : q = 1 - p := by
    dsimp only [p, q]
    rw [Nat.cast_sub hmk, sub_div, div_self hk0.ne']
  have hq_pos : 0 < q := by rw [hq_eq]; linarith
  have hprod_pos : 0 < p ^ m * q ^ (k - m) := by positivity
  have hprod_eq : p ^ m * q ^ (k - m) = (2 : ℝ) ^ (-((k : ℝ) * binEntropy2 p)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_log hprod_pos]
    congr 1
    rw [Real.log_mul (pow_pos hp_pos m).ne' (pow_pos hq_pos (k - m)).ne',
      Real.log_pow, Real.log_pow, hq_eq, binEntropy2_eq hp_pos hp_lt1]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hkm : ((k - m : ℕ) : ℝ) = (k : ℝ) * (1 - p) := by
      rw [Nat.cast_sub hmk]; dsimp only [p]; field_simp [hk0.ne']
    have hm_eq : (m : ℝ) = (k : ℝ) * p := by dsimp only [p]; field_simp [hk0.ne']
    rw [hkm, hm_eq]
    field_simp [hlog2]
  have hbase := choose_mul_rpow_ge_div_succ hm_pos hm_lt
  change 1 / ((k : ℝ) + 1) ≤ (Nat.choose k m : ℝ) * p ^ m * q ^ (k - m) at hbase
  have hmul : 1 / ((k : ℝ) + 1) ≤ (Nat.choose k m : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * binEntropy2 p)) := by
    rw [← hprod_eq]; linarith
  have hpow2_pos : 0 < (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) := by positivity
  have hinv : (2 : ℝ) ^ (-((k : ℝ) * binEntropy2 p)) * (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hfin := mul_le_mul_of_nonneg_right hmul hpow2_pos.le
  calc (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) / ((k : ℝ) + 1)
      = 1 / ((k : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) := by ring
    _ ≤ (Nat.choose k m : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * binEntropy2 p)) *
          (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) := hfin
    _ = (Nat.choose k m : ℝ) := by rw [mul_assoc, hinv, mul_one]

private theorem log2_add_one_le_rpow_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ C * (X : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (δ * Real.log 2) + 1, by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hrpow_pos : 0 < (X : ℝ) ^ δ := Real.rpow_pos_of_pos hXpos δ
  have hlog_le : Real.log ((X : ℝ) ^ δ) ≤ (X : ℝ) ^ δ :=
    le_trans (Real.log_le_sub_one_of_pos hrpow_pos) (by linarith)
  rw [Real.log_rpow hXpos] at hlog_le
  have hpow2 : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_nat : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow2
  have hnat_le : (Nat.log 2 X : ℝ) ≤ (X : ℝ) ^ δ / (δ * Real.log 2) := by
    rw [le_div_iff₀ (mul_pos hδ hlog2)]
    calc (Nat.log 2 X : ℝ) * (δ * Real.log 2)
        = δ * ((Nat.log 2 X : ℝ) * Real.log 2) := by ring
      _ ≤ δ * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left hlog_nat hδ.le
      _ ≤ (X : ℝ) ^ δ := hlog_le
  have h1_le_Xδ : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hXge1 hδ.le
  push_cast
  calc (Nat.log 2 X : ℝ) + 1
      ≤ (X : ℝ) ^ δ / (δ * Real.log 2) + 1 * (X : ℝ) ^ δ := by linarith
    _ = (1 / (δ * Real.log 2) + 1) * (X : ℝ) ^ δ := by ring

/-- Pure-`ℕ` `3^{41} < 2^{65}` certificate giving rational upper bound `log 3 / log 2 < 65 / 41`. -/
theorem pow_three_41_lt_two_65 : 3 ^ 41 < 2 ^ 65 := by decide

/-- On any dyadic shell `[2^j, 2^(j+1) - 1]` with `(o + 1) * log 3 ≤ j * θ * log 2`, EVERY `n`
in the shell having `compOddCount j n = o` drops strictly below `n^θ` at step `j` (`compIter j n < n^θ`). -/
private theorem dyadic_shell_choose_le_korec_drop_card {θ : ℝ} (hθ0 : 0 < θ) {X j o : ℕ}
    (h2j1 : 2 ^ (j + 1) - 1 ≤ X) (ho : ((o + 1 : ℕ) : ℝ) * Real.log 3 ≤ (j : ℝ) * θ * Real.log 2) :
    (Nat.choose j o : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have hsub :
      (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun n => compOddCount j n = o) ⊆
        (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hodd⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hlo, hhi⟩
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by decide)) hlo
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, le_trans hhi h2j1⟩, j, ?_⟩
    have hcomp := compIter_lt_three_pow_mul_div_add_one j n
    rw [hodd] at hcomp
    have hn_lt_2j1 : (n : ℝ) < 2 * (2 : ℝ) ^ j := by
      have h2j1_lt : 2 ^ (j + 1) - 1 < 2 ^ (j + 1) :=
        Nat.sub_lt (Nat.two_pow_pos (j + 1)) zero_lt_one
      have hnat : n < 2 * 2 ^ j := by
        calc n ≤ 2 ^ (j + 1) - 1 := hhi
          _ < 2 ^ (j + 1) := h2j1_lt
          _ = 2 * 2 ^ j := by rw [pow_succ]; ring
      exact_mod_cast hnat
    have hdiv_lt : (n : ℝ) / (2 : ℝ) ^ j + 1 < 3 := by
      have hlt2 : (n : ℝ) / (2 : ℝ) ^ j < 2 := (div_lt_iff₀ (by positivity)).mpr hn_lt_2j1
      linarith
    have hcomp_lt3 : (compIter j n : ℝ) < (3 : ℝ) ^ (o + 1) := by
      calc (compIter j n : ℝ)
          < (3 : ℝ) ^ o * ((n : ℝ) / (2 : ℝ) ^ j + 1) := hcomp
        _ < (3 : ℝ) ^ o * 3 := mul_lt_mul_of_pos_left hdiv_lt (by positivity)
        _ = (3 : ℝ) ^ (o + 1) := by rw [pow_succ]
    have h3_le_2 : (3 : ℝ) ^ (o + 1) ≤ ((2 : ℝ) ^ j) ^ θ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (o + 1)),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_pow, Real.log_pow]
      push_cast at ho ⊢
      nlinarith
    have h2_le_n : ((2 : ℝ) ^ j) ^ θ ≤ (n : ℝ) ^ θ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) hθ0.le
    exact lt_of_lt_of_le hcomp_lt3 (le_trans h3_le_2 h2_le_n)
  have hcard := Finset.card_le_card hsub
  rw [card_dyadic_shell_compOddCount_eq j o] at hcard
  exact_mod_cast hcard

/-- **5-Line Pure-`ℕ` Binomial Korec–Sanov `n^θ` Drop Theorem**:
for EVERY `θ ∈ (0, log 3 / log 4)` and EVERY `ε > 0`, there exists `c > 0` such that for all `X ≥ 2`:
`#{n ∈ [1, X] : ∃ k, compIter k n < n^θ} ≥ c * X^(binEntropy2 (θ * log 2 / log 3) - ε)`.
This beats Korec (1994)'s non-existent `< log 3 / log 4` regime and matches the sharp information-theoretic
optimal prefix-free stopping-time exponent `H₂(θ / log₂ 3)`. -/
theorem korec_sanov_binomial_drop {θ ε : ℝ} (hθ0 : 0 < θ) (hθ_crit : θ < Real.log 3 / Real.log 4)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) - ε) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set pθ : ℝ := θ * Real.log 2 / Real.log 3
  have hpθ_pos : 0 < pθ := div_pos (mul_pos hθ0 hlog2) hlog3
  have hpθ_half : pθ < (1 / 2 : ℝ) := by
    dsimp only [pθ]
    rw [log_four_eq_two_mul_log_two] at hθ_crit
    have h1 : θ * (2 * Real.log 2) < Real.log 3 := (lt_div_iff₀ (by positivity)).mp hθ_crit
    rw [div_lt_div_iff₀ hlog3 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpθ_lt1 : pθ < 1 := lt_trans hpθ_half (by norm_num)
  have hcont := continuousAt_binEntropy2 hpθ_pos hpθ_lt1
  rcases Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith) with ⟨δ, hδ_pos, hδ_ball⟩
  set δ' : ℝ := min δ (pθ / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
  set p1 : ℝ := pθ - δ' / 2
  have hp1_pos : 0 < p1 := by
    dsimp only [p1]
    have : δ' ≤ pθ / 2 := min_le_right _ _
    linarith
  have hp1_lt_pθ : p1 < pθ := by dsimp only [p1]; linarith
  -- Pick shell cutoff `J₀` so `o / j` falls inside `B(pθ, δ)` and `o + 1 ≤ pθ * j` for `j ≥ J₀`:
  set J₀ : ℕ := max (Nat.ceil (2 / (pθ - p1)) + 2) (Nat.ceil (4 / δ') + 2)
  have hlog_bd := log2_add_one_le_rpow_of_pos (δ := ε / 2) (by linarith)
  rcases hlog_bd with ⟨Clog, hClog_pos, hClog⟩
  set H := binEntropy2 pθ
  have hH_nn : 0 ≤ H := binEntropy2_nonneg hpθ_pos.le hpθ_lt1.le
  have hH_le1 : H ≤ 1 := binEntropy2_le_one hpθ_pos.le hpθ_lt1.le
  set X₀ : ℕ := 2 ^ (J₀ + 2)
  set c_large : ℝ := (1 : ℝ) / (4 * Clog)
  have hc_large_pos : 0 < c_large := by positivity
  set c_small : ℝ := (1 : ℝ) / ((X₀ : ℝ) ^ 2 + 1)
  have hc_small_pos : 0 < c_small := by positivity
  refine ⟨min c_large c_small, lt_min hc_large_pos hc_small_pos, fun {X} hX => ?_⟩
  by_cases hX_small : X < X₀
  · have h1_mem : (2 : ℕ) ∈ (Finset.Icc 1 X).filter
        (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, 1, ?_⟩
      simp only [compIter, Function.iterate_one, compStep_even (by decide : 2 % 2 = 0)]
      simpa using Real.one_lt_rpow (by norm_num) hθ0
    have hcard_ge1 : (1 : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨2, h1_mem⟩
    have hexp_le1 : H - ε ≤ 1 := by linarith
    have hX_rpow_le : (X : ℝ) ^ (H - ε) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hexp_le1
    rw [Real.rpow_one] at hX_rpow_le
    have hc_le : min c_large c_small ≤ c_small := min_le_right _ _
    have hX_lt_X₀ : (X : ℝ) ≤ (X₀ : ℝ) ^ 2 + 1 := by
      have hX_le : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX_small.le
      have hX0_pos : (0 : ℝ) ≤ (X₀ : ℝ) := Nat.cast_nonneg _
      have hX0_ge1 : (1 : ℝ) ≤ (X₀ : ℝ) := by
        exact_mod_cast Nat.one_le_pow (J₀ + 2) 2 (by decide)
      nlinarith
    have hprod : min c_large c_small * (X : ℝ) ^ (H - ε) ≤ c_small * ((X₀ : ℝ) ^ 2 + 1) :=
      mul_le_mul hc_le (le_trans hX_rpow_le hX_lt_X₀) (by positivity) hc_small_pos.le
    have hcs : c_small * ((X₀ : ℝ) ^ 2 + 1) = 1 := by
      dsimp only [c_small]; field_simp
    exact le_trans hprod (by linarith)
  · have hX_ge : X₀ ≤ X := by omega
    have hX2_ge : 1 ≤ X / 2 := by
      have hX0_4 : 4 ≤ X₀ := by
        dsimp only [X₀]
        exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    set j : ℕ := Nat.log 2 (X / 2)
    have hj_ge_J0 : J₀ ≤ j := by
      have h2J : 2 ^ J₀ ≤ X / 2 := by
        have : X₀ = 4 * 2 ^ J₀ := by dsimp only [X₀]; rw [pow_add]; ring
        omega
      exact Nat.le_log_of_pow_le (by decide) h2J
    have h2j_le_half : 2 ^ j ≤ X / 2 := Nat.pow_log_le_self 2 (by omega)
    have h2j1_le_X : 2 ^ (j + 1) - 1 ≤ X := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
    have hX_lt_4_2j : X < 4 * 2 ^ j := by
      have hhalf_lt : X / 2 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (X / 2)
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
    have hj_pos : 1 ≤ j := le_trans (by omega : 1 ≤ J₀) hj_ge_J0
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
    set o : ℕ := Nat.floor (p1 * (j : ℝ))
    have ho_le_j : o ≤ j := by
      have hfl : (o : ℝ) ≤ p1 * (j : ℝ) := Nat.floor_le (by positivity)
      have hp1_le1 : p1 ≤ 1 := by linarith
      have hoR : (o : ℝ) ≤ (j : ℝ) := le_trans hfl (by nlinarith)
      exact_mod_cast hoR
    have hj_ge_2_inv : 2 / (pθ - p1) ≤ (j : ℝ) := by
      have h1 : 2 / (pθ - p1) ≤ (Nat.ceil (2 / (pθ - p1)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / (pθ - p1)) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast le_trans (le_trans (by omega) (le_max_left _ _)) hj_ge_J0
      exact le_trans h1 h2
    have hj_ge_4_inv : 4 / δ' ≤ (j : ℝ) := by
      have h1 : 4 / δ' ≤ (Nat.ceil (4 / δ') : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 / δ') : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast le_trans (le_trans (by omega) (le_max_right _ _)) hj_ge_J0
      exact le_trans h1 h2
    have ho_succ_le : ((o + 1 : ℕ) : ℝ) * Real.log 3 ≤ (j : ℝ) * θ * Real.log 2 := by
      have hfl : (o : ℝ) ≤ p1 * (j : ℝ) := Nat.floor_le (by positivity)
      have h1_le : (1 : ℝ) ≤ (pθ - p1) * (j : ℝ) := by
        have h := (div_le_iff₀ (sub_pos.mpr hp1_lt_pθ)).mp hj_ge_2_inv
        linarith
      have ho1_le : ((o + 1 : ℕ) : ℝ) ≤ pθ * (j : ℝ) := by
        push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right ho1_le hlog3.le
      have hrhs : pθ * (j : ℝ) * Real.log 3 = (j : ℝ) * θ * Real.log 2 := by
        dsimp only [pθ]; field_simp [hlog3.ne']
      linarith
    have hcard_choose := dyadic_shell_choose_le_korec_drop_card hθ0 h2j1_le_X ho_succ_le
    have hbinom := two_rpow_binEntropy2_div_le_choose hj_pos ho_le_j
    have hoj_dist : dist ((o : ℝ) / (j : ℝ)) pθ < δ := by
      have hlt : p1 * (j : ℝ) - 1 < (o : ℝ) := by
        have := Nat.lt_floor_add_one (p1 * (j : ℝ))
        linarith
      have hle : (o : ℝ) ≤ p1 * (j : ℝ) := Nat.floor_le (by positivity)
      have h1_div_j : (1 : ℝ) / (j : ℝ) ≤ δ' / 4 := by
        rw [div_le_div_iff₀ hjR_pos (by norm_num : (0 : ℝ) < 4)]
        have := (div_le_iff₀ hδ'_pos).mp hj_ge_4_inv
        linarith
      have hlower : pθ - δ' < (o : ℝ) / (j : ℝ) := by
        have hsub : p1 - 1 / (j : ℝ) < (o : ℝ) / (j : ℝ) := by
          rw [lt_div_iff₀ hjR_pos]
          calc (p1 - 1 / (j : ℝ)) * (j : ℝ) = p1 * (j : ℝ) - 1 := by field_simp [hjR_pos.ne']
            _ < (o : ℝ) := hlt
        dsimp only [p1] at hsub
        linarith
      have hupper : (o : ℝ) / (j : ℝ) ≤ pθ := by
        rw [div_le_iff₀ hjR_pos]
        exact le_trans hle (mul_le_mul_of_nonneg_right hp1_lt_pθ.le hjR_pos.le)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [show δ' ≤ δ from min_le_left _ _]
    have hH_oj : H - ε / 2 < binEntropy2 ((o : ℝ) / (j : ℝ)) := by
      have hd := hδ_ball hoj_dist
      rw [Real.dist_eq, abs_lt] at hd
      dsimp only [H]
      linarith
    have h2j_gt : (X : ℝ) / 4 ≤ (2 : ℝ) ^ j := by
      have hX4 : (X : ℝ) ≤ 4 * (2 : ℝ) ^ j := by exact_mod_cast hX_lt_4_2j.le
      linarith
    have h2j_le_X : (2 : ℝ) ^ j ≤ (X : ℝ) := by exact_mod_cast le_trans h2j_le_half (Nat.div_le_self X 2)
    have hX_div4_rpow : (X : ℝ) ^ (H - ε / 2) / 4 ≤ (2 : ℝ) ^ ((j : ℝ) * (H - ε / 2)) := by
      have hpow2_eq : (2 : ℝ) ^ ((j : ℝ) * (H - ε / 2)) = ((2 : ℝ) ^ j) ^ (H - ε / 2) := by
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num)]
      rw [hpow2_eq]
      by_cases hsign : 0 ≤ H - ε / 2
      · have h1 : ((X : ℝ) / 4) ^ (H - ε / 2) ≤ ((2 : ℝ) ^ j) ^ (H - ε / 2) :=
          Real.rpow_le_rpow (by positivity) h2j_gt hsign
        have h4le : (4 : ℝ) ^ (H - ε / 2) ≤ 4 := by
          calc (4 : ℝ) ^ (H - ε / 2) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := Real.rpow_one 4
        have hdiv : (X : ℝ) ^ (H - ε / 2) / 4 ≤ (X : ℝ) ^ (H - ε / 2) / (4 : ℝ) ^ (H - ε / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h4le
        rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num)] at h1
        exact le_trans hdiv h1
      · have hneg : H - ε / 2 ≤ 0 := le_of_not_ge hsign
        have h1 : (X : ℝ) ^ (H - ε / 2) ≤ ((2 : ℝ) ^ j) ^ (H - ε / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2j_le_X hneg
        have hdiv4 : (X : ℝ) ^ (H - ε / 2) / 4 ≤ (X : ℝ) ^ (H - ε / 2) := by
          have : 0 ≤ (X : ℝ) ^ (H - ε / 2) := by positivity
          linarith
        exact le_trans hdiv4 h1
    have h_exp_ge : (X : ℝ) ^ (H - ε / 2) / 4 ≤
        (2 : ℝ) ^ ((j : ℝ) * binEntropy2 ((o : ℝ) / (j : ℝ))) := by
      have hexp1 : (2 : ℝ) ^ ((j : ℝ) * (H - ε / 2)) ≤
          (2 : ℝ) ^ ((j : ℝ) * binEntropy2 ((o : ℝ) / (j : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hH_oj.le hjR_pos.le)
      exact le_trans hX_div4_rpow hexp1
    have hj_le_logX : (j : ℝ) + 1 ≤ Clog * (X : ℝ) ^ (ε / 2) := by
      have hj_le : j ≤ Nat.log 2 X := Nat.log_mono_right (Nat.div_le_self X 2)
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ Nat.log 2 X + 1)
      have h1 := hClog X (by omega)
      push_cast at hjR h1 ⊢
      exact le_trans hjR h1
    have hX_split : (X : ℝ) ^ (H - ε) = (X : ℝ) ^ (H - ε / 2) / (X : ℝ) ^ (ε / 2) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      rw [eq_div_iff (Real.rpow_pos_of_pos hXpos _).ne', ← Real.rpow_add hXpos]
      congr 1; ring
    have hc_le : min c_large c_small ≤ c_large := min_le_left _ _
    have hden_pos : 0 < (j : ℝ) + 1 := by positivity
    have hmul1 : min c_large c_small * (X : ℝ) ^ (H - ε) ≤ c_large * (X : ℝ) ^ (H - ε) :=
      mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hmul2 : c_large * (X : ℝ) ^ (H - ε) =
        ((X : ℝ) ^ (H - ε / 2) / 4) / (Clog * (X : ℝ) ^ (ε / 2)) := by
      dsimp only [c_large]; rw [hX_split]; ring
    have hmul3 : ((X : ℝ) ^ (H - ε / 2) / 4) / (Clog * (X : ℝ) ^ (ε / 2)) ≤
        (2 : ℝ) ^ ((j : ℝ) * binEntropy2 ((o : ℝ) / (j : ℝ))) / ((j : ℝ) + 1) :=
      div_le_div₀ (by positivity) h_exp_ge hden_pos hj_le_logX
    exact le_trans hmul1 (by rw [hmul2]; exact le_trans hmul3 (le_trans hbinom hcard_choose))

private theorem fourty_one_div_65_lt_log2_div_log3 :
    (41 : ℝ) / 65 < Real.log 2 / Real.log 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpowR : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 65 := by exact_mod_cast pow_three_41_lt_two_65
  have hlog_lt := Real.log_lt_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 65) hlog3]
  linarith

private theorem binEntropy2_gt_of_poly8_lt_half {p target : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hcert : (1 - target) * ((693147180 : ℝ) / 1000000000) >
      let v := 1 - 2 * p
      v ^ 2 / 2 + v ^ 4 / 12 + v ^ 6 / 30 + v ^ 8 / 56 + v ^ 10 / (90 * (1 - v ^ 2))) :
    target < binEntropy2 p := by
  have hlog2_lo : (693147180 : ℝ) / 1000000000 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set v : ℝ := 1 - 2 * p
  have hv0 : 0 < v := by dsimp only [v]; linarith
  have hv1 : v < 1 := by dsimp only [v]; linarith
  have hp1 : p < 1 := by linarith
  have h1p_eq : 1 - p = (1 + v) / 2 := by dsimp only [v]; ring
  have hub := binRate_half_add_lt_poly8_add_tail hv0 hv1
  rw [← h1p_eq, binRate_symm_unit hp0 hp1] at hub
  have hmul : (1 - target) * ((693147180 : ℝ) / 1000000000) ≤ (1 - target) * Real.log 2 := by
    by_cases ht : 0 ≤ 1 - target
    · exact mul_le_mul_of_nonneg_left hlog2_lo.le ht
    · exfalso
      have hbr_pos : 0 ≤ binRate p := binRate_nonneg hp0.le hp1.le
      dsimp only [v] at hcert
      have : 0 ≤ (1 - 2 * p) ^ 2 / 2 + (1 - 2 * p) ^ 4 / 12 + (1 - 2 * p) ^ 6 / 30 +
          (1 - 2 * p) ^ 8 / 56 + (1 - 2 * p) ^ 10 / (90 * (1 - (1 - 2 * p) ^ 2)) := by
        have hv2 : 0 < 1 - (1 - 2 * p) ^ 2 := by nlinarith
        positivity
      nlinarith
  have hbr_lt : binRate p < (1 - target) * Real.log 2 := lt_of_lt_of_le (lt_trans hub hcert) hmul
  rw [show target < binEntropy2 p ↔ 1 - binEntropy2 p < 1 - target by constructor <;> intro h <;> linarith]
  rw [one_sub_binEntropy2_unit, div_lt_iff₀ hlog2_pos]
  exact hbr_lt

private theorem korec_sanov_poly8_bracket {θ target : ℝ}
    (hθ0 : 0 < θ) (hθ_crit : θ < Real.log 3 / Real.log 4)
    (hcert : (1 - target) * ((693147180 : ℝ) / 1000000000) >
      let v := 1 - 2 * ((41 / 65 : ℝ) * θ)
      v ^ 2 / 2 + v ^ 4 / 12 + v ^ 6 / 30 + v ^ 8 / 56 + v ^ 10 / (90 * (1 - v ^ 2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ target ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p_rat : ℝ := (41 / 65 : ℝ) * θ
  set pθ : ℝ := θ * Real.log 2 / Real.log 3
  have hp_rat_pos : 0 < p_rat := mul_pos (by norm_num) hθ0
  have hpθ_half : pθ < 1 / 2 := by
    dsimp only [pθ]
    rw [log_four_eq_two_mul_log_two] at hθ_crit
    have h1 : θ * (2 * Real.log 2) < Real.log 3 := (lt_div_iff₀ (by positivity)).mp hθ_crit
    rw [div_lt_div_iff₀ hlog3 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hp_lt_pθ : p_rat < pθ := by
    dsimp only [p_rat, pθ]
    calc (41 / 65 : ℝ) * θ = θ * (41 / 65) := mul_comm _ _
      _ < θ * (Real.log 2 / Real.log 3) :=
          mul_lt_mul_of_pos_left fourty_one_div_65_lt_log2_div_log3 hθ0
      _ = θ * Real.log 2 / Real.log 3 := by ring
  have hp_rat_half : p_rat < 1 / 2 := lt_trans hp_lt_pθ hpθ_half
  have ht_lt_rat : target < binEntropy2 p_rat :=
    binEntropy2_gt_of_poly8_lt_half hp_rat_pos hp_rat_half hcert
  have hmono : binEntropy2 p_rat < binEntropy2 pθ :=
    binEntropy2_strictMonoOn ⟨hp_rat_pos.le, hp_rat_half.le⟩ ⟨by linarith, hpθ_half.le⟩ hp_lt_pθ
  have ht_lt : target < binEntropy2 pθ := lt_trans ht_lt_rat hmono
  set ε : ℝ := (binEntropy2 pθ - target) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  rcases korec_sanov_binomial_drop hθ0 hθ_crit hε with ⟨c, hc, hdrop⟩
  refine ⟨c, hc, fun {X} hX => ?_⟩
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hexp : target ≤ binEntropy2 pθ - ε := by dsimp only [ε]; linarith
  have hrpow : (X : ℝ) ^ target ≤ (X : ℝ) ^ (binEntropy2 pθ - ε) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp
  exact le_trans (mul_le_mul_of_nonneg_left hrpow hc.le) (hdrop hX)

/-- **Certified Korec–Sanov Rational Bracket at `θ = 3/5`**: exponent `> 956/1000`. -/
theorem korec_sanov_drop_3_5 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ ((956 : ℝ) / 1000) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 5))).card : ℝ) :=
  korec_sanov_poly8_bracket (by norm_num)
    (lt_trans (by norm_num) log3_div_log4_bracket.1) (by norm_num)

/-- **Certified Korec–Sanov Rational Bracket at `θ = 2/3`**: exponent `> 981/1000`. -/
theorem korec_sanov_drop_2_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ ((981 : ℝ) / 1000) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3))).card : ℝ) :=
  korec_sanov_poly8_bracket (by norm_num)
    (lt_trans (by norm_num) log3_div_log4_bracket.1) (by norm_num)

/-- **Certified Korec–Sanov Rational Bracket at `θ = 7/10`**: exponent `> 990/1000`. -/
theorem korec_sanov_drop_7_10 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ ((990 : ℝ) / 1000) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 10))).card : ℝ) :=
  korec_sanov_poly8_bracket (by norm_num)
    (lt_trans (by norm_num) log3_div_log4_bracket.1) (by norm_num)

/-- **Certified Korec–Sanov Rational Bracket at `θ = 3/4`**: exponent `> 997/1000`. -/
theorem korec_sanov_drop_3_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ ((997 : ℝ) / 1000) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4))).card : ℝ) :=
  korec_sanov_poly8_bracket (by norm_num)
    (lt_trans (by norm_num) log3_div_log4_bracket.1) (by norm_num)

/-- **Certified Korec–Sanov Rational Bracket at `θ = 39/50` (`0.78`)**: exponent `> 9996/10000`. -/
theorem korec_sanov_drop_39_50 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
      c * (X : ℝ) ^ ((9996 : ℝ) / 10000) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((39 : ℝ) / 50))).card : ℝ) :=
  korec_sanov_poly8_bracket (by norm_num)
    (lt_trans (by norm_num) log3_div_log4_bracket.1) (by norm_num)

/-- **Unified `3x + 1` Unconditional `n^θ` Drop Envelope Across ALL `θ ∈ (0, 1]`**:
synthesizes the three exact unconditional regimes with ZERO new LP:
1. Low-`θ` (`0 < θ ≤ 1`): Scaled `KrasikovCert13` exponent `θ + (43/50)(1 - θ)` / log (`X^{179/200}` at `1/4`, `X^{68/75}` at `1/3`, `X^{93/100}` at `1/2`, beating Korec–Sanov across `[0, 0.5635]`);
2. Sub-critical high-`θ` (`0 < θ < log 3 / log 4`): Pure-`ℕ` Binomial Korec–Sanov `H₂(θ / log₂ 3) - ε` (certified rational milestones `3/5 → 956/1000`, `2/3 → 981/1000`, `7/10 → 990/1000`, `3/4 → 997/1000`, `39/50 → 9996/10000`);
3. Super-critical (`θ = p/q > log 3 / log 4`, i.e., `3^q < 4^p`): Korec (1994) full natural density `1` (`HasNatDensityOne`) and sharp dyadic complement power saving (`binEntropy2 (θ * log 2 / log 3) + ε`). -/
theorem unified_3x_plus_1_drop_envelope :
    (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {X : ℕ}, 4 ≤ X →
      (1 : ℝ) / (2 : ℝ) ^ 51 *
          (X : ℝ) ^ (θ + ((43 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
    (∀ {θ ε : ℝ}, 0 < θ → θ < Real.log 3 / Real.log 4 → 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
        c * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) - ε) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
    (∀ (p q : ℕ), 0 < p → 0 < q → 3 ^ q < 4 ^ p →
      HasNatDensityOne (fun n => ∃ k : ℕ, (compIter k n) ^ q < n ^ p)) ∧
    (∀ {θ ε : ℝ}, Real.log 3 / Real.log 4 < θ → θ ≤ 1 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
          C * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) + ε)) :=
  ⟨fun {_θ} hθ0 hθ1 {_X} hX => scaled_krasikov_pos_drop_086 hθ0 hθ1 hX,
   fun {_θ _ε} hθ0 hθ_crit hε => korec_sanov_binomial_drop hθ0 hθ_crit hε,
   fun p q hp hq h34 => korec_density_one p q hp hq h34,
   fun {_θ _ε} hθ_lo hθ_hi hε => korec_sharp_dyadic_power_saving hθ_lo hθ_hi hε⟩

/-! ### §2.2 Barrier 21 (`γ = 1` Harmonic Finite-`d` No-Go vs Terras `O(K²)` DP) -/

/-- `1/n`-weighted harmonic sum of `S` restricted to `[1, ⌊x⌋]` in residue class `r (mod M)`. -/
noncomputable def predHarmonicModSum (S : ℕ → Prop) (M r : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ S n), (1 : ℝ) / (n : ℝ)

/-- Even `1/n`-weighted harmonic sum of `S` in `[1, ⌊x⌋]` in residue class `r (mod M)`. -/
noncomputable def predEvenHarmonicModSum (S : ℕ → Prop) (M r : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ S n), (1 : ℝ) / (n : ℝ)

/-- Odd `1/n`-weighted harmonic sum of `S` in `[1, ⌊x⌋]` in residue class `r (mod M)`. -/
noncomputable def predOddHarmonicModSum (S : ℕ → Prop) (M r : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ S n), (1 : ℝ) / (n : ℝ)

private theorem predHarmonicModSum_eq_even_add_odd (S : ℕ → Prop) (M r : ℕ) (x : ℝ) :
    predHarmonicModSum S M r x = predEvenHarmonicModSum S M r x + predOddHarmonicModSum S M r x := by
  unfold predHarmonicModSum predEvenHarmonicModSum predOddHarmonicModSum
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ S n)) (fun n => n % 2 = 0)]
  congr 1
  · congr 1; ext n; simp only [Finset.mem_filter]; tauto
  · congr 1; ext n; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hnI, hmod, hS⟩, hne⟩; exact ⟨hnI, hmod, by omega, hS⟩
    · rintro ⟨hnI, hmod, hodd, hS⟩; exact ⟨⟨hnI, hmod, hS⟩, by omega⟩

private theorem predEvenHarmonicModSum_eq_inv2 {S : ℕ → Prop}
    (h2 : ∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n)) (k r : ℕ) (hr : r < 3 ^ k) (x : ℝ) :
    predEvenHarmonicModSum S (3 ^ k) r x =
      (1 / 2 : ℝ) * predHarmonicModSum S (3 ^ k) (inv2Mod3Pow k r) (x / 2) := by
  unfold predEvenHarmonicModSum predHarmonicModSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, heven, hSn⟩
    have hn_eq : 2 * (n / 2) = n := by omega
    have hdiv_ge : 1 ≤ n / 2 := by omega
    have hx_nn : 0 ≤ x := by
      by_contra hneg; have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hdiv_fl : n / 2 ≤ ⌊x / 2⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hx_nn)
      have h2' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      linarith
    have hmod_half : (n / 2) % 3 ^ k = inv2Mod3Pow k r := by
      have hmul : mul2Mod3Pow k ((n / 2) % 3 ^ k) = r := by
        unfold mul2Mod3Pow; rw [Nat.mul_mod_mod, hn_eq, hmod]
      have hlt : (n / 2) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have h1 := inv2_mul2Mod3Pow hlt
      rw [hmul] at h1; exact h1.symm
    exact ⟨⟨hdiv_ge, hdiv_fl⟩, hmod_half, (h2 (n / 2) hdiv_ge).mp (hn_eq.symm ▸ hSn)⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    simp only [Finset.mem_filter] at hn₁ hn₂
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmfl⟩, hmod, hSm⟩
    have hx2_nn : 0 ≤ x / 2 := by
      by_contra hneg; have : ⌊x / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have h2m_fl : 2 * m ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (m : ℝ) ≤ x / 2 := le_trans (Nat.cast_le.mpr hmfl) (Nat.floor_le hx2_nn)
      push_cast; linarith
    have h2m_mod : (2 * m) % 3 ^ k = r := by
      rw [← Nat.mul_mod_mod 2 m (3 ^ k), hmod]
      exact mul2_inv2Mod3Pow hr
    exact ⟨2 * m, ⟨⟨by omega, h2m_fl⟩, h2m_mod, by omega, (h2 m hm1).mpr hSm⟩, by omega⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    have hn_eq : 2 * (n / 2) = n := by omega
    have hnR : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn_eq.symm
    rw [hnR]; ring

private theorem sum_predOddHarmonicModSum_pos_fiber {S : ℕ → Prop}
    (hodd_pull : ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S ((3 * m + 1) / 2) → S m)
    {k : ℕ} (hk : 1 ≤ k) (c : ℕ) (hc : c < 3 ^ (k - 1)) (x : ℝ) :
    (3 / 2 : ℝ) * predHarmonicModSum S (3 ^ k) (oddTargetMod3Pow k c) (3 * x / 2) ≤
      ∑ j : Fin 3, predOddHarmonicModSum S (3 ^ k) (c + j.val * 3 ^ (k - 1)) x := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  let T := (Finset.Icc 1 ⌊3 * x / 2⌋₊).filter (fun n => n % 3 ^ k = oddTargetMod3Pow k c ∧ S n)
  let F : Fin 3 → Finset ℕ := fun j =>
    (Finset.Icc 1 ⌊x⌋₊).filter (fun m => m % 3 ^ k = c + j.val * 3 ^ (k - 1) ∧ m % 2 = 1 ∧ S m)
  unfold predHarmonicModSum predOddHarmonicModSum
  change (3 / 2 : ℝ) * (∑ n ∈ T, (1 : ℝ) / (n : ℝ)) ≤ ∑ j : Fin 3, (∑ m ∈ F j, (1 : ℝ) / (m : ℝ))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) F := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [F, Finset.mem_filter] at hm1 hm2
    have heq : j₁.val * 3 ^ (k - 1) = j₂.val * 3 ^ (k - 1) := by omega
    have hval := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := k - 1)) heq
    exact hne (Fin.ext hval)
  rw [← Finset.sum_biUnion hdisj]
  have h2n_mod_lemma : ∀ n, n % 3 ^ k = oddTargetMod3Pow k c → (2 * n) % 3 ^ k = 3 * c + 1 := by
    intro n hmod
    have hlt : 3 * c + 1 < 3 ^ k := by omega
    calc (2 * n) % 3 ^ k = (2 * (n % 3 ^ k)) % 3 ^ k := (Nat.mul_mod_mod 2 n (3 ^ k)).symm
      _ = (2 * oddTargetMod3Pow k c) % 3 ^ k := by rw [hmod]
      _ = 3 * c + 1 := by
          unfold oddTargetMod3Pow
          simpa [mul2Mod3Pow, Nat.mod_eq_of_lt hlt] using mul2_inv2Mod3Pow (k := k) hlt
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  let U : Finset ℕ := (Finset.univ : Finset (Fin 3)).biUnion F
  let f : ℕ → ℕ := fun n => (2 * n - 1) / 3
  have hf_map : ∀ n ∈ T, f n ∈ U := by
    intro n hn
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, hSn⟩
    have h2n := h2n_mod_lemma n hmod
    have h2n_mod3 : (2 * n) % 3 = 1 := by
      have h1 := congrArg (· % 3) h2n
      rw [Nat.mod_mod_of_dvd _ h3dvd] at h1
      omega
    have hm_eq : 3 * f n + 1 = 2 * n := by dsimp only [f]; omega
    have hm_ge1 : 1 ≤ f n := by omega
    have hm_odd : f n % 2 = 1 := by omega
    have hm_img : (3 * f n + 1) / 2 = n := by omega
    have hSm : S (f n) := hodd_pull (f n) hm_ge1 hm_odd (hm_img.symm ▸ hSn)
    have hx_nn : 0 ≤ 3 * x / 2 := by
      by_contra hneg; have : ⌊3 * x / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hm_fl : f n ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ 3 * x / 2 := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hx_nn)
      have h2' : (3 : ℝ) * ((f n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hm_eq
      linarith
    have hm_mod_prev : f n % 3 ^ (k - 1) = c := by
      have h3m_mod : (3 * f n + 1) % 3 ^ k = 3 * c + 1 := by rw [hm_eq, h2n]
      have hlt : 3 * c + 1 < 3 ^ k := by omega
      have h1 : (3 * f n) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 3 ^ k)] at h3m_mod
      have h3m_eq : (3 * f n) % 3 ^ k = 3 * c := by
        by_cases htop : (3 * f n) % 3 ^ k + 1 < 3 ^ k
        · rw [Nat.mod_eq_of_lt htop] at h3m_mod; omega
        · have heq' : (3 * f n) % 3 ^ k + 1 = 3 ^ k := by omega
          rw [heq', Nat.mod_self] at h3m_mod; omega
      have hmul_mod : 3 * (f n % 3 ^ (k - 1)) = (3 * f n) % 3 ^ k := by
        rw [← hpow, Nat.mul_mod_mul_left]
      omega
    let j : Fin 3 := ⟨(f n % 3 ^ k) / 3 ^ (k - 1),
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
    have hm_mod_k : f n % 3 ^ k = c + j.val * 3 ^ (k - 1) := by
      have hdiv_mod := (Nat.mod_add_div (f n % 3 ^ k) (3 ^ (k - 1))).symm
      rw [Nat.mod_mod_of_dvd _ (⟨3, by omega⟩ : 3 ^ (k - 1) ∣ 3 ^ k), hm_mod_prev] at hdiv_mod
      dsimp only [j]; linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_ge1, hm_fl⟩, hm_mod_k, hm_odd, hSm⟩⟩
  have hf_inj : Set.InjOn f T := by
    intro n₁ hn₁ n₂ hn₂ hEq
    rw [Finset.mem_coe] at hn₁ hn₂
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have h1 := congrArg (· % 3) (h2n_mod_lemma n₁ hn₁.2.1)
    have h2' := congrArg (· % 3) (h2n_mod_lemma n₂ hn₂.2.1)
    rw [Nat.mod_mod_of_dvd _ h3dvd] at h1 h2'
    have h1' : (2 * n₁) % 3 = 1 := by omega
    have h2'' : (2 * n₂) % 3 = 1 := by omega
    have hn1_ge : 1 ≤ n₁ := hn₁.1.1
    have hn2_ge : 1 ≤ n₂ := hn₂.1.1
    dsimp only [f] at hEq
    omega
  have hterm : ∀ n ∈ T, (3 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) ≤ (1 : ℝ) / ((f n : ℕ) : ℝ) := by
    intro n hn
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1.1
    have h2n := h2n_mod_lemma n hn.2.1
    have h2n_mod3 : (2 * n) % 3 = 1 := by
      have h1 := congrArg (· % 3) h2n
      rw [Nat.mod_mod_of_dvd _ h3dvd] at h1; omega
    have hm_eq : 3 * f n + 1 = 2 * n := by dsimp only [f]; omega
    have hm_pos : (0 : ℝ) < ((f n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < f n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm_le : (3 : ℝ) * ((f n : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : 3 * f n ≤ 2 * n := by omega
      exact_mod_cast this
    rw [show (3 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) = 3 / (2 * (n : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    linarith
  rw [Finset.mul_sum]
  have hsum1 : ∑ n ∈ T, (3 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) ≤ ∑ n ∈ T, (1 : ℝ) / ((f n : ℕ) : ℝ) :=
    Finset.sum_le_sum hterm
  have hsum2 : ∑ n ∈ T, (1 : ℝ) / ((f n : ℕ) : ℝ) = ∑ m ∈ T.image f, (1 : ℝ) / (m : ℝ) := by
    symm
    exact Finset.sum_image (fun x hx y hy hxy => hf_inj hx hy hxy)
  have hsub_img : T.image f ⊆ U := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    exact hf_map n hn
  have hsum3 : ∑ m ∈ T.image f, (1 : ℝ) / (m : ℝ) ≤ ∑ m ∈ U, (1 : ℝ) / (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun m _ _ => by positivity)
  exact le_trans hsum1 (by rw [hsum2]; exact hsum3)

/-- **Exact `2`-Step `1/n`-Weighted Harmonic Krasikov–Lagarias Inequality**
via `abstract_two_step_weighted_ineq` at `(α_e, α_o) = (1/2, 3/2)` -> coefficients `(1/4, 3/4, 3/2)`! -/
theorem pred_two_step_harmonic_ineq_pos {S : ℕ → Prop} (hS : PosBackwardClosed S)
    {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) (hc : ∀ i, 0 ≤ c i) (x : ℝ) :
    ((1 / 4 : ℝ) * ∑ i : Fin (3 ^ (k - 1)),
      c ⟨next4 k i.val, next4_lt k i.val⟩ * predHarmonicModSum S (3 ^ k) (3 * i.val + 2) (x / 4)) +
    ((3 / 4 : ℝ) * ∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 0 then
        liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
          predHarmonicModSum S (3 ^ k) (3 * i.val + 2) (3 * x / 4)
      else 0) +
    ((3 / 2 : ℝ) * ∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 2 then
        liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
          predHarmonicModSum S (3 ^ k) (3 * i.val + 2) (3 * x / 2)
      else 0) ≤
    ∑ i : Fin (3 ^ (k - 1)),
      c i * predHarmonicModSum S (3 ^ k) (3 * i.val + 2) x := by
  have hk1 : 1 ≤ k := by omega
  have h := abstract_two_step_weighted_ineq hk
    (predHarmonicModSum S (3 ^ k))
    (predEvenHarmonicModSum S (3 ^ k))
    (predOddHarmonicModSum S (3 ^ k))
    (1 / 2) (3 / 2) (by norm_num) (by norm_num) (3 * x / 4) (3 * x / 2) x
    (fun _ _ => by unfold predOddHarmonicModSum; exact Finset.sum_nonneg fun _ _ => by positivity)
    (fun r z _ => predHarmonicModSum_eq_even_add_odd S (3 ^ k) r z)
    (fun r z hr => predEvenHarmonicModSum_eq_inv2 hS.1 k r hr z)
    (fun u hu => by
      rw [show 3 * x / 4 = 3 * (x / 2) / 2 by ring]
      exact sum_predOddHarmonicModSum_pos_fiber hS.2 hk1 u hu (x / 2))
    (fun u hu => sum_predOddHarmonicModSum_pos_fiber hS.2 hk1 u hu x)
    c hc
  have h14 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  have h34 : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
  rwa [h14, h34] at h

/-- **BARRIER 21 (`γ = 1` Harmonic Finite-`d` Krasikov–Lagarias No-Go Theorem)**:
because `pred_two_step_harmonic_ineq_pos` yields EXACT operator weights `(α_e², α_e α_o, α_o) = (1/4, 3/4, 3/2)`,
its scale-invariant (`γ = 1`, `x^0`) finite-`k` transfer operator is IDENTICALLY `klOpTwo hk`, so by
`KrasikovLagarias.krasikov_lagarias_no_lambda_two`, EVERY finite `k ≥ 2` (`mod 3^k`) harmonic system
allows ONLY the trivial zero weight vector `c ≡ 0`! -/
theorem barrier21_harmonic_finite_d_nogo {k : ℕ} (hk : 2 ≤ k)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_nn : ∀ i, 0 ≤ c i)
    (hsub : ∀ i, c i ≤ klOpTwo hk c i) : ∀ i, c i = 0 :=
  krasikov_lagarias_no_lambda_two k hk c hc_nn hsub

/-- Pure-`ℕ` `O(K²)` Terras survival DP: `terrasSurvDP k s` counts `r : Fin (2^k)` with
`∀ j ∈ [1, k], 2^j ≤ 3^(compOddCount j r)` and `compOddCount k r = s`. -/
def terrasSurvDP : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, s =>
    (if 2 ^ (k + 1) ≤ 3 ^ s then terrasSurvDP k s else 0) +
    (if 1 ≤ s ∧ 2 ^ (k + 1) ≤ 3 ^ s then terrasSurvDP k (s - 1) else 0)

private def terrasSurvAt (k s : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun r : Fin (2 ^ k) =>
    (∀ j, 1 ≤ j → j ≤ k → 2 ^ j ≤ 3 ^ compOddCount j r.1) ∧ compOddCount k r.1 = s

private theorem compOddCount_succ_apply (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + compIter k n % 2 := by
  induction k generalizing n with
  | zero =>
    by_cases h0 : n % 2 = 0 <;> simp [compOddCount, compIter, h0]
    omega
  | succ k ih =>
    simp only [compOddCount, compIter, Function.iterate_succ_apply] at ih ⊢
    rw [ih (compStep n)]
    omega

private theorem terrasSurvAt_card_eq_dp :
    ∀ k s : ℕ, (terrasSurvAt k s).card = terrasSurvDP k s := by
  intro k
  induction k with
  | zero =>
    intro s
    cases s with
    | zero =>
      have heq : terrasSurvAt 0 0 = Finset.univ := by
        ext ⟨r, hr⟩
        simp only [terrasSurvAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true ⟨fun j hj1 hj0 => by omega, rfl⟩ trivial
      rw [heq, Finset.card_univ, Fintype.card_fin]
      rfl
    | succ s =>
      have heq : terrasSurvAt 0 (s + 1) = ∅ := by
        ext ⟨r, hr⟩
        simp [terrasSurvAt, compOddCount]
      rw [heq, Finset.card_empty]
      rfl
  | succ k ih =>
    intro s
    have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2k1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    let fE : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun r =>
      ⟨if compIter k r.1 % 2 = 0 then r.1 else r.1 + 2 ^ k, by
        split_ifs <;> have := r.isLt <;> omega⟩
    let fO : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun r =>
      ⟨if compIter k r.1 % 2 = 1 then r.1 else r.1 + 2 ^ k, by
        split_ifs <;> have := r.isLt <;> omega⟩
    have hmodE : ∀ r : Fin (2 ^ k), (fE r).1 % 2 ^ k = r.1 := by
      intro r; dsimp only [fE]; split_ifs
      · exact Nat.mod_eq_of_lt r.isLt
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hmodO : ∀ r : Fin (2 ^ k), (fO r).1 % 2 ^ k = r.1 := by
      intro r; dsimp only [fO]; split_ifs
      · exact Nat.mod_eq_of_lt r.isLt
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have h3odd : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
    have hiterE : ∀ r : Fin (2 ^ k), compIter k (fE r).1 % 2 = 0 := by
      intro r; dsimp only [fE]; split_ifs with h
      · exact h
      · have ha : compIter k (r.1 + 2 ^ k) = compIter k r.1 + 3 ^ compOddCount k r.1 := by
          have := compIter_add_pow_two k r.1 1
          simpa [compIter] using this
        have h3o : 3 ^ compOddCount k r.1 % 2 = 1 := h3odd _
        have hlt : compIter k r.1 % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [ha, Nat.add_mod, h3o]; omega
    have hiterO : ∀ r : Fin (2 ^ k), compIter k (fO r).1 % 2 = 1 := by
      intro r; dsimp only [fO]; split_ifs with h
      · exact h
      · have ha : compIter k (r.1 + 2 ^ k) = compIter k r.1 + 3 ^ compOddCount k r.1 := by
          have := compIter_add_pow_two k r.1 1
          simpa [compIter] using this
        have h3o : 3 ^ compOddCount k r.1 % 2 = 1 := h3odd _
        have hlt : compIter k r.1 % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [ha, Nat.add_mod, h3o]; omega
    have hodd_lift : ∀ j, j ≤ k → ∀ r : Fin (2 ^ k),
        compOddCount j (fE r).1 = compOddCount j r.1 ∧
        compOddCount j (fO r).1 = compOddCount j r.1 := by
      intro j hjk r
      have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
      constructor
      · rw [← compOddCount_mod j (fE r).1, ← Nat.mod_mod_of_dvd (fE r).1 hdvd, hmodE r, compOddCount_mod]
      · rw [← compOddCount_mod j (fO r).1, ← Nat.mod_mod_of_dvd (fO r).1 hdvd, hmodO r, compOddCount_mod]
    have hfE_inj : Function.Injective fE := by
      intro a b hab
      have h := congrArg (fun x : Fin (2 ^ (k + 1)) => x.1 % 2 ^ k) hab
      rw [hmodE a, hmodE b] at h
      exact Fin.ext h
    have hfO_inj : Function.Injective fO := by
      intro a b hab
      have h := congrArg (fun x : Fin (2 ^ (k + 1)) => x.1 % 2 ^ k) hab
      rw [hmodO a, hmodO b] at h
      exact Fin.ext h
    let AE : Finset (Fin (2 ^ (k + 1))) :=
      if 2 ^ (k + 1) ≤ 3 ^ s then (terrasSurvAt k s).image fE else ∅
    let AO : Finset (Fin (2 ^ (k + 1))) :=
      if 1 ≤ s ∧ 2 ^ (k + 1) ≤ 3 ^ s then (terrasSurvAt k (s - 1)).image fO else ∅
    have hdisj : Disjoint AE AO := by
      rw [Finset.disjoint_left]
      intro y hyE hyO
      dsimp only [AE, AO] at hyE hyO
      split_ifs at hyE hyO
      · rcases Finset.mem_image.mp hyE with ⟨rE, _, rfl⟩
        rcases Finset.mem_image.mp hyO with ⟨rO, _, hEq⟩
        have h1 := hiterE rE
        rw [← hEq, hiterO rO] at h1
        omega
      all_goals exact absurd (by assumption : y ∈ ∅) (Finset.notMem_empty y)
    have hpart : terrasSurvAt (k + 1) s = AE ∪ AO := by
      ext y
      simp only [Finset.mem_union, terrasSurvAt, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs_all, hs_k1⟩
        let r0 : Fin (2 ^ k) := ⟨y.1 % 2 ^ k, Nat.mod_lt y.1 h2k_pos⟩
        have hodd_k : compOddCount k r0.1 = compOddCount k y.1 := by
          dsimp only [r0]; rw [compOddCount_mod]
        have hr0_surv : ∀ j, 1 ≤ j → j ≤ k → 2 ^ j ≤ 3 ^ compOddCount j r0.1 := by
          intro j hj1 hjk
          have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
          dsimp only [r0]
          rw [← compOddCount_mod j (y.1 % 2 ^ k), Nat.mod_mod_of_dvd y.1 hdvd, compOddCount_mod]
          exact hs_all j hj1 (Nat.le_succ_of_le hjk)
        have hpow_k1 : 2 ^ (k + 1) ≤ 3 ^ s := by
          rw [← hs_k1]; exact hs_all (k + 1) (Nat.succ_pos k) le_rfl
        have hy_decomp : y.1 = r0.1 ∨ y.1 = r0.1 + 2 ^ k := by
          have hq : y.1 / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [mul_two, ← h2k1]; exact y.isLt)
          have hdm : y.1 % 2 ^ k + 2 ^ k * (y.1 / 2 ^ k) = y.1 := Nat.mod_add_div y.1 (2 ^ k)
          have h01 : y.1 / 2 ^ k = 0 ∨ y.1 / 2 ^ k = 1 := by
            rcases Nat.eq_zero_or_pos (y.1 / 2 ^ k) with h0 | hpos
            · exact Or.inl h0
            · exact Or.inr (le_antisymm (Nat.lt_succ_iff.mp hq) hpos)
          rcases h01 with h0 | h1
          · left; dsimp only [r0]; rw [h0, mul_zero, add_zero] at hdm; exact hdm.symm
          · right; dsimp only [r0]; rw [h1, mul_one] at hdm; exact hdm.symm
        have hsucc := compOddCount_succ_apply k y.1
        have hlt2 : compIter k y.1 % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases hev : compIter k y.1 % 2 = 0
        · left
          dsimp only [AE]
          split_ifs
          refine Finset.mem_image.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_surv, by omega⟩, ?_⟩
          apply Fin.ext
          dsimp only [fE]
          rcases hy_decomp with hy0 | hy1
          · have hr0_ev : compIter k r0.1 % 2 = 0 := by rw [← hy0]; exact hev
            simp only [hr0_ev, ↓reduceIte]; exact hy0.symm
          · have ha : compIter k (r0.1 + 2 ^ k) = compIter k r0.1 + 3 ^ compOddCount k r0.1 := by
              simpa [compIter] using compIter_add_pow_two k r0.1 1
            have h3o : 3 ^ compOddCount k r0.1 % 2 = 1 := h3odd _
            have hr0_odd : compIter k r0.1 % 2 ≠ 0 := by
              intro heq0
              have hmod_y : compIter k y.1 % 2 = (compIter k r0.1 + 3 ^ compOddCount k r0.1) % 2 := by
                rw [hy1, ha]
              rw [Nat.add_mod, heq0, h3o] at hmod_y
              omega
            simp only [hr0_odd, ↓reduceIte]; exact hy1.symm
        · right
          have h1s : 1 ≤ s := by omega
          dsimp only [AO]
          split_ifs with hp
          · refine Finset.mem_image.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_surv, by omega⟩, ?_⟩
            apply Fin.ext
            dsimp only [fO]
            rcases hy_decomp with hy0 | hy1
            · have hr0_odd : compIter k r0.1 % 2 = 1 := by rw [← hy0]; omega
              simp only [hr0_odd, ↓reduceIte]; exact hy0.symm
            · have ha : compIter k (r0.1 + 2 ^ k) = compIter k r0.1 + 3 ^ compOddCount k r0.1 := by
                simpa [compIter] using compIter_add_pow_two k r0.1 1
              have h3o : 3 ^ compOddCount k r0.1 % 2 = 1 := h3odd _
              have hr0_ne1 : compIter k r0.1 % 2 ≠ 1 := by
                intro heq1
                have hmod_y : compIter k y.1 % 2 = (compIter k r0.1 + 3 ^ compOddCount k r0.1) % 2 := by
                  rw [hy1, ha]
                rw [Nat.add_mod, heq1, h3o] at hmod_y
                omega
              simp only [hr0_ne1, ↓reduceIte]; exact hy1.symm
          · exact absurd ⟨h1s, hpow_k1⟩ hp
      · intro hU
        rcases hU with hE | hO
        · dsimp only [AE] at hE
          split_ifs at hE with hp
          · rcases Finset.mem_image.mp hE with ⟨r0, hr0, rfl⟩
            rcases Finset.mem_filter.mp hr0 with ⟨_, hr0_surv, hr0_s⟩
            have hsucc_fE := compOddCount_succ_apply k (fE r0).1
            have hok_fE := (hodd_lift k le_rfl r0).1
            have hk1_eq : compOddCount (k + 1) (fE r0).1 = s := by
              rw [hsucc_fE, hok_fE, hiterE r0, add_zero, hr0_s]
            refine ⟨fun j hj1 hjk1 => ?_, hk1_eq⟩
            by_cases hj_le : j ≤ k
            · rw [(hodd_lift j hj_le r0).1]; exact hr0_surv j hj1 hj_le
            · have hj_eq : j = k + 1 := by omega
              subst hj_eq; rw [hk1_eq]; exact hp
          · exact absurd hE (Finset.notMem_empty y)
        · dsimp only [AO] at hO
          split_ifs at hO with hp
          · rcases Finset.mem_image.mp hO with ⟨r0, hr0, rfl⟩
            rcases Finset.mem_filter.mp hr0 with ⟨_, hr0_surv, hr0_s⟩
            have hsucc_fO := compOddCount_succ_apply k (fO r0).1
            have hok_fO := (hodd_lift k le_rfl r0).2
            have hk1_eq : compOddCount (k + 1) (fO r0).1 = s := by
              rw [hsucc_fO, hok_fO, hiterO r0, hr0_s]; omega
            refine ⟨fun j hj1 hjk1 => ?_, hk1_eq⟩
            by_cases hj_le : j ≤ k
            · rw [(hodd_lift j hj_le r0).2]; exact hr0_surv j hj1 hj_le
            · have hj_eq : j = k + 1 := by omega
              subst hj_eq; rw [hk1_eq]; exact hp.2
          · exact absurd hO (Finset.notMem_empty y)
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hAE_card : AE.card = if 2 ^ (k + 1) ≤ 3 ^ s then terrasSurvDP k s else 0 := by
      dsimp only [AE]; split_ifs
      · rw [Finset.card_image_of_injective _ hfE_inj, ih s]
      · simp
    have hAO_card : AO.card = if 1 ≤ s ∧ 2 ^ (k + 1) ≤ 3 ^ s then terrasSurvDP k (s - 1) else 0 := by
      dsimp only [AO]; split_ifs
      · rw [Finset.card_image_of_injective _ hfO_inj, ih (s - 1)]
      · simp
    rw [hAE_card, hAO_card]
    rfl

private theorem card_lifts_mod_pow_two_stps {j K : ℕ} (hjk : j ≤ K) (u : Fin (2 ^ j)) :
    ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)).card =
      2 ^ (K - j) := by
  have hpow : 2 ^ j * 2 ^ (K - j) = 2 ^ K := by rw [← pow_add, Nat.add_sub_cancel' hjk]
  rw [← Fintype.card_fin (2 ^ (K - j)), ← Finset.card_univ]
  refine Finset.card_bij
    (fun r _ => (⟨r.1 / 2 ^ j, Nat.div_lt_of_lt_mul (calc r.1 < 2 ^ K := r.isLt
      _ = 2 ^ j * 2 ^ (K - j) := hpow.symm)⟩ : Fin (2 ^ (K - j))))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have hq : r₁.1 / 2 ^ j = r₂.1 / 2 ^ j := congrArg Fin.val hEq
    have h1 := (Nat.mod_add_div r₁.1 (2 ^ j)).symm
    have h2 := (Nat.mod_add_div r₂.1 (2 ^ j)).symm
    rw [hr₁, hq] at h1
    rw [hr₂] at h2
    exact Fin.ext (by omega)
  · intro q _
    have hlt : u.1 + 2 ^ j * q.1 < 2 ^ K := by
      have h1 : u.1 < 2 ^ j := u.isLt
      have h2 : q.1 + 1 ≤ 2 ^ (K - j) := q.isLt
      nlinarith
    refine ⟨⟨u.1 + 2 ^ j * q.1, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
    · apply Fin.ext; dsimp only
      have hdiv : (u.1 + 2 ^ j * q.1) / 2 ^ j = q.1 := by
        rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt u.isLt, add_zero]
      exact hdiv

private theorem one_sub_terrasCumDensity_eq_dp {K : ℕ} (_hK : 1 ≤ K) :
    1 - terrasCumDensity K =
      ((∑ s ∈ Finset.range (K + 1), terrasSurvDP K s : ℕ) : ℝ) / (2 : ℝ) ^ K := by
  let surv : Finset (Fin (2 ^ K)) :=
    Finset.univ.filter fun r => ∀ j, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ compOddCount j r.1
  let stopJ : ℕ → Finset (Fin (2 ^ K)) := fun j =>
    Finset.univ.filter fun r => HasFiniteCoeffStoppingTime r.1 ∧ coeffStoppingTime r.1 = j
  have hpart_univ :
      (Finset.univ : Finset (Fin (2 ^ K))) = surv ∪ (Finset.Icc 1 K).biUnion stopJ := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      surv, stopJ, Finset.mem_filter, true_and, true_iff]
    by_cases hall : ∀ j, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ compOddCount j r.1
    · left; exact hall
    · right
      push Not at hall
      rcases hall with ⟨j₀, hj₀1, hj₀K, hlt⟩
      have hc : HasFiniteCoeffStoppingTime r.1 := ⟨j₀, hj₀1, hlt⟩
      exact ⟨coeffStoppingTime r.1, ⟨coeffStoppingTime_pos hc, le_trans (coeffStoppingTime_le hj₀1 hlt) hj₀K⟩,
        hc, rfl⟩
  have hdisj_surv : Disjoint surv ((Finset.Icc 1 K).biUnion stopJ) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    simp only [Finset.mem_biUnion, Finset.mem_Icc, stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
    rcases hr2 with ⟨j, ⟨hj1, hjK⟩, hc, hcj⟩
    have hpow := pow_three_lt_pow_two_coeffStoppingTime hc
    rw [hcj] at hpow
    have hge := hr1 j hj1 hjK
    omega
  have hdisj_J : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) stopJ := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hstopJ_card : ∀ j ∈ Finset.Icc 1 K, (stopJ j).card = 2 ^ (K - j) * (terrasStopClasses j).card := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hbi : stopJ j = (terrasStopClasses j).biUnion
        (fun u => (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)) := by
      ext r
      simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨⟨r.1 % 2 ^ j, Nat.mod_lt r.1 (Nat.two_pow_pos j)⟩,
          (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.1).mp h, rfl⟩
      · rintro ⟨u, hu, hmod⟩
        refine (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.1).mpr ?_
        have hfin : (⟨r.1 % 2 ^ j, Nat.mod_lt r.1 (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = u := Fin.ext hmod
        rwa [hfin]
    rw [hbi, Finset.card_biUnion]
    · calc ∑ u ∈ terrasStopClasses j,
            ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)).card
          = ∑ _u ∈ terrasStopClasses j, 2 ^ (K - j) :=
            Finset.sum_congr rfl fun u _ => card_lifts_mod_pow_two_stps hjK u
        _ = (terrasStopClasses j).card * 2 ^ (K - j) := by simp
        _ = 2 ^ (K - j) * (terrasStopClasses j).card := mul_comm _ _
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (hm1.symm.trans hm2))
  have htot : 2 ^ K = surv.card + ∑ j ∈ Finset.Icc 1 K, 2 ^ (K - j) * (terrasStopClasses j).card := by
    have h1 := congrArg Finset.card hpart_univ
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_surv,
      Finset.card_biUnion hdisj_J] at h1
    exact h1.trans (by congr 1; exact Finset.sum_congr rfl hstopJ_card)
  have hsurv_part : surv.card = ∑ s ∈ Finset.range (K + 1), terrasSurvDP K s := by
    have hbi : surv = (Finset.range (K + 1)).biUnion (terrasSurvAt K) := by
      ext r
      simp only [surv, terrasSurvAt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨compOddCount K r.1, Nat.lt_succ_of_le (compOddCount_le K r.1), h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    have hdisj_s : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) (terrasSurvAt K) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [terrasSurvAt, Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    rw [hbi, Finset.card_biUnion hdisj_s]
    exact Finset.sum_congr rfl fun s _ => terrasSurvAt_card_eq_dp K s
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hR : (2 : ℝ) ^ K = (surv.card : ℝ) +
      ∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) htot
    push_cast at this; exact this
  have hdiv : (surv.card : ℝ) / (2 : ℝ) ^ K +
      (∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ K = 1 := by
    rw [← add_div, ← hR, div_self h2K_pos.ne']
  have hcum_eq :
      (∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ K =
        terrasCumDensity K := by
    unfold terrasCumDensity terrasDensity
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - j) * (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjK]
    rw [hpow, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (K - j) ≠ 0)]
  rw [← hsurv_part]
  linarith

private theorem terras_dp32_bound :
    (∑ s ∈ Finset.range 33, terrasSurvDP 32 s) * 10000 < 97 * 2 ^ 32 := by
  decide

/-- **Pure-`ℕ` `O(K²)` Terras `K = 32` Cumulative Density Certificate (`> 9903 / 10000 > 99 / 100`)**:
verified in pure integer DP without enumerating `2^{32}` residues! -/
theorem terrasCumDensity_32_gt_9903_10000 :
    (9903 : ℝ) / 10000 < terrasCumDensity 32 := by
  have heq := one_sub_terrasCumDensity_eq_dp (K := 32) (by decide)
  have hnatR : ((∑ s ∈ Finset.range 33, terrasSurvDP 32 s : ℕ) : ℝ) * 10000 < 97 * (2 : ℝ) ^ 32 := by
    exact_mod_cast terras_dp32_bound
  have hdiv : ((∑ s ∈ Finset.range 33, terrasSurvDP 32 s : ℕ) : ℝ) / (2 : ℝ) ^ 32 < (97 : ℝ) / 10000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Terras `K = 32` Harmonic Lower Bound (`> 99 / 100`) & Density `1`**:
in direct contrast to Barrier 21 (where EVERY finite-`d` `mod 3^d` KL harmonic system collapses to `0`),
Terras `K = 32` immediately certifies `logWeight HasFiniteDrop N ≥ (99 / 100) * harmonicSum N` for all
sufficiently large `N`, alongside `HasLogDensityOne HasFiniteDrop`. -/
theorem terras_harmonic_99_100_eventually :
    HasLogDensityOne HasFiniteDrop ∧
    (∀ᶠ N : ℕ in Filter.atTop, (99 : ℝ) / 100 * harmonicSum N ≤ logWeight HasFiniteDrop N) := by
  refine ⟨terras_stopping_time_logDensity_one, ?_⟩
  rcases real_stoppingTime_cum_density_error_le 32 with ⟨C, hC_nn, herr⟩
  have hcum := terrasCumDensity_32_gt_9903_10000
  have hstep_nat : ∀ X : ℕ, 1 ≤ X →
      (9903 : ℝ) / 10000 * (X : ℝ) - C ≤ natCount HasFiniteDrop X := by
    intro X hX
    have he := herr X hX
    rw [abs_sub_le_iff] at he
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hcard_stop :
        (((Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ 32)).card : ℝ) /
          (X : ℝ) ≥ (9903 : ℝ) / 10000 - C / (X : ℝ) := by
      linarith [he.2]
    have hmul_stop :
        (9903 : ℝ) / 10000 * (X : ℝ) - C ≤
          (((Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ 32)).card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hcard_stop hXpos.le
      rw [sub_mul, div_mul_cancel₀ _ hXpos.ne', div_mul_cancel₀ _ hXpos.ne'] at h
      exact h
    have hsub :
        (Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ 32) ⊆
          (Finset.Icc 1 X).filter HasFiniteDrop := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hfin, _⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn2, hnX⟩
      rcases hfin with ⟨k, hk1, hk_lt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnX⟩,
        k + compOddCount k n, by omega, ?_⟩
      rwa [collatzIter_compIter]
    have hle_drop :
        (((Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ 32)).card : ℝ) ≤
          natCount HasFiniteDrop X := by
      unfold natCount
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hmul_stop hle_drop
  set N0 : ℕ := Nat.ceil (10000 * C) + 1
  have hN0_ge1 : 1 ≤ N0 := by omega
  have hdense : ∀ n : ℕ, N0 ≤ n → (9902 : ℝ) / 10000 ≤ natCount HasFiniteDrop n / (n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hC_le : 10000 * C ≤ (n : ℝ) := by
      have h1 : 10000 * C ≤ (Nat.ceil (10000 * C) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (10000 * C) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (10000 * C) ≤ n)
      exact le_trans h1 h2
    have hC_div : C / (n : ℝ) ≤ (1 : ℝ) / 10000 := by
      rw [div_le_div_iff₀ hnR_pos (by norm_num : (0 : ℝ) < 10000)]
      linarith
    have hns := hstep_nat n hn_pos
    rw [le_div_iff₀ hnR_pos]
    have hCn : C ≤ (1 : ℝ) / 10000 * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hC_div hnR_pos.le
      rwa [div_mul_cancel₀ _ hnR_pos.ne'] at h
    linarith
  have hK_const : ∀ N : ℕ, N0 ≤ N →
      (9902 : ℝ) / 10000 * harmonicSum N - (9902 : ℝ) / 10000 * harmonicSum N0 ≤
        logWeight HasFiniteDrop N := by
    intro N hN
    have hN_ge1 : 1 ≤ N := le_trans hN0_ge1 hN
    have habel_drop := logWeight_eq_abel_sum HasFiniteDrop N hN_ge1
    have hsum_drop_ge :
        ∑ n ∈ Finset.Icc N0 (N - 1), natCount HasFiniteDrop n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 (N - 1), natCount HasFiniteDrop n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n _ _
        unfold natCount
        positivity
    have htail_ge :
        (9902 : ℝ) / 10000 * (∑ n ∈ Finset.Icc N0 (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          ∑ n ∈ Finset.Icc N0 (N - 1), natCount HasFiniteDrop n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : N0 ≤ n := (Finset.mem_Icc.mp hn).1
      have hterm := hdense n hn0
      calc (9902 : ℝ) / 10000 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
          ≤ (natCount HasFiniteDrop n / (n : ℝ)) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hterm (by positivity)
        _ = natCount HasFiniteDrop n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by ring
    have hdiff_harm :
        harmonicSum N - harmonicSum N0 ≤ ∑ n ∈ Finset.Icc N0 (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      unfold harmonicSum
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 N0 ∪ Finset.Icc (N0 + 1) N := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_Icc : Disjoint (Finset.Icc 1 N0) (Finset.Icc (N0 + 1) N) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2; omega
      rw [hsplit, Finset.sum_union hdisj_Icc, add_sub_cancel_left]
      by_cases hN_eq : N = N0
      · subst hN_eq
        have heq : Finset.Icc (N0 + 1) N0 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [heq, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ => by positivity
      · have hN_gt : N0 < N := lt_of_le_of_ne hN (Ne.symm hN_eq)
        refine le_of_eq (Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_)
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ hEq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [Finset.mem_Icc] at hm
          have h1 : m - 1 + 1 = m := by omega
          rw [h1]
    have hhead_nn : 0 ≤ natCount HasFiniteDrop N / (N : ℝ) := by
      unfold natCount; positivity
    have h1 := mul_le_mul_of_nonneg_left hdiff_harm (by norm_num : (0 : ℝ) ≤ 9902 / 10000)
    linarith
  have htend := Filter.Tendsto.atTop_add
    (f := fun N => (2 : ℝ) / 10000 * harmonicSum N) (g := fun _ => 0)
    (harmonicSum_tendsto_atTop.const_mul_atTop (by norm_num)) tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop N0,
    (harmonicSum_tendsto_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 10000)).eventually_ge_atTop
      ((9902 : ℝ) / 10000 * harmonicSum N0)] with N hN hbig
  have hKc := hK_const N hN
  linarith

end Part2KorecSanovAndBarrier21

/-!
## Part 3: Supercritical `5x ± 1` (`20` Weights, `mod 25`, ALL 3 Disjoint Basins + `5x - 1`) and `7x ± 1` (`21` `QR/QNR(7)` Weights, `mod 49`), Coset Witness Trap, & Scaled `n^θ` Drop Theorems
-/

section Part3Supercritical5x7x

/-- Odd compressed step `(a * m ± 1) / 2` indexed by `bPlus : Bool`. -/
def axbOddStep (a : ℕ) (bPlus : Bool) (m : ℕ) : ℕ :=
  if bPlus then (a * m + 1) / 2 else (a * m - 1) / 2

private theorem axbOddStep_eq_compStepPM (a : ℕ) (bPlus : Bool) {m : ℕ} (hm : m % 2 = 1) :
    axbOddStep a bPlus m = compStepPM a (if bPlus then 1 else -1) m := by
  cases bPlus <;> simp [axbOddStep, compStepPM, hm]

/-- Backward closure under `n ↦ 2 * n` (for `n ≥ 1`) and odd `m ↦ (a * m ± 1) / 2` (`m ≥ 1`). -/
structure AxbBackwardClosed (a : ℕ) (bPlus : Bool) (S : ℕ → Prop) : Prop where
  even_iff : ∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n)
  odd_pull : ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S (axbOddStep a bPlus m) → S m

/-- Canonical `≤ Y` drop target for `compIterPM q ε`. -/
def dropTargetPM (q : ℕ) (ε : ℤ) (Y n : ℕ) : Prop :=
  ∃ k : ℕ, compIterPM q ε k n ≤ Y

/-- Canonical finite-set basin for `compIterPM q ε`. -/
def basinPM (q : ℕ) (ε : ℤ) (T : List ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, compIterPM q ε k n ∈ T

theorem dropTargetPM_of_le {q : ℕ} {ε : ℤ} {Y n : ℕ} (hn : n ≤ Y) :
    dropTargetPM q ε Y n :=
  ⟨0, hn⟩

theorem compStepPM_two_mul (q : ℕ) (ε : ℤ) {n : ℕ} (_hn : 1 ≤ n) :
    compStepPM q ε (2 * n) = n := by
  unfold compStepPM
  have hev : (2 * n) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  omega

theorem dropTargetPM_backwardClosed (a : ℕ) (bPlus : Bool) (Y : ℕ) :
    AxbBackwardClosed a bPlus (dropTargetPM a (if bPlus then 1 else -1) Y) := by
  let ε : ℤ := if bPlus then 1 else -1
  refine ⟨fun n hn => ?_, fun m _ hm hS => ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        change compIterPM a ε 0 (2 * n) ≤ Y at hk
        rw [compIterPM_zero] at hk
        exact ⟨0, by rw [compIterPM_zero]; omega⟩
      | succ k =>
        refine ⟨k, ?_⟩
        unfold compIterPM at hk
        rwa [Function.iterate_succ_apply, compStepPM_two_mul a ε hn] at hk
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      unfold compIterPM
      rwa [Function.iterate_succ_apply, compStepPM_two_mul a ε hn]
  · rcases hS with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    unfold compIterPM
    rw [Function.iterate_succ_apply, ← axbOddStep_eq_compStepPM a bPlus hm]
    exact hk

theorem basinPM_backwardClosed (a : ℕ) (bPlus : Bool) (T : List ℕ)
    (hT : ∀ t ∈ T, ∃ P : ℕ, 1 ≤ P ∧ compIterPM a (if bPlus then 1 else -1) P t ∈ T) :
    AxbBackwardClosed a bPlus (basinPM a (if bPlus then 1 else -1) T) := by
  let ε : ℤ := if bPlus then 1 else -1
  refine ⟨fun n hn => ?_, fun m _ hm hS => ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        change compIterPM a ε 0 (2 * n) ∈ T at hk
        rw [compIterPM_zero] at hk
        rcases hT (2 * n) hk with ⟨P, hP, hTP⟩
        refine ⟨P - 1, ?_⟩
        have hPeq : P = (P - 1) + 1 := by omega
        unfold compIterPM at hTP ⊢
        rw [hPeq, Function.iterate_succ_apply, compStepPM_two_mul a ε hn] at hTP
        exact hTP
      | succ k =>
        refine ⟨k, ?_⟩
        unfold compIterPM at hk
        rwa [Function.iterate_succ_apply, compStepPM_two_mul a ε hn] at hk
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      unfold compIterPM
      rwa [Function.iterate_succ_apply, compStepPM_two_mul a ε hn]
  · rcases hS with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    unfold compIterPM
    rw [Function.iterate_succ_apply, ← axbOddStep_eq_compStepPM a bPlus hm]
    exact hk

/-- Pure-integer 1-step generalized `a * x ± 1` Krasikov–Lagarias certificate (`mod a^d`, closed `<2>`-coset). -/
structure AxbKrasikovCert where
  a : ℕ
  bPlus : Bool
  d : ℕ
  q : ℕ
  da : ℕ
  gn : ℕ
  gd : ℕ
  p_num : ℕ
  p_den : ℕ
  W_lhs : ℕ
  W_2 : ℕ
  W_da : ℕ
  r_wit : ℕ
  weights : List ℕ

namespace AxbKrasikovCert

def M (C : AxbKrasikovCert) : ℕ := C.a ^ C.d
def Mprev (C : AxbKrasikovCert) : ℕ := C.a ^ (C.d - 1)
def w (C : AxbKrasikovCert) (r : ℕ) : ℕ := C.weights.getD r 0

def oddTarget (C : AxbKrasikovCert) (u : ℕ) : ℕ :=
  let m := C.M
  let inv2 := (m + 1) / 2
  if C.bPlus then ((C.a * u + 1) * inv2) % m
  else ((C.a * u + (m - 1)) * inv2) % m

def inCDom (C : AxbKrasikovCert) (u : ℕ) : Bool :=
  (List.range C.a).all (fun j => decide (0 < C.w (u + j * C.Mprev)))

def fiberMin (C : AxbKrasikovCert) (u : ℕ) : ℕ :=
  (List.range C.a).foldl (fun acc j => min acc (C.w (u + j * C.Mprev))) (C.w u)

def preCDom (C : AxbKrasikovCert) (r : ℕ) : Option ℕ :=
  (List.range C.Mprev).find? (fun u => C.inCDom u && decide (C.oddTarget u == r))

def oddW (C : AxbKrasikovCert) (r : ℕ) : ℕ :=
  match C.preCDom r with
  | some u => C.fiberMin u
  | none => 0

def validBool (C : AxbKrasikovCert) : Bool :=
  decide (5 ≤ C.a) && (decide (C.a % 2 = 1) && (decide (2 ≤ C.d) &&
  (decide (0 < C.q) && (decide (0 < C.da) && (decide (0 < C.gn) && (decide (C.gn < C.gd) &&
  (decide (0 < C.W_lhs) && (decide (0 < C.p_den) &&
  (decide (0 < C.r_wit) && (decide (C.r_wit < C.M) && (decide (0 < C.w C.r_wit) &&
  (decide (C.weights.length = C.M) && (decide (C.w 0 = 0) &&
  (decide (2 ^ C.da * 2 ^ C.q < C.a ^ C.q) &&
  (decide (C.W_2 ^ C.gd * 2 ^ C.gn ≤ C.W_lhs ^ C.gd) &&
  (decide (C.W_da ^ C.p_den ≤ 2 ^ C.p_num * C.W_lhs ^ C.p_den) &&
  (decide (C.p_num * C.q * C.gd ≤ C.p_den * C.da * C.gn) &&
  ((List.range C.M).all (fun r =>
    if 0 < C.w r then decide (0 < C.w ((2 * r) % C.M)) else true) &&
  ((List.range C.Mprev).all (fun u =>
    if C.inCDom u then
      decide (0 < u) && (decide (C.oddTarget u < C.M) &&
      (decide (0 < C.w (C.oddTarget u)) &&
      (match C.preCDom (C.oddTarget u) with
       | some u' => decide (u' = u)
       | none => false)))
    else true) &&
  ((List.range C.M).all (fun r =>
    match C.preCDom r with
    | some u => decide (u < C.Mprev) && (C.inCDom u && decide (C.oddTarget u = r))
    | none => true) &&
  ((List.range C.M).all (fun r =>
    if 0 < C.w r then
      decide (C.W_lhs * C.w r < C.W_2 * C.w ((2 * r) % C.M) + C.W_da * C.oddW r)
    else true) &&
  (if C.bPlus then
    (List.range C.M).all (fun r =>
      if 0 < C.oddW r then decide (C.a / 2 < r) else true)
   else true))))))))))))))))))))))

end AxbKrasikovCert

private theorem axb_M_odd (C : AxbKrasikovCert) (ha : C.a % 2 = 1) : C.M % 2 = 1 := by
  unfold AxbKrasikovCert.M
  induction C.d with
  | zero => rfl
  | succ d ih => rw [pow_succ, Nat.mul_mod, ih, ha]

private theorem axb_M_pos (C : AxbKrasikovCert) (ha : 5 ≤ C.a) : 0 < C.M :=
  Nat.pow_pos (by omega)

private theorem axb_M_eq (C : AxbKrasikovCert) (hd : 2 ≤ C.d) : C.a * C.Mprev = C.M := by
  unfold AxbKrasikovCert.M AxbKrasikovCert.Mprev
  have : C.d = (C.d - 1) + 1 := by omega
  conv_rhs => rw [this, pow_succ, mul_comm]

private theorem axb_two_mul_inv2_mod (C : AxbKrasikovCert) (ha5 : 5 ≤ C.a) (ha_odd : C.a % 2 = 1)
    (hd2 : 2 ≤ C.d) :
    (2 * ((C.M + 1) / 2)) % C.M = 1 := by
  have hMod : C.M % 2 = 1 := axb_M_odd C ha_odd
  have hMgt : 1 < C.M := by
    unfold AxbKrasikovCert.M
    exact Nat.one_lt_pow (by omega : C.d ≠ 0) (by omega)
  have h2 : 2 * ((C.M + 1) / 2) = C.M + 1 := by omega
  rw [h2, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hMgt, Nat.mod_eq_of_lt hMgt]

private theorem axb_mul2_inj (C : AxbKrasikovCert) (ha5 : 5 ≤ C.a) (ha_odd : C.a % 2 = 1)
    (hd2 : 2 ≤ C.d)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < C.M) (hr₂ : r₂ < C.M)
    (heq : (2 * r₁) % C.M = (2 * r₂) % C.M) : r₁ = r₂ := by
  have hinv := axb_two_mul_inv2_mod C ha5 ha_odd hd2
  let inv2 := (C.M + 1) / 2
  have h1 : (inv2 * (2 * r₁)) % C.M = r₁ := by
    rw [← mul_assoc, mul_comm inv2 2, Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr₁]
  have h2 : (inv2 * (2 * r₂)) % C.M = r₂ := by
    rw [← mul_assoc, mul_comm inv2 2, Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr₂]
  have h3 : (inv2 * ((2 * r₁) % C.M)) % C.M = (inv2 * ((2 * r₂) % C.M)) % C.M := by rw [heq]
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod, h1, h2] at h3
  exact h3

private theorem axb_predEvenModCount_eq_inv2 {C : AxbKrasikovCert}
    (ha5 : 5 ≤ C.a) (ha_odd : C.a % 2 = 1) (hd2 : 2 ≤ C.d)
    {S : ℕ → Prop} (h2 : ∀ n : ℕ, 1 ≤ n → (S (2 * n) ↔ S n))
    {r : ℕ} (hr : r < C.M) (x : ℝ) :
    predEvenModCount S C.M ((2 * r) % C.M) x = predModCount S C.M r (x / 2) := by
  unfold predEvenModCount predModCount
  refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, heven, hSn⟩
    have hn_eq : 2 * (n / 2) = n := by omega
    have hdiv_ge : 1 ≤ n / 2 := by omega
    have hx_nn : 0 ≤ x := by
      by_contra hneg; have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hdiv_fl : n / 2 ≤ ⌊x / 2⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hx_nn)
      have h2' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      linarith
    have hmod_r : (n / 2) % C.M = r := by
      apply axb_mul2_inj C ha5 ha_odd hd2 (Nat.mod_lt _ (axb_M_pos C ha5)) hr
      rw [Nat.mul_mod_mod, hn_eq, hmod]
    exact ⟨⟨hdiv_ge, hdiv_fl⟩, hmod_r, (h2 (n / 2) hdiv_ge).mp (hn_eq.symm ▸ hSn)⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    simp only [Finset.mem_filter] at hn₁ hn₂
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmfl⟩, hmod, hSm⟩
    have hx2_nn : 0 ≤ x / 2 := by
      by_contra hneg; have : ⌊x / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have h2m_fl : 2 * m ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (m : ℝ) ≤ x / 2 := le_trans (Nat.cast_le.mpr hmfl) (Nat.floor_le hx2_nn)
      push_cast; linarith
    have h2m_mod : (2 * m) % C.M = (2 * r) % C.M := by
      rw [← Nat.mul_mod_mod 2 m C.M, hmod]
    exact ⟨2 * m, ⟨⟨by omega, h2m_fl⟩, h2m_mod, by omega, (h2 m hm1).mpr hSm⟩, by omega⟩

private theorem axb_fiberMin_le {C : AxbKrasikovCert} {u j : ℕ} (hj : j < C.a) :
    C.fiberMin u ≤ C.w (u + j * C.Mprev) := by
  have hfold_mono : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a k => min a (C.w (u + k * C.Mprev))) acc ≤ acc := by
    intro l
    induction l with
    | nil => intro acc; exact le_rfl
    | cons hd tl ih =>
      intro acc
      exact le_trans (ih _) (min_le_left _ _)
  have hfold_mem : ∀ (l : List ℕ) (acc : ℕ), j ∈ l →
      l.foldl (fun a k => min a (C.w (u + k * C.Mprev))) acc ≤ C.w (u + j * C.Mprev) := by
    intro l
    induction l with
    | nil => intro acc hmem; simp at hmem
    | cons hd tl ih =>
      intro acc hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · exact le_trans (hfold_mono tl _) (min_le_right _ _)
      · exact ih _ htl
  exact hfold_mem (List.range C.a) (C.w u) (List.mem_range.mpr hj)

private theorem axb_odd_fiber_pullback {C : AxbKrasikovCert}
    (ha5 : 5 ≤ C.a) (ha_odd : C.a % 2 = 1) (hd2 : 2 ≤ C.d)
    {S : ℕ → Prop} (hodd_pull : ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → S (axbOddStep C.a C.bPlus m) → S m)
    {u : ℕ} (hu1 : 1 ≤ u) (hu : u < C.Mprev)
    {x y : ℝ} (hy_bound : if C.bPlus then 2 * y ≤ (C.a : ℝ) * x else 2 * y + 1 ≤ (C.a : ℝ) * x) :
    predModCount S C.M (C.oddTarget u) y ≤
      ∑ j : Fin C.a, predOddModCount S C.M (u + j.1 * C.Mprev) x := by
  have hMpos : 0 < C.M := axb_M_pos C ha5
  have hMprev_pos : 0 < C.Mprev := Nat.pow_pos (by omega : 0 < C.a)
  have hMeq : C.a * C.Mprev = C.M := axb_M_eq C hd2
  have hinv := axb_two_mul_inv2_mod C ha5 ha_odd hd2
  let T := (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % C.M = C.oddTarget u ∧ S n)
  let F : Fin C.a → Finset ℕ := fun j =>
    (Finset.Icc 1 ⌊x⌋₊).filter (fun m => m % C.M = u + j.1 * C.Mprev ∧ m % 2 = 1 ∧ S m)
  change T.card ≤ ∑ j : Fin C.a, (F j).card
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.a))) F := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [F, Finset.mem_filter] at hm1 hm2
    have heq : j₁.1 * C.Mprev = j₂.1 * C.Mprev := by omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hMprev_pos heq))
  rw [← Finset.card_biUnion hdisj]
  have h2n_mod : ∀ n : ℕ, n % C.M = C.oddTarget u →
      (2 * n) % C.M = if C.bPlus then C.a * u + 1 else C.a * u - 1 := by
    intro n hmod
    have hlt_plus : C.a * u + 1 < C.M := by
      have : C.a * u + C.a ≤ C.a * C.Mprev := by nlinarith
      omega
    have hlt_minus : C.a * u - 1 < C.M := by
      have : C.a * u ≤ C.a * C.Mprev := Nat.mul_le_mul_left C.a hu.le
      omega
    have hau5 : 5 ≤ C.a * u := by nlinarith
    calc (2 * n) % C.M = (2 * (n % C.M)) % C.M := (Nat.mul_mod_mod 2 n C.M).symm
      _ = (2 * C.oddTarget u) % C.M := by rw [hmod]
      _ = if C.bPlus then C.a * u + 1 else C.a * u - 1 := by
        unfold AxbKrasikovCert.oddTarget
        cases hbp : C.bPlus
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc (2 * (((C.a * u + (C.M - 1)) * ((C.M + 1) / 2)) % C.M)) % C.M
              = ((2 * ((C.M + 1) / 2)) * (C.a * u + (C.M - 1))) % C.M := by
                  rw [Nat.mul_mod_mod]; congr 1; ring
            _ = (((2 * ((C.M + 1) / 2)) % C.M) * (C.a * u + (C.M - 1))) % C.M :=
                  (Nat.mod_mul_mod _ _ C.M).symm
            _ = (C.a * u + (C.M - 1)) % C.M := by rw [hinv, one_mul]
            _ = (C.M + (C.a * u - 1)) % C.M := by congr 1; omega
            _ = (C.a * u - 1) % C.M := Nat.add_mod_left C.M _
            _ = C.a * u - 1 := Nat.mod_eq_of_lt hlt_minus
        · simp only [↓reduceIte]
          calc (2 * (((C.a * u + 1) * ((C.M + 1) / 2)) % C.M)) % C.M
              = ((2 * ((C.M + 1) / 2)) * (C.a * u + 1)) % C.M := by
                  rw [Nat.mul_mod_mod]; congr 1; ring
            _ = (((2 * ((C.M + 1) / 2)) % C.M) * (C.a * u + 1)) % C.M :=
                  (Nat.mod_mul_mod _ _ C.M).symm
            _ = (C.a * u + 1) % C.M := by rw [hinv, one_mul]
            _ = C.a * u + 1 := Nat.mod_eq_of_lt hlt_plus
  have hadvd : C.a ∣ C.M := ⟨C.Mprev, hMeq.symm⟩
  let g : ℕ → ℕ := fun n => if C.bPlus then (2 * n - 1) / C.a else (2 * n + 1) / C.a
  have hg_spec : ∀ n, 1 ≤ n → n % C.M = C.oddTarget u →
      if C.bPlus then C.a * g n + 1 = 2 * n else C.a * g n - 1 = 2 * n := by
    intro n hn1 hmod
    have h2n := h2n_mod n hmod
    have hau5 : 5 ≤ C.a * u := by nlinarith
    have h1 := congrArg (· % C.a) h2n
    rw [Nat.mod_mod_of_dvd _ hadvd] at h1
    cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · have hmod_a : (2 * n + 1) % C.a = 0 := by
        rw [Nat.add_mod, h1, ← Nat.add_mod, Nat.sub_add_cancel (by omega : 1 ≤ C.a * u),
          Nat.mul_mod_right]
      have hmul : C.a * g n = 2 * n + 1 := by
        dsimp only [g]; rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_a)
      omega
    · have hmod_1 : (2 * n) % C.a = 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.a)]
      have hdvd1 : C.a ∣ 2 * n - 1 := ⟨2 * n / C.a, by
        have hq := Nat.div_add_mod (2 * n) C.a; omega⟩
      have hmul : C.a * g n = 2 * n - 1 := by
        dsimp only [g]; rw [hbp]; simp only [↓reduceIte]
        exact Nat.mul_div_cancel' hdvd1
      omega
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro n hn
    rw [Finset.mem_coe] at hn ⊢
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnfl⟩, hmod, hSn⟩
    have h2n := h2n_mod n hmod
    have hm_eq := hg_spec n hn1 hmod
    have hm_ge1 : 1 ≤ g n := by
      cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hm_eq
      · have : 1 ≤ C.a * g n := by omega
        by_contra h0; have hg0 : g n = 0 := by omega
        rw [hg0, mul_zero] at this; omega
      · by_contra h0; have hg0 : g n = 0 := by omega
        rw [hg0, mul_zero, zero_add] at hm_eq; omega
    have hm_odd : g n % 2 = 1 := by
      cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hm_eq
      · have h1 : (C.a * g n) % 2 = 1 := by omega
        rw [Nat.mul_mod, ha_odd, one_mul, Nat.mod_mod] at h1; exact h1
      · have h1 : (C.a * g n) % 2 = 1 := by omega
        rw [Nat.mul_mod, ha_odd, one_mul, Nat.mod_mod] at h1; exact h1
    have hm_img : axbOddStep C.a C.bPlus (g n) = n := by
      unfold axbOddStep
      cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hm_eq ⊢ <;> omega
    have hSm : S (g n) := hodd_pull (g n) hm_ge1 hm_odd (hm_img.symm ▸ hSn)
    have hy_nn : 0 ≤ y := by
      by_contra hneg; have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hx_nn : 0 ≤ x := by
      have hy_bnd := hy_bound
      cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hy_bnd
      · have : 0 ≤ (C.a : ℝ) * x := by linarith
        nlinarith [show (0 : ℝ) < (C.a : ℝ) by exact_mod_cast (by omega : 0 < C.a)]
      · have : 0 ≤ (C.a : ℝ) * x := by linarith
        nlinarith [show (0 : ℝ) < (C.a : ℝ) by exact_mod_cast (by omega : 0 < C.a)]
    have hm_fl : g n ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h1 : (n : ℝ) ≤ y := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le hy_nn)
      have ha_pos : (0 : ℝ) < (C.a : ℝ) := by exact_mod_cast (by omega : 0 < C.a)
      cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hm_eq hy_bound
      · have h2' : (C.a : ℝ) * ((g n : ℕ) : ℝ) - 1 = 2 * (n : ℝ) := by
          have : C.a * g n = 2 * n + 1 := by omega
          have hR : (C.a : ℝ) * ((g n : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast this
          linarith
        nlinarith
      · have h2' : (C.a : ℝ) * ((g n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hm_eq
        nlinarith
    have hm_mod_prev : g n % C.Mprev = u := by
      have hM1 : 1 < C.M := by
        unfold AxbKrasikovCert.M
        exact Nat.one_lt_pow (by omega : C.d ≠ 0) (by omega)
      have h_mod_M : (C.a * g n) % C.M = C.a * u := by
        have hlt_au1 : C.a * u + 1 < C.M := by
          have h1 : C.a * (u + 1) ≤ C.a * C.Mprev := Nat.mul_le_mul_left C.a hu
          rw [mul_add, mul_one, hMeq] at h1; omega
        cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hm_eq h2n
        · have h1 : C.a * g n = 2 * n + 1 := by omega
          have h2' : (2 * n) % C.M = C.a * u - 1 := h2n
          have hsum : (2 * n + 1) % C.M = ((2 * n) % C.M + 1) % C.M := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hM1]
          rw [h1, hsum, h2', Nat.sub_add_cancel (Nat.mul_pos (by omega) hu1),
            Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hlt_au1)]
        · have h1 : (C.a * g n + 1) % C.M = C.a * u + 1 := by rw [hm_eq, h2n]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hM1] at h1
          by_cases htop : (C.a * g n) % C.M + 1 < C.M
          · rw [Nat.mod_eq_of_lt htop] at h1; omega
          · have hltm := Nat.mod_lt (C.a * g n) hMpos
            have heq' : (C.a * g n) % C.M + 1 = C.M := by omega
            rw [heq', Nat.mod_self] at h1; omega
      have hmul_mod : C.a * (g n % C.Mprev) = (C.a * g n) % C.M := by
        rw [← hMeq, Nat.mul_mod_mul_left]
      have hca : C.a * (g n % C.Mprev) = C.a * u := by rw [hmul_mod, h_mod_M]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < C.a) hca
    let j : Fin C.a := ⟨(g n % C.M) / C.Mprev,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hMeq]; exact Nat.mod_lt _ hMpos)⟩
    have hm_mod_M : g n % C.M = u + j.1 * C.Mprev := by
      have hdiv_mod := (Nat.mod_add_div (g n % C.M) C.Mprev).symm
      rw [Nat.mod_mod_of_dvd _ ⟨C.a, by rw [← hMeq, mul_comm]⟩, hm_mod_prev] at hdiv_mod
      dsimp only [j]; linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_ge1, hm_fl⟩, hm_mod_M, hm_odd, hSm⟩⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    rw [Finset.mem_coe] at hn₁ hn₂
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hm_eq1 := hg_spec n₁ hn₁.1.1 hn₁.2.1
    have hm_eq2 := hg_spec n₂ hn₂.1.1 hn₂.2.1
    rw [hEq] at hm_eq1
    cases hbp : C.bPlus <;> simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hm_eq1 hm_eq2 <;> omega

private structure AxbValidSpec (C : AxbKrasikovCert) : Prop where
  ha5 : 5 ≤ C.a
  ha_odd : C.a % 2 = 1
  hd2 : 2 ≤ C.d
  hq : 0 < C.q
  hda : 0 < C.da
  hgn : 0 < C.gn
  hgd : C.gn < C.gd
  hWlhs : 0 < C.W_lhs
  hpden : 0 < C.p_den
  hrwit1 : 0 < C.r_wit
  hrwitM : C.r_wit < C.M
  hrwitW : 0 < C.w C.r_wit
  hw0 : C.w 0 = 0
  hrho_da : 2 ^ C.da * 2 ^ C.q < C.a ^ C.q
  hW2 : C.W_2 ^ C.gd * 2 ^ C.gn ≤ C.W_lhs ^ C.gd
  hWda : C.W_da ^ C.p_den ≤ 2 ^ C.p_num * C.W_lhs ^ C.p_den
  hp_exp : C.p_num * C.q * C.gd ≤ C.p_den * C.da * C.gn
  hcdom : ∀ u < C.Mprev, C.inCDom u = true →
    0 < u ∧ C.oddTarget u < C.M ∧ 0 < C.w (C.oddTarget u) ∧ C.preCDom (C.oddTarget u) = some u
  hpre : ∀ r < C.M, ∀ u, C.preCDom r = some u → u < C.Mprev ∧ C.inCDom u = true ∧ C.oddTarget u = r
  hmargin : ∀ r < C.M, 0 < C.w r →
    C.W_lhs * C.w r < C.W_2 * C.w ((2 * r) % C.M) + C.W_da * C.oddW r
  hb0 : C.bPlus = true → ∀ r < C.M, 0 < C.oddW r → C.a / 2 < r

private theorem AxbKrasikovCert.toValidSpec {C : AxbKrasikovCert} (hV : C.validBool = true) :
    AxbValidSpec C := by
  have hVb := hV
  unfold AxbKrasikovCert.validBool at hVb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hVb
  rcases hVb with ⟨ha5, ha_odd, hd2, hq, hda, hgn, hgd, hWlhs, hpden, hrwit1, hrwitM, hrwitW,
    _, hw0, hrho_da, hW2, hWda, hp_exp, _, hcdom, hpre, hm, hb0⟩
  refine ⟨ha5, ha_odd, hd2, hq, hda, hgn, hgd, hWlhs, hpden, hrwit1, hrwitM, hrwitW, hw0,
    hrho_da, hW2, hWda, hp_exp, fun u hu hcu => ?_, fun r hr u hu => ?_, fun r hr hwr => ?_,
    fun hbp r hr hod => ?_⟩
  · have hcu' := hcdom u hu
    rw [hcu] at hcu'
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcu'
    rcases hcu' with ⟨hu0, hot, hwot, hmatch⟩
    refine ⟨hu0, hot, hwot, ?_⟩
    cases hpc : C.preCDom (C.oddTarget u) with
    | none => rw [hpc] at hmatch; simp at hmatch
    | some u' =>
      rw [hpc] at hmatch
      simp only [decide_eq_true_eq] at hmatch
      subst hmatch; rfl
  · have hpre' := hpre r hr
    rw [hu] at hpre'
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hpre'
  · have hm' := hm r hr
    simpa [hwr] using hm'
  · rw [hbp] at hb0
    simp only [↓reduceIte, List.all_eq_true, List.mem_range] at hb0
    have hb0' := hb0 r hr
    simpa [hod] using hb0'

private theorem pred_one_step_weighted_ineq {C : AxbKrasikovCert} (hV : C.validBool = true)
    {S : ℕ → Prop} (hS : AxbBackwardClosed C.a C.bPlus S)
    {x y : ℝ} (hy_bound : if C.bPlus then 2 * y ≤ (C.a : ℝ) * x else 2 * y + 1 ≤ (C.a : ℝ) * x) :
    (∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) * (predModCount S C.M r (x / 2) : ℝ)) +
    (∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) * (predModCount S C.M r y : ℝ)) ≤
    ∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predModCount S C.M r x : ℝ) := by
  have hSpec := AxbKrasikovCert.toValidSpec hV
  have ha5 := hSpec.ha5
  have ha_odd := hSpec.ha_odd
  have hd2 := hSpec.hd2
  have hcdom := hSpec.hcdom
  have hpre := hSpec.hpre
  have hMeq : C.a * C.Mprev = C.M := axb_M_eq C hd2
  have hsplit :
      ∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predModCount S C.M r x : ℝ) =
      (∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predEvenModCount S C.M r x : ℝ)) +
      (∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predOddModCount S C.M r x : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := predModCount_eq_even_add_odd S C.M r x
    have hR : (predModCount S C.M r x : ℝ) =
        (predEvenModCount S C.M r x : ℝ) + (predOddModCount S C.M r x : ℝ) := by
      exact_mod_cast this
    rw [hR]; ring
  have heven_eq :
      ∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predEvenModCount S C.M r x : ℝ) =
      ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) * (predModCount S C.M r (x / 2) : ℝ) := by
    symm
    refine Finset.sum_bij (fun r _ => (2 * r) % C.M) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (axb_M_pos C ha5))
    · intro r₁ hr₁ r₂ hr₂ hEq
      exact axb_mul2_inj C ha5 ha_odd hd2 (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hEq
    · intro s hs
      have hs_lt : s < C.M := Finset.mem_range.mp hs
      let inv2 := (C.M + 1) / 2
      have hinv := axb_two_mul_inv2_mod C ha5 ha_odd hd2
      refine ⟨(inv2 * s) % C.M, Finset.mem_range.mpr (Nat.mod_lt _ (axb_M_pos C ha5)), ?_⟩
      calc (2 * ((inv2 * s) % C.M)) % C.M
          = (2 * (inv2 * s)) % C.M := Nat.mul_mod_mod 2 _ C.M
        _ = ((2 * inv2) % C.M * s) % C.M := by
            rw [← mul_assoc]; exact (Nat.mod_mul_mod (2 * inv2) s C.M).symm
        _ = s := by rw [hinv, one_mul, Nat.mod_eq_of_lt hs_lt]
    · intro r hr
      rw [axb_predEvenModCount_eq_inv2 ha5 ha_odd hd2 hS.even_iff (Finset.mem_range.mp hr) x]
  let CD := (Finset.range C.Mprev).filter (fun u => C.inCDom u = true)
  have hodd_step1 :
      ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) * (predModCount S C.M r y : ℝ) =
      ∑ u ∈ CD, (C.fiberMin u : ℝ) * (predModCount S C.M (C.oddTarget u) y : ℝ) := by
    let D := (Finset.range C.M).filter (fun r => C.preCDom r ≠ none)
    have hsumD :
        ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) * (predModCount S C.M r y : ℝ) =
        ∑ r ∈ D, (C.oddW r : ℝ) * (predModCount S C.M r y : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hrD
      simp only [Finset.mem_filter, not_and, not_not] at hrD
      have hnone : C.preCDom r = none := hrD hr
      simp [AxbKrasikovCert.oddW, hnone]
    rw [hsumD]
    symm
    refine Finset.sum_bij (fun u _ => C.oddTarget u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hc := hcdom u (Finset.mem_range.mp hu'.1) hu'.2
      simp only [D, Finset.mem_filter, Finset.mem_range]
      refine ⟨hc.2.1, ?_⟩
      rw [hc.2.2.2]
      exact Option.some_ne_none u
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁' := Finset.mem_filter.mp hu₁
      have hu₂' := Finset.mem_filter.mp hu₂
      have hc₁ := (hcdom u₁ (Finset.mem_range.mp hu₁'.1) hu₁'.2).2.2.2
      have hc₂ := (hcdom u₂ (Finset.mem_range.mp hu₂'.1) hu₂'.2).2.2.2
      rw [hEq, hc₂] at hc₁
      exact (Option.some.inj hc₁).symm
    · intro r hr
      simp only [D, Finset.mem_filter, Finset.mem_range] at hr
      rcases Option.ne_none_iff_exists'.mp hr.2 with ⟨u, hu_eq⟩
      have hp := hpre r hr.1 u hu_eq
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩, hp.2.2⟩
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hc := (hcdom u (Finset.mem_range.mp hu'.1) hu'.2).2.2.2
      simp only [AxbKrasikovCert.oddW, hc]
  have hodd_step2 :
      ∑ u ∈ CD, (C.fiberMin u : ℝ) * (predModCount S C.M (C.oddTarget u) y : ℝ) ≤
      ∑ u ∈ CD, ∑ j : Fin C.a,
        (C.w (u + j.1 * C.Mprev) : ℝ) * (predOddModCount S C.M (u + j.1 * C.Mprev) x : ℝ) := by
    apply Finset.sum_le_sum
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hu1 := (hcdom u (Finset.mem_range.mp hu'.1) hu'.2).1
    have hpull := axb_odd_fiber_pullback ha5 ha_odd hd2 hS.odd_pull hu1 (Finset.mem_range.mp hu'.1) hy_bound
    calc (C.fiberMin u : ℝ) * (predModCount S C.M (C.oddTarget u) y : ℝ)
        ≤ (C.fiberMin u : ℝ) * ∑ j : Fin C.a, (predOddModCount S C.M (u + j.1 * C.Mprev) x : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hpull) (Nat.cast_nonneg _)
      _ = ∑ j : Fin C.a, (C.fiberMin u : ℝ) * (predOddModCount S C.M (u + j.1 * C.Mprev) x : ℝ) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin C.a, (C.w (u + j.1 * C.Mprev) : ℝ) * (predOddModCount S C.M (u + j.1 * C.Mprev) x : ℝ) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast axb_fiberMin_le j.isLt) (Nat.cast_nonneg _)
  have hodd_step3 :
      ∑ u ∈ CD, ∑ j : Fin C.a,
        (C.w (u + j.1 * C.Mprev) : ℝ) * (predOddModCount S C.M (u + j.1 * C.Mprev) x : ℝ) ≤
      ∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predOddModCount S C.M r x : ℝ) := by
    let phi : CD × Fin C.a → ℕ := fun p => p.1.1 + p.2.1 * C.Mprev
    have hCD_lt : ∀ p ∈ (Finset.univ : Finset (CD × Fin C.a)), phi p ∈ Finset.range C.M := by
      intro p _
      have hu : p.1.1 < C.Mprev := Finset.mem_range.mp (Finset.mem_filter.mp p.1.2).1
      have hj : p.2.1 < C.a := p.2.isLt
      simp only [phi, Finset.mem_range]
      nlinarith
    have hphi_inj : Set.InjOn phi (Finset.univ : Finset (CD × Fin C.a)) := by
      intro p₁ _ p₂ _ hEq
      have hu₁ : p₁.1.1 < C.Mprev := Finset.mem_range.mp (Finset.mem_filter.mp p₁.1.2).1
      have hu₂ : p₂.1.1 < C.Mprev := Finset.mem_range.mp (Finset.mem_filter.mp p₂.1.2).1
      have hMprev_pos : 0 < C.Mprev := Nat.pow_pos (by omega : 0 < C.a)
      have hmod1 : phi p₁ % C.Mprev = p₁.1.1 := by
        dsimp only [phi]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₁]
      have hmod2 : phi p₂ % C.Mprev = p₂.1.1 := by
        dsimp only [phi]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₂]
      have hdiv1 : phi p₁ / C.Mprev = p₁.2.1 := by
        dsimp only [phi]
        rw [add_comm, mul_comm p₁.2.1 C.Mprev, Nat.mul_add_div hMprev_pos, Nat.div_eq_of_lt hu₁, add_zero]
      have hdiv2 : phi p₂ / C.Mprev = p₂.2.1 := by
        dsimp only [phi]
        rw [add_comm, mul_comm p₂.2.1 C.Mprev, Nat.mul_add_div hMprev_pos, Nat.div_eq_of_lt hu₂, add_zero]
      have hu_eq : p₁.1.1 = p₂.1.1 := by rw [← hmod1, ← hmod2, hEq]
      have hj_eq : p₁.2.1 = p₂.2.1 := by rw [← hdiv1, ← hdiv2, hEq]
      ext <;> simp [hu_eq, hj_eq]
    have hprod_eq :
        ∑ u ∈ CD, ∑ j : Fin C.a,
          (C.w (u + j.1 * C.Mprev) : ℝ) * (predOddModCount S C.M (u + j.1 * C.Mprev) x : ℝ) =
        ∑ r ∈ (Finset.univ : Finset (CD × Fin C.a)).image phi,
          (C.w r : ℝ) * (predOddModCount S C.M r x : ℝ) := by
      rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ hEq => hphi_inj hp₁ hp₂ hEq)]
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_coe_sort CD]
    rw [hprod_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
      exact hCD_lt p hp
    · intro _ _ _; positivity
  linarith

/-- Real base step `ρ = 2^(1/q)`, γ exponent `gn/gd`, and real boundary / weight comparisons. -/
private lemma axb_rho_bounds {C : AxbKrasikovCert} (hS : AxbValidSpec C) :
    let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
    let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
    (1 : ℝ) ≤ ρ ∧ ρ ≤ 2 ∧
    (∀ u : ℕ, ρ ^ u = (2 : ℝ) ^ ((u : ℝ) / (C.q : ℝ))) ∧
    ρ ^ C.da < (C.a : ℝ) / 2 ∧
    (C.W_2 : ℝ) / (C.W_lhs : ℝ) ≤ ρ ^ (-((C.q : ℕ) : ℝ) * γ) ∧
    (C.W_da : ℝ) / (C.W_lhs : ℝ) ≤ ρ ^ (((C.da : ℕ) : ℝ) * γ) := by
  intro ρ γ
  have hq0 : (0 : ℝ) < (C.q : ℝ) := by exact_mod_cast hS.hq
  have hgd0 : (0 : ℝ) < (C.gd : ℝ) := by exact_mod_cast Nat.lt_trans hS.hgn hS.hgd
  have hWlhs0 : (0 : ℝ) < (C.W_lhs : ℝ) := by exact_mod_cast hS.hWlhs
  have hpden0 : C.p_den ≠ 0 := hS.hpden.ne'
  have hgd_ne : C.gd ≠ 0 := (Nat.lt_trans hS.hgn hS.hgd).ne'
  have hρ_ge1 : (1 : ℝ) ≤ ρ := Real.one_le_rpow (by norm_num) (by positivity)
  have hρ_le2 : ρ ≤ 2 := by
    calc ρ = (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ)) := rfl
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ (by exact_mod_cast hS.hq) hq0.le)
      _ = 2 := Real.rpow_one 2
  have hρ_pow : ∀ u : ℕ, ρ ^ u = (2 : ℝ) ^ ((u : ℝ) / (C.q : ℝ)) := by
    intro u; dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, inv_mul_eq_div]
  have hρ_da : ρ ^ C.da < (C.a : ℝ) / 2 := by
    rw [hρ_pow]
    have hnatR : (2 : ℝ) ^ C.da * (2 : ℝ) ^ C.q < (C.a : ℝ) ^ C.q := by exact_mod_cast hS.hrho_da
    have hpow : ((2 : ℝ) ^ ((C.da : ℝ) / (C.q : ℝ))) ^ C.q < ((C.a : ℝ) / 2) ^ C.q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((C.da : ℝ) / (C.q : ℝ))) C.q,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast,
        div_pow]
      rw [lt_div_iff₀ (by positivity)]
      exact hnatR
    by_contra hge
    have hle : ((C.a : ℝ) / 2) ^ C.q ≤ ((2 : ℝ) ^ ((C.da : ℝ) / (C.q : ℝ))) ^ C.q :=
      pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) C.q
    linarith
  have hW2 : (C.W_2 : ℝ) / (C.W_lhs : ℝ) ≤ ρ ^ (-((C.q : ℕ) : ℝ) * γ) := by
    have hneg : ρ ^ (-((C.q : ℕ) : ℝ) * γ) = (2 : ℝ) ^ (-γ) := by
      dsimp only [ρ]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; field_simp [hq0.ne']
    rw [hneg]
    have hpow : ((C.W_2 : ℝ) / (C.W_lhs : ℝ)) ^ C.gd ≤ ((2 : ℝ) ^ (-γ)) ^ C.gd := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) C.gd, ← Real.rpow_mul (by norm_num)]
      have hexp : -γ * (C.gd : ℝ) = -((C.gn : ℕ) : ℝ) := by
        dsimp only [γ]; field_simp [hgd0.ne']
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hS.hW2
    exact le_of_pow_le_pow_left₀ hgd_ne (by positivity) hpow
  have hWda : (C.W_da : ℝ) / (C.W_lhs : ℝ) ≤ ρ ^ (((C.da : ℕ) : ℝ) * γ) := by
    have hpos_da : ρ ^ (((C.da : ℕ) : ℝ) * γ) = (2 : ℝ) ^ ((C.da : ℝ) * γ / (C.q : ℝ)) := by
      dsimp only [ρ]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hpos_da]
    have hp_le : (C.p_num : ℝ) / (C.p_den : ℝ) ≤ (C.da : ℝ) * γ / (C.q : ℝ) := by
      dsimp only [γ]
      have hpden0R : (0 : ℝ) < (C.p_den : ℝ) := by exact_mod_cast hS.hpden
      rw [mul_div_assoc', div_div, div_le_div_iff₀ hpden0R (mul_pos hgd0 hq0)]
      have hnatR : (C.p_num : ℝ) * (C.q : ℝ) * (C.gd : ℝ) ≤
          (C.p_den : ℝ) * (C.da : ℝ) * (C.gn : ℝ) := by exact_mod_cast hS.hp_exp
      calc (C.p_num : ℝ) * ((C.gd : ℝ) * (C.q : ℝ))
          = (C.p_num : ℝ) * (C.q : ℝ) * (C.gd : ℝ) := by ring
        _ ≤ (C.p_den : ℝ) * (C.da : ℝ) * (C.gn : ℝ) := hnatR
        _ = (C.da : ℝ) * (C.gn : ℝ) * (C.p_den : ℝ) := by ring
    have hpow_p : ((C.W_da : ℝ) / (C.W_lhs : ℝ)) ^ C.p_den ≤ ((2 : ℝ) ^ ((C.p_num : ℝ) / (C.p_den : ℝ))) ^ C.p_den := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((C.p_num : ℝ) / (C.p_den : ℝ))) C.p_den,
        ← Real.rpow_mul (by norm_num)]
      have hpden0R : (0 : ℝ) < (C.p_den : ℝ) := by exact_mod_cast hS.hpden
      rw [div_mul_cancel₀ _ hpden0R.ne', Real.rpow_natCast, div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast hS.hWda
    have h1 := le_of_pow_le_pow_left₀ hpden0 (by positivity) hpow_p
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_le)
  exact ⟨hρ_ge1, hρ_le2, hρ_pow, hρ_da, hW2, hWda⟩

/-- **Generic `AxbKrasikovCert` Discrete Mellin Telescoping Inequality**:
for ANY valid `C`, ANY backward-closed `S`, any `t_min` satisfying the cutoff bound, and any `N ≥ t_min`,
the margin-weighted `ρ^{-γ u}` trajectory sum on `[t_min, N]` is bounded above by `TOP(N) + B_0(t_min)`.
In particular, when `C.bPlus = true` and `t_min = 0`, **`B_0 = 0` IDENTICALLY**! -/
theorem axb_mellin_upper {C : AxbKrasikovCert} (hV : C.validBool = true)
    {S : ℕ → Prop} (hS : AxbBackwardClosed C.a C.bPlus S)
    (t_min : ℕ) (ht_min : C.bPlus = true ∨ C.q ≤ t_min)
    (hcut : ∀ t : ℕ, t_min ≤ t →
      let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
      if C.bPlus then 2 * ρ ^ (t + C.da) ≤ (C.a : ℝ) * ρ ^ t
      else 2 * ρ ^ (t + C.da) + 1 ≤ (C.a : ℝ) * ρ ^ t)
    {N : ℕ} (hN : t_min ≤ N) :
    let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
    let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
    let marg : ℕ → ℝ := fun r =>
      (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
      (C.W_lhs : ℝ) * (C.w r : ℝ)
    let A : ℕ → ℝ := fun r =>
      ∑ u ∈ Finset.Icc t_min N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
    let TOP : ℝ := (C.W_2 : ℝ) * ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
      ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
    let B0 : ℝ := (C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
      ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
    ∑ r ∈ Finset.range C.M, marg r * A r ≤ TOP + B0 := by
  intro ρ γ marg A TOP B0
  have hSpec := C.toValidSpec hV
  have hrb := axb_rho_bounds hSpec
  have hρ_pos : 0 < ρ := by positivity
  have hWlhs_pos : (0 : ℝ) < (C.W_lhs : ℝ) := by exact_mod_cast hSpec.hWlhs
  -- Sum the 1-step inequality over `t ∈ [t_min, N]` weighted by `W_lhs * ρ^(-t * γ)`:
  have h1step_sum :
      ∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ((∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
              (predModCount S C.M r (ρ ^ t / 2) : ℝ)) +
           (∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
              (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ))) ≤
      ∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predModCount S C.M r (ρ ^ t) : ℝ) := by
    apply Finset.sum_le_sum
    intro t ht
    have htm : t_min ≤ t := (Finset.mem_Icc.mp ht).1
    exact mul_le_mul_of_nonneg_left (pred_one_step_weighted_ineq hV hS (hcut t htm)) (by positivity)
  -- Swap `t` and `r` sums on RHS:
  have hrhs_swap :
      (∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (C.w r : ℝ) * (predModCount S C.M r (ρ ^ t) : ℝ)) =
      ∑ r ∈ Finset.range C.M, ((C.W_lhs : ℝ) * (C.w r : ℝ)) * A r := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [A]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  -- Lower bound the even shifted sum by `C.W_2 * w((2*r)%M) * (A r - top_u)`:
  have h_even_lb :
      ∑ r ∈ Finset.range C.M,
        (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
          (A r - ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) ≤
      ∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    have hrew_t :
        ∑ t ∈ Finset.Icc t_min N,
          ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
            ((C.w ((2 * r) % C.M) : ℝ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ)) =
        (C.W_lhs : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
          ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew_t]
    by_cases hNmax : max t_min C.q ≤ N
    · have hNC : C.q ≤ N := le_trans (le_max_right _ _) hNmax
      have hdrop_tq :
          ∑ t ∈ Finset.Icc (max t_min C.q) N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) ≤
          ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; exact ⟨le_trans (le_max_left _ _) ht.1, ht.2⟩
        · intro _ _ _; positivity
      have hshift_eq :
          ∑ t ∈ Finset.Icc (max t_min C.q) N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) =
          ρ ^ (-((C.q : ℕ) : ℝ) * γ) *
            ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
              ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t - C.q) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro t₁ ht₁ t₂ ht₂ hEq; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
        · intro u hu; simp only [Finset.mem_Icc] at hu
          have hqm : C.q ≤ max t_min C.q := le_max_right _ _
          refine ⟨u + C.q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          have hqt : C.q ≤ t := le_trans (le_max_right _ _) (Finset.mem_Icc.mp ht).1
          have hdiv2 : ρ ^ t / 2 = ρ ^ (t - C.q) := by
            have hqpow : ρ ^ C.q = 2 := by
              rw [hrb.2.2.1 C.q, div_self (by exact_mod_cast hSpec.hq.ne'), Real.rpow_one]
            have hmul : ρ ^ t = ρ ^ (t - C.q) * ρ ^ C.q := by
              rw [← pow_add, Nat.sub_add_cancel hqt]
            rw [hmul, hqpow]; ring
          have hexp : ρ ^ (-(t : ℝ) * γ) = ρ ^ (-((C.q : ℕ) : ℝ) * γ) * ρ ^ (-((t - C.q : ℕ) : ℝ) * γ) := by
            rw [← Real.rpow_add hρ_pos]
            congr 1
            rw [Nat.cast_sub hqt]
            ring
          rw [hdiv2, hexp]; ring
      have hsplit_u :
          A r - ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
          ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
        dsimp only [A]
        have hlo_le : max t_min C.q - C.q ≤ t_min := by
          rcases ht_min with hbp | hqt
          · by_cases hlt : t_min ≤ C.q
            · rw [max_eq_right hlt, Nat.sub_self]; exact Nat.zero_le _
            · rw [max_eq_left (le_of_not_ge hlt)]; omega
          · rw [max_eq_left hqt]; omega
        have hpartA :
            A r ≤ (∑ u ∈ Finset.Icc t_min (N - C.q), ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) +
              (∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) := by
          dsimp only [A]
          have hsub_u : Finset.Icc t_min N ⊆ Finset.Icc t_min (N - C.q) ∪ Finset.Icc (N + 1 - C.q) N := by
            intro u hu; simp only [Finset.mem_Icc, Finset.mem_union] at hu ⊢; omega
          have hdisj_u : Disjoint (Finset.Icc t_min (N - C.q)) (Finset.Icc (N + 1 - C.q) N) := by
            rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [Finset.mem_Icc] at hu1 hu2; omega
          rw [← Finset.sum_union hdisj_u]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity)
        have hsub_t0 : Finset.Icc t_min (N - C.q) ⊆ Finset.Icc (max t_min C.q - C.q) (N - C.q) := by
          intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
        have hle_t0 :
            ∑ u ∈ Finset.Icc t_min (N - C.q), ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
            ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
              ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_t0 (fun _ _ _ => by positivity)
        linarith
      have hW2_mul : (C.W_2 : ℝ) ≤ (C.W_lhs : ℝ) * ρ ^ (-((C.q : ℕ) : ℝ) * γ) := by
        have hdiv := hrb.2.2.2.2.1
        rw [div_le_iff₀ hWlhs_pos] at hdiv
        linarith
      have hpos_sum_u : 0 ≤ ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
              (A r - ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ))
          ≤ (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
              ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
                ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
            mul_le_mul_of_nonneg_left hsplit_u (by positivity)
        _ ≤ ((C.W_lhs : ℝ) * ρ ^ (-((C.q : ℕ) : ℝ) * γ)) * (C.w ((2 * r) % C.M) : ℝ) *
              ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
                ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
            have hw_nn : 0 ≤ (C.w ((2 * r) % C.M) : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW2_mul hw_nn) hpos_sum_u
        _ = (C.W_lhs : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
              (ρ ^ (-((C.q : ℕ) : ℝ) * γ) *
                ∑ u ∈ Finset.Icc (max t_min C.q - C.q) (N - C.q),
                  ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) := by ring
        _ = (C.W_lhs : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
              ∑ t ∈ Finset.Icc (max t_min C.q) N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) := by
            rw [← hshift_eq]
        _ ≤ (C.W_lhs : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
              ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) :=
            mul_le_mul_of_nonneg_left hdrop_tq (by positivity)
    · have hNC : N < C.q := by omega
      have hsub_empty : Finset.Icc t_min N ⊆ Finset.Icc (N + 1 - C.q) N := by
        intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      have hle_top : A r ≤ ∑ u ∈ Finset.Icc (N + 1 - C.q) N,
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
        dsimp only [A]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_empty (fun _ _ _ => by positivity)
      have hlhs_le0 : (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
          (A r - ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle_top)
      have hrhs_ge0 : 0 ≤ (C.W_lhs : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
          ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      exact le_trans hlhs_le0 hrhs_ge0
  -- Lower bound the odd shifted sum by `C.W_da * oddW r * (A r - B0_r)`:
  have h_odd_lb :
      ∑ r ∈ Finset.range C.M,
        (C.W_da : ℝ) * (C.oddW r : ℝ) *
          (A r - ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) ≤
      ∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) * (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    have hrew_t :
        ∑ t ∈ Finset.Icc t_min N,
          ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
            ((C.oddW r : ℝ) * (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ)) =
        (C.W_lhs : ℝ) * (C.oddW r : ℝ) *
          ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew_t]
    have hshift_eq :
        ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ) =
        ρ ^ (((C.da : ℕ) : ℝ) * γ) *
          ∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t + C.da) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ _ t₂ _ hEq; omega
      · intro u hu; simp only [Finset.mem_Icc] at hu
        exact ⟨u - C.da, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _
        have hexp : ρ ^ (-(t : ℝ) * γ) =
            ρ ^ (((C.da : ℕ) : ℝ) * γ) * ρ ^ (-((t + C.da : ℕ) : ℝ) * γ) := by
          rw [← Real.rpow_add hρ_pos]
          congr 1; push_cast; ring
        rw [hexp]; ring
    have hsplit_u :
        A r - ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
        ∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
      have hsub_u : Finset.Icc t_min N ⊆
          Finset.Icc t_min (min (t_min + C.da - 1) N) ∪ Finset.Icc (t_min + C.da) (N + C.da) := by
        intro u hu; simp only [Finset.mem_Icc, Finset.mem_union] at hu ⊢; omega
      have hdisj_u : Disjoint (Finset.Icc t_min (min (t_min + C.da - 1) N))
          (Finset.Icc (t_min + C.da) (N + C.da)) := by
        have hda1 : 1 ≤ C.da := hSpec.hda
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_Icc] at hu1 hu2; omega
      have hle_sum : A r ≤
          (∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) +
          (∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) := by
        dsimp only [A]
        rw [← Finset.sum_union hdisj_u]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity)
      linarith
    have hWda_mul : (C.W_da : ℝ) ≤ (C.W_lhs : ℝ) * ρ ^ (((C.da : ℕ) : ℝ) * γ) := by
      have hdiv := hrb.2.2.2.2.2
      rw [div_le_iff₀ hWlhs_pos] at hdiv
      linarith
    have hpos_sum_u : 0 ≤ ∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (C.W_da : ℝ) * (C.oddW r : ℝ) *
            (A r - ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
              ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ))
        ≤ (C.W_da : ℝ) * (C.oddW r : ℝ) *
            ∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
              ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
          mul_le_mul_of_nonneg_left hsplit_u (by positivity)
      _ ≤ ((C.W_lhs : ℝ) * ρ ^ (((C.da : ℕ) : ℝ) * γ)) * (C.oddW r : ℝ) *
            ∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
              ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
          have hod_nn : 0 ≤ (C.oddW r : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWda_mul hod_nn) hpos_sum_u
      _ = (C.W_lhs : ℝ) * (C.oddW r : ℝ) *
            (ρ ^ (((C.da : ℕ) : ℝ) * γ) *
              ∑ u ∈ Finset.Icc (t_min + C.da) (N + C.da),
                ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) := by ring
      _ = (C.W_lhs : ℝ) * (C.oddW r : ℝ) *
            ∑ t ∈ Finset.Icc t_min N, ρ ^ (-(t : ℝ) * γ) * (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ) := by
          rw [← hshift_eq]
  -- Distribute `1`-step sum into even + odd:
  have hsplit_lhs :
      (∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ((∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
              (predModCount S C.M r (ρ ^ t / 2) : ℝ)) +
           (∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
              (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ)))) =
      (∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) * (predModCount S C.M r (ρ ^ t / 2) : ℝ)) +
      (∑ t ∈ Finset.Icc t_min N,
        ((C.W_lhs : ℝ) * ρ ^ (-(t : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) * (predModCount S C.M r (ρ ^ (t + C.da)) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsplit_lhs, hrhs_swap] at h1step_sum
  have htot := le_trans (add_le_add h_even_lb h_odd_lb) h1step_sum
  -- Rearrange `marg * A ≤ TOP + B0`:
  have hrearr :
      ∑ r ∈ Finset.range C.M, marg r * A r =
      (∑ r ∈ Finset.range C.M, (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
        (A r - ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ))) +
      (∑ r ∈ Finset.range C.M, (C.W_da : ℝ) * (C.oddW r : ℝ) *
        (A r - ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ))) -
      ∑ r ∈ Finset.range C.M, ((C.W_lhs : ℝ) * (C.w r : ℝ)) * A r +
      (TOP + B0) := by
    have hTOP_eq : TOP = ∑ r ∈ Finset.range C.M,
        (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) *
          ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
      dsimp only [TOP]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hB0_eq : B0 = ∑ r ∈ Finset.range C.M,
        (C.W_da : ℝ) * (C.oddW r : ℝ) *
          ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
      dsimp only [B0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hTOP_eq, hB0_eq]
    dsimp only [marg]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  linarith

private def AxbKrasikovCert.wMax (C : AxbKrasikovCert) : ℕ :=
  (List.range C.M).foldl (fun acc r => max acc (C.w r)) 0

private lemma axb_w_le_wMax (C : AxbKrasikovCert) {r : ℕ} (hr : r < C.M) :
    C.w r ≤ C.wMax := by
  have hfold_mono : ∀ (l : List ℕ) (acc : ℕ),
      acc ≤ l.foldl (fun a k => max a (C.w k)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact le_rfl
    | cons hd tl ih => intro acc; exact le_trans (le_max_left _ _) (ih _)
  have hfold_mem : ∀ (l : List ℕ) (acc : ℕ), r ∈ l →
      C.w r ≤ l.foldl (fun a k => max a (C.w k)) acc := by
    intro l
    induction l with
    | nil => intro acc hmem; simp at hmem
    | cons hd tl ih =>
      intro acc hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · exact le_trans (le_max_right _ _) (hfold_mono tl _)
      · exact ih _ htl
  exact hfold_mem (List.range C.M) 0 (List.mem_range.mpr hr)

private lemma axb_sum_predModCount_le_card (M : ℕ) (S : ℕ → Prop) (x : ℝ) :
    ∑ r ∈ Finset.range M, (predModCount S M r x : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter S).card : ℝ) := by
  have hnat : ∑ r ∈ Finset.range M, predModCount S M r x ≤
      ((Finset.Icc 1 ⌊x⌋₊).filter S).card := by
    by_cases hM0 : M = 0
    · subst hM0; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
        (fun r => (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ S n)) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_filter] at hn1 hn2
      exact hne (hn1.2.1.symm.trans hn2.2.1)
    have hsub : (Finset.range M).biUnion
        (fun r => (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ S n)) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter S := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨r, _, hnr⟩
      simp only [Finset.mem_filter] at hnr ⊢
      exact ⟨hnr.1, hnr.2.2⟩
    calc ∑ r ∈ Finset.range M, predModCount S M r x
        = ((Finset.range M).biUnion
            (fun r => (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ S n))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.Icc 1 ⌊x⌋₊).filter S).card := Finset.card_le_card hsub
  exact_mod_cast hnat

private lemma axb_TOP_le {C : AxbKrasikovCert} (hSpec : AxbValidSpec C)
    (S : ℕ → Prop) (N : ℕ) :
    let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
    let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
    (C.W_2 : ℝ) * ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
      ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
    ((2 : ℝ) * (C.W_2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ)) *
      ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) := by
  intro ρ γ
  have hrb := axb_rho_bounds hSpec
  have hρ_pos : 0 < ρ := by positivity
  have hMpos : 0 < C.M := axb_M_pos C hSpec.ha5
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]
    have hgd0 : (0 : ℝ) < (C.gd : ℝ) := by exact_mod_cast Nat.lt_trans hSpec.hgn hSpec.hgd
    exact (div_le_one hgd0).mpr (by exact_mod_cast hSpec.hgd.le)
  have hqpow : ρ ^ ((C.q : ℝ) * γ) ≤ 2 := by
    calc ρ ^ ((C.q : ℝ) * γ) = ((2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))) ^ ((C.q : ℝ) * γ) := rfl
      _ = (2 : ℝ) ^ (((1 : ℝ) / (C.q : ℝ)) * ((C.q : ℝ) * γ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ γ := by
          congr 1; have hq0 : (C.q : ℝ) ≠ 0 := by exact_mod_cast hSpec.hq.ne'
          field_simp [hq0]
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
      _ = 2 := Real.rpow_one 2
  have hinner : ∀ r ∈ Finset.range C.M,
      (C.w ((2 * r) % C.M) : ℝ) *
        ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
      ((2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) * ρ ^ (-(N : ℝ) * γ)) * (predModCount S C.M r (ρ ^ N) : ℝ) := by
    intro r _
    have hw_le : (C.w ((2 * r) % C.M) : ℝ) ≤ (C.wMax : ℝ) := by
      exact_mod_cast axb_w_le_wMax C (Nat.mod_lt _ hMpos)
    have hterm_u : ∀ u ∈ Finset.Icc (N + 1 - C.q) N,
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
        2 * ρ ^ (-(N : ℝ) * γ) * (predModCount S C.M r (ρ ^ N) : ℝ) := by
      intro u hu
      have huI := Finset.mem_Icc.mp hu
      have hPu : (predModCount S C.M r (ρ ^ u) : ℝ) ≤ (predModCount S C.M r (ρ ^ N) : ℝ) := by
        exact_mod_cast predModCount_mono (pow_le_pow_right₀ hrb.1 huI.2)
      have hρ_exp : ρ ^ (-(u : ℝ) * γ) ≤ 2 * ρ ^ (-(N : ℝ) * γ) := by
        have hleq : -(u : ℝ) * γ ≤ (C.q : ℝ) * γ + -(N : ℝ) * γ := by
          have hNu : (N : ℝ) - (C.q : ℝ) ≤ (u : ℝ) := by
            have : N ≤ u + C.q := by omega
            have hR : (N : ℝ) ≤ (u : ℝ) + (C.q : ℝ) := by exact_mod_cast this
            linarith
          nlinarith
        calc ρ ^ (-(u : ℝ) * γ) ≤ ρ ^ ((C.q : ℝ) * γ + -(N : ℝ) * γ) :=
              Real.rpow_le_rpow_of_exponent_le hrb.1 hleq
          _ = ρ ^ ((C.q : ℝ) * γ) * ρ ^ (-(N : ℝ) * γ) := Real.rpow_add hρ_pos _ _
          _ ≤ 2 * ρ ^ (-(N : ℝ) * γ) := mul_le_mul_of_nonneg_right hqpow (by positivity)
      exact mul_le_mul hρ_exp hPu (Nat.cast_nonneg _) (by positivity)
    have hsum_u := Finset.sum_le_sum hterm_u
    have hcard_u : (Finset.Icc (N + 1 - C.q) N).card ≤ C.q := by
      rw [Nat.card_Icc]; omega
    have hcard_uR : ((Finset.Icc (N + 1 - C.q) N).card : ℝ) ≤ (C.q : ℝ) := by exact_mod_cast hcard_u
    have hconst_nn : 0 ≤ 2 * ρ ^ (-(N : ℝ) * γ) * (predModCount S C.M r (ρ ^ N) : ℝ) := by positivity
    calc (C.w ((2 * r) % C.M) : ℝ) *
          ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
        ≤ (C.wMax : ℝ) * (((Finset.Icc (N + 1 - C.q) N).card : ℝ) *
            (2 * ρ ^ (-(N : ℝ) * γ) * (predModCount S C.M r (ρ ^ N) : ℝ))) := by
          apply mul_le_mul hw_le ?_ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          simpa [Finset.sum_const, nsmul_eq_mul] using hsum_u
      _ ≤ (C.wMax : ℝ) * ((C.q : ℝ) * (2 * ρ ^ (-(N : ℝ) * γ) * (predModCount S C.M r (ρ ^ N) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_uR hconst_nn) (by positivity)
      _ = ((2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) * ρ ^ (-(N : ℝ) * γ)) * (predModCount S C.M r (ρ ^ N) : ℝ) := by ring
  have hsum_r := Finset.sum_le_sum hinner
  rw [← Finset.mul_sum] at hsum_r
  have hmul_W2 := mul_le_mul_of_nonneg_left hsum_r (by positivity : (0 : ℝ) ≤ (C.W_2 : ℝ))
  have hcard := axb_sum_predModCount_le_card C.M S (ρ ^ N)
  calc (C.W_2 : ℝ) * ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
          ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
      ≤ (C.W_2 : ℝ) * (((2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) * ρ ^ (-(N : ℝ) * γ)) *
          ∑ r ∈ Finset.range C.M, (predModCount S C.M r (ρ ^ N) : ℝ)) := hmul_W2
    _ ≤ (C.W_2 : ℝ) * (((2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) * ρ ^ (-(N : ℝ) * γ)) *
          (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ((2 : ℝ) * (C.W_2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ)) *
          ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) := by ring

private lemma axb_B0_eq_zero_of_bPlus {C : AxbKrasikovCert} (hSpec : AxbValidSpec C)
    (hbp : C.bPlus = true) (S : ℕ → Prop) (N : ℕ) :
    let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
    let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
    (C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
      ∑ u ∈ Finset.Icc 0 (min (0 + C.da - 1) N),
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) = 0 := by
  intro ρ γ
  have hrb := axb_rho_bounds hSpec
  have hsum_zero :
      ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
        ∑ u ∈ Finset.Icc 0 (min (0 + C.da - 1) N),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    by_cases hod : C.oddW r = 0
    · rw [hod, Nat.cast_zero, zero_mul]
    · have hr_gt : C.a / 2 < r := hSpec.hb0 hbp r (Finset.mem_range.mp hr) (Nat.pos_of_ne_zero hod)
      have hinner_zero :
          ∑ u ∈ Finset.Icc 0 (min (0 + C.da - 1) N),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hu_lt : u < C.da := by
          have := (Finset.mem_Icc.mp hu).2
          have hda1 : 1 ≤ C.da := hSpec.hda
          omega
        have hρu_lt : ρ ^ u < (r : ℝ) := by
          have h1 : ρ ^ u ≤ ρ ^ C.da := pow_le_pow_right₀ hrb.1 hu_lt.le
          have h2 : (C.a : ℝ) / 2 < (r : ℝ) := by
            have : C.a < 2 * r := by omega
            have hR : (C.a : ℝ) < 2 * (r : ℝ) := by exact_mod_cast this
            linarith
          exact lt_trans (lt_of_le_of_lt h1 hrb.2.2.2.1) h2
        have hzero : predModCount S C.M r (ρ ^ u) = 0 := by
          unfold predModCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro n hn hbad
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hnfl⟩
          have hn_le : (n : ℝ) ≤ ρ ^ u := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le (by positivity))
          have hn_lt_r : n < r := by
            have : (n : ℝ) < (r : ℝ) := lt_of_le_of_lt hn_le hρu_lt
            exact_mod_cast this
          have hmod_n : n % C.M = n := Nat.mod_eq_of_lt (lt_trans hn_lt_r (Finset.mem_range.mp hr))
          omega
        rw [hzero, Nat.cast_zero, mul_zero]
      rw [hinner_zero, mul_zero]
  rw [hsum_zero, mul_zero]

private lemma icc_term_le_sum (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {a b u : ℕ}
    (hu : u ∈ Finset.Icc a b) : f u ≤ ∑ k ∈ Finset.Icc a b, f k :=
  Finset.single_le_sum (fun k _ => hf k) hu

/-- **Generic `ax + 1` Fixed-Seed Witness Count Theorem (`B_0 = 0`)**:
for ANY valid `AxbKrasikovCert` with `bPlus = true`, ANY backward-closed `S`, and ANY witness seed `s ≥ 1`
with `S s` and `0 < C.w (s % C.M)`,
`∃ c > 0, ∀ X ≥ s, c * X^γ ≤ #{n ∈ [1, X] : S n}`!
Applies directly in 1 line to ALL THREE `5x + 1` basins `{1}, {13}, {17}` and `7x + 1` basin `{1}`! -/
theorem axb_pos_witness_count {C : AxbKrasikovCert} (hV : C.validBool = true)
    (hbp : C.bPlus = true) {S : ℕ → Prop} (hS : AxbBackwardClosed C.a true S)
    {s : ℕ} (hs1 : 1 ≤ s) (hSs : S s) (hws : 0 < C.w (s % C.M)) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, s ≤ X →
      c * (X : ℝ) ^ ((C.gn : ℝ) / (C.gd : ℝ)) ≤
        (((Finset.Icc 1 X).filter S).card : ℝ) := by
  have hSpec := C.toValidSpec hV
  have hrb := axb_rho_bounds hSpec
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
  let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
  have hρ_pos : 0 < ρ := by positivity
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]
    have hgd0 : (0 : ℝ) < (C.gd : ℝ) := by exact_mod_cast Nat.lt_trans hSpec.hgn hSpec.hgd
    exact (div_le_one hgd0).mpr (by exact_mod_cast hSpec.hgd.le)
  have hq0 : (0 : ℝ) < (C.q : ℝ) := by exact_mod_cast hSpec.hq
  let t0 : ℕ := Nat.log 2 (s ^ C.q) + 1
  have hs_le_t0 : (s : ℝ) ≤ ρ ^ t0 := by
    rw [hrb.2.2.1 t0]
    have hnat : s ^ C.q < 2 ^ t0 := Nat.lt_pow_succ_log_self (by decide) (s ^ C.q)
    have hR : (s : ℝ) ^ C.q < ((2 : ℝ) ^ ((t0 : ℝ) / (C.q : ℝ))) ^ C.q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((t0 : ℝ) / (C.q : ℝ))) C.q,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ hSpec.hq.ne' (by positivity) hR.le
  let X0 : ℕ := s ^ 2 + 2 ^ (t0 + 1)
  have hX0_ge_s : s ≤ X0 := by
    dsimp only [X0]; nlinarith [Nat.two_pow_pos (t0 + 1)]
  let Ctop : ℝ := (2 : ℝ) * (C.W_2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ)
  let Cden : ℝ := Ctop + 1
  have hCtop_nn : 0 ≤ Ctop := by dsimp only [Ctop]; positivity
  have hCden_pos : 0 < Cden := by dsimp only [Cden]; linarith
  let c_large : ℝ := ρ ^ (-((t0 : ℝ) * γ)) / (4 * Cden)
  have hc_large_pos : 0 < c_large := by positivity
  let c_small : ℝ := (1 : ℝ) / ((X0 : ℝ) + 1)
  have hc_small_pos : 0 < c_small := by positivity
  refine ⟨min c_large c_small, lt_min hc_large_pos hc_small_pos, fun X hXs => ?_⟩
  by_cases hX_small : X < X0
  · have hcard1 : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter S).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hXs⟩, hSs⟩⟩
    have hXγ : (X : ℝ) ^ γ ≤ (X : ℝ) := by
      calc (X : ℝ) ^ γ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hγ_le1
        _ = (X : ℝ) := Real.rpow_one _
    have h1 : min c_large c_small * (X : ℝ) ^ γ ≤ c_small * ((X0 : ℝ) + 1) :=
      mul_le_mul (min_le_right _ _) (le_trans hXγ (by exact_mod_cast (by omega : X ≤ X0 + 1)))
        (by positivity) hc_small_pos.le
    have hcs : c_small * ((X0 : ℝ) + 1) = 1 := by dsimp only [c_small]; field_simp
    exact le_trans h1 (by linarith)
  · have hX_ge : X0 ≤ X := by omega
    let N : ℕ := Nat.log 2 (X ^ C.q)
    have hXpos : 0 < X := by omega
    have hN_le : ρ ^ N ≤ (X : ℝ) := by
      rw [hrb.2.2.1 N]
      have hnat : 2 ^ N ≤ X ^ C.q := Nat.pow_log_le_self 2 (by positivity)
      have hR : ((2 : ℝ) ^ ((N : ℝ) / (C.q : ℝ))) ^ C.q ≤ (X : ℝ) ^ C.q := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / (C.q : ℝ))) C.q,
          ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
        exact_mod_cast hnat
      exact le_of_pow_le_pow_left₀ hSpec.hq.ne' (by positivity) hR
    have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by
      rw [hrb.2.2.1 (N + 1)]
      have hnat : X ^ C.q < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) (X ^ C.q)
      have hR : (X : ℝ) ^ C.q < ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (C.q : ℝ))) ^ C.q := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (C.q : ℝ))) C.q,
          ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
        exact_mod_cast hnat
      by_contra hge
      have hle := pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) C.q
      linarith
    have hN_ge_t0 : t0 ≤ N := by
      have ht0X : 2 ^ t0 ≤ X ^ C.q := by
        have h1 : 2 ^ t0 ≤ X0 := by
          dsimp only [X0]
          exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_add_left _ _)
        have h2 : X0 ≤ X ^ C.q := le_trans hX_ge (Nat.le_self_pow hSpec.hq.ne' X)
        exact le_trans h1 h2
      exact Nat.le_log_of_pow_le (by decide) ht0X
    have hcut : ∀ t : ℕ, 0 ≤ t →
        if C.bPlus then 2 * ρ ^ (t + C.da) ≤ (C.a : ℝ) * ρ ^ t
        else 2 * ρ ^ (t + C.da) + 1 ≤ (C.a : ℝ) * ρ ^ t := by
      intro t _
      rw [hbp]; simp only [↓reduceIte, pow_add]
      have h1 : 2 * ρ ^ C.da ≤ (C.a : ℝ) := by linarith [hrb.2.2.2.1]
      nlinarith [show (0 : ℝ) ≤ ρ ^ t by positivity]
    have hS' : AxbBackwardClosed C.a C.bPlus S := by rw [hbp]; exact hS
    have hmellin := axb_mellin_upper hV hS' 0 (Or.inl hbp) hcut (Nat.zero_le N)
    have hB0 : (C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
        ∑ u ∈ Finset.Icc 0 (min (0 + C.da - 1) N),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) = 0 :=
      axb_B0_eq_zero_of_bPlus hSpec hbp S N
    have hTOP := axb_TOP_le hSpec S N
    let r0 : ℕ := s % C.M
    have hr0 : r0 < C.M := Nat.mod_lt s (axb_M_pos C hSpec.ha5)
    have hmarg_ge1 : ∀ r ∈ Finset.range C.M, 0 < C.w r →
        (1 : ℝ) ≤ (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
          (C.W_lhs : ℝ) * (C.w r : ℝ) := by
      intro r hr hwr
      have hm := hSpec.hmargin r (Finset.mem_range.mp hr) hwr
      have hR : (C.W_lhs : ℝ) * (C.w r : ℝ) + 1 ≤
          (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) := by
        exact_mod_cast hm
      linarith
    have hmarg_nn : ∀ r ∈ Finset.range C.M,
        0 ≤ ((C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
          (C.W_lhs : ℝ) * (C.w r : ℝ)) *
          ∑ u ∈ Finset.Icc 0 N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
      intro r hr
      have hsum_nn : 0 ≤ ∑ u ∈ Finset.Icc 0 N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      by_cases hwr : 0 < C.w r
      · have h1 := hmarg_ge1 r hr hwr
        exact mul_nonneg (by linarith) hsum_nn
      · have hw0 : C.w r = 0 := by omega
        rw [hw0, Nat.cast_zero, mul_zero, sub_zero]
        exact mul_nonneg (by positivity) hsum_nn
    have hlhs_ge :
        ρ ^ (-((t0 : ℝ) * γ)) ≤
          ∑ r ∈ Finset.range C.M,
            ((C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
              (C.W_lhs : ℝ) * (C.w r : ℝ)) *
              ∑ u ∈ Finset.Icc 0 N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
      have hsingle := Finset.single_le_sum hmarg_nn (Finset.mem_range.mpr hr0)
      have hm1 := hmarg_ge1 r0 (Finset.mem_range.mpr hr0) hws
      have hterm_t0 : (1 : ℝ) ≤ (predModCount S C.M r0 (ρ ^ t0) : ℝ) := by
        unfold predModCount
        have hmem : s ∈ (Finset.Icc 1 ⌊ρ ^ t0⌋₊).filter (fun n => n % C.M = r0 ∧ S n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, Nat.le_floor hs_le_t0⟩, rfl, hSs⟩
        exact_mod_cast Finset.card_pos.mpr ⟨s, hmem⟩
      have hsum_ge_t0 :
          ρ ^ (-(t0 : ℝ) * γ) * (predModCount S C.M r0 (ρ ^ t0) : ℝ) ≤
          ∑ u ∈ Finset.Icc 0 N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r0 (ρ ^ u) : ℝ) :=
        icc_term_le_sum (fun u => ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r0 (ρ ^ u) : ℝ))
          (fun _ => by positivity) (Finset.mem_Icc.mpr ⟨Nat.zero_le t0, hN_ge_t0⟩)
      have hterm_lb : ρ ^ (-((t0 : ℝ) * γ)) ≤ ρ ^ (-(t0 : ℝ) * γ) * (predModCount S C.M r0 (ρ ^ t0) : ℝ) := by
        rw [neg_mul]
        calc ρ ^ (-((t0 : ℝ) * γ)) = ρ ^ (-((t0 : ℝ) * γ)) * 1 := (mul_one _).symm
          _ ≤ ρ ^ (-((t0 : ℝ) * γ)) * (predModCount S C.M r0 (ρ ^ t0) : ℝ) :=
              mul_le_mul_of_nonneg_left hterm_t0 (by positivity)
      have hmul_lb := mul_le_mul hm1 (le_trans hterm_lb hsum_ge_t0) (by positivity) (by linarith)
      rw [one_mul] at hmul_lb
      exact le_trans hmul_lb hsingle
    have hρN_ge_X2 : (X : ℝ) / 2 ≤ ρ ^ N := by
      have : ρ ^ (N + 1) = ρ ^ N * ρ := pow_succ _ _
      nlinarith [hrb.2.1, show (0 : ℝ) ≤ ρ ^ N by positivity]
    have hρN_exp : ρ ^ (-(N : ℝ) * γ) ≤ 2 * (X : ℝ) ^ (-γ) := by
      have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
      have h1 : (ρ ^ N) ^ (-γ) ≤ ((X : ℝ) / 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hρN_ge_X2 (by linarith)
      have h2 : ρ ^ (-(N : ℝ) * γ) = (ρ ^ N) ^ (-γ) := by
        rw [← Real.rpow_natCast ρ N, ← Real.rpow_mul hρ_pos.le]
        congr 1; ring
      have h3 : ((X : ℝ) / 2) ^ (-γ) = 2 ^ γ * (X : ℝ) ^ (-γ) := by
        rw [Real.div_rpow hXposR.le (by norm_num), Real.rpow_neg hXposR.le, Real.rpow_neg (by norm_num)]
        field_simp
      have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
        calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
          _ = 2 := Real.rpow_one 2
      have h2γ_mul : (2 : ℝ) ^ γ * (X : ℝ) ^ (-γ) ≤ 2 * (X : ℝ) ^ (-γ) :=
        mul_le_mul_of_nonneg_right h2γ (by positivity)
      rw [h2]; exact le_trans h1 (by rw [h3]; exact h2γ_mul)
    have hcard_le : (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) ≤
        (((Finset.Icc 1 X).filter S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnI, hSn⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnfl⟩
        have hnX : n ≤ X := by
          have h1 : (n : ℝ) ≤ ρ ^ N := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le (by positivity))
          exact_mod_cast (le_trans h1 hN_le)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hSn⟩
    have htop_bd :
        Ctop * ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) ≤
        2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ) := by
      have hC_le : Ctop ≤ Cden := by dsimp only [Cden]; linarith
      have h1 : Ctop * ρ ^ (-(N : ℝ) * γ) ≤ Cden * (2 * (X : ℝ) ^ (-γ)) :=
        mul_le_mul hC_le hρN_exp (by positivity) hCden_pos.le
      calc Ctop * ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ)
          ≤ (Cden * (2 * (X : ℝ) ^ (-γ))) * (((Finset.Icc 1 X).filter S).card : ℝ) :=
            mul_le_mul h1 hcard_le (by positivity) (by positivity)
        _ = 2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ) := by ring
    have hmellin_chain : ρ ^ (-((t0 : ℝ) * γ)) ≤
        2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ) := by
      have hmellin' :
          ∑ r ∈ Finset.range C.M,
            ((C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
              (C.W_lhs : ℝ) * (C.w r : ℝ)) *
              ∑ u ∈ Finset.Icc 0 N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
          ((C.W_2 : ℝ) * ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
            ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) +
          ((C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
            ∑ u ∈ Finset.Icc 0 (min (0 + C.da - 1) N), ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) :=
        hmellin
      have hTOP' :
          (C.W_2 : ℝ) * ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
            ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
          Ctop * ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) := hTOP
      have hRHS_le :
          ((C.W_2 : ℝ) * ∑ r ∈ Finset.range C.M, (C.w ((2 * r) % C.M) : ℝ) *
            ∑ u ∈ Finset.Icc (N + 1 - C.q) N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) +
          ((C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
            ∑ u ∈ Finset.Icc 0 (min (0 + C.da - 1) N), ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)) ≤
          Ctop * ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) := by
        rw [hB0, add_zero]; exact hTOP'
      exact le_trans hlhs_ge (le_trans hmellin' (le_trans hRHS_le htop_bd))
    have hXγ_pos : 0 < (X : ℝ) ^ γ := by positivity
    have hmul_Xγ := mul_le_mul_of_nonneg_right hmellin_chain hXγ_pos.le
    have hinv_X : (X : ℝ) ^ (-γ) * (X : ℝ) ^ γ = 1 := by
      rw [← Real.rpow_add (by exact_mod_cast hXpos), neg_add_cancel, Real.rpow_zero]
    have hc_le : min c_large c_small ≤ c_large := min_le_left _ _
    have hLHS : min c_large c_small * (X : ℝ) ^ γ ≤ c_large * (X : ℝ) ^ γ :=
      mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hdiv_step : c_large * (X : ℝ) ^ γ ≤ (((Finset.Icc 1 X).filter S).card : ℝ) := by
      have hcl_eq : c_large = ρ ^ (-((t0 : ℝ) * γ)) / (4 * Cden) := rfl
      have hsimp : ρ ^ (-((t0 : ℝ) * γ)) / (4 * Cden) * (X : ℝ) ^ γ ≤
          (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ / (2 * Cden) := by
        have hC2_pos : 0 < 2 * Cden := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hC2_pos]
        have hstep : ρ ^ (-((t0 : ℝ) * γ)) * (X : ℝ) ^ γ * (2 * Cden) ≤
            (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ * (4 * Cden) := by
          calc ρ ^ (-((t0 : ℝ) * γ)) * (X : ℝ) ^ γ * (2 * Cden)
              ≤ (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ * (2 * Cden) :=
                  mul_le_mul_of_nonneg_right hmul_Xγ hC2_pos.le
            _ ≤ (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ * (4 * Cden) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact hstep
      have hrhs_eq :
          (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ / (2 * Cden) =
          (((Finset.Icc 1 X).filter S).card : ℝ) := by
        calc (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ / (2 * Cden)
            = (2 * Cden) * (((Finset.Icc 1 X).filter S).card : ℝ) * ((X : ℝ) ^ (-γ) * (X : ℝ) ^ γ) / (2 * Cden) := by ring
          _ = (2 * Cden) * (((Finset.Icc 1 X).filter S).card : ℝ) * 1 / (2 * Cden) := by rw [hinv_X]
          _ = (((Finset.Icc 1 X).filter S).card : ℝ) := by field_simp [hCden_pos.ne']
      rw [hrhs_eq] at hsimp
      rw [hcl_eq]
      exact hsimp
    exact le_trans hLHS hdiv_step

private lemma axb_B0_le_max {C : AxbKrasikovCert} (hSpec : AxbValidSpec C)
    (S : ℕ → Prop) (t_min N : ℕ) :
    let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
    let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
    (C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
      ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
    (C.W_da : ℝ) * (C.M : ℝ) * (C.wMax : ℝ) * (C.da : ℝ) * ρ ^ (t_min + C.da) + 1 := by
  intro ρ γ
  have hrb := axb_rho_bounds hSpec
  have hMpos : 0 < C.M := axb_M_pos C hSpec.ha5
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have ha1 : 0 < C.a := by have := hSpec.ha5; omega
  have hda1 : 1 ≤ C.da := hSpec.hda
  have hpre_le : ∀ r ∈ Finset.range C.M, (C.oddW r : ℝ) ≤ (C.wMax : ℝ) := by
    intro r hr
    dsimp only [AxbKrasikovCert.oddW]
    cases hpr : C.preCDom r with
    | none => simp
    | some u =>
      have hfb : C.fiberMin u ≤ C.w u := by simpa using axb_fiberMin_le ha1
      have hu_spec := hSpec.hpre r (Finset.mem_range.mp hr) u hpr
      have hu_lt_M : u < C.M := by
        have : C.Mprev ≤ C.M := by
          rw [← axb_M_eq C hSpec.hd2]; exact Nat.le_mul_of_pos_left C.Mprev ha1
        omega
      exact_mod_cast le_trans hfb (axb_w_le_wMax C hu_lt_M)
  have hinner_u : ∀ r ∈ Finset.range C.M,
      ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
      (C.da : ℝ) * ρ ^ (t_min + C.da) := by
    intro r _
    have hterm : ∀ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
        ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤ ρ ^ (t_min + C.da) := by
      intro u hu
      have huI := Finset.mem_Icc.mp hu
      have hexp_le1 : ρ ^ (-(u : ℝ) * γ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hrb.1 (by nlinarith)
      have hP_le : (predModCount S C.M r (ρ ^ u) : ℝ) ≤ ρ ^ u := by
        have hcard : predModCount S C.M r (ρ ^ u) ≤ ⌊ρ ^ u⌋₊ := by
          unfold predModCount
          calc ((Finset.Icc 1 ⌊ρ ^ u⌋₊).filter _).card ≤ (Finset.Icc 1 ⌊ρ ^ u⌋₊).card := Finset.card_filter_le _ _
            _ = ⌊ρ ^ u⌋₊ := by rw [Nat.card_Icc]; omega
        exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
      have hρu_le : ρ ^ u ≤ ρ ^ (t_min + C.da) := pow_le_pow_right₀ hrb.1 (by omega)
      calc ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
          ≤ 1 * ρ ^ (t_min + C.da) := mul_le_mul hexp_le1 (le_trans hP_le hρu_le) (Nat.cast_nonneg _) zero_le_one
        _ = ρ ^ (t_min + C.da) := one_mul _
    have hcard_u : (Finset.Icc t_min (min (t_min + C.da - 1) N)).card ≤ C.da := by
      rw [Nat.card_Icc]; omega
    calc ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
            ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
        ≤ ∑ _u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N), ρ ^ (t_min + C.da) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc t_min (min (t_min + C.da - 1) N)).card : ℝ) * ρ ^ (t_min + C.da) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.da : ℝ) * ρ ^ (t_min + C.da) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_u) (by positivity)
  have hsum_r : ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
        ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤
      (C.M : ℝ) * ((C.wMax : ℝ) * ((C.da : ℝ) * ρ ^ (t_min + C.da))) := by
    calc ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
            ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
              ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ)
        ≤ ∑ r ∈ Finset.range C.M, (C.wMax : ℝ) * ((C.da : ℝ) * ρ ^ (t_min + C.da)) :=
            Finset.sum_le_sum fun r hr => mul_le_mul (hpre_le r hr) (hinner_u r hr)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (C.M : ℝ) * ((C.wMax : ℝ) * ((C.da : ℝ) * ρ ^ (t_min + C.da))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_r (by positivity : (0 : ℝ) ≤ (C.W_da : ℝ))
  nlinarith

private lemma axb_tB_bound {M : ℕ} {B0_max γ : ℝ} (hM : 0 < M) (_hB : 0 < B0_max)
    (h1γ : 0 < 1 - γ) {Y : ℕ}
    (hY : 2 ^ (Nat.ceil (((Nat.log 2 (Nat.ceil (8 * (M : ℝ) * B0_max) + 1) + 1 : ℕ) : ℝ) / (1 - γ)) + 1) ≤ Y) :
    B0_max ≤ (Y : ℝ) ^ (1 - γ) / (8 * (M : ℝ)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let K_B : ℕ := Nat.ceil (8 * (M : ℝ) * B0_max) + 1
  let tB : ℕ := Nat.ceil (((Nat.log 2 K_B + 1 : ℕ) : ℝ) / (1 - γ)) + 1
  have hKB_ge : 8 * (M : ℝ) * B0_max ≤ (K_B : ℝ) := by
    dsimp only [K_B]; have := Nat.le_ceil (8 * (M : ℝ) * B0_max); push_cast; linarith
  have hKB_lt : (K_B : ℝ) < (2 : ℝ) ^ (Nat.log 2 K_B + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) K_B
  have htB_exp : ((Nat.log 2 K_B + 1 : ℕ) : ℝ) ≤ (tB : ℝ) * (1 - γ) := by
    have hc := Nat.le_ceil (((Nat.log 2 K_B + 1 : ℕ) : ℝ) / (1 - γ))
    have hc' := (div_le_iff₀ h1γ).mp hc
    have htB_ge : (Nat.ceil (((Nat.log 2 K_B + 1 : ℕ) : ℝ) / (1 - γ)) : ℝ) ≤ (tB : ℝ) := by
      dsimp only [tB]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right htB_ge h1γ.le
    exact le_trans hc' hmul
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 K_B + 1) ≤ (Y : ℝ) ^ (1 - γ) := by
    have h2Y : (2 : ℝ) ^ tB ≤ (Y : ℝ) := by dsimp only [tB, K_B]; exact_mod_cast hY
    calc (2 : ℝ) ^ (Nat.log 2 K_B + 1)
        = (2 : ℝ) ^ ((Nat.log 2 K_B + 1 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ ((tB : ℝ) * (1 - γ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) htB_exp
      _ = ((2 : ℝ) ^ tB) ^ (1 - γ) := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (Y : ℝ) ^ (1 - γ) := Real.rpow_le_rpow (by positivity) h2Y h1γ.le
  have h8MB : 8 * (M : ℝ) * B0_max ≤ (Y : ℝ) ^ (1 - γ) := le_trans hKB_ge (le_trans hKB_lt.le hpow_le)
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma axb_scaled_algebra {Y1γ M_R Wtop rhoN B0_max X_R γ Ctop card_fl card_X lhs top B0 : ℝ}
    (hMpos : 0 < M_R) (hCtop : 0 < Ctop) (hXpos : 0 < X_R)
    (_hWnn : 0 ≤ Wtop) (hrhoN_nn : 0 ≤ rhoN) (hfl_nn : 0 ≤ card_fl) (_hX_nn : 0 ≤ card_X)
    (hlhs : Y1γ / (4 * M_R) ≤ lhs) (hmellin : lhs ≤ top + B0)
    (htop : top ≤ Wtop * rhoN * card_fl) (hB0 : B0 ≤ B0_max)
    (hB0_half : B0_max ≤ Y1γ / (8 * M_R)) (hWcoef : Wtop ≤ Ctop)
    (hrhoN : rhoN ≤ 2 * X_R ^ (-γ)) (hcard : card_fl ≤ card_X) :
    (1 / (16 * M_R * Ctop)) * X_R ^ γ * Y1γ ≤ card_X := by
  have h1 : Y1γ / (4 * M_R) - B0_max ≤ Wtop * rhoN * card_fl := by linarith
  have h2 : Y1γ / (8 * M_R) ≤ Y1γ / (4 * M_R) - B0_max := by
    have heq : Y1γ / (4 * M_R) - Y1γ / (8 * M_R) = Y1γ / (8 * M_R) := by
      field_simp [hMpos.ne']; ring
    linarith
  have h3 : Wtop * rhoN * card_fl ≤ 2 * Ctop * X_R ^ (-γ) * card_X := by
    have hA : Wtop * rhoN ≤ Ctop * (2 * X_R ^ (-γ)) :=
      mul_le_mul hWcoef hrhoN hrhoN_nn hCtop.le
    calc Wtop * rhoN * card_fl
        ≤ (Ctop * (2 * X_R ^ (-γ))) * card_X :=
            mul_le_mul hA hcard hfl_nn (by positivity)
      _ = 2 * Ctop * X_R ^ (-γ) * card_X := by ring
  have h4 : Y1γ / (8 * M_R) ≤ 2 * Ctop * X_R ^ (-γ) * card_X := le_trans h2 (le_trans h1 h3)
  have hXγ_pos : 0 < X_R ^ γ := Real.rpow_pos_of_pos hXpos γ
  have hmul := mul_le_mul_of_nonneg_right h4 hXγ_pos.le
  have hinv : X_R ^ (-γ) * X_R ^ γ = 1 := by
    rw [← Real.rpow_add hXpos, neg_add_cancel, Real.rpow_zero]
  have hrhs_eq : (2 * Ctop * X_R ^ (-γ) * card_X) * X_R ^ γ / (2 * Ctop) = card_X := by
    calc (2 * Ctop * X_R ^ (-γ) * card_X) * X_R ^ γ / (2 * Ctop)
        = (2 * Ctop) * card_X * (X_R ^ (-γ) * X_R ^ γ) / (2 * Ctop) := by ring
      _ = (2 * Ctop) * card_X * 1 / (2 * Ctop) := by rw [hinv]
      _ = card_X := by field_simp [hCtop.ne']
  have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Ctop)
  rw [hrhs_eq] at hdiv
  have hlhs_eq : (1 / (16 * M_R * Ctop)) * X_R ^ γ * Y1γ =
      Y1γ / (8 * M_R) * X_R ^ γ / (2 * Ctop) := by
    field_simp [hMpos.ne', hCtop.ne']; ring
  rw [hlhs_eq]
  exact hdiv

private lemma axb_scaled_count_large_body {C : AxbKrasikovCert} (hV : C.validBool = true)
    (hSpec : AxbValidSpec C) {t_min : ℕ} (ht_min : C.bPlus = true ∨ C.q ≤ t_min)
    (hcut : ∀ t : ℕ, t_min ≤ t →
      let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
      if C.bPlus then 2 * ρ ^ (t + C.da) ≤ (C.a : ℝ) * ρ ^ t
      else 2 * ρ ^ (t + C.da) + 1 ≤ (C.a : ℝ) * ρ ^ t)
    {B0_max Ctop : ℝ} (hCtop_pos : 0 < Ctop)
    (hB0_eq : (C.W_da : ℝ) * (C.M : ℝ) * (C.wMax : ℝ) * (C.da : ℝ) *
      ((2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))) ^ (t_min + C.da) + 1 = B0_max)
    (hCtop_coef : (2 : ℝ) * (C.W_2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) ≤ Ctop)
    {X Y : ℕ} (hY_ge_8M : 8 * C.M ≤ Y) (hY_ge_tmin : 2 ^ (t_min + 2) ≤ Y)
    (hB0_half : B0_max ≤ (Y : ℝ) ^ (1 - (C.gn : ℝ) / (C.gd : ℝ)) / (8 * (C.M : ℝ)))
    (hYX : Y ≤ X) :
    (1 / (16 * (C.M : ℝ) * Ctop)) * (X : ℝ) ^ ((C.gn : ℝ) / (C.gd : ℝ)) *
        (Y : ℝ) ^ (1 - (C.gn : ℝ) / (C.gd : ℝ)) ≤
      (((Finset.Icc 1 X).filter (dropTargetPM C.a (if C.bPlus then 1 else -1) Y)).card : ℝ) := by
  have hrb := axb_rho_bounds hSpec
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
  let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
  let ε : ℤ := if C.bPlus then 1 else -1
  have hρ_pos : 0 < ρ := by positivity
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]
    have hgd0 : (0 : ℝ) < (C.gd : ℝ) := by exact_mod_cast Nat.lt_trans hSpec.hgn hSpec.hgd
    exact (div_lt_one hgd0).mpr (by exact_mod_cast hSpec.hgd)
  have hq0 : (0 : ℝ) < (C.q : ℝ) := by exact_mod_cast hSpec.hq
  have hMpos : 0 < C.M := axb_M_pos C hSpec.ha5
  have hMposR : (0 : ℝ) < (C.M : ℝ) := by exact_mod_cast hMpos
  have hY1 : 1 ≤ Y := by omega
  have hX1 : 1 ≤ X := le_trans hY1 hYX
  let S := dropTargetPM C.a ε Y
  have hSb : AxbBackwardClosed C.a C.bPlus S := dropTargetPM_backwardClosed C.a C.bPlus Y
  let m0 : ℕ := Nat.log 2 (Y ^ C.q)
  let N : ℕ := Nat.log 2 (X ^ C.q)
  have hm0_le : ρ ^ m0 ≤ (Y : ℝ) := by
    rw [hrb.2.2.1 m0]
    have hnat : 2 ^ m0 ≤ Y ^ C.q := Nat.pow_log_le_self 2 (by positivity)
    have hR : ((2 : ℝ) ^ ((m0 : ℝ) / (C.q : ℝ))) ^ C.q ≤ (Y : ℝ) ^ C.q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m0 : ℝ) / (C.q : ℝ))) C.q,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ hSpec.hq.ne' (by positivity) hR
  have hY_lt : (Y : ℝ) < ρ ^ (m0 + 1) := by
    rw [hrb.2.2.1 (m0 + 1)]
    have hnat : Y ^ C.q < 2 ^ (m0 + 1) := Nat.lt_pow_succ_log_self (by decide) (Y ^ C.q)
    have hR : (Y : ℝ) ^ C.q < ((2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / (C.q : ℝ))) ^ C.q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / (C.q : ℝ))) C.q,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
      exact_mod_cast hnat
    by_contra hge
    have hle := pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) C.q
    linarith
  have hm0_ge_tmin : t_min ≤ m0 := by
    have hpow : 2 ^ t_min ≤ Y ^ C.q := by
      have h1 : 2 ^ t_min ≤ Y :=
        le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right t_min 2)) hY_ge_tmin
      exact le_trans h1 (Nat.le_self_pow hSpec.hq.ne' Y)
    exact Nat.le_log_of_pow_le (by decide) hpow
  have hN_ge_m0 : m0 ≤ N := Nat.log_mono_right (Nat.pow_le_pow_left hYX C.q)
  have hN_le : ρ ^ N ≤ (X : ℝ) := by
    rw [hrb.2.2.1 N]
    have hnat : 2 ^ N ≤ X ^ C.q := Nat.pow_log_le_self 2 (by positivity)
    have hR : ((2 : ℝ) ^ ((N : ℝ) / (C.q : ℝ))) ^ C.q ≤ (X : ℝ) ^ C.q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / (C.q : ℝ))) C.q,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ hSpec.hq.ne' (by positivity) hR
  have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by
    rw [hrb.2.2.1 (N + 1)]
    have hnat : X ^ C.q < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) (X ^ C.q)
    have hR : (X : ℝ) ^ C.q < ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (C.q : ℝ))) ^ C.q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (C.q : ℝ))) C.q,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
      exact_mod_cast hnat
    by_contra hge
    have hle := pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) C.q
    linarith
  have hmellin := axb_mellin_upper hV hSb t_min ht_min hcut (le_trans hm0_ge_tmin hN_ge_m0)
  have hm0_ge_Y2 : (Y : ℝ) / 2 ≤ ρ ^ m0 := by
    have : ρ ^ (m0 + 1) = ρ ^ m0 * ρ := pow_succ _ _
    nlinarith [hrb.2.1, show (0 : ℝ) ≤ ρ ^ m0 by positivity]
  have hP_rwit : (Y : ℝ) / (4 * (C.M : ℝ)) ≤ (predModCount S C.M C.r_wit (ρ ^ m0) : ℝ) := by
    have hk_bound : ⌊ρ ^ m0⌋₊ / C.M ≤ predModCount S C.M C.r_wit (ρ ^ m0) := by
      unfold predModCount
      let img : ℕ → ℕ := fun k => C.r_wit + k * C.M
      have hsub : (Finset.range (⌊ρ ^ m0⌋₊ / C.M)).image img ⊆
          (Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % C.M = C.r_wit ∧ S n) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        dsimp only [img]
        have hk_lt : k < ⌊ρ ^ m0⌋₊ / C.M := Finset.mem_range.mp hk
        have hkm_le : C.r_wit + k * C.M ≤ ⌊ρ ^ m0⌋₊ := by
          have : k + 1 ≤ ⌊ρ ^ m0⌋₊ / C.M := hk_lt
          have := Nat.mul_le_mul_right C.M this
          have hdiv := Nat.div_mul_le_self ⌊ρ ^ m0⌋₊ C.M
          have hrwM := hSpec.hrwitM
          nlinarith
        have hn_le_Y : C.r_wit + k * C.M ≤ Y := by
          have h1 : ((C.r_wit + k * C.M : ℕ) : ℝ) ≤ ρ ^ m0 :=
            le_trans (Nat.cast_le.mpr hkm_le) (Nat.floor_le (by positivity))
          exact_mod_cast (le_trans h1 hm0_le)
        have hrw1 := hSpec.hrwit1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkm_le⟩, ?_, ?_⟩
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSpec.hrwitM]
        · exact dropTargetPM_of_le hn_le_Y
      have hinj : Function.Injective img := by
        intro a b hab; dsimp only [img] at hab
        have h1 : a * C.M = b * C.M := by omega
        exact Nat.eq_of_mul_eq_mul_right hMpos h1
      calc ⌊ρ ^ m0⌋₊ / C.M = (Finset.range (⌊ρ ^ m0⌋₊ / C.M)).card := (Finset.card_range _).symm
        _ = ((Finset.range (⌊ρ ^ m0⌋₊ / C.M)).image img).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((Finset.Icc 1 ⌊ρ ^ m0⌋₊).filter (fun n => n % C.M = C.r_wit ∧ S n)).card := Finset.card_le_card hsub
    have hfl_ge : (Y : ℝ) / 2 - 1 ≤ (⌊ρ ^ m0⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (ρ ^ m0)
      linarith
    have hdiv_ge : (Y : ℝ) / (4 * (C.M : ℝ)) ≤ ((⌊ρ ^ m0⌋₊ / C.M : ℕ) : ℝ) := by
      have hnat_dm := Nat.div_add_mod ⌊ρ ^ m0⌋₊ C.M
      have hmod_lt : ⌊ρ ^ m0⌋₊ % C.M < C.M := Nat.mod_lt _ hMpos
      have hR : (⌊ρ ^ m0⌋₊ : ℝ) ≤ (C.M : ℝ) * ((⌊ρ ^ m0⌋₊ / C.M : ℕ) : ℝ) + (C.M : ℝ) := by
        have : ⌊ρ ^ m0⌋₊ ≤ C.M * (⌊ρ ^ m0⌋₊ / C.M) + C.M := by omega
        exact_mod_cast this
      have hYR : 8 * (C.M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge_8M
      have hM_ge1 : (1 : ℝ) ≤ (C.M : ℝ) := by exact_mod_cast hMpos
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact le_trans hdiv_ge (by exact_mod_cast hk_bound)
  have hm0_exp : (Y : ℝ) ^ (-γ) ≤ ρ ^ (-((m0 : ℝ) * γ)) := by
    have hrew : ρ ^ (-((m0 : ℝ) * γ)) = (ρ ^ m0) ^ (-γ) := by
      rw [← Real.rpow_natCast ρ m0, ← Real.rpow_mul hρ_pos.le]
      congr 1; ring
    rw [hrew]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hm0_le (by linarith)
  have hY1γ_eq : (Y : ℝ) ^ (1 - γ) = (Y : ℝ) * (Y : ℝ) ^ (-γ) := by
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
    rw [sub_eq_add_neg, Real.rpow_add hYpos, Real.rpow_one]
  have hmarg_nn : ∀ r ∈ Finset.range C.M,
      0 ≤ ((C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
        (C.W_lhs : ℝ) * (C.w r : ℝ)) *
        ∑ u ∈ Finset.Icc t_min N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
    intro r hr
    have hsum_nn : 0 ≤ ∑ u ∈ Finset.Icc t_min N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    by_cases hwr : 0 < C.w r
    · have hhR : (C.W_lhs : ℝ) * (C.w r : ℝ) + 1 ≤
          (C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) := by
        exact_mod_cast hSpec.hmargin r (Finset.mem_range.mp hr) hwr
      exact mul_nonneg (by linarith) hsum_nn
    · have hw0 : C.w r = 0 := by omega
      rw [hw0, Nat.cast_zero, mul_zero, sub_zero]
      exact mul_nonneg (by positivity) hsum_nn
  have hlhs_ge : (Y : ℝ) ^ (1 - γ) / (4 * (C.M : ℝ)) ≤
      ∑ r ∈ Finset.range C.M,
        ((C.W_2 : ℝ) * (C.w ((2 * r) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW r : ℝ) -
          (C.W_lhs : ℝ) * (C.w r : ℝ)) *
          ∑ u ∈ Finset.Icc t_min N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) := by
    have hsingle := Finset.single_le_sum hmarg_nn (Finset.mem_range.mpr hSpec.hrwitM)
    have hm1 : (1 : ℝ) ≤ (C.W_2 : ℝ) * (C.w ((2 * C.r_wit) % C.M) : ℝ) +
        (C.W_da : ℝ) * (C.oddW C.r_wit : ℝ) - (C.W_lhs : ℝ) * (C.w C.r_wit : ℝ) := by
      have hhR : (C.W_lhs : ℝ) * (C.w C.r_wit : ℝ) + 1 ≤
          (C.W_2 : ℝ) * (C.w ((2 * C.r_wit) % C.M) : ℝ) + (C.W_da : ℝ) * (C.oddW C.r_wit : ℝ) := by
        exact_mod_cast hSpec.hmargin C.r_wit hSpec.hrwitM hSpec.hrwitW
      linarith
    have hsum_ge_m0 :
        ρ ^ (-(m0 : ℝ) * γ) * (predModCount S C.M C.r_wit (ρ ^ m0) : ℝ) ≤
        ∑ u ∈ Finset.Icc t_min N, ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M C.r_wit (ρ ^ u) : ℝ) :=
      icc_term_le_sum (fun u => ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M C.r_wit (ρ ^ u) : ℝ))
        (fun _ => by positivity) (Finset.mem_Icc.mpr ⟨hm0_ge_tmin, hN_ge_m0⟩)
    have hterm_m0 : (Y : ℝ) ^ (1 - γ) / (4 * (C.M : ℝ)) ≤
        ρ ^ (-(m0 : ℝ) * γ) * (predModCount S C.M C.r_wit (ρ ^ m0) : ℝ) := by
      have hm0_exp' : (Y : ℝ) ^ (-γ) ≤ ρ ^ (-(m0 : ℝ) * γ) := by
        rw [neg_mul]; exact hm0_exp
      rw [hY1γ_eq, show (Y : ℝ) * (Y : ℝ) ^ (-γ) / (4 * (C.M : ℝ)) =
        (Y : ℝ) ^ (-γ) * ((Y : ℝ) / (4 * (C.M : ℝ))) by ring]
      exact mul_le_mul hm0_exp' hP_rwit (by positivity) (by positivity)
    exact le_trans (by simpa [one_mul] using mul_le_mul hm1 (le_trans hterm_m0 hsum_ge_m0) (by positivity) (by linarith)) hsingle
  have hB0_le :
      (C.W_da : ℝ) * ∑ r ∈ Finset.range C.M, (C.oddW r : ℝ) *
        ∑ u ∈ Finset.Icc t_min (min (t_min + C.da - 1) N),
          ρ ^ (-(u : ℝ) * γ) * (predModCount S C.M r (ρ ^ u) : ℝ) ≤ B0_max := by
    have hB := axb_B0_le_max hSpec S t_min N
    exact le_trans hB hB0_eq.le
  have hTOP := axb_TOP_le hSpec S N
  have hρN_ge_X2 : (X : ℝ) / 2 ≤ ρ ^ N := by
    have : ρ ^ (N + 1) = ρ ^ N * ρ := pow_succ _ _
    nlinarith [hrb.2.1, show (0 : ℝ) ≤ ρ ^ N by positivity]
  have hρN_exp : ρ ^ (-(N : ℝ) * γ) ≤ 2 * (X : ℝ) ^ (-γ) := by
    have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have h1 : (ρ ^ N) ^ (-γ) ≤ ((X : ℝ) / 2) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hρN_ge_X2 (by linarith)
    have h2 : ρ ^ (-(N : ℝ) * γ) = (ρ ^ N) ^ (-γ) := by
      rw [← Real.rpow_natCast ρ N, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
    have h3 : ((X : ℝ) / 2) ^ (-γ) = 2 ^ γ * (X : ℝ) ^ (-γ) := by
      rw [Real.div_rpow hXposR.le (by norm_num), Real.rpow_neg hXposR.le, Real.rpow_neg (by norm_num)]
      field_simp
    have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
      calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_lt1.le
        _ = 2 := Real.rpow_one 2
    rw [h2]; exact le_trans h1 (by rw [h3]; exact mul_le_mul_of_nonneg_right h2γ (by positivity))
  have hcard_le : (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) ≤ (((Finset.Icc 1 X).filter S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnI, hSn⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnfl⟩
      have hnX : n ≤ X := by
        have h1 : (n : ℝ) ≤ ρ ^ N := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le (by positivity))
        exact_mod_cast (le_trans h1 hN_le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hSn⟩
  exact axb_scaled_algebra hMposR hCtop_pos (by exact_mod_cast hX1)
    (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hlhs_ge hmellin hTOP hB0_le hB0_half hCtop_coef hρN_exp hcard_le

/-- **Generic `AxbKrasikovCert` Large-`Y` Scaled `E(Y)` Lower Bound**:
for ANY valid `C` (BOTH `bPlus = true` and `bPlus = false`!), there exist `Y₀ ≥ 1` and `c > 0`
such that for all `Y₀ ≤ Y ≤ X`:
`c * X^γ * Y^(1 - γ) ≤ #{n ∈ [1, X] : ∃ k, compIterPM C.a (if C.bPlus then 1 else -1) k n ≤ Y}`.
(Note: for `bPlus = true`, `Y₀ = 1` works too via `axb_pos_witness_count` at `s = 1` when `r_wit = 1`!) -/
theorem axb_scaled_count_large {C : AxbKrasikovCert} (hV : C.validBool = true) :
    ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ X Y : ℕ, Y₀ ≤ Y → Y ≤ X →
      c * (X : ℝ) ^ ((C.gn : ℝ) / (C.gd : ℝ)) * (Y : ℝ) ^ (1 - (C.gn : ℝ) / (C.gd : ℝ)) ≤
        (((Finset.Icc 1 X).filter (dropTargetPM C.a (if C.bPlus then 1 else -1) Y)).card : ℝ) := by
  have hSpec := AxbKrasikovCert.toValidSpec hV
  have hrb := axb_rho_bounds hSpec
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (C.q : ℝ))
  let γ : ℝ := (C.gn : ℝ) / (C.gd : ℝ)
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]
    have hgd0 : (0 : ℝ) < (C.gd : ℝ) := by exact_mod_cast Nat.lt_trans hSpec.hgn hSpec.hgd
    exact (div_lt_one hgd0).mpr (by exact_mod_cast hSpec.hgd)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  have hq0 : (0 : ℝ) < (C.q : ℝ) := by exact_mod_cast hSpec.hq
  have hgap_pos : 0 < (C.a : ℝ) - 2 * ρ ^ C.da := by linarith [hrb.2.2.2.1]
  have hMpos : 0 < C.M := axb_M_pos C hSpec.ha5
  let x_min_nat : ℕ := if C.bPlus then 1 else Nat.ceil (1 / ((C.a : ℝ) - 2 * ρ ^ C.da)) + 2 ^ C.q + 1
  let t_min : ℕ := if C.bPlus then 0 else Nat.log 2 (x_min_nat ^ C.q) + C.q + 1
  have ht_min : C.bPlus = true ∨ C.q ≤ t_min := by
    cases hbp : C.bPlus
    · right; simp only [t_min, hbp, Bool.false_eq_true, ↓reduceIte]; omega
    · left; rfl
  have hxmin_le : (x_min_nat : ℝ) ≤ ρ ^ t_min := by
    cases hbp : C.bPlus
    · rw [hrb.2.2.1 t_min]
      have h1 : x_min_nat ^ C.q < 2 ^ (Nat.log 2 (x_min_nat ^ C.q) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (x_min_nat ^ C.q)
      have h2 : Nat.log 2 (x_min_nat ^ C.q) + 1 ≤ t_min := by
        dsimp only [t_min]; rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hnat : x_min_nat ^ C.q < 2 ^ t_min := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
      have hR : (x_min_nat : ℝ) ^ C.q < ((2 : ℝ) ^ ((t_min : ℝ) / (C.q : ℝ))) ^ C.q := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((t_min : ℝ) / (C.q : ℝ))) C.q,
          ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]
        exact_mod_cast hnat
      exact le_of_pow_le_pow_left₀ hSpec.hq.ne' (by positivity) hR.le
    · dsimp only [x_min_nat, t_min]; simp [hbp]
  have hcut : ∀ t : ℕ, t_min ≤ t →
      if C.bPlus then 2 * ρ ^ (t + C.da) ≤ (C.a : ℝ) * ρ ^ t
      else 2 * ρ ^ (t + C.da) + 1 ≤ (C.a : ℝ) * ρ ^ t := by
    intro t ht
    cases hbp : C.bPlus
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hρt : (x_min_nat : ℝ) ≤ ρ ^ t := le_trans hxmin_le (pow_le_pow_right₀ hrb.1 ht)
      have hceil : 1 / ((C.a : ℝ) - 2 * ρ ^ C.da) ≤ (x_min_nat : ℝ) := by
        dsimp only [x_min_nat]; rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hc := Nat.le_ceil (1 / ((C.a : ℝ) - 2 * ρ ^ C.da))
        have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ C.q := one_le_pow₀ (by norm_num)
        push_cast; linarith
      have h1_le : 1 ≤ ((C.a : ℝ) - 2 * ρ ^ C.da) * ρ ^ t := by
        have h1 : 1 ≤ ((C.a : ℝ) - 2 * ρ ^ C.da) * (x_min_nat : ℝ) := by
          rw [← div_le_iff₀' hgap_pos]; exact hceil
        exact le_trans h1 (mul_le_mul_of_nonneg_left hρt hgap_pos.le)
      rw [pow_add]
      linarith
    · simp only [↓reduceIte, pow_add]
      have h1 : 2 * ρ ^ C.da ≤ (C.a : ℝ) := by linarith [hrb.2.2.2.1]
      nlinarith [show (0 : ℝ) ≤ ρ ^ t by positivity]
  let B0_max : ℝ := (C.W_da : ℝ) * (C.M : ℝ) * (C.wMax : ℝ) * (C.da : ℝ) * ρ ^ (t_min + C.da) + 1
  have hB0_max_pos : 0 < B0_max := by positivity
  let K_B : ℕ := Nat.ceil (8 * (C.M : ℝ) * B0_max) + 1
  let tB : ℕ := Nat.ceil (((Nat.log 2 K_B + 1 : ℕ) : ℝ) / (1 - γ)) + 1
  let Y0 : ℕ := max (8 * C.M) (max (2 ^ (t_min + 2)) (2 ^ tB))
  have hY0_ge1 : 1 ≤ Y0 := le_trans (by omega : 1 ≤ 8 * C.M) (le_max_left _ _)
  let Ctop : ℝ := (2 : ℝ) * (C.W_2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) + 1
  have hCtop_pos : 0 < Ctop := by positivity
  let c_large : ℝ := (1 : ℝ) / (16 * (C.M : ℝ) * Ctop)
  let c_small : ℝ := (1 : ℝ) / (4 * (C.M : ℝ) * (Y0 : ℝ) ^ 2 + 1)
  have hcl_pos : 0 < c_large := by dsimp only [c_large]; positivity
  have hcs_pos : 0 < c_small := by dsimp only [c_small]; positivity
  refine ⟨Y0, hY0_ge1, min c_large c_small, lt_min hcl_pos hcs_pos, fun X Y hYY0 hYX => ?_⟩
  have hY_ge_8M : 8 * C.M ≤ Y := le_trans (le_max_left _ _) hYY0
  have hY_ge_tmin : 2 ^ (t_min + 2) ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hYY0
  have hY_ge_tB : 2 ^ tB ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hYY0
  have hB0_half : B0_max ≤ (Y : ℝ) ^ (1 - γ) / (8 * (C.M : ℝ)) :=
    axb_tB_bound hMpos hB0_max_pos h1γ_pos (by simpa [K_B, tB] using hY_ge_tB)
  have hTOP_coef : (2 : ℝ) * (C.W_2 : ℝ) * (C.wMax : ℝ) * (C.q : ℝ) ≤ Ctop := by
    dsimp only [Ctop]; linarith
  have hmain := axb_scaled_count_large_body hV hSpec ht_min hcut hCtop_pos rfl hTOP_coef
    hY_ge_8M hY_ge_tmin hB0_half hYX
  have hLHS_le : min c_large c_small * (X : ℝ) ^ γ * (Y : ℝ) ^ (1 - γ) ≤
      c_large * (X : ℝ) ^ γ * (Y : ℝ) ^ (1 - γ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
  exact le_trans hLHS_le hmain

/-- **Helper: Large-`Y₀` Scaled `E(Y)` Lower Bound ⇒ Unconditional Fixed-`θ` `n^θ` Drop Theorem**
(works for ALL odd `a x ± 1`, even `7x - 1` whose `E(1) = {2^k}` is only `O(log X)`!). -/
theorem drop_lower_bound_of_scaled_count_ge_Y0 {iter : ℕ → ℕ → ℕ} {c γ : ℝ} {Y0 : ℕ}
    (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (_hY0 : 1 ≤ Y0)
    (h2 : ∀ Y n : ℕ, 1 ≤ n → ((∃ k, iter k (2 * n) ≤ Y) ↔ (∃ k, iter k n ≤ Y)))
    (h2_step : iter 1 2 = 1)
    (hscaled : ∀ X Y : ℕ, Y0 ≤ Y → Y ≤ X →
      c * (X : ℝ) ^ γ * (Y : ℝ) ^ (1 - γ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, iter k n ≤ Y)).card : ℝ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  let X_thr : ℕ := Nat.ceil (2 * ((Y0 : ℝ) + 1) ^ (1 / θ)) + 4
  let c_small : ℝ := (1 : ℝ) / ((X_thr : ℝ) ^ 2 + 1)
  refine ⟨min (c / 4) c_small, lt_min (by positivity) (by positivity), fun {X} hX => ?_⟩
  by_cases hX_sm : (⌊((X : ℝ) / 2) ^ θ⌋₊) < Y0
  · have h2_mem : (2 : ℕ) ∈ (Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, 1, ?_⟩
      rw [h2_step, Nat.cast_one]
      simpa using Real.one_lt_rpow (by norm_num) hθ0
    have hcard_ge1 : (1 : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨2, h2_mem⟩
    have hX2_lt : ((X : ℝ) / 2) ^ θ < (Y0 : ℝ) := by
      have hfl : (⌊((X : ℝ) / 2) ^ θ⌋₊ : ℝ) + 1 ≤ (Y0 : ℝ) := by exact_mod_cast hX_sm
      have hlt := Nat.lt_floor_add_one (((X : ℝ) / 2) ^ θ)
      linarith
    have hX_le_thr : (X : ℝ) ≤ (X_thr : ℝ) := by
      have h1 : (X : ℝ) / 2 ≤ ((Y0 : ℝ) + 1) ^ (1 / θ) := by
        have hpos_x2 : 0 ≤ (X : ℝ) / 2 := by positivity
        calc (X : ℝ) / 2 = (((X : ℝ) / 2) ^ θ) ^ (1 / θ) := by
              rw [← Real.rpow_mul hpos_x2, mul_one_div_cancel hθ0.ne', Real.rpow_one]
          _ ≤ ((Y0 : ℝ) + 1) ^ (1 / θ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have hc_ceil := Nat.le_ceil (2 * ((Y0 : ℝ) + 1) ^ (1 / θ))
      dsimp only [X_thr]; push_cast; linarith
    have hexp_le1 : θ + γ * (1 - θ) ≤ 1 := by nlinarith
    have hXrpow : (X : ℝ) ^ (θ + γ * (1 - θ)) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ (θ + γ * (1 - θ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hexp_le1
        _ = (X : ℝ) := Real.rpow_one _
    have hden_ge1 : (1 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 X + 1)
    have hthr_nat : 1 ≤ X_thr := by dsimp only [X_thr]; omega
    have hthr_ge1 : (1 : ℝ) ≤ (X_thr : ℝ) := by exact_mod_cast hthr_nat
    have h1 : min (c / 4) c_small * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        c_small * ((X_thr : ℝ) ^ 2 + 1) := by
      have hdiv_le : min (c / 4) c_small * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          min (c / 4) c_small * (X : ℝ) ^ (θ + γ * (1 - θ)) := div_le_self (by positivity) hden_ge1
      have hX_le2 : (X : ℝ) ≤ (X_thr : ℝ) ^ 2 + 1 := by nlinarith
      exact le_trans hdiv_le (mul_le_mul (min_le_right _ _) (le_trans hXrpow hX_le2) (by positivity) (by positivity))
    have hcs : c_small * ((X_thr : ℝ) ^ 2 + 1) = 1 := by dsimp only [c_small]; field_simp
    exact le_trans h1 (by linarith)
  · have hY_ge_Y0 : Y0 ≤ ⌊((X : ℝ) / 2) ^ θ⌋₊ := by omega
    have hle := drop_lower_bound_at_X hc hγ0 hγ1 h2 hθ0 hθ1 hX
      (fun Y _ hYX heq => hscaled X Y (heq ▸ hY_ge_Y0) hYX)
    have hmin_le : min (c / 4) c_small * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (c / 4) * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
    exact le_trans hmin_le hle

/-! ### Part 3B: Concrete `5x ± 1` and `7x ± 1` Certificates, Supercritical Basins, Coset Trap, & `n^θ` Drop Theorems -/

/-- Exact reflection of a modulo-`a^d` Krasikov–Lagarias certificate (`a*x + 1 ↔ a*x - 1`):
flips `bPlus`, negates weights `w(r) ↦ w((-r) mod M)`, and sends `r_wit ↦ M - r_wit`. -/
def AxbKrasikovCert.reflect (C : AxbKrasikovCert) : AxbKrasikovCert :=
  { C with
    bPlus := !C.bPlus
    r_wit := C.M - C.r_wit
    weights := match C.weights with | [] => [] | w0 :: tl => w0 :: tl.reverse }

/-- **`5x + 1` `d = 2` (`mod 25`, `20` weights, `γ = 1/4`) certificate** (`min_margin = +137,153`). -/
def cert5p_d2 : AxbKrasikovCert :=
  { a := 5, bPlus := true, d := 2, q := 10, da := 13, gn := 1, gd := 4,
    p_num := 13, p_den := 40, W_lhs := 100000, W_2 := 84089, W_da := 125266, r_wit := 1,
    weights := [0, 589, 703, 777, 839, 0, 498, 546, 1000, 563, 0, 288, 595, 493, 652,
      0, 457, 471, 672, 413, 0, 394, 345, 846, 710] }

/-- **`5x + 1` `d = 3` (`mod 125`, `100` weights, `γ = 29/100`) certificate** (`min_margin = +21,540`). -/
def cert5p_d3 : AxbKrasikovCert :=
  { a := 5, bPlus := true, d := 3, q := 10, da := 13, gn := 29, gd := 100,
    p_num := 3, p_den := 8, W_lhs := 100000, W_2 := 81790, W_da := 129683, r_wit := 1,
    weights := [0, 503, 616, 594, 755, 0, 275, 339, 924, 484, 0, 125, 337, 444, 416,
      0, 322, 369, 593, 284, 0, 282, 154, 591, 414, 0, 544, 524, 510, 763,
      0, 441, 395, 526, 453, 0, 188, 393, 348, 585, 0, 389, 346, 520, 189,
      0, 213, 273, 507, 641, 0, 285, 667, 625, 642, 0, 428, 413, 934, 322,
      0, 224, 540, 410, 485, 0, 277, 395, 555, 362, 0, 301, 231, 787, 482,
      0, 427, 623, 716, 430, 0, 321, 477, 1000, 425, 0, 222, 523, 232, 510,
      0, 336, 262, 620, 335, 0, 322, 295, 785, 642, 0, 508, 350, 620, 817,
      0, 427, 416, 786, 506, 0, 240, 524, 415, 506, 0, 339, 413, 395, 338,
      0, 337, 276, 811, 662] }

/-- **`5x - 1` `d = 2` (`mod 25`, `20` weights, `γ = 1/4`) tuned certificate** (`min_margin = +92,061`, `r_wit = 1`). -/
def cert5m_d2 : AxbKrasikovCert :=
  { a := 5, bPlus := false, d := 2, q := 10, da := 13, gn := 1, gd := 4,
    p_num := 13, p_den := 40, W_lhs := 100000, W_2 := 84089, W_da := 125266, r_wit := 1,
    weights := [0, 6363, 7569, 3529, 2966, 0, 4199, 4995, 3529, 4453, 0, 6301, 4995, 5349, 2966,
      0, 4199, 10000, 5297, 4497, 0, 8407, 7495, 7068, 5942] }

/-- **`5x - 1` `d = 3` (`mod 125`, `100` weights, `γ = 29/100`) reflected certificate**. -/
def cert5m_d3 : AxbKrasikovCert := cert5p_d3.reflect

/-- **`7x + 1` `d = 2` (`mod 49`, `21` `QR(7)` weights, `γ = 7/50`) certificate** (`min_margin = +238,904`). -/
def cert7p_d2 : AxbKrasikovCert :=
  { a := 7, bPlus := true, d := 2, q := 5, da := 9, gn := 7, gd := 50,
    p_num := 1, p_den := 4, W_lhs := 100000, W_2 := 90751, W_da := 118920, r_wit := 1,
    weights := [0, 818, 904, 0, 1000, 0, 0, 0, 683, 358, 0, 561, 0, 0, 0, 456, 757, 0, 398, 0, 0,
      0, 622, 490, 0, 739, 0, 0, 0, 322, 506, 0, 837, 0, 0, 0, 442, 668, 0, 762, 0, 0,
      0, 603, 689, 0, 544, 0, 0] }

/-- **`7x - 1` `d = 2` (`mod 49`, `21` `QNR(-7)` weights, `γ = 7/50`) reflected certificate**. -/
def cert7m_d2 : AxbKrasikovCert := cert7p_d2.reflect

/-- **`7x + 1` `d = 3` (`mod 343`, `147` `QR(7)` weights, `γ = 9/50`) certificate** (`min_margin = +92,960`). -/
def cert7p_d3 : AxbKrasikovCert :=
  { a := 7, bPlus := true, d := 3, q := 5, da := 9, gn := 9, gd := 50,
    p_num := 8, p_den := 25, W_lhs := 100000, W_2 := 88270, W_da := 124833, r_wit := 1,
    weights := [0, 612, 695, 0, 789, 0, 0, 0, 359, 276, 0, 603, 0, 0, 0, 261, 409, 0, 315, 0, 0,
      0, 685, 320, 0, 538, 0, 0, 0, 188, 298, 0, 554, 0, 0, 0, 359, 535, 0, 611, 0, 0,
      0, 416, 778, 0, 365, 0, 0, 0, 612, 809, 0, 789, 0, 0, 0, 388, 216, 0, 339, 0, 0,
      0, 325, 881, 0, 246, 0, 0, 0, 672, 408, 0, 608, 0, 0, 0, 214, 298, 0, 681, 0, 0,
      0, 298, 473, 0, 883, 0, 0, 0, 416, 440, 0, 413, 0, 0, 0, 612, 695, 0, 918, 0, 0,
      0, 527, 228, 0, 339, 0, 0, 0, 261, 442, 0, 246, 0, 0, 0, 387, 320, 0, 683, 0, 0,
      0, 221, 370, 0, 1000, 0, 0, 0, 281, 551, 0, 501, 0, 0, 0, 416, 763, 0, 465, 0, 0,
      0, 691, 881, 0, 834, 0, 0, 0, 464, 245, 0, 339, 0, 0, 0, 320, 838, 0, 288, 0, 0,
      0, 480, 339, 0, 538, 0, 0, 0, 242, 530, 0, 554, 0, 0, 0, 281, 473, 0, 501, 0, 0,
      0, 470, 537, 0, 365, 0, 0, 0, 712, 695, 0, 789, 0, 0, 0, 776, 216, 0, 591, 0, 0,
      0, 261, 599, 0, 261, 0, 0, 0, 387, 363, 0, 538, 0, 0, 0, 200, 298, 0, 554, 0, 0,
      0, 281, 601, 0, 501, 0, 0, 0, 485, 440, 0, 365, 0, 0, 0, 776, 734, 0, 891, 0, 0,
      0, 738, 253, 0, 422, 0, 0, 0, 466, 409, 0, 246, 0, 0, 0, 473, 320, 0, 627, 0, 0,
      0, 188, 520, 0, 600, 0, 0, 0, 318, 473, 0, 866, 0, 0, 0, 529, 440, 0, 426, 0, 0,
      0, 646, 784, 0, 1000, 0, 0, 0, 359, 216, 0, 415, 0, 0, 0, 457, 528, 0, 279, 0, 0,
      0, 387, 374, 0, 569, 0, 0, 0, 188, 365, 0, 951, 0, 0, 0, 329, 500, 0, 620, 0, 0,
      0, 440, 546, 0, 386, 0, 0] }

/-- **`7x - 1` `d = 3` (`mod 343`, `147` `QNR(-7)` weights, `γ = 9/50`) reflected certificate**. -/
def cert7m_d3 : AxbKrasikovCert := cert7p_d3.reflect

private def allRangeFuel : ℕ → (ℕ → Bool) → ℕ → ℕ → Bool
  | 0, f, lo, len => (List.range len).all (fun i => f (lo + i))
  | d + 1, f, lo, len =>
    if len ≤ 1 then (if len = 0 then true else f lo)
    else
      let half := len / 2
      allRangeFuel d f lo half && allRangeFuel d f (lo + half) (len - half)

private lemma allRangeFuel_sound (d : ℕ) (f : ℕ → Bool) (lo len : ℕ)
    (h : allRangeFuel d f lo len = true) :
    ∀ i : ℕ, lo ≤ i → i < lo + len → f i = true := by
  induction d generalizing lo len with
  | zero =>
    simp only [allRangeFuel, List.all_eq_true, List.mem_range] at h
    intro i hi1 hi2
    have hlt : i - lo < len := by omega
    simpa [show lo + (i - lo) = i by omega] using h (i - lo) hlt
  | succ d ih =>
    simp only [allRangeFuel] at h
    split_ifs at h with hle h0
    · intro i hi1 hi2; omega
    · intro i hi1 hi2
      have : i = lo := by omega
      subst this; exact h
    · simp only [Bool.and_eq_true] at h
      intro i hi1 hi2
      by_cases hi_half : i < lo + len / 2
      · exact ih lo (len / 2) h.1 i hi1 hi_half
      · exact ih (lo + len / 2) (len - len / 2) h.2 i (by omega) (by omega)

private lemma allRangeFuel_of_forall (d : ℕ) (f : ℕ → Bool) (lo len : ℕ)
    (h : ∀ i, lo ≤ i → i < lo + len → f i = true) :
    allRangeFuel d f lo len = true := by
  induction d generalizing lo len with
  | zero =>
    simp only [allRangeFuel, List.all_eq_true, List.mem_range]
    intro i hi; exact h (lo + i) (by omega) (by omega)
  | succ d ih =>
    simp only [allRangeFuel]
    split_ifs with hle h0
    · rfl
    · exact h lo le_rfl (by omega)
    · simp only [Bool.and_eq_true]
      exact ⟨ih lo (len / 2) (fun i hi1 hi2 => h i hi1 (by omega)),
        ih (lo + len / 2) (len - len / 2) (fun i hi1 hi2 => h i (by omega) (by omega))⟩

private def findRangeFuel : ℕ → (ℕ → Bool) → ℕ → ℕ → Option ℕ
  | 0, f, lo, len => ((List.range len).map (lo + ·)).find? f
  | d + 1, f, lo, len =>
    if len ≤ 1 then (if len = 0 then none else if f lo then some lo else none)
    else
      let half := len / 2
      match findRangeFuel d f lo half with
      | some u => some u
      | none => findRangeFuel d f (lo + half) (len - half)

private lemma list_range_map_add (lo a b : ℕ) :
    (List.range (a + b)).map (lo + ·) =
    (List.range a).map (lo + ·) ++ (List.range b).map ((lo + a) + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton,
      List.range_succ, List.map_append, List.map_singleton, ih, List.append_assoc]
    congr 3; omega

private lemma list_find?_append {α : Type} (l₁ l₂ : List α) (p : α → Bool) :
    (l₁ ++ l₂).find? p = match l₁.find? p with | some x => some x | none => l₂.find? p := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons]
    cases hpa : p a
    · simp [ih]
    · simp

private lemma findRangeFuel_eq_find? (d : ℕ) (f : ℕ → Bool) (lo len : ℕ) :
    findRangeFuel d f lo len = ((List.range len).map (lo + ·)).find? f := by
  induction d generalizing lo len with
  | zero => rfl
  | succ d ih =>
    simp only [findRangeFuel]
    split_ifs with hle h0 hfl
    · subst h0; simp
    · have h1 : len = 1 := by omega
      rw [h1]; simp [hfl]
    · have h1 : len = 1 := by omega
      have hff : f lo = false := Bool.eq_false_iff.mpr hfl
      rw [h1]; simp [hff]
    · have heq : len = len / 2 + (len - len / 2) := by omega
      conv_rhs => rw [heq, list_range_map_add, list_find?_append]
      rw [ih lo (len / 2), ih (lo + len / 2) (len - len / 2)]
      cases List.find? f (List.map (fun x => lo + x) (List.range (len / 2))) <;> rfl

private lemma list_find?_congr {α : Type} (l : List α) {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.find? f = l.find? g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.find?_cons]
    rw [h a (List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private inductive BalTree (α : Type) : Type
  | leaf : α → BalTree α
  | node : ℕ → BalTree α → BalTree α → BalTree α

private def BalTree.get {α : Type} : BalTree α → ℕ → α
  | .leaf a, _ => a
  | .node h l r, i => if i < h then l.get i else r.get (i - h)

private lemma list_getD_drop {α : Type} (l : List α) (h j : ℕ) (d : α) :
    (l.drop h).getD j d = l.getD (h + j) d := by
  induction h generalizing l with
  | zero => simp
  | succ h ih =>
    cases l with
    | nil => simp
    | cons a t => simp only [List.drop_succ_cons, List.getD_cons_succ, Nat.succ_add]; exact ih t

private def BalTree.ofListLin {α : Type} (defaultVal : α) : List α → BalTree α
  | [] => .leaf defaultVal
  | a :: t => .node 1 (.leaf a) (ofListLin defaultVal t)

private lemma BalTree.get_ofListLin {α : Type} (defaultVal : α) (l : List α) (i : ℕ) :
    (BalTree.ofListLin defaultVal l).get i = l.getD i defaultVal := by
  induction l generalizing i with
  | nil => simp [BalTree.ofListLin, BalTree.get]
  | cons a t ih =>
    simp only [BalTree.ofListLin, BalTree.get]
    split_ifs with hi
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · cases i with
      | zero => omega
      | succ k => simpa [Nat.succ_sub_one] using ih k

private def fastLen {α : Type} (acc : ℕ) : List α → ℕ
  | [] => acc
  | [_] => acc + 1
  | [_, _] => acc + 2
  | [_, _, _] => acc + 3
  | [_, _, _, _] => acc + 4
  | [_, _, _, _, _] => acc + 5
  | [_, _, _, _, _, _] => acc + 6
  | [_, _, _, _, _, _, _] => acc + 7
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: t => fastLen (acc + 8) t

private lemma fastLen_eq {α : Type} (acc : ℕ) (l : List α) :
    fastLen acc l = acc + l.length := by
  match l with
  | [] => simp [fastLen]
  | [_] => simp [fastLen]
  | [_, _] => simp [fastLen]
  | [_, _, _] => simp [fastLen]
  | [_, _, _, _] => simp [fastLen]
  | [_, _, _, _, _] => simp [fastLen]
  | [_, _, _, _, _, _] => simp [fastLen]
  | [_, _, _, _, _, _, _] => simp [fastLen]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: t =>
    simp only [fastLen]
    rw [fastLen_eq (acc + 8) t]
    simp only [List.length_cons]
    omega

private def dropFast {α : Type} : ℕ → List α → List α
  | 0, l => l
  | 1, _ :: t => t
  | 2, _ :: _ :: t => t
  | 3, _ :: _ :: _ :: t => t
  | 4, _ :: _ :: _ :: _ :: t => t
  | 5, _ :: _ :: _ :: _ :: _ :: t => t
  | 6, _ :: _ :: _ :: _ :: _ :: _ :: t => t
  | 7, _ :: _ :: _ :: _ :: _ :: _ :: _ :: t => t
  | n + 8, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: t => dropFast n t
  | _, _ => []

private lemma dropFast_eq {α : Type} (n : ℕ) (l : List α) :
    dropFast n l = l.drop n := by
  match n, l with
  | 0, l => simp [dropFast]
  | 1, _ :: t => simp [dropFast]
  | 2, _ :: _ :: t => simp [dropFast]
  | 3, _ :: _ :: _ :: t => simp [dropFast]
  | 4, _ :: _ :: _ :: _ :: t => simp [dropFast]
  | 5, _ :: _ :: _ :: _ :: _ :: t => simp [dropFast]
  | 6, _ :: _ :: _ :: _ :: _ :: _ :: t => simp [dropFast]
  | 7, _ :: _ :: _ :: _ :: _ :: _ :: _ :: t => simp [dropFast]
  | n + 8, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: t =>
    simp only [dropFast]
    rw [dropFast_eq n t]
    rfl
  | _ + 1, [] => simp [dropFast]
  | _ + 2, [_] => simp [dropFast]
  | _ + 3, [_, _] => simp [dropFast]
  | _ + 4, [_, _, _] => simp [dropFast]
  | _ + 5, [_, _, _, _] => simp [dropFast]
  | _ + 6, [_, _, _, _, _] => simp [dropFast]
  | _ + 7, [_, _, _, _, _, _] => simp [dropFast]
  | _ + 8, [_, _, _, _, _, _, _] => simp [dropFast]

private def BalTree.ofListFuel {α : Type} (d : ℕ) (defaultVal : α) (n : ℕ) (l : List α) : BalTree α :=
  match d with
  | 0 => BalTree.ofListLin defaultVal l
  | d + 1 =>
    if n ≤ 1 then .leaf (l.headD defaultVal)
    else
      let h := n / 2
      .node h (ofListFuel d defaultVal h l) (ofListFuel d defaultVal (n - h) (dropFast h l))

private lemma BalTree.get_ofListFuel {α : Type} (d : ℕ) (defaultVal : α) (n : ℕ) (l : List α)
    (i : ℕ) (hin : i < n) :
    (BalTree.ofListFuel d defaultVal n l).get i = l.getD i defaultVal := by
  induction d generalizing n l i with
  | zero => exact BalTree.get_ofListLin defaultVal l i
  | succ d ih =>
    simp only [BalTree.ofListFuel]
    split_ifs with hn
    · have hi0 : i = 0 := by omega
      subst hi0
      cases l <;> simp [BalTree.get]
    · simp only [BalTree.get]
      by_cases hih : i < n / 2
      · simp only [hih, ↓reduceIte]; exact ih (n / 2) l i hih
      · simp only [hih, ↓reduceIte]
        rw [ih (n - n / 2) (dropFast (n / 2) l) (i - n / 2) (by omega), dropFast_eq, list_getD_drop]
        congr 1; omega

private def BalTree.tabulateLin {α : Type} (f : ℕ → α) : ℕ → ℕ → BalTree α
  | lo, 0 => .leaf (f lo)
  | lo, k + 1 => .node 1 (.leaf (f lo)) (tabulateLin f (lo + 1) k)

private lemma BalTree.get_tabulateLin {α : Type} (f : ℕ → α) (lo n i : ℕ) (hi : i < n) :
    (BalTree.tabulateLin f lo n).get i = f (lo + i) := by
  induction n generalizing lo i with
  | zero => omega
  | succ k ih =>
    simp only [BalTree.tabulateLin, BalTree.get]
    split_ifs with hi1
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · rw [ih (lo + 1) (i - 1) (by omega)]
      congr 1; omega

private def BalTree.tabulateFuel {α : Type} (d : ℕ) (f : ℕ → α) (lo len : ℕ) : BalTree α :=
  match d with
  | 0 => BalTree.tabulateLin f lo len
  | d + 1 =>
    if len ≤ 1 then .leaf (f lo)
    else
      let h := len / 2
      .node h (tabulateFuel d f lo h) (tabulateFuel d f (lo + h) (len - h))

private lemma BalTree.get_tabulateFuel {α : Type} (d : ℕ) (f : ℕ → α) (lo len i : ℕ) (hi : i < len) :
    (BalTree.tabulateFuel d f lo len).get i = f (lo + i) := by
  induction d generalizing lo len i with
  | zero => exact BalTree.get_tabulateLin f lo len i hi
  | succ d ih =>
    simp only [BalTree.tabulateFuel]
    split_ifs with hle
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · simp only [BalTree.get]
      by_cases hih : i < len / 2
      · simp only [hih, ↓reduceIte]; exact ih lo (len / 2) i hih
      · simp only [hih, ↓reduceIte]
        rw [ih (lo + len / 2) (len - len / 2) (i - len / 2) (by omega)]
        congr 1; omega

private def sumRangeFuel : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, f, lo, len => ((List.range len).map (fun i => f (lo + i))).sum
  | d + 1, f, lo, len =>
    if len ≤ 1 then (if len = 0 then 0 else f lo)
    else
      let h := len / 2
      sumRangeFuel d f lo h + sumRangeFuel d f (lo + h) (len - h)

private lemma sumRangeFuel_eq (d : ℕ) (f : ℕ → ℕ) (lo len : ℕ) :
    sumRangeFuel d f lo len = ∑ i ∈ Finset.range len, f (lo + i) := by
  induction d generalizing lo len with
  | zero =>
    simp only [sumRangeFuel]
    induction len with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]
  | succ d ih =>
    simp only [sumRangeFuel]
    split_ifs with hle h0
    · subst h0; simp
    · have h1 : len = 1 := by omega
      rw [h1]; simp
    · have heq : len = len / 2 + (len - len / 2) := by omega
      rw [ih lo (len / 2), ih (lo + len / 2) (len - len / 2)]
      conv_rhs => rw [heq, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; omega

private def sumListBinFuel : ℕ → (ℕ → ℕ) → ℕ → List ℕ → ℕ
  | 0, g, _, l => (l.map g).sum
  | d + 1, g, n, l =>
    if n ≤ 1 then (if n = 0 then 0 else g (l.headD 0))
    else
      let h := n / 2
      sumListBinFuel d g h (l.take h) + sumListBinFuel d g (n - h) (l.drop h)

private lemma sumListBinFuel_eq (d : ℕ) (g : ℕ → ℕ) (n : ℕ) (l : List ℕ) (hl : l.length = n) :
    sumListBinFuel d g n l = (l.map g).sum := by
  induction d generalizing n l with
  | zero => rfl
  | succ d ih =>
    simp only [sumListBinFuel]
    split_ifs with hle h0
    · subst h0; cases l <;> simp_all
    · rcases List.length_eq_one_iff.mp (by omega : l.length = 1) with ⟨a, rfl⟩
      simp
    · rw [ih (n / 2) (l.take (n / 2)) (by simp [hl]; omega),
        ih (n - n / 2) (l.drop (n / 2)) (by simp [hl]),
        ← List.sum_append, ← List.map_append, List.take_append_drop]

private def fastValidBool (C : AxbKrasikovCert) : Bool :=
  let m := C.M
  let mp := C.Mprev
  let wt := BalTree.ofListFuel 10 0 m C.weights
  let wf : ℕ → ℕ := fun r => wt.get r
  let inCDomF : ℕ → Bool := fun u =>
    allRangeFuel 10 (fun j => decide (0 < wf (u + j * mp))) 0 C.a
  let inCDomTab := BalTree.tabulateFuel 10 inCDomF 0 mp
  let inCDomTF : ℕ → Bool := fun u => inCDomTab.get u
  let fiberMinF : ℕ → ℕ := fun u =>
    (List.range C.a).foldl (fun acc j => min acc (wf (u + j * mp))) (wf u)
  let preCDomF : ℕ → Option ℕ := fun r =>
    findRangeFuel 10 (fun u => decide (C.oddTarget u == r) && inCDomTF u) 0 mp
  let oddWTab := BalTree.tabulateFuel 10 (fun r =>
    match preCDomF r with | some u => fiberMinF u | none => 0) 0 m
  let oddWF : ℕ → ℕ := fun r => oddWTab.get r
  decide (5 ≤ C.a) && (decide (C.a % 2 = 1) && (decide (2 ≤ C.d) &&
  (decide (0 < C.q) && (decide (0 < C.da) && (decide (0 < C.gn) && (decide (C.gn < C.gd) &&
  (decide (0 < C.W_lhs) && (decide (0 < C.p_den) &&
  (decide (0 < C.r_wit) && (decide (C.r_wit < m) && (decide (0 < wf C.r_wit) &&
  (decide (fastLen 0 C.weights = m) && (decide (wf 0 = 0) &&
  (decide (2 ^ C.da * 2 ^ C.q < C.a ^ C.q) &&
  (decide (C.W_2 ^ C.gd * 2 ^ C.gn ≤ C.W_lhs ^ C.gd) &&
  (decide (C.W_da ^ C.p_den ≤ 2 ^ C.p_num * C.W_lhs ^ C.p_den) &&
  (decide (C.p_num * C.q * C.gd ≤ C.p_den * C.da * C.gn) &&
  (allRangeFuel 10 (fun r => if 0 < wf r then decide (0 < wf ((2 * r) % m)) else true) 0 m &&
  (allRangeFuel 10 (fun u =>
    if inCDomTF u then
      decide (0 < u) && (decide (C.oddTarget u < m) &&
      (decide (0 < wf (C.oddTarget u)) &&
      (match preCDomF (C.oddTarget u) with
       | some u' => decide (u' = u)
       | none => false)))
    else true) 0 mp &&
  (allRangeFuel 10 (fun r =>
    match preCDomF r with
    | some u => decide (u < mp) && (inCDomTF u && decide (C.oddTarget u = r))
    | none => true) 0 m &&
  (allRangeFuel 10 (fun r =>
    if 0 < wf r then decide (C.W_lhs * wf r < C.W_2 * wf ((2 * r) % m) + C.W_da * oddWF r) else true) 0 m &&
  (if C.bPlus then
    allRangeFuel 10 (fun r => if 0 < oddWF r then decide (C.a / 2 < r) else true) 0 m
   else true))))))))))))))))))))))

private theorem fastValidBool_sound {C : AxbKrasikovCert} (hF : fastValidBool C = true) :
    C.validBool = true := by
  have hF' := hF
  dsimp only [fastValidBool] at hF'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hF'
  rcases hF' with ⟨ha5, ha_odd, hd2, hq, hda, hgn, hgd, hWlhs, hpden, hrwit1, hrwitM, hrwitW,
    hlen, hw0, hrho_da, hW2, hWda, hp_exp, h2mul, hcdom, hpre, hmarg, hb0⟩
  have hMpos : 0 < C.M := axb_M_pos C ha5
  have hMeq : C.a * C.Mprev = C.M := axb_M_eq C hd2
  have hw_eq : ∀ r < C.M, (BalTree.ofListFuel 10 0 C.M C.weights).get r = C.w r :=
    fun r hr => BalTree.get_ofListFuel 10 0 C.M C.weights r hr
  have hinC_eq : ∀ u < C.Mprev,
      allRangeFuel 10 (fun j => decide (0 < (BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev))) 0 C.a =
      C.inCDom u := by
    intro u hu
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      unfold AxbKrasikovCert.inCDom; rw [List.all_eq_true]; intro j hj
      have hja : j < C.a := List.mem_range.mp hj
      have hlt : u + j * C.Mprev < C.M := by
        have h1 : j + 1 ≤ C.a := hja
        have h2 : (j + 1) * C.Mprev ≤ C.a * C.Mprev := Nat.mul_le_mul_right C.Mprev h1
        nlinarith [hMeq]
      have h1 := allRangeFuel_sound 10 _ 0 C.a h j (Nat.zero_le j) (by omega)
      rwa [hw_eq _ hlt] at h1
    · intro h
      unfold AxbKrasikovCert.inCDom at h; rw [List.all_eq_true] at h
      refine allRangeFuel_of_forall 10 _ 0 C.a (fun j _ hj => ?_)
      have hja : j < C.a := by omega
      have hlt : u + j * C.Mprev < C.M := by
        have h1 : j + 1 ≤ C.a := hja
        have h2 : (j + 1) * C.Mprev ≤ C.a * C.Mprev := Nat.mul_le_mul_right C.Mprev h1
        nlinarith [hMeq]
      rw [hw_eq _ hlt]
      exact h j (List.mem_range.mpr hja)
  have hinCT_eq : ∀ u < C.Mprev,
      (BalTree.tabulateFuel 10
        (fun u => allRangeFuel 10 (fun j => decide (0 < (BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev))) 0 C.a)
        0 C.Mprev).get u = C.inCDom u := by
    intro u hu
    rw [BalTree.get_tabulateFuel 10 _ 0 C.Mprev u hu, Nat.zero_add, hinC_eq u hu]
  have hfib_eq : ∀ u < C.Mprev,
      (List.range C.a).foldl (fun acc j => min acc ((BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev)))
        ((BalTree.ofListFuel 10 0 C.M C.weights).get u) = C.fiberMin u := by
    intro u hu
    unfold AxbKrasikovCert.fiberMin
    have huM : u < C.M := by
      have h1 : 1 * C.Mprev ≤ C.a * C.Mprev := Nat.mul_le_mul_right C.Mprev (by omega)
      omega
    rw [hw_eq u huM]
    have hfold : ∀ (l : List ℕ) (acc : ℕ), (∀ j ∈ l, j < C.a) →
        l.foldl (fun a j => min a ((BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev))) acc =
        l.foldl (fun a j => min a (C.w (u + j * C.Mprev))) acc := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons j t ih =>
        intro acc hj
        have hja : j < C.a := hj j (List.mem_cons_self)
        have hlt : u + j * C.Mprev < C.M := by
          have h1 : j + 1 ≤ C.a := hja
          have h2 : (j + 1) * C.Mprev ≤ C.a * C.Mprev := Nat.mul_le_mul_right C.Mprev h1
          nlinarith [hMeq]
        simp only [List.foldl_cons]
        rw [hw_eq _ hlt]
        exact ih _ fun x hx => hj x (List.mem_cons_of_mem j hx)
    exact hfold (List.range C.a) _ fun j hj => List.mem_range.mp hj
  have hpre_eq : ∀ r : ℕ,
      findRangeFuel 10 (fun u =>
        decide (C.oddTarget u == r) &&
        (BalTree.tabulateFuel 10
          (fun u => allRangeFuel 10 (fun j => decide (0 < (BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev))) 0 C.a)
          0 C.Mprev).get u) 0 C.Mprev = C.preCDom r := by
    intro r
    rw [findRangeFuel_eq_find?]
    simp only [Nat.zero_add, List.map_id']
    unfold AxbKrasikovCert.preCDom
    apply list_find?_congr
    intro u hu
    rw [Bool.and_comm, hinCT_eq u (List.mem_range.mp hu)]
  have hoddW_eq : ∀ r < C.M,
      (BalTree.tabulateFuel 10 (fun r =>
        match findRangeFuel 10 (fun u =>
          decide (C.oddTarget u == r) &&
          (BalTree.tabulateFuel 10
            (fun u => allRangeFuel 10 (fun j => decide (0 < (BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev))) 0 C.a)
            0 C.Mprev).get u) 0 C.Mprev with
        | some u => (List.range C.a).foldl (fun acc j => min acc ((BalTree.ofListFuel 10 0 C.M C.weights).get (u + j * C.Mprev)))
            ((BalTree.ofListFuel 10 0 C.M C.weights).get u)
        | none => 0) 0 C.M).get r = C.oddW r := by
    intro r hr
    rw [BalTree.get_tabulateFuel 10 _ 0 C.M r hr, Nat.zero_add, hpre_eq r]
    unfold AxbKrasikovCert.oddW
    cases hpc : C.preCDom r with
    | none => rfl
    | some u =>
      have hu_lt : u < C.Mprev := by
        unfold AxbKrasikovCert.preCDom at hpc
        exact List.mem_range.mp (List.mem_of_find?_eq_some hpc)
      exact hfib_eq u hu_lt
  unfold AxbKrasikovCert.validBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨ha5, ha_odd, hd2, hq, hda, hgn, hgd, hWlhs, hpden, hrwit1, hrwitM, ?_, ?_, ?_, hrho_da, hW2, hWda, hp_exp,
    ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hw_eq C.r_wit hrwitM]
  · simpa [fastLen_eq] using hlen
  · rwa [← hw_eq 0 hMpos]
  · intro r hr
    have hthis := allRangeFuel_sound 10 _ 0 C.M h2mul r (Nat.zero_le r) (by omega)
    simp only [hw_eq r hr, hw_eq ((2 * r) % C.M) (Nat.mod_lt _ hMpos)] at hthis
    exact hthis
  · intro u hu
    have hthis := allRangeFuel_sound 10 _ 0 C.Mprev hcdom u (Nat.zero_le u) (by omega)
    cases hcu : C.inCDom u
    · simp
    · simp only [hinCT_eq u hu, hpre_eq (C.oddTarget u), hcu, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hthis ⊢
      rcases hthis with ⟨hu0, hot, hwot, hm⟩
      rw [← hw_eq (C.oddTarget u) hot]
      exact ⟨hu0, hot, hwot, hm⟩
  · intro r hr
    have hthis := allRangeFuel_sound 10 _ 0 C.M hpre r (Nat.zero_le r) (by omega)
    cases hpc : C.preCDom r with
    | none => simp
    | some u =>
      simp only [hpre_eq r, hpc, Bool.and_eq_true, decide_eq_true_eq] at hthis ⊢
      simpa only [hinCT_eq u hthis.1] using hthis
  · intro r hr
    have hthis := allRangeFuel_sound 10 _ 0 C.M hmarg r (Nat.zero_le r) (by omega)
    simp only [hw_eq r hr, hw_eq ((2 * r) % C.M) (Nat.mod_lt _ hMpos), hoddW_eq r hr] at hthis
    exact hthis
  · cases hbp : C.bPlus
    · simp
    · rw [hbp] at hb0
      simp only [↓reduceIte] at hb0
      simp only [↓reduceIte, List.all_eq_true, List.mem_range]
      intro r hr
      have hthis := allRangeFuel_sound 10 _ 0 C.M hb0 r (Nat.zero_le r) (by omega)
      simp only [hoddW_eq r hr] at hthis
      exact hthis

theorem cert5p_d2_valid : cert5p_d2.validBool = true := fastValidBool_sound (by decide)
theorem cert5p_d3_valid : cert5p_d3.validBool = true := fastValidBool_sound (by decide)
theorem cert5m_d2_valid : cert5m_d2.validBool = true := fastValidBool_sound (by decide)
theorem cert5m_d3_valid : cert5m_d3.validBool = true := fastValidBool_sound (by decide)
theorem cert7p_d2_valid : cert7p_d2.validBool = true := fastValidBool_sound (by decide)
theorem cert7m_d2_valid : cert7m_d2.validBool = true := fastValidBool_sound (by decide)
theorem cert7p_d3_valid : cert7p_d3.validBool = true := fastValidBool_sound (by decide)
theorem cert7m_d3_valid : cert7m_d3.validBool = true := fastValidBool_sound (by decide)

private lemma basinPM_closed_step {a : ℕ} {bPlus : Bool} {T : List ℕ}
    (hstep : ∀ t ∈ T, compStepPM a (if bPlus then 1 else -1) t ∈ T) :
    ∀ t ∈ T, ∃ P : ℕ, 1 ≤ P ∧ compIterPM a (if bPlus then 1 else -1) P t ∈ T := by
  intro t ht
  exact ⟨1, le_rfl, hstep t ht⟩

private lemma compIterPM_mem_of_closed {a : ℕ} {ε : ℤ} {T : List ℕ}
    (hstep : ∀ t ∈ T, compStepPM a ε t ∈ T) {k n : ℕ} (hn : n ∈ T) :
    compIterPM a ε k n ∈ T := by
  induction k generalizing n with
  | zero => rw [compIterPM_zero]; exact hn
  | succ k ih =>
    unfold compIterPM at ih ⊢
    rw [Function.iterate_succ_apply]
    exact ih (hstep n hn)

private lemma basinPM_singleton_eq_cycle {a : ℕ} {ε : ℤ} {s : ℕ} {T : List ℕ}
    (hsT : s ∈ T) (_hstep : ∀ t ∈ T, compStepPM a ε t ∈ T)
    (hreach : ∀ t ∈ T, ∃ d : ℕ, compIterPM a ε d t = s) (n : ℕ) :
    basinPM a ε [s] n ↔ basinPM a ε T n := by
  constructor
  · rintro ⟨k, hk⟩
    simp only [List.mem_singleton] at hk
    exact ⟨k, hk ▸ hsT⟩
  · rintro ⟨k, hk⟩
    rcases hreach _ hk with ⟨d, hd⟩
    refine ⟨d + k, ?_⟩
    simp only [List.mem_singleton]
    unfold compIterPM at hd ⊢
    rwa [Function.iterate_add_apply]

private lemma basinPM_disjoint_of_closed {a : ℕ} {ε : ℤ} {T₁ T₂ : List ℕ}
    (h1 : ∀ t ∈ T₁, compStepPM a ε t ∈ T₁) (h2 : ∀ t ∈ T₂, compStepPM a ε t ∈ T₂)
    (hdisj : ∀ x ∈ T₁, x ∉ T₂) (n : ℕ) :
    ¬ (basinPM a ε T₁ n ∧ basinPM a ε T₂ n) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  by_cases hle : k₁ ≤ k₂
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hmem : compIterPM a ε (k₁ + d) n ∈ T₁ := by
      unfold compIterPM
      rw [add_comm, Function.iterate_add_apply]
      exact compIterPM_mem_of_closed h1 hk₁
    exact hdisj _ hmem hk₂
  · have hge : k₂ ≤ k₁ := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hmem : compIterPM a ε (k₂ + d) n ∈ T₂ := by
      unfold compIterPM
      rw [add_comm, Function.iterate_add_apply]
      exact compIterPM_mem_of_closed h2 hk₂
    exact hdisj _ hk₁ hmem

/-- **`5x + 1` ALL THREE Disjoint Basins (`{1}, {13}, {17}`): Supercritical `X^{1/4}` & `X^{29/100}` Lower Bounds**:
every one of the three known `5x + 1` cycle basins has `≥ c * X^{1/4}` (and `≥ c' * X^{29/100}`) witnesses in `[1, X]`,
and the three basins are pairwise disjoint! -/
theorem basin_5p_1_ge_1_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [1])).card : ℝ) := by
  let T1 : List ℕ := [1, 3, 8, 4, 2]
  have hcl : ∀ t ∈ T1, compStepPM 5 1 t ∈ T1 := by decide
  have hr : ∀ t ∈ T1, ∃ d : ℕ, compIterPM 5 1 d t = 1 := fun t ht => by
    have ha : (T1.all fun x => (List.range 6).any fun d => decide (compIterPM 5 1 d x = 1)) = true := by decide
    rw [List.all_eq_true] at ha
    have := ha t ht
    rw [List.any_eq_true] at this
    rcases this with ⟨d, _, hd⟩
    exact ⟨d, decide_eq_true_eq.mp hd⟩
  have hS := basinPM_backwardClosed 5 true T1 (basinPM_closed_step hcl)
  have heq : ∀ n, basinPM 5 1 [1] n ↔ basinPM 5 1 T1 n :=
    basinPM_singleton_eq_cycle (by decide) hcl hr
  rcases axb_pos_witness_count cert5p_d2_valid rfl hS (s := 1) (by omega) ⟨0, by decide⟩ (by decide)
    with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 1 X).filter (basinPM 5 1 T1) = (Finset.Icc 1 X).filter (basinPM 5 1 [1]) := by
    ext n; simp [heq n]
  have hbdX := hbd X hX
  simp only [↓reduceIte] at hbdX
  have hγ : (cert5p_d2.gn : ℝ) / (cert5p_d2.gd : ℝ) = (1 : ℝ) / 4 := by
    rw [show cert5p_d2.gn = 1 from rfl, show cert5p_d2.gd = 4 from rfl]; norm_num
  rw [hfilt, hγ] at hbdX
  exact hbdX

theorem basin_5p_13_ge_1_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X →
      c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [13])).card : ℝ) := by
  let T13 : List ℕ := [13, 33, 83, 208, 104, 52, 26]
  have hcl : ∀ t ∈ T13, compStepPM 5 1 t ∈ T13 := by decide
  have hr : ∀ t ∈ T13, ∃ d : ℕ, compIterPM 5 1 d t = 13 := fun t ht => by
    have ha : (T13.all fun x => (List.range 8).any fun d => decide (compIterPM 5 1 d x = 13)) = true := by decide
    rw [List.all_eq_true] at ha
    have := ha t ht
    rw [List.any_eq_true] at this
    rcases this with ⟨d, _, hd⟩
    exact ⟨d, decide_eq_true_eq.mp hd⟩
  have hS := basinPM_backwardClosed 5 true T13 (basinPM_closed_step hcl)
  have heq : ∀ n, basinPM 5 1 [13] n ↔ basinPM 5 1 T13 n :=
    basinPM_singleton_eq_cycle (by decide) hcl hr
  rcases axb_pos_witness_count cert5p_d2_valid rfl hS (s := 13) (by omega) ⟨0, by decide⟩ (by decide)
    with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 1 X).filter (basinPM 5 1 T13) = (Finset.Icc 1 X).filter (basinPM 5 1 [13]) := by
    ext n; simp [heq n]
  have hbdX := hbd X hX
  simp only [↓reduceIte] at hbdX
  have hγ : (cert5p_d2.gn : ℝ) / (cert5p_d2.gd : ℝ) = (1 : ℝ) / 4 := by
    rw [show cert5p_d2.gn = 1 from rfl, show cert5p_d2.gd = 4 from rfl]; norm_num
  rw [hfilt, hγ] at hbdX
  exact hbdX

theorem basin_5p_17_ge_1_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 17 ≤ X →
      c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [17])).card : ℝ) := by
  let T17 : List ℕ := [17, 43, 108, 54, 27, 68, 34]
  have hcl : ∀ t ∈ T17, compStepPM 5 1 t ∈ T17 := by decide
  have hr : ∀ t ∈ T17, ∃ d : ℕ, compIterPM 5 1 d t = 17 := fun t ht => by
    have ha : (T17.all fun x => (List.range 8).any fun d => decide (compIterPM 5 1 d x = 17)) = true := by decide
    rw [List.all_eq_true] at ha
    have := ha t ht
    rw [List.any_eq_true] at this
    rcases this with ⟨d, _, hd⟩
    exact ⟨d, decide_eq_true_eq.mp hd⟩
  have hS := basinPM_backwardClosed 5 true T17 (basinPM_closed_step hcl)
  have heq : ∀ n, basinPM 5 1 [17] n ↔ basinPM 5 1 T17 n :=
    basinPM_singleton_eq_cycle (by decide) hcl hr
  rcases axb_pos_witness_count cert5p_d2_valid rfl hS (s := 17) (by omega) ⟨0, by decide⟩ (by decide)
    with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 1 X).filter (basinPM 5 1 T17) = (Finset.Icc 1 X).filter (basinPM 5 1 [17]) := by
    ext n; simp [heq n]
  have hbdX := hbd X hX
  simp only [↓reduceIte] at hbdX
  have hγ : (cert5p_d2.gn : ℝ) / (cert5p_d2.gd : ℝ) = (1 : ℝ) / 4 := by
    rw [show cert5p_d2.gn = 1 from rfl, show cert5p_d2.gd = 4 from rfl]; norm_num
  rw [hfilt, hγ] at hbdX
  exact hbdX

theorem basins_5p_pairwise_disjoint :
    (∀ n : ℕ, ¬ (basinPM 5 1 [1] n ∧ basinPM 5 1 [13] n)) ∧
    (∀ n : ℕ, ¬ (basinPM 5 1 [1] n ∧ basinPM 5 1 [17] n)) ∧
    (∀ n : ℕ, ¬ (basinPM 5 1 [13] n ∧ basinPM 5 1 [17] n)) := by
  let T1 : List ℕ := [1, 3, 8, 4, 2]
  let T13 : List ℕ := [13, 33, 83, 208, 104, 52, 26]
  let T17 : List ℕ := [17, 43, 108, 54, 27, 68, 34]
  have h1 : ∀ t ∈ T1, compStepPM 5 1 t ∈ T1 := by decide
  have h13 : ∀ t ∈ T13, compStepPM 5 1 t ∈ T13 := by decide
  have h17 : ∀ t ∈ T17, compStepPM 5 1 t ∈ T17 := by decide
  have he1 : ∀ n, basinPM 5 1 [1] n → basinPM 5 1 T1 n := fun n ⟨k, hk⟩ =>
    ⟨k, (List.mem_singleton.mp hk) ▸ (by decide : 1 ∈ T1)⟩
  have he13 : ∀ n, basinPM 5 1 [13] n → basinPM 5 1 T13 n := fun n ⟨k, hk⟩ =>
    ⟨k, (List.mem_singleton.mp hk) ▸ (by decide : 13 ∈ T13)⟩
  have he17 : ∀ n, basinPM 5 1 [17] n → basinPM 5 1 T17 n := fun n ⟨k, hk⟩ =>
    ⟨k, (List.mem_singleton.mp hk) ▸ (by decide : 17 ∈ T17)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n ⟨ha, hb⟩
    exact basinPM_disjoint_of_closed h1 h13 (by decide) n ⟨he1 n ha, he13 n hb⟩
  · intro n ⟨ha, hb⟩
    exact basinPM_disjoint_of_closed h1 h17 (by decide) n ⟨he1 n ha, he17 n hb⟩
  · intro n ⟨ha, hb⟩
    exact basinPM_disjoint_of_closed h13 h17 (by decide) n ⟨he13 n ha, he17 n hb⟩

theorem basin_5p_1_ge_29_100 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((29 : ℝ) / 100) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [1])).card : ℝ) := by
  let T1 : List ℕ := [1, 3, 8, 4, 2]
  have hcl : ∀ t ∈ T1, compStepPM 5 1 t ∈ T1 := by decide
  have hr : ∀ t ∈ T1, ∃ d : ℕ, compIterPM 5 1 d t = 1 := fun t ht => by
    have ha : (T1.all fun x => (List.range 6).any fun d => decide (compIterPM 5 1 d x = 1)) = true := by decide
    rw [List.all_eq_true] at ha
    have := ha t ht
    rw [List.any_eq_true] at this
    rcases this with ⟨d, _, hd⟩
    exact ⟨d, decide_eq_true_eq.mp hd⟩
  have hS := basinPM_backwardClosed 5 true T1 (basinPM_closed_step hcl)
  have heq : ∀ n, basinPM 5 1 [1] n ↔ basinPM 5 1 T1 n :=
    basinPM_singleton_eq_cycle (by decide) hcl hr
  rcases axb_pos_witness_count cert5p_d3_valid rfl hS (s := 1) (by omega) ⟨0, by decide⟩ (by decide)
    with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 1 X).filter (basinPM 5 1 T1) = (Finset.Icc 1 X).filter (basinPM 5 1 [1]) := by
    ext n; simp [heq n]
  have hgn : cert5p_d3.gn = 29 := rfl
  have hgd : cert5p_d3.gd = 100 := rfl
  have hbdX := hbd X hX
  simp only [↓reduceIte] at hbdX
  rw [hfilt] at hbdX
  rw [hgn, hgd] at hbdX
  exact hbdX

/-- **`7x + 1` `{1}` Basin: Supercritical `X^{7/50}` (`d = 2`) & `X^{9/50}` (`d = 3`) Lower Bounds**
(connected via `sevenStepPM_iter_eq_compIterPM` to the committed `7x + 1` map!). -/
theorem basin_7p_1_ge_7_50 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (basinPM 7 1 [1])).card : ℝ) := by
  let T7 : List ℕ := [1, 4, 2]
  have hcl : ∀ t ∈ T7, compStepPM 7 1 t ∈ T7 := by decide
  have hr : ∀ t ∈ T7, ∃ d : ℕ, compIterPM 7 1 d t = 1 := fun t ht => by
    have ha : (T7.all fun x => (List.range 4).any fun d => decide (compIterPM 7 1 d x = 1)) = true := by decide
    rw [List.all_eq_true] at ha
    have := ha t ht
    rw [List.any_eq_true] at this
    rcases this with ⟨d, _, hd⟩
    exact ⟨d, decide_eq_true_eq.mp hd⟩
  have hS := basinPM_backwardClosed 7 true T7 (basinPM_closed_step hcl)
  have heq : ∀ n, basinPM 7 1 [1] n ↔ basinPM 7 1 T7 n :=
    basinPM_singleton_eq_cycle (by decide) hcl hr
  rcases axb_pos_witness_count cert7p_d2_valid rfl hS (s := 1) (by omega) ⟨0, by decide⟩ (by decide)
    with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 1 X).filter (basinPM 7 1 T7) = (Finset.Icc 1 X).filter (basinPM 7 1 [1]) := by
    ext n; simp [heq n]
  have hbdX := hbd X hX
  simp only [↓reduceIte] at hbdX
  rw [hfilt, show cert7p_d2.gn = 7 from rfl, show cert7p_d2.gd = 50 from rfl] at hbdX
  exact hbdX

theorem basin_7p_1_ge_9_50 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((9 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (basinPM 7 1 [1])).card : ℝ) := by
  let T7 : List ℕ := [1, 4, 2]
  have hcl : ∀ t ∈ T7, compStepPM 7 1 t ∈ T7 := by decide
  have hr : ∀ t ∈ T7, ∃ d : ℕ, compIterPM 7 1 d t = 1 := fun t ht => by
    have ha : (T7.all fun x => (List.range 4).any fun d => decide (compIterPM 7 1 d x = 1)) = true := by decide
    rw [List.all_eq_true] at ha
    have := ha t ht
    rw [List.any_eq_true] at this
    rcases this with ⟨d, _, hd⟩
    exact ⟨d, decide_eq_true_eq.mp hd⟩
  have hS := basinPM_backwardClosed 7 true T7 (basinPM_closed_step hcl)
  have heq : ∀ n, basinPM 7 1 [1] n ↔ basinPM 7 1 T7 n :=
    basinPM_singleton_eq_cycle (by decide) hcl hr
  rcases axb_pos_witness_count cert7p_d3_valid rfl hS (s := 1) (by omega) ⟨0, by decide⟩ (by decide)
    with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 1 X).filter (basinPM 7 1 T7) = (Finset.Icc 1 X).filter (basinPM 7 1 [1]) := by
    ext n; simp [heq n]
  have hgn : cert7p_d3.gn = 9 := rfl
  have hgd : cert7p_d3.gd = 50 := rfl
  have hbdX := hbd X hX
  simp only [↓reduceIte] at hbdX
  rw [hfilt] at hbdX
  rw [hgn, hgd] at hbdX
  exact hbdX

/-- **`7x - 1` `{2^k}` Coset Witness Trap**:
because `(7 * m - 1)/2 = 2^j` implies `2^{j+1} + 1 ≡ 0 (mod 7)` (impossible since `2^3 ≡ 1 (mod 7)`),
`Pow2Set := {n | ∃ k, n = 2^k}` is backward-closed for `7x - 1`, satisfies `Pow2Set 1`,
yet has ONLY `≤ Nat.log 2 X + 1` elements in `[1, X]` (explaining why `7x - 1` `B_0` finite-cut
requires a non-trivial-seed cut unlike `7x + 1`!). -/
theorem sevenMinusOne_pow2_backwardClosed_and_log_bound :
    let Pow2Set : ℕ → Prop := fun n => ∃ k : ℕ, n = 2 ^ k
    AxbBackwardClosed 7 false Pow2Set ∧ Pow2Set 1 ∧
      ∀ X : ℕ, 1 ≤ X → ((Finset.Icc 1 X).filter Pow2Set).card ≤ Nat.log 2 X + 1 := by
  intro Pow2Set
  have h7 : ∀ j : ℕ, (2 ^ (j + 1) + 1) % 7 ≠ 0 := by
    intro j
    have hpow : (2 ^ (j + 1)) % 7 = (2 ^ ((j + 1) % 3)) % 7 := by
      have hdiv := Nat.div_add_mod (j + 1) 3
      conv_lhs => rw [← hdiv, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 7 + 1 by norm_num]
      rw [Nat.mul_mod, Nat.pow_mod, show (7 + 1) % 7 = 1 by decide, one_pow,
        Nat.mod_eq_of_lt (by decide : 1 < 7), one_mul, Nat.mod_mod]
    rw [Nat.add_mod, hpow]
    have hm3 : (j + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (j + 1) % 3 <;> decide
  refine ⟨⟨fun n hn => ?_, fun m hm1 hm_odd hstep => ?_⟩, ⟨0, rfl⟩, fun X hX => ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k => refine ⟨k, ?_⟩; rw [pow_succ'] at hk; omega
    · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; rw [pow_succ', hk]
  · rcases hstep with ⟨j, hj⟩
    have hstep_val : axbOddStep 7 false m = (7 * m - 1) / 2 := rfl
    rw [hstep_val] at hj
    have heven : (7 * m - 1) % 2 = 0 := by omega
    have hmul : 7 * m = 2 ^ (j + 1) + 1 := by
      rw [pow_succ']; omega
    have hmod0 : (2 ^ (j + 1) + 1) % 7 = 0 := by
      rw [← hmul, Nat.mul_mod_right]
    exact absurd hmod0 (h7 j)
  · have hsub : (Finset.Icc 1 X).filter Pow2Set ⊆ (Finset.range (Nat.log 2 X + 1)).image (fun k => 2 ^ k) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, k, rfl⟩
      rcases Finset.mem_Icc.mp hnI with ⟨_, hkX⟩
      have hk_le : k ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide) (by omega : X ≠ 0)).mpr hkX
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

/-! #### Pure-ℕ Finite-Cut Certificate for `5x - 1` `Basin({1, 2})` (`cert5m_d2`, `t_min = 40`, `t_hit = 140`) -/

private def listStrictInc5m : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && listStrictInc5m (b :: t)

private lemma listStrictInc5m_nodup : ∀ l : List ℕ, listStrictInc5m l = true → l.Nodup := by
  intro l h
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.nodup_singleton a
    | cons b t' =>
      simp only [listStrictInc5m, Bool.and_eq_true, decide_eq_true_eq] at h
      have hsub : ∀ l' : List ℕ, ∀ x : ℕ, listStrictInc5m (x :: l') = true → ∀ y ∈ x :: l', x ≤ y := by
        intro l'
        induction l' with
        | nil => intro x _ y hy; simp at hy; omega
        | cons z r ihr =>
          intro x hx y hy
          simp only [listStrictInc5m, Bool.and_eq_true, decide_eq_true_eq] at hx
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact le_of_lt (lt_of_lt_of_le hx.1 (ihr z hx.2 y hy'))
      have ha_not : a ∉ b :: t' := fun hm => by
        have := hsub t' b h.2 a hm; omega
      exact List.nodup_cons.mpr ⟨ha_not, ih h.2⟩

private lemma list_filter_nodup_sum_eq (l : List ℕ) (hl : l.Nodup) (p : ℕ → Bool) (g : ℕ → ℕ) :
    ((l.filter p).map g).sum = ∑ n ∈ l.toFinset.filter (fun x => p x = true), g n := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha_not, ht⟩
    have ih' := ih ht
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
      have hfilt : (a :: t).toFinset.filter (fun x => p x = true) = t.toFinset.filter (fun x => p x = true) := by
        ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨rfl | hxt, hpx⟩
          · rw [hpa] at hpx; exact absurd hpx Bool.false_ne_true
          · exact ⟨hxt, hpx⟩
        · rintro ⟨hxt, hpx⟩; exact ⟨Or.inr hxt, hpx⟩
      rw [hfilt]; exact ih'
    · simp only [List.filter_cons, hpa, ↓reduceIte, List.map_cons, List.sum_cons]
      have hfilt : (a :: t).toFinset.filter (fun x => p x = true) =
          insert a (t.toFinset.filter (fun x => p x = true)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨rfl | hxt, hpx⟩
          · left; rfl
          · right; exact ⟨hxt, hpx⟩
        · rintro (rfl | ⟨hxt, hpx⟩)
          · exact ⟨Or.inl rfl, hpa⟩
          · exact ⟨Or.inr hxt, hpx⟩
      have ha_f : a ∉ t.toFinset.filter (fun x => p x = true) := fun hm =>
        ha_not (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
      rw [hfilt, Finset.sum_insert ha_f, ih']

private def seeds5m : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 20, 21, 24, 26, 28, 31, 32, 34,
   40, 42, 45, 48, 52, 56, 64, 68, 77, 80, 84, 90, 96, 104, 109, 112, 128, 136,
   154, 160, 168, 180, 192, 205, 208, 218, 224, 256, 269, 272, 333, 336, 349, 360,
   384, 410, 416, 436, 448, 512, 533, 538, 544, 666, 672, 689, 698, 717, 720, 768,
   820, 832, 853, 861, 872, 896, 1024, 1049, 1066, 1076, 1088, 1311, 1332, 1344,
   1640, 1664, 1706, 1722, 1741, 1744, 1792, 2048, 2098, 2132, 2152, 2176, 2622, 2664]

private def lo10_5m : List ℕ := [1000, 1071, 1148, 1231, 1319, 1414, 1515, 1624, 1741, 1866]
private def hi10_5m : List ℕ := [1000, 1072, 1149, 1232, 1320, 1415, 1516, 1625, 1742, 1867]
private def lo40_5m : List ℕ :=
  [10000, 9828, 9659, 9493, 9330, 9170, 9012, 8857, 8705, 8555, 8408, 8264, 8122, 7982, 7845, 7711,
   7578, 7448, 7320, 7194, 7071, 6949, 6830, 6712, 6597, 6484, 6372, 6263, 6155, 6049, 5946, 5843,
   5743, 5644, 5547, 5452, 5358, 5266, 5176, 5087]
private def hi40_5m : List ℕ :=
  [10000, 9829, 9660, 9494, 9331, 9171, 9013, 8858, 8706, 8556, 8409, 8265, 8123, 7983, 7846, 7712,
   7579, 7449, 7321, 7195, 7072, 6950, 6831, 6713, 6598, 6485, 6373, 6264, 6156, 6050, 5947, 5844,
   5744, 5645, 5548, 5453, 5359, 5267, 5177, 5088]

private def oddW5mLit : List ℕ :=
  [0, 0, 4199, 0, 0, 0, 0, 3529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4995, 0, 0, 0, 0, 2966, 0, 0]

private def marg5mLit : List ℕ :=
  [0, 169641, 18499908, 189711, 150081, 0, 124555, 191971688, 189711, 119433, 0,
   147055, 156838, 158307, 150081, 0, 124555, 151987, 144789, 92061, 0, 190000,
   187189, 136223, 141052]

private def lo10Tree5m : BalTree ℕ := BalTree.ofListFuel 10 0 10 lo10_5m
private def hi10Tree5m : BalTree ℕ := BalTree.ofListFuel 10 0 10 hi10_5m
private def lo40Tree5m : BalTree ℕ := BalTree.ofListFuel 10 0 40 lo40_5m
private def hi40Tree5m : BalTree ℕ := BalTree.ofListFuel 10 0 40 hi40_5m
private def oddWTree5m : BalTree ℕ := BalTree.ofListFuel 10 0 25 oddW5mLit
private def margTree5m : BalTree ℕ := BalTree.ofListFuel 10 0 25 marg5mLit

private def flLo5m (u : ℕ) : ℕ := (2 ^ (u / 10) * lo10Tree5m.get (u % 10)) / 1000
private def flHi5m (u : ℕ) : ℕ := (2 ^ (u / 10) * hi10Tree5m.get (u % 10)) / 1000
private def lo40Val5m (u : ℕ) : ℕ := lo40Tree5m.get (u % 40) * 2 ^ (3 - u / 40)
private def hi40Val5m (u : ℕ) : ℕ := hi40Tree5m.get (u % 40) * 2 ^ (3 - u / 40)
private def countMod5m (r K : ℕ) : ℕ :=
  if r = 0 then K / 25 else if r ≤ K then (K - r) / 25 + 1 else 0

private def sInt5mTerm (u : ℕ) : ℕ :=
  let fl := flLo5m u
  lo40Val5m u * sumListBinFuel 10 (fun n => if n ≤ fl then margTree5m.get (n % 25) else 0) 100 seeds5m

private def sInt5mFast : ℕ := sumRangeFuel 10 sInt5mTerm 40 101

private def b0Triv5mTerm (u : ℕ) : ℕ :=
  let fh := flHi5m u
  hi40Val5m u * (125266 * sumRangeFuel 10 (fun r => oddWTree5m.get r * countMod5m r fh) 0 25)

private def b0Triv5mFast : ℕ := sumRangeFuel 10 b0Triv5mTerm 40 13

private theorem hlo10_5m_dec :
    allRangeFuel 10 (fun r => decide (lo10Tree5m.get r ^ 10 ≤ 2 ^ r * 1000 ^ 10)) 0 10 = true := by decide

private theorem hhi10_5m_dec :
    allRangeFuel 10 (fun r => decide (2 ^ r * 1000 ^ 10 ≤ hi10Tree5m.get r ^ 10)) 0 10 = true := by decide

private theorem hlo40_5m_dec :
    allRangeFuel 10 (fun r => decide (lo40Tree5m.get r ^ 40 * 2 ^ r ≤ 10000 ^ 40)) 0 40 = true := by decide

private theorem hhi40_5m_dec :
    allRangeFuel 10 (fun r => decide (10000 ^ 40 ≤ hi40Tree5m.get r ^ 40 * 2 ^ r)) 0 40 = true := by decide

private theorem hseeds5m_len : seeds5m.length = 100 := by decide

private theorem hseeds5m_inc : listStrictInc5m seeds5m = true := by decide

private theorem hseeds5m_ok :
    (seeds5m.all fun n =>
      decide (1 ≤ n) && (decide (n ≤ 2664) &&
        (decide (compIterPM 5 (-1) 20 n = 1) || decide (compIterPM 5 (-1) 20 n = 2)))) = true := by
  decide

private theorem hoddW5m_dec :
    allRangeFuel 10 (fun r => decide (oddWTree5m.get r = cert5m_d2.oddW r)) 0 25 = true := by decide

private theorem hmarg5m_dec :
    allRangeFuel 10 (fun r =>
      decide (margTree5m.get r =
        cert5m_d2.W_2 * cert5m_d2.w ((2 * r) % 25) + cert5m_d2.W_da * cert5m_d2.oddW r -
          cert5m_d2.W_lhs * cert5m_d2.w r) &&
      decide (cert5m_d2.W_lhs * cert5m_d2.w r ≤
        cert5m_d2.W_2 * cert5m_d2.w ((2 * r) % 25) + cert5m_d2.W_da * cert5m_d2.oddW r)) 0 25 = true := by
  decide

private theorem hb0_lt_sInt_5m : b0Triv5mFast < sInt5mFast := by decide

private lemma list_ite_nodup_le_sum {S : ℕ → Prop} {M : ℕ} (hM : 0 < M)
    (l : List ℕ) (hl : l.Nodup) (g : ℕ → ℕ) (fl : ℕ) {x : ℝ} (hfl : (fl : ℝ) ≤ x)
    (hS : ∀ n ∈ l, 1 ≤ n ∧ S n) :
    (l.map (fun n => if n ≤ fl then g (n % M) else 0)).sum ≤
      ∑ r ∈ Finset.range M, g r * predModCount S M r x := by
  let p : ℕ → Bool := fun n => decide (n ≤ fl)
  have h1 : (l.map (fun n => if n ≤ fl then g (n % M) else 0)).sum =
      ((l.filter p).map (fun n => g (n % M))).sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨_, ht⟩
      have ih' := ih ht (fun n hn => hS n (List.mem_cons_of_mem a hn))
      by_cases ha : a ≤ fl
      · simp [p, ha, ih']
      · simp [p, ha, ih']
  rw [h1, list_filter_nodup_sum_eq l hl]
  let H := l.toFinset.filter (fun n => p n = true)
  have hmaps : ∀ n ∈ H, n % M ∈ Finset.range M := fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hM)
  have hfib : (∑ n ∈ H, g (n % M)) =
      ∑ r ∈ Finset.range M, g r * (H.filter (fun n => n % M = r)).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := H) (t := Finset.range M) (g := fun n => n % M) hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcon : ∑ n ∈ H.filter (fun n => n % M = r), g (n % M) =
        ∑ _n ∈ H.filter (fun n => n % M = r), g r :=
      Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    rw [hcon, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hfib]
  refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (Finset.card_le_card fun n hn => ?_)
  rcases Finset.mem_filter.mp hn with ⟨hnH, hmod⟩
  rcases Finset.mem_filter.mp hnH with ⟨hnFin, hpn⟩
  have hok := hS n (List.mem_toFinset.mp hnFin)
  have hnle : n ≤ fl := decide_eq_true_eq.mp hpn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hok.1, Nat.le_floor (le_trans (Nat.cast_le.mpr hnle) hfl)⟩, hmod, hok.2⟩

private lemma card_mod_le_countMod5m {r : ℕ} (hr : r < 25) (K : ℕ) :
    ((Finset.Icc 1 K).filter (fun n => n % 25 = r)).card ≤ countMod5m r K := by
  dsimp only [countMod5m]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte]
    calc ((Finset.Icc 1 K).filter (fun n => n % 25 = 0)).card
        ≤ (Finset.range (K / 25)).card := by
          refine Finset.card_le_card_of_injOn (fun n => n / 25 - 1) ?_ ?_
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
            rcases hn with ⟨⟨hn1, hnK⟩, hmod⟩
            have hmul : 25 * (n / 25) = n := by have := Nat.div_add_mod n 25; omega
            have hpos : 1 ≤ n / 25 := by
              by_contra h0; have : n / 25 = 0 := by omega
              rw [this, mul_zero] at hmul; omega
            have hleK : n / 25 ≤ K / 25 := Nat.div_le_div_right hnK
            rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
          · intro n₁ hn₁ n₂ hn₂ hEq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
            have hm1 : 25 * (n₁ / 25) = n₁ := by have := Nat.div_add_mod n₁ 25; omega
            have hm2 : 25 * (n₂ / 25) = n₂ := by have := Nat.div_add_mod n₂ 25; omega
            have hp1 : 1 ≤ n₁ / 25 := by
              by_contra h0; have : n₁ / 25 = 0 := by omega
              rw [this, mul_zero] at hm1; omega
            have hp2 : 1 ≤ n₂ / 25 := by
              by_contra h0; have : n₂ / 25 = 0 := by omega
              rw [this, mul_zero] at hm2; omega
            dsimp only at hEq
            have hdiv : n₁ / 25 = n₂ / 25 := by omega
            omega
      _ = K / 25 := Finset.card_range _
  · simp only [hr0, ↓reduceIte]
    by_cases hrK : r ≤ K
    · simp only [hrK, ↓reduceIte]
      calc ((Finset.Icc 1 K).filter (fun n => n % 25 = r)).card
          ≤ (Finset.range ((K - r) / 25 + 1)).card := by
            refine Finset.card_le_card_of_injOn (fun n => n / 25) ?_ ?_
            · intro n hn
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
              rcases hn with ⟨⟨_, hnK⟩, hmod⟩
              have hdm := Nat.div_add_mod n 25
              have hle : 25 * (n / 25) ≤ K - r := by omega
              have hdiv : n / 25 ≤ (K - r) / 25 := by
                calc n / 25 = (25 * (n / 25)) / 25 := by rw [Nat.mul_div_right _ (by decide)]
                  _ ≤ (K - r) / 25 := Nat.div_le_div_right hle
              rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
            · intro n₁ hn₁ n₂ hn₂ hEq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
              have hm1 := Nat.div_add_mod n₁ 25
              have hm2 := Nat.div_add_mod n₂ 25
              dsimp only at hEq; omega
        _ = (K - r) / 25 + 1 := Finset.card_range _
    · simp only [hrK, ↓reduceIte]
      have hE : (Finset.Icc 1 K).filter (fun n => n % 25 = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n hn hmod
        have hnK := (Finset.mem_Icc.mp hn).2
        have hmod_le := Nat.mod_le n 25
        omega
      rw [hE]; exact Finset.card_empty.le

private lemma flLo5m_le (u : ℕ) :
    (flLo5m u : ℝ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ u := by
  have h10 := allRangeFuel_sound 10 _ 0 10 hlo10_5m_dec (u % 10) (Nat.zero_le _)
    (by omega : u % 10 < 0 + 10)
  have hnat10 : lo10Tree5m.get (u % 10) ^ 10 ≤ 2 ^ (u % 10) * 1000 ^ 10 := decide_eq_true_eq.mp h10
  have hpow : (lo10Tree5m.get (u % 10) : ℝ) ^ 10 ≤ (2 : ℝ) ^ (u % 10) * (1000 : ℝ) ^ 10 := by
    exact_mod_cast hnat10
  have hpow2 : ((2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10)) ^ 10 = (2 : ℝ) ^ (u % 10) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num),
      show (((u % 10 : ℕ) : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((u % 10 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hdiv : ((lo10Tree5m.get (u % 10) : ℝ) / 1000) ^ 10 ≤ ((2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10)) ^ 10 := by
    rw [div_pow, hpow2, div_le_iff₀ (by positivity)]
    exact hpow
  have hrt : (lo10Tree5m.get (u % 10) : ℝ) / 1000 ≤ (2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10) :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hdiv
  have hdm : 10 * (u / 10) + u % 10 = u := Nat.div_add_mod u 10
  have hdmR : (u : ℝ) / 10 = ((u / 10 : ℕ) : ℝ) + ((u % 10 : ℕ) : ℝ) / 10 := by
    have h1 : (10 : ℝ) * ((u / 10 : ℕ) : ℝ) + ((u % 10 : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hdm
    linarith
  have hρu : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ u = (2 : ℝ) ^ (u / 10) * (2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 10)) u, ← Real.rpow_mul (by norm_num),
      show ((1 : ℝ) / 10) * ((u : ℕ) : ℝ) = (u : ℝ) / 10 by ring,
      hdmR, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hmul : (2 : ℝ) ^ (u / 10) * ((lo10Tree5m.get (u % 10) : ℝ) / 1000) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ u := by
    rw [hρu]
    exact mul_le_mul_of_nonneg_left hrt (by positivity)
  have hnat_div : (flLo5m u : ℝ) ≤ (2 : ℝ) ^ (u / 10) * ((lo10Tree5m.get (u % 10) : ℝ) / 1000) := by
    dsimp only [flLo5m]
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    exact_mod_cast (by
      rw [mul_comm _ 1000]; exact Nat.mul_div_le (2 ^ (u / 10) * lo10Tree5m.get (u % 10)) 1000)
  exact le_trans hnat_div hmul

private lemma flHi5m_ge (u : ℕ) :
    ⌊((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ u⌋₊ ≤ flHi5m u := by
  have h10 := allRangeFuel_sound 10 _ 0 10 hhi10_5m_dec (u % 10) (Nat.zero_le _)
    (by omega : u % 10 < 0 + 10)
  have hnat10 : 2 ^ (u % 10) * 1000 ^ 10 ≤ hi10Tree5m.get (u % 10) ^ 10 := decide_eq_true_eq.mp h10
  have hpow2 : ((2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10)) ^ 10 = (2 : ℝ) ^ (u % 10) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num),
      show (((u % 10 : ℕ) : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((u % 10 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hpow : ((2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10) * 1000) ^ 10 ≤ (hi10Tree5m.get (u % 10) : ℝ) ^ 10 := by
    rw [mul_pow, hpow2]
    exact_mod_cast hnat10
  have hrt : (2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10) ≤ (hi10Tree5m.get (u % 10) : ℝ) / 1000 := by
    have h := le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
    rwa [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  have hdm : 10 * (u / 10) + u % 10 = u := Nat.div_add_mod u 10
  have hdmR : (u : ℝ) / 10 = ((u / 10 : ℕ) : ℝ) + ((u % 10 : ℕ) : ℝ) / 10 := by
    have h1 : (10 : ℝ) * ((u / 10 : ℕ) : ℝ) + ((u % 10 : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hdm
    linarith
  have hρu : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ u = (2 : ℝ) ^ (u / 10) * (2 : ℝ) ^ (((u % 10 : ℕ) : ℝ) / 10) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 10)) u, ← Real.rpow_mul (by norm_num),
      show ((1 : ℝ) / 10) * ((u : ℕ) : ℝ) = (u : ℝ) / 10 by ring,
      hdmR, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hmul : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ u ≤ (2 : ℝ) ^ (u / 10) * ((hi10Tree5m.get (u % 10) : ℝ) / 1000) := by
    rw [hρu]
    exact mul_le_mul_of_nonneg_left hrt (by positivity)
  have hlt_succ : (2 : ℝ) ^ (u / 10) * ((hi10Tree5m.get (u % 10) : ℝ) / 1000) < ((flHi5m u + 1 : ℕ) : ℝ) := by
    dsimp only [flHi5m]
    rw [← mul_div_assoc, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    have hdm2 := Nat.div_add_mod (2 ^ (u / 10) * hi10Tree5m.get (u % 10)) 1000
    have hm2 := Nat.mod_lt (2 ^ (u / 10) * hi10Tree5m.get (u % 10)) (by decide : 0 < 1000)
    exact_mod_cast (by omega :
      2 ^ (u / 10) * hi10Tree5m.get (u % 10) < (2 ^ (u / 10) * hi10Tree5m.get (u % 10) / 1000 + 1) * 1000)
  have hfl_lt := (Nat.floor_lt (by positivity)).mpr (lt_of_le_of_lt hmul hlt_succ)
  omega

private lemma lo40Val5m_le {u : ℕ} (hu140 : u ≤ 140) :
    (lo40Val5m u : ℝ) ≤ 80000 * ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (-(u : ℝ) * ((1 : ℝ) / 4)) := by
  have h40 := allRangeFuel_sound 10 _ 0 40 hlo40_5m_dec (u % 40) (Nat.zero_le _)
    (by omega : u % 40 < 0 + 40)
  have hnat40 : lo40Tree5m.get (u % 40) ^ 40 * 2 ^ (u % 40) ≤ 10000 ^ 40 := decide_eq_true_eq.mp h40
  have hpow2 : ((2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) ^ 40 = ((2 : ℝ) ^ (u % 40))⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) 40, ← Real.rpow_mul (by norm_num),
      show (-((u % 40 : ℕ) : ℝ) / 40) * ((40 : ℕ) : ℝ) = -((u % 40 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpow40 : (lo40Tree5m.get (u % 40) : ℝ) ^ 40 ≤
      ((10000 : ℝ) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) ^ 40 := by
    rw [mul_pow, hpow2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast hnat40
  have hrt := le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow40
  have hq_exp : u / 40 ≤ 3 := by omega
  have h2_eq : (2 : ℝ) ^ (3 - u / 40) = (8 : ℝ) * (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, eq_div_iff (by positivity),
      ← pow_add, Nat.sub_add_cancel hq_exp]
    norm_num
  have hdm : 40 * (u / 40) + u % 40 = u := Nat.div_add_mod u 40
  have hρu : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (-(u : ℝ) * ((1 : ℝ) / 4)) = (2 : ℝ) ^ (-((u : ℝ) / 40)) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsplit : (2 : ℝ) ^ (-((u : ℝ) / 40)) =
      (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1
    have hdmR : 40 * ((u / 40 : ℕ) : ℝ) + ((u % 40 : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hdm
    linarith
  dsimp only [lo40Val5m]
  rw [Nat.cast_mul, Nat.cast_pow, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, h2_eq, hρu, hsplit]
  calc (lo40Tree5m.get (u % 40) : ℝ) * (8 * (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)))
      ≤ ((10000 : ℝ) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) * (8 * (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hrt (by positivity)
    _ = 80000 * ((2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) := by ring

private lemma hi40Val5m_ge {u : ℕ} (hu52 : u ≤ 52) :
    80000 * ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (-(u : ℝ) * ((1 : ℝ) / 4)) ≤ (hi40Val5m u : ℝ) := by
  have h40 := allRangeFuel_sound 10 _ 0 40 hhi40_5m_dec (u % 40) (Nat.zero_le _)
    (by omega : u % 40 < 0 + 40)
  have hnat40 : 10000 ^ 40 ≤ hi40Tree5m.get (u % 40) ^ 40 * 2 ^ (u % 40) := decide_eq_true_eq.mp h40
  have hpow2 : ((2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) ^ 40 = ((2 : ℝ) ^ (u % 40))⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) 40, ← Real.rpow_mul (by norm_num),
      show (-((u % 40 : ℕ) : ℝ) / 40) * ((40 : ℕ) : ℝ) = -((u % 40 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpow40 : ((10000 : ℝ) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) ^ 40 ≤
      (hi40Tree5m.get (u % 40) : ℝ) ^ 40 := by
    rw [mul_pow, hpow2, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat40
  have hrt := le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow40
  have hq_exp : u / 40 ≤ 3 := by omega
  have h2_eq : (2 : ℝ) ^ (3 - u / 40) = (8 : ℝ) * (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, eq_div_iff (by positivity),
      ← pow_add, Nat.sub_add_cancel hq_exp]
    norm_num
  have hdm : 40 * (u / 40) + u % 40 = u := Nat.div_add_mod u 40
  have hρu : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (-(u : ℝ) * ((1 : ℝ) / 4)) = (2 : ℝ) ^ (-((u : ℝ) / 40)) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsplit : (2 : ℝ) ^ (-((u : ℝ) / 40)) =
      (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1
    have hdmR : 40 * ((u / 40 : ℕ) : ℝ) + ((u % 40 : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hdm
    linarith
  dsimp only [hi40Val5m]
  rw [Nat.cast_mul, Nat.cast_pow, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, h2_eq, hρu, hsplit]
  calc 80000 * ((2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40))
      = ((10000 : ℝ) * (2 : ℝ) ^ (-((u % 40 : ℕ) : ℝ) / 40)) * (8 * (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ))) := by ring
    _ ≤ (hi40Tree5m.get (u % 40) : ℝ) * (8 * (2 : ℝ) ^ (-((u / 40 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hrt (by positivity)

private lemma margTree5m_eq {r : ℕ} (hr : r < 25) :
    (margTree5m.get r : ℝ) =
      (cert5m_d2.W_2 : ℝ) * (cert5m_d2.w ((2 * r) % 25) : ℝ) +
        (cert5m_d2.W_da : ℝ) * (cert5m_d2.oddW r : ℝ) -
        (cert5m_d2.W_lhs : ℝ) * (cert5m_d2.w r : ℝ) := by
  have hm := allRangeFuel_sound 10 _ 0 25 hmarg5m_dec r (Nat.zero_le r) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  rw [hm.1, Nat.cast_sub hm.2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]

private lemma oddWTree5m_eq {r : ℕ} (hr : r < 25) :
    oddWTree5m.get r = cert5m_d2.oddW r :=
  decide_eq_true_eq.mp (allRangeFuel_sound 10 _ 0 25 hoddW5m_dec r (Nat.zero_le r) (by omega))

private lemma sInt5mFast_le {S : ℕ → Prop} {N : ℕ} (hN140 : 140 ≤ N)
    (hseed : ∀ n ∈ seeds5m, 1 ≤ n ∧ S n) :
    (sInt5mFast : ℝ) / 80000 ≤
      ∑ r ∈ Finset.range cert5m_d2.M,
        ((cert5m_d2.W_2 : ℝ) * (cert5m_d2.w ((2 * r) % cert5m_d2.M) : ℝ) +
          (cert5m_d2.W_da : ℝ) * (cert5m_d2.oddW r : ℝ) -
          (cert5m_d2.W_lhs : ℝ) * (cert5m_d2.w r : ℝ)) *
          ∑ u ∈ Finset.Icc 40 N,
            ((2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))) ^
              (-(u : ℝ) * ((cert5m_d2.gn : ℝ) / (cert5m_d2.gd : ℝ))) *
            (predModCount S cert5m_d2.M r (((2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))) ^ u) : ℝ) := by
  rw [show cert5m_d2.M = 25 from rfl, show cert5m_d2.q = 10 from rfl,
    show cert5m_d2.gn = 1 from rfl, show cert5m_d2.gd = 4 from rfl]
  norm_num only
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 10)
  let γ : ℝ := (1 : ℝ) / 4
  have hnodup : seeds5m.Nodup := listStrictInc5m_nodup seeds5m hseeds5m_inc
  have hsInt_eq : sInt5mFast = ∑ i ∈ Finset.range 101,
      lo40Val5m (40 + i) *
        (seeds5m.map (fun n => if n ≤ flLo5m (40 + i) then margTree5m.get (n % 25) else 0)).sum := by
    dsimp only [sInt5mFast]
    rw [sumRangeFuel_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [sInt5mTerm]
    rw [sumListBinFuel_eq 10 _ 100 seeds5m hseeds5m_len]
  have hterm_140 : ∀ i ∈ Finset.range 101,
      ((lo40Val5m (40 + i) *
        (seeds5m.map (fun n => if n ≤ flLo5m (40 + i) then margTree5m.get (n % 25) else 0)).sum : ℕ) : ℝ) ≤
      80000 * (ρ ^ (-((40 + i : ℕ) : ℝ) * γ) *
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ (40 + i)) : ℝ)) := by
    intro i hi
    have hi_lt : i < 101 := Finset.mem_range.mp hi
    let u := 40 + i
    have hlo40' : (lo40Val5m u : ℝ) ≤ 80000 * ρ ^ (-(u : ℝ) * γ) := lo40Val5m_le (by omega)
    have hsum_nat := list_ite_nodup_le_sum (by decide : 0 < 25) seeds5m hnodup
      (fun r => margTree5m.get r) (flLo5m u) (flLo5m_le u) hseed
    have hsum_R : (((seeds5m.map (fun n => if n ≤ flLo5m u then margTree5m.get (n % 25) else 0)).sum : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_mul]
    calc (lo40Val5m u : ℝ) * (((seeds5m.map (fun n => if n ≤ flLo5m u then margTree5m.get (n % 25) else 0)).sum : ℕ) : ℝ)
        ≤ (80000 * ρ ^ (-(u : ℝ) * γ)) *
            ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) :=
          mul_le_mul hlo40' hsum_R (by positivity) (by positivity)
      _ = 80000 * (ρ ^ (-(u : ℝ) * γ) *
            ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ)) := by ring
  have hbij_140 :
      ∑ i ∈ Finset.range 101, ρ ^ (-((40 + i : ℕ) : ℝ) * γ) *
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ (40 + i)) : ℝ) =
      ∑ u ∈ (Finset.Icc (40 : ℕ) 140), ρ ^ (-(u : ℝ) * γ) *
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) := by
    refine Finset.sum_bij (fun i _ => 40 + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _ _ hEq; omega
    · intro u hu; simp only [Finset.mem_Icc] at hu; exact ⟨u - 40, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hsum101 : (sInt5mFast : ℝ) ≤ 80000 * ∑ u ∈ (Finset.Icc (40 : ℕ) 140), ρ ^ (-(u : ℝ) * γ) *
      ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) := by
    rw [hsInt_eq, Nat.cast_sum, ← hbij_140, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hterm_140 i hi
  have hsub_u : Finset.Icc (40 : ℕ) 140 ⊆ Finset.Icc (40 : ℕ) N := by
    intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
  have hdrop :
      ∑ u ∈ (Finset.Icc (40 : ℕ) 140), ρ ^ (-(u : ℝ) * γ) *
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) ≤
      ∑ u ∈ (Finset.Icc (40 : ℕ) N), ρ ^ (-(u : ℝ) * γ) *
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity)
  have hrew_sum :
      ∑ u ∈ (Finset.Icc (40 : ℕ) N), ρ ^ (-(u : ℝ) * γ) *
        ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) =
      ∑ r ∈ Finset.range 25,
        ((cert5m_d2.W_2 : ℝ) * (cert5m_d2.w ((2 * r) % 25) : ℝ) +
          (cert5m_d2.W_da : ℝ) * (cert5m_d2.oddW r : ℝ) -
          (cert5m_d2.W_lhs : ℝ) * (cert5m_d2.w r : ℝ)) *
          ∑ u ∈ (Finset.Icc (40 : ℕ) N), ρ ^ (-(u : ℝ) * γ) * (predModCount S 25 r (ρ ^ u) : ℝ) := by
    have h1 :
        ∑ r ∈ Finset.range 25,
          (margTree5m.get r : ℝ) *
            ∑ u ∈ (Finset.Icc (40 : ℕ) N), ρ ^ (-(u : ℝ) * γ) * (predModCount S 25 r (ρ ^ u) : ℝ) =
        ∑ u ∈ (Finset.Icc (40 : ℕ) N), ρ ^ (-(u : ℝ) * γ) *
          ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => by ring
    rw [← h1]
    refine Finset.sum_congr rfl fun r hr => by rw [margTree5m_eq (Finset.mem_range.mp hr)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 80000)]
  calc (sInt5mFast : ℝ)
      ≤ 80000 * ∑ u ∈ (Finset.Icc (40 : ℕ) 140), ρ ^ (-(u : ℝ) * γ) *
          ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) := hsum101
    _ ≤ 80000 * ∑ u ∈ (Finset.Icc (40 : ℕ) N), ρ ^ (-(u : ℝ) * γ) *
          ∑ r ∈ Finset.range 25, (margTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) :=
        mul_le_mul_of_nonneg_left hdrop (by norm_num)
    _ = 80000 * _ := by rw [hrew_sum]
    _ = _ * 80000 := by rw [mul_comm]

private lemma b0Triv5mFast_ge {S : ℕ → Prop} {N : ℕ} (hN52 : 52 ≤ N) :
    (cert5m_d2.W_da : ℝ) * ∑ r ∈ Finset.range cert5m_d2.M, (cert5m_d2.oddW r : ℝ) *
      ∑ u ∈ Finset.Icc 40 (min (40 + cert5m_d2.da - 1) N),
        ((2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))) ^
          (-(u : ℝ) * ((cert5m_d2.gn : ℝ) / (cert5m_d2.gd : ℝ))) *
        (predModCount S cert5m_d2.M r (((2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))) ^ u) : ℝ) ≤
      (b0Triv5mFast : ℝ) / 80000 := by
  have hmin : min (40 + cert5m_d2.da - 1) N = 52 := by
    rw [show cert5m_d2.da = 13 from rfl]; omega
  rw [hmin, show cert5m_d2.M = 25 from rfl, show cert5m_d2.q = 10 from rfl,
    show cert5m_d2.gn = 1 from rfl, show cert5m_d2.gd = 4 from rfl,
    show cert5m_d2.W_da = 125266 from rfl]
  norm_num only
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 10)
  let γ : ℝ := (1 : ℝ) / 4
  have hodd_congr :
      ∑ r ∈ Finset.range 25, (cert5m_d2.oddW r : ℝ) *
        ∑ u ∈ Finset.Icc (40 : ℕ) 52, ρ ^ (-(u : ℝ) * γ) * (predModCount S 25 r (ρ ^ u) : ℝ) =
      ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) *
        ∑ u ∈ Finset.Icc (40 : ℕ) 52, ρ ^ (-(u : ℝ) * γ) * (predModCount S 25 r (ρ ^ u) : ℝ) :=
    Finset.sum_congr rfl fun r hr => by rw [oddWTree5m_eq (Finset.mem_range.mp hr)]
  have hswap :
      (125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) *
        ∑ u ∈ Finset.Icc (40 : ℕ) 52, ρ ^ (-(u : ℝ) * γ) * (predModCount S 25 r (ρ ^ u) : ℝ) =
      ∑ u ∈ Finset.Icc (40 : ℕ) 52, ρ ^ (-(u : ℝ) * γ) *
        ((125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ)) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => by ring
  have hbij :
      ∑ u ∈ Finset.Icc (40 : ℕ) 52, ρ ^ (-(u : ℝ) * γ) *
        ((125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ)) =
      ∑ i ∈ Finset.range 13, ρ ^ (-((40 + i : ℕ) : ℝ) * γ) *
        ((125266 : ℝ) *
          ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ (40 + i)) : ℝ)) := by
    symm
    refine Finset.sum_bij (fun i _ => 40 + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _ _ hEq; omega
    · intro u hu; simp only [Finset.mem_Icc] at hu; exact ⟨u - 40, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hb0_eq : b0Triv5mFast = ∑ i ∈ Finset.range 13,
      hi40Val5m (40 + i) *
        (125266 * ∑ r ∈ Finset.range 25, oddWTree5m.get r * countMod5m r (flHi5m (40 + i))) := by
    dsimp only [b0Triv5mFast]
    rw [sumRangeFuel_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [b0Triv5mTerm]
    rw [sumRangeFuel_eq]
    simp only [Nat.zero_add]
  rw [hodd_congr, hswap, hbij, le_div_iff₀ (by norm_num : (0 : ℝ) < 80000), mul_comm _ 80000, hb0_eq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi_lt : i < 13 := Finset.mem_range.mp hi
  let u := 40 + i
  have hhi40' : 80000 * ρ ^ (-(u : ℝ) * γ) ≤ (hi40Val5m u : ℝ) := hi40Val5m_ge (by omega)
  have hinner_le : ∀ r ∈ Finset.range 25, predModCount S 25 r (ρ ^ u) ≤ countMod5m r (flHi5m u) := by
    intro r hr
    have hP_le : predModCount S 25 r (ρ ^ u) ≤
        ((Finset.Icc 1 (flHi5m u)).filter (fun n => n % 25 = r)).card := by
      apply Finset.card_le_card
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hmodr, _⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, le_trans hnfl (flHi5m_ge u)⟩, hmodr⟩
    exact le_trans hP_le (card_mod_le_countMod5m (Finset.mem_range.mp hr) (flHi5m u))
  have hsum25_le :
      (125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ) ≤
      (125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (countMod5m r (flHi5m u) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hinner_le r hr) (Nat.cast_nonneg _)
  have hrhs_cast :
      (hi40Val5m u : ℝ) * ((125266 : ℝ) *
        ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (countMod5m r (flHi5m u) : ℝ)) =
      ((hi40Val5m u * (125266 * ∑ r ∈ Finset.range 25, oddWTree5m.get r * countMod5m r (flHi5m u)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, show ((125266 : ℕ) : ℝ) = (125266 : ℝ) by norm_num, Nat.cast_sum]
    refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun r _ => (Nat.cast_mul _ _).symm))
  rw [← hrhs_cast]
  calc 80000 * (ρ ^ (-(u : ℝ) * γ) *
          ((125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ)))
      = (80000 * ρ ^ (-(u : ℝ) * γ)) *
          ((125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (predModCount S 25 r (ρ ^ u) : ℝ)) := by ring
    _ ≤ (hi40Val5m u : ℝ) *
          ((125266 : ℝ) * ∑ r ∈ Finset.range 25, (oddWTree5m.get r : ℝ) * (countMod5m r (flHi5m u) : ℝ)) :=
        mul_le_mul hhi40' hsum25_le (by positivity) (by positivity)

theorem basin_5m_1_ge_1_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 (-1) [1, 2])).card : ℝ) := by
  have hSpec := AxbKrasikovCert.toValidSpec cert5m_d2_valid
  have hrb := axb_rho_bounds hSpec
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))
  let γ : ℝ := (cert5m_d2.gn : ℝ) / (cert5m_d2.gd : ℝ)
  have hq10 : cert5m_d2.q = 10 := rfl
  have hda13 : cert5m_d2.da = 13 := rfl
  have hγ_eq : γ = (1 : ℝ) / 4 := by
    dsimp only [γ]; rw [show cert5m_d2.gn = 1 from rfl, show cert5m_d2.gd = 4 from rfl]; norm_num
  have hρ_pos : 0 < ρ := by positivity
  let T5m : List ℕ := [1, 2]
  have hcl5m : ∀ t ∈ T5m, compStepPM 5 (-1) t ∈ T5m := by decide
  let S := basinPM 5 (-1) T5m
  have hS : AxbBackwardClosed 5 false S := basinPM_backwardClosed 5 false T5m (basinPM_closed_step hcl5m)
  have hcut : ∀ t : ℕ, 40 ≤ t → 2 * ρ ^ (t + cert5m_d2.da) + 1 ≤ (5 : ℝ) * ρ ^ t := by
    intro t ht
    rw [hda13]
    have hpow40 : (16 : ℝ) ≤ ρ ^ 40 := by
      have h40 := hrb.2.2.1 40
      change ρ ^ 40 = (2 : ℝ) ^ ((40 : ℝ) / (cert5m_d2.q : ℝ)) at h40
      rw [h40, hq10, show (40 : ℝ) / ((10 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hρ13_le : 32 * ρ ^ 13 ≤ 79 := by
      have h13 := hrb.2.2.1 13
      change ρ ^ 13 = (2 : ℝ) ^ ((13 : ℝ) / (cert5m_d2.q : ℝ)) at h13
      have hnat : (32 : ℕ) ^ 10 * 2 ^ 13 ≤ 79 ^ 10 := by decide
      have hpow : (32 * ρ ^ 13) ^ 10 ≤ (79 : ℝ) ^ 10 := by
        rw [mul_pow, h13, hq10, ← Real.rpow_natCast ((2 : ℝ) ^ ((13 : ℝ) / ((10 : ℕ) : ℝ))) 10,
          ← Real.rpow_mul (by norm_num),
          show ((13 : ℝ) / ((10 : ℕ) : ℝ)) * ((10 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact_mod_cast hnat
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
    have hρt : (16 : ℝ) ≤ ρ ^ t := le_trans hpow40 (pow_le_pow_right₀ hrb.1 ht)
    have h1 : 1 ≤ (5 - 2 * ρ ^ 13) * ρ ^ t := by
      have hpos : 0 ≤ 5 - 2 * ρ ^ 13 := by linarith
      calc (1 : ℝ) ≤ 16 * (5 - 2 * ρ ^ 13) := by linarith
        _ ≤ ρ ^ t * (5 - 2 * ρ ^ 13) := mul_le_mul_of_nonneg_right hρt hpos
        _ = (5 - 2 * ρ ^ 13) * ρ ^ t := by ring
    rw [pow_add]; linarith
  have hseed : ∀ n ∈ seeds5m, 1 ≤ n ∧ S n := fun n hn => by
    have hok := List.all_eq_true.mp hseeds5m_ok n hn
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1, 20, by rcases hok.2.2 with h | h <;> simp [T5m, h]⟩
  let Ctop : ℝ := (2 : ℝ) * (cert5m_d2.W_2 : ℝ) * (cert5m_d2.wMax : ℝ) * (cert5m_d2.q : ℝ)
  let Cden : ℝ := Ctop + 1
  have hCden_pos : 0 < Cden := by dsimp only [Cden, Ctop]; positivity
  let c_large : ℝ := (1 : ℝ) / (160000 * Cden)
  let c_small : ℝ := (1 : ℝ) / (16385 : ℝ)
  refine ⟨min c_large c_small, lt_min (by dsimp only [c_large]; positivity) (by dsimp only [c_small]; positivity),
    fun X hX1 => ?_⟩
  by_cases hX_small : X < 16384
  · have hS1 : S 1 := ⟨0, by decide⟩
    have hcard1 : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter S).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩, hS1⟩⟩
    have hXγ : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have h1 : min c_large c_small * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ c_small * 16385 :=
      mul_le_mul (min_le_right _ _) (le_trans hXγ (by exact_mod_cast (by omega : X ≤ 16385)))
        (by positivity) (by positivity)
    have hcs : c_small * 16385 = 1 := by dsimp only [c_small]; norm_num
    exact le_trans h1 (by linarith)
  · have hX16384 : 16384 ≤ X := by omega
    let N : ℕ := Nat.log 2 (X ^ 10)
    have hN140 : 140 ≤ N := by
      have h140 : 2 ^ 140 ≤ X ^ 10 := by
        calc 2 ^ 140 = (2 ^ 14) ^ 10 := by rw [← pow_mul]
          _ ≤ X ^ 10 := Nat.pow_le_pow_left hX16384 10
      exact Nat.le_log_of_pow_le (by decide) h140
    have hN40 : 40 ≤ N := by omega
    have hN52 : 52 ≤ N := by omega
    have hN_le : ρ ^ N ≤ (X : ℝ) := by
      have hnat : 2 ^ N ≤ X ^ 10 := Nat.pow_log_le_self 2 (by positivity)
      have hpow : (ρ ^ N) ^ 10 ≤ (X : ℝ) ^ 10 := by
        have hN := hrb.2.2.1 N
        change ρ ^ N = (2 : ℝ) ^ ((N : ℝ) / (cert5m_d2.q : ℝ)) at hN
        rw [hN, hq10, ← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / ((10 : ℕ) : ℝ))) 10,
          ← Real.rpow_mul (by norm_num),
          show ((N : ℝ) / ((10 : ℕ) : ℝ)) * ((10 : ℕ) : ℝ) = (N : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact_mod_cast hnat
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
    have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by
      have hnat : X ^ 10 < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) (X ^ 10)
      have hpow : (X : ℝ) ^ 10 < (ρ ^ (N + 1)) ^ 10 := by
        have hN1 := hrb.2.2.1 (N + 1)
        change ρ ^ (N + 1) = (2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (cert5m_d2.q : ℝ)) at hN1
        rw [hN1, hq10, ← Real.rpow_natCast ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) 10,
          ← Real.rpow_mul (by norm_num),
          show (((N + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) * ((10 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact_mod_cast hnat
      by_contra hge
      have hle := pow_le_pow_left₀ (by positivity) (le_of_not_gt hge) 10
      linarith
    have hmellin := axb_mellin_upper cert5m_d2_valid hS 40 (Or.inr (by rw [hq10]; decide)) hcut hN40
    have hTOP := axb_TOP_le hSpec S N
    have hlhs_ge := sInt5mFast_le (S := S) hN140 hseed
    have hB0_le := b0Triv5mFast_ge (S := S) hN52
    have hdiff_ge1 : (1 : ℝ) / 80000 ≤ (sInt5mFast : ℝ) / 80000 - (b0Triv5mFast : ℝ) / 80000 := by
      have h1 : (b0Triv5mFast : ℝ) + 1 ≤ (sInt5mFast : ℝ) := by exact_mod_cast hb0_lt_sInt_5m
      linarith
    have hρN_ge_X2 : (X : ℝ) / 2 ≤ ρ ^ N := by
      have h1 : (X : ℝ) < ρ ^ N * ρ := by rw [← pow_succ]; exact hX_lt
      have h2 : ρ ^ N * ρ ≤ ρ ^ N * 2 := mul_le_mul_of_nonneg_left hrb.2.1 (by positivity)
      linarith
    have hρN_exp : ρ ^ (-(N : ℝ) * γ) ≤ 2 * (X : ℝ) ^ (-γ) := by
      have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have h1 : (ρ ^ N) ^ (-γ) ≤ ((X : ℝ) / 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hρN_ge_X2 (by rw [hγ_eq]; norm_num)
      have h2 : ρ ^ (-(N : ℝ) * γ) = (ρ ^ N) ^ (-γ) := by
        rw [← Real.rpow_natCast ρ N, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
      have h3 : ((X : ℝ) / 2) ^ (-γ) = 2 ^ γ * (X : ℝ) ^ (-γ) := by
        rw [Real.div_rpow hXposR.le (by norm_num), Real.rpow_neg hXposR.le, Real.rpow_neg (by norm_num)]
        field_simp
      have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
        calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hγ_eq]; norm_num)
          _ = 2 := Real.rpow_one 2
      rw [h2]; exact le_trans h1 (by rw [h3]; exact mul_le_mul_of_nonneg_right h2γ (by positivity))
    have hcard_le : (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) ≤ (((Finset.Icc 1 X).filter S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnI, hSn⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnfl⟩
        have hnX : n ≤ X := by
          have h1 : (n : ℝ) ≤ ρ ^ N := le_trans (Nat.cast_le.mpr hnfl) (Nat.floor_le (by positivity))
          exact_mod_cast (le_trans h1 hN_le)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hSn⟩
    have hC_le : Ctop ≤ Cden := by dsimp only [Cden]; linarith
    have htop_bd :
        Ctop * ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ) ≤
        2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ) := by
      have h1 : Ctop * ρ ^ (-(N : ℝ) * γ) ≤ Cden * (2 * (X : ℝ) ^ (-γ)) :=
        mul_le_mul hC_le hρN_exp (by positivity) hCden_pos.le
      calc Ctop * ρ ^ (-(N : ℝ) * γ) * (((Finset.Icc 1 ⌊ρ ^ N⌋₊).filter S).card : ℝ)
          ≤ (Cden * (2 * (X : ℝ) ^ (-γ))) * (((Finset.Icc 1 X).filter S).card : ℝ) :=
            mul_le_mul h1 hcard_le (by positivity) (by positivity)
        _ = 2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ) := by ring
    have hchain : (1 : ℝ) / 80000 ≤ 2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ) := by
      dsimp only [ρ, γ] at hlhs_ge hmellin hTOP hB0_le ⊢
      have hcomb := le_trans hlhs_ge (le_trans hmellin (add_le_add hTOP hB0_le))
      have hsub : (sInt5mFast : ℝ) / 80000 - (b0Triv5mFast : ℝ) / 80000 ≤
          Ctop * ((2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))) ^ (-(N : ℝ) * ((cert5m_d2.gn : ℝ) / (cert5m_d2.gd : ℝ))) *
            (((Finset.Icc 1 ⌊((2 : ℝ) ^ ((1 : ℝ) / (cert5m_d2.q : ℝ))) ^ N⌋₊).filter S).card : ℝ) := by
        linarith
      exact le_trans hdiff_ge1 (le_trans hsub htop_bd)
    have hXγ_pos : 0 < (X : ℝ) ^ γ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hchain hXγ_pos.le
    have hinv : (X : ℝ) ^ (-γ) * (X : ℝ) ^ γ = 1 := by
      rw [← Real.rpow_add (by exact_mod_cast hX1), neg_add_cancel, Real.rpow_zero]
    have hLHS_le : min c_large c_small * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ c_large * (X : ℝ) ^ γ := by
      rw [hγ_eq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hrhs_eq :
        (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ / (2 * Cden) =
        (((Finset.Icc 1 X).filter S).card : ℝ) := by
      calc (2 * Cden * (X : ℝ) ^ (-γ) * (((Finset.Icc 1 X).filter S).card : ℝ)) * (X : ℝ) ^ γ / (2 * Cden)
          = (2 * Cden) * (((Finset.Icc 1 X).filter S).card : ℝ) * ((X : ℝ) ^ (-γ) * (X : ℝ) ^ γ) / (2 * Cden) := by
            ring
        _ = (2 * Cden) * (((Finset.Icc 1 X).filter S).card : ℝ) * 1 / (2 * Cden) := by rw [hinv]
        _ = (((Finset.Icc 1 X).filter S).card : ℝ) := by field_simp [hCden_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Cden)
    rw [hrhs_eq] at hdiv
    have hcl_eq : c_large * (X : ℝ) ^ γ = ((1 : ℝ) / 80000 * (X : ℝ) ^ γ) / (2 * Cden) := by
      dsimp only [c_large]; field_simp [hCden_pos.ne']; ring
    rw [hcl_eq] at hLHS_le
    exact le_trans hLHS_le hdiv

/-! #### Scaled `n^θ` Drop Theorems for `5x ± 1` and `7x ± 1` -/

private theorem axb_scaled_drop_of_cert {C : AxbKrasikovCert} (hV : C.validBool = true)
    (h2_step : compIterPM C.a (if C.bPlus then 1 else -1) 1 2 = 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((C.gn : ℝ) / (C.gd : ℝ)) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM C.a (if C.bPlus then 1 else -1) k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  rcases axb_scaled_count_large hV with ⟨Y0, hY0, c, hc, hscaled⟩
  have hSpec := AxbKrasikovCert.toValidSpec hV
  have hgd0 : (0 : ℝ) < (C.gd : ℝ) := by exact_mod_cast Nat.lt_trans hSpec.hgn hSpec.hgd
  exact drop_lower_bound_of_scaled_count_ge_Y0 hc (by positivity)
    ((div_le_one hgd0).mpr (by exact_mod_cast hSpec.hgd.le)) hY0
    (fun Y n hn => (dropTargetPM_backwardClosed C.a C.bPlus Y).1 n hn)
    h2_step hscaled hθ0 hθ1

private theorem axb_scaled_drop_of_vals {C : AxbKrasikovCert} (hV : C.validBool = true)
    (a : ℕ) (b : ℤ) (γ : ℝ)
    (ha : C.a = a) (hb : (if C.bPlus then (1 : ℤ) else -1) = b)
    (hγ : (C.gn : ℝ) / (C.gd : ℝ) = γ)
    (h2_step : compIterPM a b 1 2 = 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM a b k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have h2' : compIterPM C.a (if C.bPlus then (1 : ℤ) else -1) 1 2 = 1 := by
    rw [ha, hb]; exact h2_step
  have h := axb_scaled_drop_of_cert hV h2' hθ0 hθ1
  rwa [ha, hb, hγ] at h

private theorem sqrt_drop_of_scaled {iter : ℕ → ℕ → ℕ} {γ η : ℝ}
    (hscaled : ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
        cθ * (X : ℝ) ^ (θ + γ * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter
            (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ))
    (hη : (1 : ℝ) / 2 + γ * (1 - (1 : ℝ) / 2) = η) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ η / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (iter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ) := by
  rcases hscaled (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num) with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun {X} hX => ?_⟩
  rw [← hη]
  exact hbd hX

/-- **Scaled `5x + 1` Krasikov–Lagarias `n^θ` Drop Theorems (`γ = 1/4` at `d = 2` & `γ = 29/100` at `d = 3`)**:
including `√n` drop exponents `5/8` (`0.625`) and `129/200` (`0.645`). -/
theorem scaled_5x_plus_one_drop_1_4 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((1 : ℝ) / 4) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 5 1 k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  axb_scaled_drop_of_vals cert5p_d2_valid 5 1 ((1 : ℝ) / 4) rfl rfl
    (by rw [show cert5p_d2.gn = 1 from rfl, show cert5p_d2.gd = 4 from rfl]; norm_num)
    (by decide) hθ0 hθ1

theorem scaled_5x_plus_one_drop_29_100 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((29 : ℝ) / 100) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 5 1 k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  axb_scaled_drop_of_vals cert5p_d3_valid 5 1 ((29 : ℝ) / 100) rfl rfl
    (by rw [show cert5p_d3.gn = 29 from rfl, show cert5p_d3.gd = 100 from rfl]; norm_num)
    (by decide) hθ0 hθ1

theorem scaled_5x_plus_one_sqrt_drop_129_200 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((129 : ℝ) / 200) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 5 1 k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ) :=
  sqrt_drop_of_scaled (fun hθ0 hθ1 => scaled_5x_plus_one_drop_29_100 hθ0 hθ1) (by norm_num)

/-- **Scaled `5x - 1` Krasikov–Lagarias `n^θ` Drop Theorems (`γ = 1/4` at `d = 2` & `γ = 29/100` at `d = 3`)**:
including `√n` drop exponents `5/8` (`0.625`) and `129/200` (`0.645`). -/
theorem scaled_5x_minus_one_drop_1_4 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((1 : ℝ) / 4) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 5 (-1) k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  axb_scaled_drop_of_vals cert5m_d2_valid 5 (-1) ((1 : ℝ) / 4) rfl rfl
    (by rw [show cert5m_d2.gn = 1 from rfl, show cert5m_d2.gd = 4 from rfl]; norm_num)
    (by decide) hθ0 hθ1

theorem scaled_5x_minus_one_drop_29_100 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((29 : ℝ) / 100) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 5 (-1) k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  axb_scaled_drop_of_vals cert5m_d3_valid 5 (-1) ((29 : ℝ) / 100) rfl rfl
    (by rw [show cert5m_d3.gn = 29 from rfl, show cert5m_d3.gd = 100 from rfl]; norm_num)
    (by decide) hθ0 hθ1

theorem scaled_5x_minus_one_sqrt_drop_129_200 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((129 : ℝ) / 200) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 5 (-1) k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ) :=
  sqrt_drop_of_scaled (fun hθ0 hθ1 => scaled_5x_minus_one_drop_29_100 hθ0 hθ1) (by norm_num)

/-- **Scaled `7x + 1` Krasikov–Lagarias `n^θ` Drop Theorems (`γ = 7/50` at `d = 2` & `γ = 9/50` at `d = 3`)**:
including `√n` drop exponents `57/100` (`0.57`) and `59/100` (`0.59`), bridged to `sevenStepPM`. -/
theorem scaled_7x_plus_one_drop_7_50 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((7 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 7 1 k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  axb_scaled_drop_of_vals cert7p_d2_valid 7 1 ((7 : ℝ) / 50) rfl rfl
    (by rw [show cert7p_d2.gn = 7 from rfl, show cert7p_d2.gd = 50 from rfl]; norm_num)
    (by decide) hθ0 hθ1

theorem scaled_7x_plus_one_drop_9_50 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((9 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, ((sevenStepPM 1)^[k] n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have h := axb_scaled_drop_of_vals cert7p_d3_valid 7 1 ((9 : ℝ) / 50) rfl rfl
    (by rw [show cert7p_d3.gn = 9 from rfl, show cert7p_d3.gd = 50 from rfl]; norm_num)
    (by decide) hθ0 hθ1
  simp_rw [sevenStepPM_iter_eq_compIterPM (Or.inl rfl)]
  exact h

theorem scaled_7x_plus_one_sqrt_drop_59_100 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((59 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, ((sevenStepPM 1)^[k] n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ) :=
  sqrt_drop_of_scaled (iter := fun k n => (sevenStepPM 1)^[k] n)
    (fun hθ0 hθ1 => scaled_7x_plus_one_drop_9_50 hθ0 hθ1) (by norm_num)

/-- **Scaled `7x - 1` Krasikov–Lagarias `n^θ` Drop Theorems (`γ = 7/50` at `d = 2` & `γ = 9/50` at `d = 3`)**:
despite `E(1) = {2^k}` having only `O(log X)` elements (`sevenMinusOne_pow2_backwardClosed_and_log_bound`),
large-`Y₀` backward closure yields `≥ cθ * X^(θ + (9/50)(1-θ)) / (log_2 X + 1)` (`√n` drop `59/100`)! -/
theorem scaled_7x_minus_one_drop_7_50 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((7 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, (compIterPM 7 (-1) k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) :=
  axb_scaled_drop_of_vals cert7m_d2_valid 7 (-1) ((7 : ℝ) / 50) rfl rfl
    (by rw [show cert7m_d2.gn = 7 from rfl, show cert7m_d2.gd = 50 from rfl]; norm_num)
    (by decide) hθ0 hθ1

theorem scaled_7x_minus_one_drop_9_50 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
      cθ * (X : ℝ) ^ (θ + ((9 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, ((sevenStepPM (-1))^[k] n : ℝ) < (n : ℝ) ^ θ)).card : ℝ) := by
  have h := axb_scaled_drop_of_vals cert7m_d3_valid 7 (-1) ((9 : ℝ) / 50) rfl rfl
    (by rw [show cert7m_d3.gn = 9 from rfl, show cert7m_d3.gd = 50 from rfl]; norm_num)
    (by decide) hθ0 hθ1
  simp_rw [sevenStepPM_iter_eq_compIterPM (Or.inr rfl)]
  exact h

theorem scaled_7x_minus_one_sqrt_drop_59_100 :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((59 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ∃ k : ℕ, ((sevenStepPM (-1))^[k] n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ) :=
  sqrt_drop_of_scaled (iter := fun k n => (sevenStepPM (-1))^[k] n)
    (fun hθ0 hθ1 => scaled_7x_minus_one_drop_9_50 hθ0 hθ1) (by norm_num)

end Part3Supercritical5x7x

/-!
===============================================================================
PART 4: MASTER CAPSTONE THEOREM
===============================================================================
-/

section Part4Master

/-- **Master Capstone — Scaled `3x ± 1` Krasikov–Lagarias `n^θ` Drop, Binomial Korec–Sanov Envelope, Barrier 21 (`γ = 1` Harmonic No-Go vs Terras `O(K²)`), and Supercritical `5x ± 1` / `7x ± 1` Basins & Scaled Drops**:

Combines all four unconditional pillars in one theorem over standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`):
1. **Part 1 (Scaled `3x ± 1` Krasikov–Lagarias, `γ = 43/50`)**: `n^θ` drop lower bounds
   `≥ c * X^(θ + (43/50)(1 - θ)) / (Nat.log 2 X + 1)` across ALL `θ ∈ (0, 1]` for positive `3x + 1`
   (`1/4 → 179/200`, `1/3 → 68/75`, `1/2 → 93/100`), reflected `3x - 1` (`negCompIter`), and `compIterInt`
   on `ℤ_{< 0}`.
2. **Part 2 (Pure-`ℕ` Binomial Korec–Sanov Envelope & Barrier 21)**: Stirling-free `H₂(θ / log₂ 3)`
   `n^θ` drop with certified rational brackets (`3/5 → 956/1000`, `2/3 → 981/1000`, `7/10 → 990/1000`,
   `3/4 → 997/1000`, `39/50 → 9996/10000`), unified 3-regime `3x + 1` drop envelope, Barrier 21 (`γ = 1`
   finite-`d` KL harmonic collapse `c ≡ 0`), and contrasting Terras `K = 32` DP density `> 9903/10000`,
   `HasLogDensityOne HasFiniteDrop`, and eventual `99/100 * harmonicSum N ≤ logWeight HasFiniteDrop N`.
3. **Part 3 (Supercritical `5x ± 1` & `7x ± 1`)**: polynomial lower bounds for ALL 3 disjoint `5x + 1`
   basins (`{1}, {13}, {17}` at `γ = 1/4`, plus `{1}` at `γ = 29/100`), `5x - 1` `Basin({1, 2})` (`γ = 1/4`
   via finite-cut certificate), `7x + 1` `{1}` basin (`γ = 7/50` and `9/50`), `7x - 1` `{2^k}` coset
   witness trap (`O(log X)`), and scaled `n^θ` / `√n` drop theorems on `5x ± 1` (`129/200`) and `7x ± 1`
   (`59/100` on `sevenStepPM`). -/
theorem scaled_krasikov_and_korec_drop_exponents_master :
    -- Part 1: Scaled `3x ± 1` Krasikov–Lagarias `n^θ` & `√n` drop (`γ = 43/50`)
    (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {X : ℕ}, 4 ≤ X →
      (1 : ℝ) / (2 : ℝ) ^ 51 *
          (X : ℝ) ^ (θ + ((43 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
    (∀ {X : ℕ}, 4 ≤ X →
      (1 : ℝ) / (2 : ℝ) ^ 51 *
          (X : ℝ) ^ ((179 : ℝ) / 200) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4))).card : ℝ)) ∧
    (∀ {X : ℕ}, 4 ≤ X →
      (1 : ℝ) / (2 : ℝ) ^ 51 *
          (X : ℝ) ^ ((68 : ℝ) / 75) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3))).card : ℝ)) ∧
    (∀ {X : ℕ}, 4 ≤ X →
      (1 : ℝ) / (2 : ℝ) ^ 51 *
          (X : ℝ) ^ ((93 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < Real.sqrt (n : ℝ))).card : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ (θ + ((43 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (negCompIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
      c * (X : ℝ) ^ ((93 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∃ k : ℕ, -Real.sqrt (n : ℝ) < (compIterInt k (-(n : ℤ)) : ℝ))).card : ℝ)) ∧
    -- Part 2: Pure-`ℕ` Binomial Korec–Sanov `n^θ` brackets, unified `3x + 1` envelope, & Barrier 21
    ((∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
        c * (X : ℝ) ^ ((956 : ℝ) / 1000) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 5))).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
        c * (X : ℝ) ^ ((981 : ℝ) / 1000) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3))).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
        c * (X : ℝ) ^ ((990 : ℝ) / 1000) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 10))).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
        c * (X : ℝ) ^ ((997 : ℝ) / 1000) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4))).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
        c * (X : ℝ) ^ ((9996 : ℝ) / 10000) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ ((39 : ℝ) / 50))).card : ℝ))) ∧
    ((∀ {θ ε : ℝ}, 0 < θ → θ < Real.log 3 / Real.log 4 → 0 < ε →
        ∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 2 ≤ X →
          c * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) - ε) ≤
            (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIter k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
     (∀ (p q : ℕ), 0 < p → 0 < q → 3 ^ q < 4 ^ p →
        HasNatDensityOne (fun n => ∃ k : ℕ, (compIter k n) ^ q < n ^ p)) ∧
     (∀ {θ ε : ℝ}, Real.log 3 / Real.log 4 < θ → θ ≤ 1 → 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
          (((Finset.Icc 1 X).filter
              (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
            C * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) + ε))) ∧
    (∀ {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 ≤ c i) → (∀ i, c i ≤ klOpTwo hk c i) → ∀ i, c i = 0) ∧
    ((9903 : ℝ) / 10000 < terrasCumDensity 32 ∧
      HasLogDensityOne HasFiniteDrop ∧
      (∀ᶠ N : ℕ in Filter.atTop, (99 : ℝ) / 100 * harmonicSum N ≤ logWeight HasFiniteDrop N)) ∧
    -- Part 3: Supercritical `5x ± 1` (`1/4, 29/100 → 129/200`) & `7x ± 1` (`7/50, 9/50 → 59/100`)
    ((∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [1])).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X →
        c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [13])).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 17 ≤ X →
        c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [17])).card : ℝ)) ∧
     ((∀ n : ℕ, ¬ (basinPM 5 1 [1] n ∧ basinPM 5 1 [13] n)) ∧
      (∀ n : ℕ, ¬ (basinPM 5 1 [1] n ∧ basinPM 5 1 [17] n)) ∧
      (∀ n : ℕ, ¬ (basinPM 5 1 [13] n ∧ basinPM 5 1 [17] n))) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((29 : ℝ) / 100) ≤ (((Finset.Icc 1 X).filter (basinPM 5 1 [1])).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (((Finset.Icc 1 X).filter (basinPM 5 (-1) [1, 2])).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (basinPM 7 1 [1])).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((9 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (basinPM 7 1 [1])).card : ℝ)) ∧
     (let Pow2Set : ℕ → Prop := fun n => ∃ k : ℕ, n = 2 ^ k
      AxbBackwardClosed 7 false Pow2Set ∧ Pow2Set 1 ∧
        ∀ X : ℕ, 1 ≤ X → ((Finset.Icc 1 X).filter Pow2Set).card ≤ Nat.log 2 X + 1)) ∧
    ((∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
        cθ * (X : ℝ) ^ (θ + ((29 : ℝ) / 100) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIterPM 5 1 k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
        c * (X : ℝ) ^ ((129 : ℝ) / 200) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIterPM 5 1 k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ)) ∧
     (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
        cθ * (X : ℝ) ^ (θ + ((29 : ℝ) / 100) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIterPM 5 (-1) k n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
        c * (X : ℝ) ^ ((129 : ℝ) / 200) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, (compIterPM 5 (-1) k n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ)) ∧
     (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
        cθ * (X : ℝ) ^ (θ + ((9 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, ((sevenStepPM 1)^[k] n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
        c * (X : ℝ) ^ ((59 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, ((sevenStepPM 1)^[k] n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ)) ∧
     (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∃ cθ : ℝ, 0 < cθ ∧ ∀ {X : ℕ}, 4 ≤ X →
        cθ * (X : ℝ) ^ (θ + ((9 : ℝ) / 50) * (1 - θ)) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, ((sevenStepPM (-1))^[k] n : ℝ) < (n : ℝ) ^ θ)).card : ℝ)) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ {X : ℕ}, 4 ≤ X →
        c * (X : ℝ) ^ ((59 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, ((sevenStepPM (-1))^[k] n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).card : ℝ))) :=
  ⟨fun {_θ} hθ0 hθ1 {_X} hX => scaled_krasikov_pos_drop_086 hθ0 hθ1 hX,
   fun {_X} hX => scaled_krasikov_pos_quartic_drop_179 hX,
   fun {_X} hX => scaled_krasikov_pos_cbrt_drop_68 hX,
   fun {_X} hX => scaled_krasikov_pos_sqrt_drop_093 hX,
   scaled_krasikov_neg_drop_086,
   scaled_krasikov_intNeg_sqrt_drop_093,
   ⟨korec_sanov_drop_3_5, korec_sanov_drop_2_3, korec_sanov_drop_7_10,
    korec_sanov_drop_3_4, korec_sanov_drop_39_50⟩,
   unified_3x_plus_1_drop_envelope.2,
   fun {_k} hk c hc_nn hsub => barrier21_harmonic_finite_d_nogo hk c hc_nn hsub,
   ⟨terrasCumDensity_32_gt_9903_10000, terras_harmonic_99_100_eventually⟩,
   ⟨basin_5p_1_ge_1_4, basin_5p_13_ge_1_4, basin_5p_17_ge_1_4, basins_5p_pairwise_disjoint,
    basin_5p_1_ge_29_100, basin_5m_1_ge_1_4, basin_7p_1_ge_7_50, basin_7p_1_ge_9_50,
    sevenMinusOne_pow2_backwardClosed_and_log_bound⟩,
   ⟨fun {_θ} hθ0 hθ1 => scaled_5x_plus_one_drop_29_100 hθ0 hθ1,
    scaled_5x_plus_one_sqrt_drop_129_200,
    fun {_θ} hθ0 hθ1 => scaled_5x_minus_one_drop_29_100 hθ0 hθ1,
    scaled_5x_minus_one_sqrt_drop_129_200,
    fun {_θ} hθ0 hθ1 => scaled_7x_plus_one_drop_9_50 hθ0 hθ1,
    scaled_7x_plus_one_sqrt_drop_59_100,
    fun {_θ} hθ0 hθ1 => scaled_7x_minus_one_drop_9_50 hθ0 hθ1,
    scaled_7x_minus_one_sqrt_drop_59_100⟩⟩

end Part4Master

end ScaledKrasikovAndKorecDropExponents

end
