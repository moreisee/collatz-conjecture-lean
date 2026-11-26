module

public import Collatz.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terras's Theorem (1976): Parity-Vector Bijection and Density-1 Stopping Times

This file proves Terras's (1976) theorem unconditionally:

1. **Terras Parity-Vector Bijection**: `r : Fin (2^k) ↦ compParityVec k r.1` is a bijection
   onto `Fin k → Bool`.
2. **Exact Binomial Distribution**: `card {r : Fin (2^k) | compOddCount k r.1 = m} = Nat.choose k m`.
3. **Quantitative Coefficient-Stopping Density Bound**:
   `k * card {r : Fin (2^k) | 2^k ≤ 3^(compOddCount k r.1)} ≤ 16 * 2^k` for all `k > 0`,
   plus exact finite-threshold drop for every coefficient-stopping residue class.
4. **Terras's Asymptotic Density-1 Theorem (1976)**:
   The natural density of `{n ≥ 1 | ∃ t > 0, collatzIter t n < n}` tends to `1` as `N → ∞`
   (equivalently, the density of `NoFiniteDrop` tends to `0`).
-/

@[expose] public section

/-!
## 1. Terras Parity-Vector Bijection Theorem
-/

/-- The length-`k` parity vector of `n` under `compStep`: coordinate `i` is `true` iff
`compIter i n` is odd. -/
def compParityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide (compIter i.1 n % 2 = 1)

section ParityBijection

private theorem pow_three_mod_two (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    omega

private theorem two_dvd_pow_two_of_pos {d : ℕ} (hd : 0 < d) : 2 ∣ 2 ^ d := by
  cases d with
  | zero => omega
  | succ d => exact ⟨2 ^ d, by ring⟩

/-- `compParityVec k n` is invariant under adding multiples of `2^k`. -/
theorem compParityVec_add_pow_two (k n q : ℕ) :
    compParityVec k (n + 2 ^ k * q) = compParityVec k n := by
  funext i
  simp only [compParityVec]
  have hsplit : k = i.1 + (k - i.1) := by omega
  have hpow : 2 ^ k * q = 2 ^ i.1 * (2 ^ (k - i.1) * q) := by
    conv_lhs => rw [hsplit, pow_add]
    ring
  rw [hpow]
  change decide ((compStep^[i.1]) (n + 2 ^ i.1 * (2 ^ (k - i.1) * q)) % 2 = 1) =
    decide ((compStep^[i.1]) n % 2 = 1)
  rw [compIter_add_pow_two]
  have hdvd : 2 ∣ 2 ^ (k - i.1) := two_dvd_pow_two_of_pos (by omega)
  rcases hdvd with ⟨t, ht⟩
  have hmod :
      ((compStep^[i.1]) n + 3 ^ compOddCount i.1 n * (2 ^ (k - i.1) * q)) % 2 =
        (compStep^[i.1]) n % 2 := by
    rw [ht]
    have : 3 ^ compOddCount i.1 n * (2 * t * q) = 2 * (3 ^ compOddCount i.1 n * t * q) := by ring
    rw [this]
    omega
  rw [hmod]

/-- `compParityVec k n` depends only on `n % 2^k`. -/
theorem compParityVec_mod (k n : ℕ) :
    compParityVec k (n % 2 ^ k) = compParityVec k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (compParityVec_add_pow_two k (n % 2 ^ k) (n / 2 ^ k)).symm

private theorem compParityVec_injective (k : ℕ) :
    Function.Injective (fun r : Fin (2 ^ k) => compParityVec k r.1) := by
  induction k with
  | zero =>
    intro r₁ r₂ _
    exact Fin.ext (by omega)
  | succ k ih =>
    intro r₁ r₂ heq
    have hprefix : compParityVec k r₁.1 = compParityVec k r₂.1 := by
      funext i
      have hi := congrFun heq i.castSucc
      simpa [compParityVec] using hi
    have hmod_vec : compParityVec k (r₁.1 % 2 ^ k) = compParityVec k (r₂.1 % 2 ^ k) := by
      rw [compParityVec_mod, compParityVec_mod, hprefix]
    let f₁ : Fin (2 ^ k) := ⟨r₁.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let f₂ : Fin (2 ^ k) := ⟨r₂.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hfeq : f₁ = f₂ := ih hmod_vec
    have hmod_eq : r₁.1 % 2 ^ k = r₂.1 % 2 ^ k := congrArg Fin.val hfeq
    set r₀ := r₁.1 % 2 ^ k
    set q₁ := r₁.1 / 2 ^ k
    set q₂ := r₂.1 / 2 ^ k
    have hr₁_eq : r₁.1 = r₀ + 2 ^ k * q₁ := (Nat.mod_add_div r₁.1 (2 ^ k)).symm
    have hr₂_eq : r₂.1 = r₀ + 2 ^ k * q₂ := by
      rw [hmod_eq]
      exact (Nat.mod_add_div r₂.1 (2 ^ k)).symm
    have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
    have hq₁ : q₁ < 2 := by
      have hr₁_lt : r₁.1 < 2 ^ k * 2 := by rw [← hpow2]; exact r₁.2
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hq₂ : q₂ < 2 := by
      have hr₂_lt : r₂.1 < 2 ^ k * 2 := by rw [← hpow2]; exact r₂.2
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hlast := congrFun heq (Fin.last k)
    simp only [compParityVec, Fin.val_last] at hlast
    have hpar : compIter k r₁.1 % 2 = compIter k r₂.1 % 2 := by
      have hiff : (compIter k r₁.1 % 2 = 1) ↔ (compIter k r₂.1 % 2 = 1) := by
        simpa [decide_eq_decide] using hlast
      omega
    change (compStep^[k]) r₁.1 % 2 = (compStep^[k]) r₂.1 % 2 at hpar
    rw [hr₁_eq, hr₂_eq, compIter_add_pow_two, compIter_add_pow_two] at hpar
    have h3odd : 3 ^ compOddCount k r₀ % 2 = 1 := pow_three_mod_two _
    have hq_eq : q₁ = q₂ := by
      have h1 : q₁ = 0 ∨ q₁ = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq₁)
      have h2 : q₂ = 0 ∨ q₂ = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq₂)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hpar
        simp only [mul_zero, add_zero, mul_one] at hpar
        omega
      · rw [h1, h2] at hpar
        simp only [mul_zero, add_zero, mul_one] at hpar
        omega
      · rw [h1, h2]
    exact Fin.ext (by rw [hr₁_eq, hr₂_eq, hq_eq])

/-- **Terras Parity-Vector Bijection Theorem (1976)**:
`r ↦ compParityVec k r.1` is a bijection from `Fin (2^k)` to `Fin k → Bool`. -/
theorem compParityVec_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => compParityVec k r.1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨compParityVec_injective k, ?_⟩
  simp

end ParityBijection

/-!
## 2. Exact Binomial Distribution of Odd-Step Counts
-/

section BinomialDistribution

/-- The odd-step count `compOddCount k n` equals the Hamming weight of `compParityVec k n`. -/
theorem compOddCount_eq_card_true (k n : ℕ) :
    compOddCount k n =
      ((Finset.univ : Finset (Fin k)).filter (fun i => compParityVec k n i = true)).card := by
  induction k generalizing n with
  | zero => simp [compOddCount]
  | succ k ih =>
    rw [compOddCount, ih (compStep n)]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    simp only [compParityVec, Fin.val_zero, compIter_zero]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h1 : n % 2 = 1 := by omega
      simp [h1]

/-- **Exact Binomial Distribution**:
the number of residue classes `r : Fin (2^k)` with `compOddCount k r.1 = m` equals `Nat.choose k m`. -/
theorem card_compOddCount_eq (k m : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m)).card =
      Nat.choose k m := by
  have hbij := compParityVec_bijective k
  have hstep1 :
      ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m)).card =
        ((Finset.univ : Finset (Fin k → Bool)).filter
          (fun v => ((Finset.univ : Finset (Fin k)).filter (fun i => v i = true)).card = m)).card := by
    refine Finset.card_bij (fun r _ => compParityVec k r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← compOddCount_eq_card_true, hr]
    · intro r₁ _ r₂ _ heq
      exact hbij.1 heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hbij.2 v with ⟨r, hr⟩
      dsimp only at hr
      refine ⟨r, ?_, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [compOddCount_eq_card_true, hr, hv]
  rw [hstep1]
  have hstep2 :
      ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun v => ((Finset.univ : Finset (Fin k)).filter (fun i => v i = true)).card = m)).card =
        ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    refine Finset.card_bij
      (fun v _ => (Finset.univ : Finset (Fin k)).filter (fun i => v i = true)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro v₁ _ v₂ _ heq
      funext i
      have hmem : i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => v₁ j = true) ↔
          i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => v₂ j = true) := by
        rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · intro s hs
      have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : (Finset.univ : Finset (Fin k)).filter (fun i => decide (i ∈ s) = true) = s := by
          ext i
          simp
        rw [hfilt, hcard]
      · ext i
        simp
  rw [hstep2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end BinomialDistribution

/-!
## 3. Quantitative Coefficient-Stopping Density Bound and Finite Threshold Drop
-/

section CoeffStopping

private theorem sum_choose_succ (k : ℕ) (f : ℕ → ℤ) :
    ∑ m ∈ Finset.range (k + 2), f m * (Nat.choose (k + 1) m : ℤ) =
      ∑ m ∈ Finset.range (k + 1), (f m + f (m + 1)) * (Nat.choose k m : ℤ) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
  have hmid :
      ∑ m ∈ Finset.range k, f (m + 1) * (Nat.choose (k + 1) (m + 1) : ℤ) =
        (∑ m ∈ Finset.range k, f (m + 1) * (Nat.choose k m : ℤ)) +
          ∑ m ∈ Finset.range k, f (m + 1) * (Nat.choose k (m + 1) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hmid]
  have hrhs :
      ∑ m ∈ Finset.range (k + 1), (f m + f (m + 1)) * (Nat.choose k m : ℤ) =
        (∑ m ∈ Finset.range (k + 1), f m * (Nat.choose k m : ℤ)) +
          ∑ m ∈ Finset.range (k + 1), f (m + 1) * (Nat.choose k m : ℤ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hrhs, Finset.sum_range_succ' (fun m => f m * (Nat.choose k m : ℤ)) k,
    Finset.sum_range_succ (fun m => f (m + 1) * (Nat.choose k m : ℤ)) k]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
  ring

/-- Elementary binomial variance identity:
`∑_{m=0}^k (2m - k)^2 * C(k, m) = k * 2^k`. -/
theorem sum_sq_sub_choose (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), ((2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ)) =
      (k : ℤ) * (2 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_choose_succ k (fun m => (2 * (m : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2)]
    have hpara :
        ∑ m ∈ Finset.range (k + 1),
            ((2 * (m : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
              (2 * ((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2) * (Nat.choose k m : ℤ) =
          2 * (∑ m ∈ Finset.range (k + 1), (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ)) +
            2 * (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      push_cast
      ring
    rw [hpara, ih]
    have hsum2 : (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℤ)) = (2 : ℤ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [hsum2]
    push_cast
    ring

/-- Since `3^5 = 243 < 256 = 2^8`, any `k > 0` and `m` with `8 * m ≤ 5 * k` satisfy `3^m < 2^k`. -/
theorem pow_three_lt_pow_two_of_eight_mul_le {k m : ℕ} (hk : 0 < k) (h : 8 * m ≤ 5 * k) :
    3 ^ m < 2 ^ k := by
  have h8 : (3 ^ m) ^ 8 < (2 ^ k) ^ 8 := by
    calc
      (3 ^ m) ^ 8 = 3 ^ (8 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ 3 ^ (5 * k) := Nat.pow_le_pow_right (by omega) h
      _ = 243 ^ k := by rw [pow_mul]; norm_num
      _ < 256 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
      _ = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
      _ = (2 ^ k) ^ 8 := by rw [← pow_mul, mul_comm]
  by_contra hge
  push Not at hge
  have : (2 ^ k) ^ 8 ≤ (3 ^ m) ^ 8 := Nat.pow_le_pow_left hge 8
  omega

/-- **Quantitative Coefficient-Stopping Density Bound**:
for every `k > 0`, at most `(16 / k) * 2^k` residues mod `2^k` fail the coefficient-stopping
condition `3^(compOddCount k r) < 2^k`. -/
theorem card_non_coeff_stopping (k : ℕ) (hk : 0 < k) :
    k * ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card ≤ 16 * 2 ^ k := by
  let S := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)
  have hcard_eq :
      S.card =
        ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 2 ^ k ≤ 3 ^ m), Nat.choose k m := by
    have hbi :
        S = ((Finset.range (k + 1)).filter (fun m => 2 ^ k ≤ 3 ^ m)).biUnion
          (fun m => (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m)) := by
      ext r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro hr
        exact ⟨compOddCount k r.1, ⟨Nat.lt_succ_of_le (compOddCount_le k r.1), hr⟩, rfl⟩
      · rintro ⟨m, ⟨_, hm⟩, rfl⟩
        exact hm
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro m _
      exact card_compOddCount_eq k m
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (hr₁.symm.trans hr₂)
  have hZ : ((k : ℤ) ^ 2) * (S.card : ℤ) ≤ 16 * ((k : ℤ) * (2 : ℤ) ^ k) := by
    rw [hcard_eq, Nat.cast_sum, Finset.mul_sum]
    calc
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 2 ^ k ≤ 3 ^ m),
          (k : ℤ) ^ 2 * (Nat.choose k m : ℤ)
          ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 2 ^ k ≤ 3 ^ m),
              16 * (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm_pow : 2 ^ k ≤ 3 ^ m := (Finset.mem_filter.mp hm).2
            have h58 : 5 * k < 8 * m := by
              by_contra hle
              push Not at hle
              have hlt := pow_three_lt_pow_two_of_eight_mul_le hk hle
              omega
            have hsq : (k : ℤ) ^ 2 ≤ 16 * (2 * (m : ℤ) - (k : ℤ)) ^ 2 := by
              have hlin : (k : ℤ) ≤ 4 * (2 * (m : ℤ) - (k : ℤ)) := by omega
              nlinarith
            exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
      _ ≤ ∑ m ∈ Finset.range (k + 1),
            16 * (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m _ _
            positivity
      _ = 16 * ∑ m ∈ Finset.range (k + 1), (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            ring
      _ = 16 * ((k : ℤ) * (2 : ℤ) ^ k) := by rw [sum_sq_sub_choose]
  have hN : k * (k * S.card) ≤ k * (16 * 2 ^ k) := by
    have hZ' : ((k * (k * S.card) : ℕ) : ℤ) ≤ ((k * (16 * 2 ^ k) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp hZ'
  exact Nat.le_of_mul_le_mul_left hN hk

/-- Any `n ≡ r (mod 2^k)` in a coefficient-stopping residue class (`3^(compOddCount k r) < 2^k`)
that exceeds the finite threshold `compConst k r / (2^k - 3^(compOddCount k r))` satisfies
`compIter k n < n`. -/
theorem compIter_lt_of_coeff_stopping {k r n : ℕ}
    (hcoeff : 3 ^ compOddCount k r < 2 ^ k) (hmod : n % 2 ^ k = r)
    (hthresh : compConst k r / (2 ^ k - 3 ^ compOddCount k r) < n) :
    compIter k n < n := by
  have hm_eq : compOddCount k n = compOddCount k r := by
    rw [← compOddCount_mod k n, hmod]
  have hc_eq : compConst k n = compConst k r := by
    rw [← compConst_mod k n, hmod]
  set m := compOddCount k r
  set C := compConst k r
  set D := 2 ^ k - 3 ^ m
  have hD_pos : 0 < D := by omega
  have hC_lt : C < D * n := by
    have hdiv_mod : D * (C / D) + C % D = C := Nat.div_add_mod C D
    have hmod_lt : C % D < D := Nat.mod_lt C hD_pos
    have hle : C / D + 1 ≤ n := hthresh
    have hmul : D * (C / D + 1) ≤ D * n := Nat.mul_le_mul_left D hle
    have hstep : D * (C / D + 1) = D * (C / D) + D := by ring
    omega
  have haff := comp_affine k n
  rw [hm_eq, hc_eq] at haff
  have h2k_eq : 3 ^ m * n + D * n = 2 ^ k * n := by
    have : 3 ^ m + D = 2 ^ k := by omega
    calc
      3 ^ m * n + D * n = (3 ^ m + D) * n := by ring
      _ = 2 ^ k * n := by rw [this]
  have hlt_mul : 2 ^ k * compIter k n < 2 ^ k * n := by
    change 2 ^ k * (compStep^[k] n) < 2 ^ k * n
    rw [haff]
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

/-- Coefficient-stopping corollary for the standard Collatz map `collatzStep`:
for `k > 0`, any `n ≡ r (mod 2^k)` exceeding the finite threshold drops strictly below `n`
in positive steps of `collatzStep`. -/
theorem hasFiniteDrop_of_coeff_stopping {k r n : ℕ} (hk : 0 < k)
    (hcoeff : 3 ^ compOddCount k r < 2 ^ k) (hmod : n % 2 ^ k = r)
    (hthresh : compConst k r / (2 ^ k - 3 ^ compOddCount k r) < n) :
    ∃ t > 0, collatzIter t n < n := by
  have hdrop := compIter_lt_of_coeff_stopping hcoeff hmod hthresh
  refine ⟨k + compOddCount k n, by omega, ?_⟩
  rw [collatzIter_compIter]
  exact hdrop

/-- Uniform finite threshold over all residue classes mod `2^k`. -/
def terrasThreshold (k : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (2 ^ k))).sup
    (fun r => compConst k r.1 / (2 ^ k - 3 ^ compOddCount k r.1))

end CoeffStopping

/-!
## 4. Terras's Asymptotic Density-1 Stopping-Time Theorem (1976)
-/

/-- `n` has a finite Collatz stopping time: some positive iterate drops strictly below `n`. -/
def HasFiniteDrop (n : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ collatzIter t n < n

/-- `n > 1` has no finite Collatz stopping time: every positive iterate is `≥ n`. -/
def NoFiniteDrop (n : ℕ) : Prop :=
  1 < n ∧ ∀ t : ℕ, 0 < t → n ≤ collatzIter t n

section TerrasDensity

open scoped Classical

private theorem card_Icc_filter_mod_le (d r N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => n % d = r)).card ≤ N / d + 1 := by
  have hle :
      ((Finset.Icc 1 N).filter (fun n => n % d = r)).card ≤ (Finset.range (N / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)))
    · intro a ha b hb hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      have h1 := Nat.div_add_mod a d
      have h2 := Nat.div_add_mod b d
      dsimp only at hdiv
      rw [hdiv, ha.2, ← hb.2] at h1
      omega
  simpa using hle

/-- Explicit finite-`N` upper bound on the exceptional set `{n ∈ [1, N] | ¬ HasFiniteDrop n}`
at any depth `k > 0`. -/
theorem card_exceptional_le (k N : ℕ) (hk : 0 < k) :
    ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteDrop n)).card ≤
      terrasThreshold k +
        ((Finset.univ : Finset (Fin (2 ^ k))).filter
          (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card * (N / 2 ^ k + 1) := by
  let M := terrasThreshold k
  let B := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ¬ HasFiniteDrop n) ⊆
        Finset.Icc 1 M ∪ B.biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % 2 ^ k = r.1)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases hleM : n ≤ M
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn.1.1, hleM⟩)
    · apply Finset.mem_union_right
      let r : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩
      refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        push Not at hlt
        have hsup : compConst k r.1 / (2 ^ k - 3 ^ compOddCount k r.1) ≤ M :=
          Finset.le_sup (f := fun x : Fin (2 ^ k) =>
            compConst k x.1 / (2 ^ k - 3 ^ compOddCount k x.1)) (Finset.mem_univ r)
        have hdrop : HasFiniteDrop n :=
          hasFiniteDrop_of_coeff_stopping hk hlt rfl (by omega)
        exact hn.2 hdrop
      · simp [r, hn.1.1, hn.1.2]
  calc
    ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteDrop n)).card
        ≤ (Finset.Icc 1 M ∪
            B.biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % 2 ^ k = r.1))).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 M).card +
          (B.biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % 2 ^ k = r.1))).card :=
          Finset.card_union_le _ _
    _ ≤ M + ∑ r ∈ B, ((Finset.Icc 1 N).filter (fun n => n % 2 ^ k = r.1)).card := by
          have hIcc : (Finset.Icc 1 M).card ≤ M := by rw [Nat.card_Icc]; omega
          exact Nat.add_le_add hIcc Finset.card_biUnion_le
    _ ≤ M + ∑ _r ∈ B, (N / 2 ^ k + 1) := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro r _
          exact card_Icc_filter_mod_le (2 ^ k) r.1 N
    _ = M + B.card * (N / 2 ^ k + 1) := by
          simp [Finset.sum_const, smul_eq_mul]

/-- **Terras's Theorem (1976), ε-δ form**:
the fraction of integers `n ∈ [1, N]` failing to drop strictly below `n` tends to `0`. -/
theorem terras_exceptional_density_lt :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ) < ε := by
  intro ε hε
  obtain ⟨k, hk_real⟩ := exists_nat_gt (32 / ε)
  have hk_pos : 0 < k := by
    have h32 : (0 : ℝ) < 32 / ε := by positivity
    have hk0 : (0 : ℝ) < (k : ℝ) := lt_trans h32 hk_real
    exact_mod_cast hk0
  have hk_eps : (16 : ℝ) / (k : ℝ) < ε / 2 := by
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [div_lt_iff₀ hk_pos_R]
    have hmul : 32 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_real
    linarith
  let M := terrasThreshold k
  let B := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)
  let C : ℕ := M + 2 ^ k
  obtain ⟨N₀, hN₀_real⟩ := exists_nat_gt (2 * (C : ℝ) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt : 2 * (C : ℝ) / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀_real (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  have hC_eps : (C : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos_R]
    have hmul : 2 * (C : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hB_le_pow : B.card ≤ 2 ^ k := by
    calc
      B.card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := Finset.card_filter_le _ _
      _ = 2 ^ k := by simp
  have hB_ratio : (B.card : ℝ) / ((2 : ℝ) ^ k) ≤ 16 / (k : ℝ) := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [div_le_div_iff₀ h2k_pos hk_pos_R]
    have hnat := card_non_coeff_stopping k hk_pos
    have hcast : ((k * B.card : ℕ) : ℝ) ≤ ((16 * 2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have hdiv_le : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((2 : ℝ) ^ k) := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [le_div_iff₀ h2k_pos]
    have hmul : (N / 2 ^ k) * 2 ^ k ≤ N := Nat.div_mul_le_self N (2 ^ k)
    exact_mod_cast hmul
  have hcard :
      (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) ≤
        (M : ℝ) + (B.card : ℝ) * (((N / 2 ^ k : ℕ) : ℝ) + 1) := by
    have hnat := card_exceptional_le k N hk_pos
    exact_mod_cast hnat
  have hbound :
      (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ) ≤
        (C : ℝ) / (N : ℝ) + (B.card : ℝ) / ((2 : ℝ) ^ k) := by
    have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hstep1 :
        (M : ℝ) + (B.card : ℝ) * (((N / 2 ^ k : ℕ) : ℝ) + 1) ≤
          (C : ℝ) + (B.card : ℝ) * ((N : ℝ) / ((2 : ℝ) ^ k)) := by
      have hBC : (B.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hB_le_pow
      have hCeq : (C : ℝ) = (M : ℝ) + (2 : ℝ) ^ k := by simp [C]
      nlinarith
    have hnum :
        (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) ≤
          (C : ℝ) + (B.card : ℝ) * ((N : ℝ) / ((2 : ℝ) ^ k)) :=
      le_trans hcard hstep1
    calc
      (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ)
          ≤ ((C : ℝ) + (B.card : ℝ) * ((N : ℝ) / ((2 : ℝ) ^ k))) / (N : ℝ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hN_pos_R)
      _ = (C : ℝ) / (N : ℝ) + (B.card : ℝ) / ((2 : ℝ) ^ k) := by
            field_simp [ne_of_gt hN_pos_R]
  linarith

/-- **Terras's Theorem (1976), limit form for the exceptional set**:
the density of `{n ∈ [1, N] | ¬ HasFiniteDrop n}` converges to `0` as `N → ∞`. -/
theorem terras_exceptional_density_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := terras_exceptional_density_lt ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hN₀ N hN

/-- **Terras's Theorem (1976), `NoFiniteDrop` form**:
the natural density of `NoFiniteDrop` converges to `0` as `N → ∞`. -/
theorem terras_noFiniteDrop_density_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter NoFiniteDrop).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := terras_exceptional_density_lt ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hsub :
      (Finset.Icc 1 N).filter NoFiniteDrop ⊆
        (Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rintro ⟨t, ht, hlt⟩
    have hge := hn.2.2 t ht
    omega
  have hle :
      (((Finset.Icc 1 N).filter NoFiniteDrop).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
  exact lt_of_le_of_lt hle (hN₀ N hN)

/-- **Terras's Asymptotic Density-1 Stopping-Time Theorem (1976)**:
the natural density of `{n ≥ 1 | ∃ t > 0, collatzIter t n < n}` converges to `1` as `N → ∞`. -/
theorem terras_stopping_time_density_tendsto_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hlim :
      Filter.Tendsto
        (fun N : ℕ =>
          1 - (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub terras_exceptional_density_tendsto_zero
  rw [sub_zero] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd :=
    Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (p := fun n => ∃ t > 0, collatzIter t n < n)
  have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [hIcc] at hadd
  have haddR :
      (((Finset.Icc 1 N).filter (fun n => ∃ t > 0, collatzIter t n < n)).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => ¬ ∃ t > 0, collatzIter t n < n)).card : ℝ) =
        (N : ℝ) := by
    exact_mod_cast hadd
  field_simp [hN_ne]
  linarith

end TerrasDensity

end
