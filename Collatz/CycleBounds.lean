module

public import Collatz.Core

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syracuse Cycle Bounds and Small-Length Cycle Elimination

This file develops the multiplicative structure of nontrivial Syracuse cycles and proves:

1. **Cycle rotation invariance**: periodicity, total 2-adic exponent `syracuseExpSum`,
   non-divisibility by `3`, and `n_j % 6 ∈ {1, 5}` (coprimality to `6`) hold for every element
   of a Syracuse cycle.
2. **Cycle minimum existence**: every Syracuse `k`-cycle contains a minimum element `m` with the
   same period `k` and exponent sum `S`.
3. **Exact Syracuse Cycle Product Equation**:
   `2^(syracuseExpSum k n) * ∏ j ∈ Finset.range k, syracuseIter j n = ∏ j ∈ Finset.range k, (3 * syracuseIter j n + 1)`.
4. **Master Minimum-Element Inequality (Crandall–Eliahou)**:
   `2^S * m^k ≤ (3 * m + 1)^k`, and strictly `2^S * m^k < (3 * m + 1)^k` whenever `1 < m`.
5. **Unconditional elimination of nontrivial Syracuse cycles** of length `k ∈ {1, 2, 3, 4, 5}`.
-/

@[expose] public section

/-!
## 1. Cycle Rotation Invariance and Coprimality to 6
-/

section CycleRotation

theorem syracuseStep_not_dvd_three (x : ℕ) : ¬ (3 ∣ syracuseStep x) := by
  intro hdvd
  have hmul := syracuseVal_mul_syracuseStep x
  rcases hdvd with ⟨q, hq⟩
  rw [hq] at hmul
  have h3 : 3 * (2 ^ syracuseVal x * q) = 3 * x + 1 := by
    calc
      3 * (2 ^ syracuseVal x * q) = 2 ^ syracuseVal x * (3 * q) := by ring
      _ = 3 * x + 1 := hmul
  omega

theorem syracuse_cycle_rot_period {k n : ℕ} (hcyc : syracuseIter k n = n) (j : ℕ) :
    syracuseIter k (syracuseIter j n) = syracuseIter j n := by
  rw [← syracuseIter_add, add_comm, syracuseIter_add, hcyc]

private theorem syracuseIter_mul_period {k n : ℕ} (hcyc : syracuseIter k n = n) (q : ℕ) :
    syracuseIter (q * k) n = n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, syracuseIter_add, hcyc, ih]

theorem syracuseIter_mod_period {k n : ℕ} (hcyc : syracuseIter k n = n) (j : ℕ) :
    syracuseIter (j % k) n = syracuseIter j n := by
  have hdiv : j % k + (j / k) * k = j := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod j k
  conv_rhs => rw [← hdiv]
  rw [syracuseIter_add, syracuseIter_mul_period hcyc (j / k)]

private theorem syracuseExpSum_rot_one {k x : ℕ} (hcyc : syracuseIter k x = x) :
    syracuseExpSum k (syracuseStep x) = syracuseExpSum k x := by
  have h1 : syracuseExpSum (k + 1) x = syracuseExpSum k x + syracuseVal x := by
    rw [syracuseExpSum, hcyc]
  have h2 : syracuseExpSum (k + 1) x = syracuseExpSum k (syracuseStep x) + syracuseVal x := by
    rw [syracuseExpSum_eq_sum, Finset.sum_range_succ', syracuseIter_zero, syracuseExpSum_eq_sum]
    simp only [syracuseIter_succ]
  omega

theorem syracuse_cycle_rot_expSum {k n : ℕ} (hcyc : syracuseIter k n = n) (j : ℕ) :
    syracuseExpSum k (syracuseIter j n) = syracuseExpSum k n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [syracuseIter_succ', syracuseExpSum_rot_one (syracuse_cycle_rot_period hcyc j), ih]

theorem syracuse_cycle_not_dvd_three {k n : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n = n)
    (j : ℕ) : ¬ (3 ∣ syracuseIter j n) := by
  have hrot := syracuse_cycle_rot_period hcyc j
  cases k with
  | zero => omega
  | succ k =>
    rw [syracuseIter_succ'] at hrot
    rw [← hrot]
    exact syracuseStep_not_dvd_three _

theorem syracuse_cycle_mod_six {k n : ℕ} (hodd : Odd n) (hk : 0 < k)
    (hcyc : syracuseIter k n = n) (j : ℕ) :
    syracuseIter j n % 6 = 1 ∨ syracuseIter j n % 6 = 5 := by
  have h2 : syracuseIter j n % 2 = 1 := syracuseIter_mod_two (Nat.odd_iff.mp hodd) j
  have h3 : ¬ (3 ∣ syracuseIter j n) := syracuse_cycle_not_dvd_three hk hcyc j
  omega

theorem syracuse_cycle_coprime_six {k n : ℕ} (hodd : Odd n) (hk : 0 < k)
    (hcyc : syracuseIter k n = n) (j : ℕ) :
    Nat.Coprime (syracuseIter j n) 6 := by
  have h6 := syracuse_cycle_mod_six hodd hk hcyc j
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  rw [Nat.gcd_rec]
  rcases h6 with h | h <;> simp [h]

end CycleRotation

/-!
## 2. Cycle Minimum Existence
-/

section CycleMin

/-- Every Syracuse `k`-cycle (`k > 0`) on an odd positive integer `n` contains a minimum element
`m = syracuseIter j₀ n` (`j₀ < k`) which is odd, positive, coprime to `6`, has the same period
`k` and exponent sum `syracuseExpSum k m = syracuseExpSum k n`, and satisfies `m ≤ syracuseIter j m`
for all `j`. -/
theorem syracuse_cycle_exists_min {k n : ℕ} (hn : 0 < n) (hodd : Odd n) (hk : 0 < k)
    (hcyc : syracuseIter k n = n) :
    ∃ j₀ < k,
      let m := syracuseIter j₀ n
      0 < m ∧ Odd m ∧ ¬ (3 ∣ m) ∧ (m % 6 = 1 ∨ m % 6 = 5) ∧
      syracuseIter k m = m ∧
      syracuseExpSum k m = syracuseExpSum k n ∧
      (∀ j, m ≤ syracuseIter j n) ∧
      (∀ j, m ≤ syracuseIter j m) := by
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  rcases Finset.exists_min_image (Finset.range k) (fun j => syracuseIter j n) hne with
    ⟨j₀, hj₀, hmin_range⟩
  have hj₀_lt : j₀ < k := Finset.mem_range.mp hj₀
  have hmin_all : ∀ j, syracuseIter j₀ n ≤ syracuseIter j n := by
    intro j
    rw [← syracuseIter_mod_period hcyc j]
    exact hmin_range (j % k) (Finset.mem_range.mpr (Nat.mod_lt j hk))
  refine ⟨j₀, hj₀_lt,
    syracuseIter_pos hn j₀,
    syracuseIter_odd hodd j₀,
    syracuse_cycle_not_dvd_three hk hcyc j₀,
    syracuse_cycle_mod_six hodd hk hcyc j₀,
    syracuse_cycle_rot_period hcyc j₀,
    syracuse_cycle_rot_expSum hcyc j₀,
    hmin_all,
    fun j => by rw [← syracuseIter_add]; exact hmin_all (j + j₀)⟩

end CycleMin

/-!
## 3. Exact Syracuse Cycle Product Equation
-/

section CycleProduct

private theorem syracuse_prod_shift {k n : ℕ} (hcyc : syracuseIter k n = n) :
    (∏ j ∈ Finset.range k, syracuseIter (j + 1) n) =
      ∏ j ∈ Finset.range k, syracuseIter j n := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : 0 < n := by
      rw [← hcyc, syracuseIter_succ']
      exact syracuseStep_pos _
    have h1 : (∏ j ∈ Finset.range (k + 1 + 1), syracuseIter j n) =
        (∏ j ∈ Finset.range (k + 1), syracuseIter j n) * n := by
      rw [Finset.prod_range_succ, hcyc]
    have h2 : (∏ j ∈ Finset.range (k + 1 + 1), syracuseIter j n) =
        (∏ j ∈ Finset.range (k + 1), syracuseIter (j + 1) n) * n := by
      rw [Finset.prod_range_succ', syracuseIter_zero]
    exact Nat.eq_of_mul_eq_mul_right hn (h2.symm.trans h1)

/-- **Exact Syracuse Cycle Product Equation**:
along any Syracuse `k`-cycle starting at `n`,
`2^(syracuseExpSum k n) * ∏_{j < k} S^j(n) = ∏_{j < k} (3 * S^j(n) + 1)`. -/
theorem syracuse_cycle_prod {k n : ℕ} (hcyc : syracuseIter k n = n) :
    2 ^ syracuseExpSum k n * (∏ j ∈ Finset.range k, syracuseIter j n) =
      ∏ j ∈ Finset.range k, (3 * syracuseIter j n + 1) := by
  calc
    2 ^ syracuseExpSum k n * (∏ j ∈ Finset.range k, syracuseIter j n)
        = (∏ j ∈ Finset.range k, 2 ^ syracuseVal (syracuseIter j n)) *
            (∏ j ∈ Finset.range k, syracuseIter (j + 1) n) := by
          rw [syracuseExpSum_eq_sum, Finset.prod_pow_eq_pow_sum, syracuse_prod_shift hcyc]
    _ = ∏ j ∈ Finset.range k,
          (2 ^ syracuseVal (syracuseIter j n) * syracuseIter (j + 1) n) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ j ∈ Finset.range k, (3 * syracuseIter j n + 1) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [syracuseIter_succ', syracuseVal_mul_syracuseStep]

end CycleProduct

/-!
## 4. Master Minimum-Element Inequality (Crandall–Eliahou)
-/

section CrandallEliahou

/-- Among odd natural numbers, `1` is the unique fixed point of `syracuseStep`. -/
theorem syracuseStep_eq_self_iff {m : ℕ} (hodd : Odd m) :
    syracuseStep m = m ↔ m = 1 := by
  constructor
  · intro hfix
    have hmul := syracuseVal_mul_syracuseStep m
    rw [hfix] at hmul
    have hm : 0 < m := by
      have := Nat.odd_iff.mp hodd
      omega
    have hv : 0 < syracuseVal m := syracuseVal_pos (Nat.odd_iff.mp hodd)
    match hval : syracuseVal m with
    | 0 => omega
    | 1 =>
      rw [hval] at hmul
      omega
    | 2 =>
      rw [hval] at hmul
      omega
    | v + 3 =>
      rw [hval] at hmul
      change 2 ^ (v + 3) * m = 3 * m + 1 at hmul
      have hge8 : 8 ≤ 2 ^ (v + 3) := by
        have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
        have : 2 ^ (v + 3) = 8 * 2 ^ v := by ring
        omega
      have h8m : 8 * m ≤ 2 ^ (v + 3) * m := Nat.mul_le_mul_right m hge8
      omega
  · rintro rfl
    exact syracuseStep_one

/-- **Master Minimum-Element Inequality (non-strict)**:
if `m > 0` is the minimum element of a Syracuse `k`-cycle, then
`2^(syracuseExpSum k m) * m^k ≤ (3 * m + 1)^k`. -/
theorem syracuse_cycle_min_le {k m : ℕ} (hm : 0 < m)
    (hcyc : syracuseIter k m = m) (hmin : ∀ j, m ≤ syracuseIter j m) :
    2 ^ syracuseExpSum k m * m ^ k ≤ (3 * m + 1) ^ k := by
  let P := ∏ j ∈ Finset.range k, syracuseIter j m
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => syracuseIter_pos hm j
  have hprod_le :
      (∏ j ∈ Finset.range k, (m * (3 * syracuseIter j m + 1))) ≤
        ∏ j ∈ Finset.range k, ((3 * m + 1) * syracuseIter j m) := by
    apply Finset.prod_le_prod
    intro j _
    have hj := hmin j
    nlinarith
  have hlhs : (∏ j ∈ Finset.range k, (m * (3 * syracuseIter j m + 1))) =
      (2 ^ syracuseExpSum k m * m ^ k) * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← syracuse_cycle_prod hcyc]
    ring
  have hrhs : (∏ j ∈ Finset.range k, ((3 * m + 1) * syracuseIter j m)) =
      (3 * m + 1) ^ k * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hlhs, hrhs] at hprod_le
  exact Nat.le_of_mul_le_mul_right hprod_le hP_pos

/-- **Master Minimum-Element Inequality (strict for nontrivial cycles)**:
if `m > 1` is odd and is the minimum element of a Syracuse `k`-cycle (`k > 0`), then
`2^(syracuseExpSum k m) * m^k < (3 * m + 1)^k`. -/
theorem syracuse_cycle_min_lt {k m : ℕ} (hm : 1 < m) (hodd : Odd m) (hk : 0 < k)
    (hcyc : syracuseIter k m = m) (hmin : ∀ j, m ≤ syracuseIter j m) :
    2 ^ syracuseExpSum k m * m ^ k < (3 * m + 1) ^ k := by
  have hm_pos : 0 < m := by omega
  have hne_step : syracuseStep m ≠ m := by
    intro hfix
    have h1 := (syracuseStep_eq_self_iff hodd).mp hfix
    omega
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    exact hne_step hcyc
  have h1_mem : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have h1_lt : m < syracuseIter 1 m := by
    have hle := hmin 1
    have hne : syracuseIter 1 m ≠ m := hne_step
    omega
  let P := ∏ j ∈ Finset.range k, syracuseIter j m
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => syracuseIter_pos hm_pos j
  have hprod_lt :
      (∏ j ∈ Finset.range k, (m * (3 * syracuseIter j m + 1))) <
        ∏ j ∈ Finset.range k, ((3 * m + 1) * syracuseIter j m) := by
    have hsplit_lhs :
        (∏ j ∈ Finset.range k, (m * (3 * syracuseIter j m + 1))) =
          (m * (3 * syracuseIter 1 m + 1)) *
            ∏ j ∈ (Finset.range k).erase 1, (m * (3 * syracuseIter j m + 1)) :=
      (Finset.mul_prod_erase (Finset.range k) _ h1_mem).symm
    have hsplit_rhs :
        (∏ j ∈ Finset.range k, ((3 * m + 1) * syracuseIter j m)) =
          ((3 * m + 1) * syracuseIter 1 m) *
            ∏ j ∈ (Finset.range k).erase 1, ((3 * m + 1) * syracuseIter j m) :=
      (Finset.mul_prod_erase (Finset.range k) _ h1_mem).symm
    rw [hsplit_lhs, hsplit_rhs]
    have hstrict1 : m * (3 * syracuseIter 1 m + 1) < (3 * m + 1) * syracuseIter 1 m := by
      nlinarith
    have hrest_le :
        (∏ j ∈ (Finset.range k).erase 1, (m * (3 * syracuseIter j m + 1))) ≤
          ∏ j ∈ (Finset.range k).erase 1, ((3 * m + 1) * syracuseIter j m) := by
      apply Finset.prod_le_prod
      intro j _
      have hj := hmin j
      nlinarith
    have hrest_pos :
        0 < ∏ j ∈ (Finset.range k).erase 1, ((3 * m + 1) * syracuseIter j m) := by
      apply Finset.prod_pos
      intro j _
      have hj := syracuseIter_pos hm_pos j
      exact Nat.mul_pos (by omega) hj
    calc
      (m * (3 * syracuseIter 1 m + 1)) *
          ∏ j ∈ (Finset.range k).erase 1, (m * (3 * syracuseIter j m + 1))
          ≤ (m * (3 * syracuseIter 1 m + 1)) *
              ∏ j ∈ (Finset.range k).erase 1, ((3 * m + 1) * syracuseIter j m) :=
            Nat.mul_le_mul_left _ hrest_le
      _ < ((3 * m + 1) * syracuseIter 1 m) *
            ∏ j ∈ (Finset.range k).erase 1, ((3 * m + 1) * syracuseIter j m) :=
          Nat.mul_lt_mul_of_pos_right hstrict1 hrest_pos
  have hlhs : (∏ j ∈ Finset.range k, (m * (3 * syracuseIter j m + 1))) =
      (2 ^ syracuseExpSum k m * m ^ k) * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← syracuse_cycle_prod hcyc]
    ring
  have hrhs : (∏ j ∈ Finset.range k, ((3 * m + 1) * syracuseIter j m)) =
      (3 * m + 1) ^ k * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hlhs, hrhs] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

end CrandallEliahou

/-!
## 5. Unconditional Elimination of Nontrivial Syracuse Cycles for `k = 1, 2, 3, 4, 5`
-/

section SmallCycleElimination

/-- Helper: if a Syracuse `k`-cycle starting at `n` has minimum element `1`, then `n = 1`. -/
private theorem eq_one_of_cycle_min_eq_one {k n j₀ : ℕ} (hk : 0 < k)
    (hcyc : syracuseIter k n = n) (h1 : syracuseIter j₀ n = 1) : n = 1 :=
  (syracusePeriodic_reachesOne_iff ⟨k, hk, hcyc⟩).mp ⟨j₀, h1⟩

private theorem two_pow_ge_of_gt {S a b : ℕ} (hgt : a < 2 ^ S) (hpow : 2 ^ b ≤ a) :
    2 ^ (b + 1) ≤ 2 ^ S := by
  have hlt : b < S := by
    by_contra hle
    push Not at hle
    have : 2 ^ S ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hle
    omega
  exact Nat.pow_le_pow_right (by omega) hlt

/-- No nontrivial Syracuse cycle of length `k = 1`. -/
theorem no_nontrivial_syracuse_cycle_k1 {n : ℕ} (_hn : 0 < n) (hodd : Odd n)
    (hcyc : syracuseIter 1 n = n) : n = 1 :=
  (syracuseStep_eq_self_iff hodd).mp hcyc

/-- No nontrivial Syracuse cycle of length `k = 2`. -/
theorem no_nontrivial_syracuse_cycle_k2 {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcyc : syracuseIter 2 n = n) : n = 1 := by
  by_contra hne1
  rcases syracuse_cycle_exists_min hn hodd (by omega) hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, hm_mod6, hm_cyc, _, _, hm_min⟩
  set m := syracuseIter j₀ n
  have hm_ne1 : m ≠ 1 := fun h => hne1 (eq_one_of_cycle_min_eq_one (by omega) hcyc h)
  have hm_ge5 : 5 ≤ m := by omega
  have hpow : 3 ^ 2 < 2 ^ syracuseExpSum 2 m := syracuse_cycle_pow_lt (by omega) hm_cyc
  have h16 : 16 ≤ 2 ^ syracuseExpSum 2 m :=
    two_pow_ge_of_gt (a := 3 ^ 2) (b := 3) hpow (by norm_num)
  have hce : 2 ^ syracuseExpSum 2 m * m ^ 2 < (3 * m + 1) ^ 2 :=
    syracuse_cycle_min_lt (by omega) hm_odd (by omega) hm_cyc hm_min
  have h16m : 16 * m ^ 2 ≤ 2 ^ syracuseExpSum 2 m * m ^ 2 :=
    Nat.mul_le_mul_right _ h16
  nlinarith

/-- No nontrivial Syracuse cycle of length `k = 3`. -/
theorem no_nontrivial_syracuse_cycle_k3 {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcyc : syracuseIter 3 n = n) : n = 1 := by
  by_contra hne1
  rcases syracuse_cycle_exists_min hn hodd (by omega) hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, hm_mod6, hm_cyc, _, _, hm_min⟩
  set m := syracuseIter j₀ n
  have hm_ne1 : m ≠ 1 := fun h => hne1 (eq_one_of_cycle_min_eq_one (by omega) hcyc h)
  have hm_ge5 : 5 ≤ m := by omega
  have hpow : 3 ^ 3 < 2 ^ syracuseExpSum 3 m := syracuse_cycle_pow_lt (by omega) hm_cyc
  have h32 : 32 ≤ 2 ^ syracuseExpSum 3 m :=
    two_pow_ge_of_gt (a := 3 ^ 3) (b := 4) hpow (by norm_num)
  have hce : 2 ^ syracuseExpSum 3 m * m ^ 3 < (3 * m + 1) ^ 3 :=
    syracuse_cycle_min_lt (by omega) hm_odd (by omega) hm_cyc hm_min
  have h32m : 32 * m ^ 3 ≤ 2 ^ syracuseExpSum 3 m * m ^ 3 :=
    Nat.mul_le_mul_right _ h32
  have hm_lt6 : m < 6 := by
    by_contra hge6
    push Not at hge6
    have h6 : (3 * m + 1) ^ 3 < 32 * m ^ 3 := by
      have hm2 : 36 ≤ m ^ 2 := by nlinarith
      nlinarith
    omega
  have hm5 : m = 5 := by omega
  rw [hm5] at hm_cyc
  exact absurd hm_cyc (by decide)

/-- No nontrivial Syracuse cycle of length `k = 4`. -/
theorem no_nontrivial_syracuse_cycle_k4 {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcyc : syracuseIter 4 n = n) : n = 1 := by
  by_contra hne1
  rcases syracuse_cycle_exists_min hn hodd (by omega) hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, hm_mod6, hm_cyc, _, _, hm_min⟩
  set m := syracuseIter j₀ n
  have hm_ne1 : m ≠ 1 := fun h => hne1 (eq_one_of_cycle_min_eq_one (by omega) hcyc h)
  have hm_ge5 : 5 ≤ m := by omega
  have hpow : 3 ^ 4 < 2 ^ syracuseExpSum 4 m := syracuse_cycle_pow_lt (by omega) hm_cyc
  have h128 : 128 ≤ 2 ^ syracuseExpSum 4 m :=
    two_pow_ge_of_gt (a := 3 ^ 4) (b := 6) hpow (by norm_num)
  have hce : 2 ^ syracuseExpSum 4 m * m ^ 4 < (3 * m + 1) ^ 4 :=
    syracuse_cycle_min_lt (by omega) hm_odd (by omega) hm_cyc hm_min
  have h128m : 128 * m ^ 4 ≤ 2 ^ syracuseExpSum 4 m * m ^ 4 :=
    Nat.mul_le_mul_right _ h128
  have hge : (3 * m + 1) ^ 4 < 128 * m ^ 4 := by
    have hm2 : 25 ≤ m ^ 2 := by nlinarith
    have hm3 : 125 ≤ m ^ 3 := by nlinarith
    nlinarith
  omega

/-- No nontrivial Syracuse cycle of length `k = 5`. -/
theorem no_nontrivial_syracuse_cycle_k5 {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcyc : syracuseIter 5 n = n) : n = 1 := by
  by_contra hne1
  rcases syracuse_cycle_exists_min hn hodd (by omega) hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, hm_mod6, hm_cyc, _, _, hm_min⟩
  set m := syracuseIter j₀ n
  have hm_ne1 : m ≠ 1 := fun h => hne1 (eq_one_of_cycle_min_eq_one (by omega) hcyc h)
  have hm_ge5 : 5 ≤ m := by omega
  have hpow : 3 ^ 5 < 2 ^ syracuseExpSum 5 m := syracuse_cycle_pow_lt (by omega) hm_cyc
  have h256 : 256 ≤ 2 ^ syracuseExpSum 5 m :=
    two_pow_ge_of_gt (a := 3 ^ 5) (b := 7) hpow (by norm_num)
  have hce : 2 ^ syracuseExpSum 5 m * m ^ 5 < (3 * m + 1) ^ 5 :=
    syracuse_cycle_min_lt (by omega) hm_odd (by omega) hm_cyc hm_min
  have h256m : 256 * m ^ 5 ≤ 2 ^ syracuseExpSum 5 m * m ^ 5 :=
    Nat.mul_le_mul_right _ h256
  have hm_lt32 : m < 32 := by
    by_contra hge32
    push Not at hge32
    have hpoly : 13 * m ^ 5 > 405 * m ^ 4 + 270 * m ^ 3 + 90 * m ^ 2 + 15 * m + 1 := by
      have h1 : 32 * m ^ 4 ≤ m ^ 5 := by
        have : m ^ 5 = m * m ^ 4 := by ring
        nlinarith [Nat.zero_le (m ^ 4)]
      have h2 : 32 * m ^ 3 ≤ m ^ 4 := by
        have : m ^ 4 = m * m ^ 3 := by ring
        nlinarith [Nat.zero_le (m ^ 3)]
      have h3 : 32 * m ^ 2 ≤ m ^ 3 := by
        have : m ^ 3 = m * m ^ 2 := by ring
        nlinarith [Nat.zero_le (m ^ 2)]
      have h4 : 32 * m ≤ m ^ 2 := by nlinarith
      omega
    have hexpand : (3 * m + 1) ^ 5 =
        243 * m ^ 5 + 405 * m ^ 4 + 270 * m ^ 3 + 90 * m ^ 2 + 15 * m + 1 := by ring
    omega
  have hcases :
      m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19 ∨ m = 23 ∨ m = 25 ∨ m = 29 ∨ m = 31 := by
    omega
  rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    (rw [hm] at hm_cyc; exact absurd hm_cyc (by decide))

/-- Combined theorem: no nontrivial Syracuse cycle of length `1 ≤ k ≤ 4`. -/
theorem no_nontrivial_syracuse_cycle_le_four {k n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hk : 0 < k) (hk4 : k ≤ 4) (hcyc : syracuseIter k n = n) : n = 1 := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact no_nontrivial_syracuse_cycle_k1 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k2 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k3 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k4 hn hodd hcyc

/-- Combined theorem: no nontrivial Syracuse cycle of length `1 ≤ k ≤ 5`. -/
theorem no_nontrivial_syracuse_cycle_le_five {k n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hk : 0 < k) (hk5 : k ≤ 5) (hcyc : syracuseIter k n = n) : n = 1 := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact no_nontrivial_syracuse_cycle_k1 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k2 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k3 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k4 hn hodd hcyc
  · exact no_nontrivial_syracuse_cycle_k5 hn hodd hcyc

end SmallCycleElimination

end
