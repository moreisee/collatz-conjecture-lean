module

public import Collatz.CycleBounds
public import Collatz.BoundedCheck

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pure-ℕ Farey-Sandwich Lower Bounds on Nontrivial Collatz Cycles

This file establishes unconditional lower bounds on the length of any nontrivial positive
Collatz/Syracuse cycle purely in natural-number arithmetic (zero real analysis, zero logarithms,
zero continued-fraction libraries, standard Lean axioms only):

1. **Pure-ℕ Integer Bernoulli Bound**:
   `(3 * m + 1) * (2 ^ S - 3 ^ k) ≤ k * 2 ^ S` for the minimum element `m` of a Syracuse `k`-cycle.
2. **Exact Step-Count Identity**:
   `syracuseCollatzSteps k n = syracuseExpSum k n + k`.
3. **Unimodular Farey-Sandwich Theorem (Eliahou mechanism)**:
   Given any Farey bracket `2 ^ p₀ < 3 ^ q₀`, `3 ^ q₁ < 2 ^ p₁`, `p₁ * q₀ = p₀ * q₁ + 1` and
   threshold `(3 * N + 1) ^ q₁ < 2 ^ p₁ * N ^ q₁` with `N ≤ m`, any cycle satisfies
   `k = a * q₁ + b * q₀` and `S = a * p₁ + b * p₀` for integers `a, b ≥ 1`, hence
   `q₁ + q₀ ≤ k`, `p₁ + p₀ ≤ S`, and `(p₁ + q₁) + (p₀ + q₀) ≤ S + k`.
4. **Immediate Unconditional Lower Bound (`k ≥ 253`, `S ≥ 401`, `L ≥ 654`)**:
   Combining the Farey-sandwich theorem at the upper semiconvergent `(317, 200)` / `(84, 53)`
   (`N = 12825 ≤ 25001`) with the kernel-verified `reachesOne_le_25000` from `Collatz.BoundedCheck`.
5. **Parameterized Upgrade (`k ≥ 971`, `S ≥ 1539`, `L ≥ 2510`)**:
   `farey_971_of_reachesOne_le_99781` at `(485, 306)` / `(1054, 665)` (`N = 99781`).
-/

@[expose] public section

/-!
## 1. Pure-ℕ Integer Bernoulli Inequality and Crandall–Bernoulli Cycle Bound
-/

section BernoulliBound

/-- Pure-ℕ integer Bernoulli inequality: for `1 ≤ m` and `1 ≤ k`,
`m ^ (k + 1) ≤ m * (m - 1) ^ k + k * m ^ k`. -/
theorem nat_bernoulli_sub {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    m ^ (k + 1) ≤ m * (m - 1) ^ k + k * m ^ k := by
  have hbase : ∀ j : ℕ, 1 ≤ j → m ^ j ≤ (m - 1) ^ j + j * m ^ (j - 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        simp
        omega
      | succ j =>
        have hih' : m ^ (j + 1) ≤ (m - 1) ^ (j + 1) + (j + 1) * m ^ j := by
          simpa using ih (by omega)
        have hmul : m ^ (j + 1) * (m - 1) ≤
            ((m - 1) ^ (j + 1) + (j + 1) * m ^ j) * (m - 1) :=
          Nat.mul_le_mul_right (m - 1) hih'
        have hstep1 : m ^ (j + 2) = m ^ (j + 1) * (m - 1) + m ^ (j + 1) := by
          have hm_split : m = (m - 1) + 1 := by omega
          calc
            m ^ (j + 2) = m ^ (j + 1) * m := by rw [pow_succ]
            _ = m ^ (j + 1) * ((m - 1) + 1) := by nth_rw 2 [hm_split]
            _ = m ^ (j + 1) * (m - 1) + m ^ (j + 1) := by ring
        have hstep2 : (j + 1) * m ^ j * (m - 1) ≤ (j + 1) * m ^ (j + 1) := by
          have hle : m - 1 ≤ m := Nat.sub_le m 1
          calc
            (j + 1) * m ^ j * (m - 1) ≤ (j + 1) * m ^ j * m :=
              Nat.mul_le_mul_left _ hle
            _ = (j + 1) * m ^ (j + 1) := by rw [pow_succ]; ring
        have hstep3 : ((m - 1) ^ (j + 1) + (j + 1) * m ^ j) * (m - 1) =
            (m - 1) ^ (j + 2) + (j + 1) * m ^ j * (m - 1) := by
          rw [pow_succ]; ring
        have hstep4 : (j + 2) * m ^ (j + 1) = (j + 1) * m ^ (j + 1) + m ^ (j + 1) := by ring
        change m ^ (j + 2) ≤ (m - 1) ^ (j + 2) + (j + 2) * m ^ (j + 1)
        omega
  have h1 := Nat.mul_le_mul_left m (hbase k hk)
  have hpow : m * m ^ k = m ^ (k + 1) := by rw [pow_succ']
  have hpow2 : m * (k * m ^ (k - 1)) = k * m ^ k := by
    have hk_eq : k = (k - 1) + 1 := by omega
    calc
      m * (k * m ^ (k - 1)) = k * (m * m ^ (k - 1)) := by ring
      _ = k * m ^ ((k - 1) + 1) := by rw [pow_succ']
      _ = k * m ^ k := by rw [← hk_eq]
  rw [hpow, mul_add, hpow2] at h1
  exact h1

/-- Pure-ℕ Crandall–Bernoulli cycle bound: if `2 ^ S * m ^ k ≤ (3 * m + 1) ^ k` and `3 ^ k < 2 ^ S`,
then `(3 * m + 1) * (2 ^ S - 3 ^ k) ≤ k * 2 ^ S`. -/
theorem syracuse_cycle_bernoulli_bound {m k S : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hpow : 3 ^ k < 2 ^ S) (hprod : 2 ^ S * m ^ k ≤ (3 * m + 1) ^ k) :
    (3 * m + 1) * (2 ^ S - 3 ^ k) ≤ k * 2 ^ S := by
  by_cases hk_big : 3 * m + 1 ≤ k
  · calc
      (3 * m + 1) * (2 ^ S - 3 ^ k) ≤ k * (2 ^ S - 3 ^ k) :=
        Nat.mul_le_mul_right _ hk_big
      _ ≤ k * 2 ^ S := Nat.mul_le_mul_left k (Nat.sub_le _ _)
  · have hlt : k < 3 * m + 1 := by omega
    have hbern := nat_bernoulli_sub (m := 3 * m + 1) (k := k) (by omega) hk
    simp only [Nat.add_sub_cancel] at hbern
    have hmul_prod : (3 * m + 1 - k) * (2 ^ S * m ^ k) ≤ (3 * m + 1 - k) * (3 * m + 1) ^ k :=
      Nat.mul_le_mul_left _ hprod
    have hbern_sub : (3 * m + 1 - k) * (3 * m + 1) ^ k ≤ (3 * m + 1) * (3 * m) ^ k := by
      have hsplit : (3 * m + 1 - k) * (3 * m + 1) ^ k + k * (3 * m + 1) ^ k =
          (3 * m + 1) ^ (k + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt), pow_succ']
      omega
    have hchain : (3 * m + 1 - k) * 2 ^ S * m ^ k ≤ (3 * m + 1) * 3 ^ k * m ^ k := by
      calc
        (3 * m + 1 - k) * 2 ^ S * m ^ k = (3 * m + 1 - k) * (2 ^ S * m ^ k) := by ring
        _ ≤ (3 * m + 1 - k) * (3 * m + 1) ^ k := hmul_prod
        _ ≤ (3 * m + 1) * (3 * m) ^ k := hbern_sub
        _ = (3 * m + 1) * 3 ^ k * m ^ k := by rw [mul_pow]; ring
    have hcancel : (3 * m + 1 - k) * 2 ^ S ≤ (3 * m + 1) * 3 ^ k :=
      Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hm)
    zify [le_of_lt hpow, le_of_lt hlt] at hcancel ⊢
    linarith

/-- Crandall–Bernoulli bound stated directly for any odd Syracuse `k`-cycle. -/
theorem syracuse_cycle_bernoulli_of_cycle {k n : ℕ} (hn : 0 < n) (hodd : Odd n) (hk : 0 < k)
    (hcyc : syracuseIter k n = n) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ syracuseIter k m = m ∧
      syracuseExpSum k m = syracuseExpSum k n ∧
      (∀ j, m ≤ syracuseIter j n) ∧
      (3 * m + 1) * (2 ^ syracuseExpSum k n - 3 ^ k) ≤ k * 2 ^ syracuseExpSum k n := by
  rcases syracuse_cycle_exists_min hn hodd hk hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, _, hm_cyc, hm_exp, hm_min_n, hm_min_m⟩
  refine ⟨syracuseIter j₀ n, hm_pos, hm_odd, hm_cyc, hm_exp, hm_min_n, ?_⟩
  rw [← hm_exp]
  exact syracuse_cycle_bernoulli_bound hm_pos hk (syracuse_cycle_pow_lt hk hm_cyc)
    (syracuse_cycle_min_le hm_pos hm_cyc hm_min_m)

end BernoulliBound

/-!
## 2. Exact Total Collatz Step Count Identity
-/

section StepCount

/-- `syracuseExpSum (k + 1) n = syracuseVal n + syracuseExpSum k (syracuseStep n)`. -/
theorem syracuseExpSum_succ_left (k n : ℕ) :
    syracuseExpSum (k + 1) n = syracuseVal n + syracuseExpSum k (syracuseStep n) := by
  rw [syracuseExpSum_eq_sum, Finset.sum_range_succ', syracuseIter_zero, syracuseExpSum_eq_sum]
  simp only [syracuseIter_succ]
  omega

/-- Exact identity relating total standard Collatz steps `L = syracuseCollatzSteps k n`,
total halvings `S = syracuseExpSum k n`, and odd-step count `k`: `L = S + k`. -/
theorem syracuseCollatzSteps_eq_expSum_add (k n : ℕ) :
    syracuseCollatzSteps k n = syracuseExpSum k n + k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [syracuseCollatzSteps, ih (syracuseStep n), syracuseExpSum_succ_left]
    omega

end StepCount

/-!
## 3. Pure-ℕ Unimodular Farey-Sandwich Theorem (Eliahou Mechanism)
-/

section FareySandwich

private theorem pow_le_of_pow_le_pow_left {a b k : ℕ} (hk : 0 < k) (h : a ^ k ≤ b ^ k) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- **Pure-ℕ Unimodular Farey-Sandwich Theorem**:
Given any unimodular Farey bracket `(p₀, q₀)`, `(p₁, q₁)` straddling `log₂ 3`
(`2 ^ p₀ < 3 ^ q₀`, `p₁ * q₀ = p₀ * q₁ + 1`), if `m, k, S > 0` satisfy
`3 ^ k < 2 ^ S`, `2 ^ S * m ^ k ≤ (3 * m + 1) ^ k`, and `N ≤ m` with
`(3 * N + 1) ^ q₁ < 2 ^ p₁ * N ^ q₁`, then `k = a * q₁ + b * q₀` and `S = a * p₁ + b * p₀`
for integers `a, b ≥ 1`. -/
theorem farey_sandwich_abstract {m k S p₀ q₀ p₁ q₁ N : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hq₀ : 0 < q₀)
    (hpow : 3 ^ k < 2 ^ S) (hprod : 2 ^ S * m ^ k ≤ (3 * m + 1) ^ k)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hge : N ≤ m) (hthresh : (3 * N + 1) ^ q₁ < 2 ^ p₁ * N ^ q₁) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀ := by
  -- Step 1: `k * p₀ < S * q₀` from `2 ^ p₀ < 3 ^ q₀` and `3 ^ k < 2 ^ S`.
  have h1 : k * p₀ < S * q₀ := by
    have hlt1 : (2 ^ p₀) ^ k < (3 ^ q₀) ^ k := Nat.pow_lt_pow_left hlow (by omega)
    have hlt2 : (3 ^ k) ^ q₀ < (2 ^ S) ^ q₀ := Nat.pow_lt_pow_left hpow (by omega)
    have hpow_lt : 2 ^ (k * p₀) < 2 ^ (S * q₀) := by
      calc
        2 ^ (k * p₀) = (2 ^ p₀) ^ k := by rw [← pow_mul, mul_comm]
        _ < (3 ^ q₀) ^ k := hlt1
        _ = (3 ^ k) ^ q₀ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ S) ^ q₀ := hlt2
        _ = 2 ^ (S * q₀) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  -- Step 2: `S * q₁ < k * p₁` by contradiction against `(3 * N + 1) ^ q₁ < 2 ^ p₁ * N ^ q₁`.
  have h2 : S * q₁ < k * p₁ := by
    by_contra hle
    push Not at hle
    have h2pow : (2 ^ p₁) ^ k ≤ (2 ^ S) ^ q₁ := by
      rw [← pow_mul, ← pow_mul, mul_comm p₁ k]
      exact Nat.pow_le_pow_right (by omega) hle
    have hprod_q1 : (2 ^ S * m ^ k) ^ q₁ ≤ ((3 * m + 1) ^ k) ^ q₁ :=
      Nat.pow_le_pow_left hprod q₁
    have hcombined : (2 ^ p₁ * m ^ q₁) ^ k ≤ ((3 * m + 1) ^ q₁) ^ k := by
      calc
        (2 ^ p₁ * m ^ q₁) ^ k = (2 ^ p₁) ^ k * m ^ (k * q₁) := by
          rw [mul_pow, ← pow_mul m q₁ k, mul_comm q₁ k]
        _ ≤ (2 ^ S) ^ q₁ * m ^ (k * q₁) := Nat.mul_le_mul_right _ h2pow
        _ = (2 ^ S * m ^ k) ^ q₁ := by rw [mul_pow, ← pow_mul m k q₁]
        _ ≤ ((3 * m + 1) ^ k) ^ q₁ := hprod_q1
        _ = ((3 * m + 1) ^ q₁) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k q₁]
    have hm_bound : 2 ^ p₁ * m ^ q₁ ≤ (3 * m + 1) ^ q₁ :=
      pow_le_of_pow_le_pow_left hk hcombined
    have hmono1 : (3 * m + 1) * N ≤ (3 * N + 1) * m := by nlinarith
    have hmono : (3 * m + 1) ^ q₁ * N ^ q₁ ≤ (3 * N + 1) ^ q₁ * m ^ q₁ := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hmono1 q₁
    have hcontra : 2 ^ p₁ * m ^ q₁ * N ^ q₁ < 2 ^ p₁ * N ^ q₁ * m ^ q₁ := by
      calc
        2 ^ p₁ * m ^ q₁ * N ^ q₁ ≤ (3 * m + 1) ^ q₁ * N ^ q₁ :=
          Nat.mul_le_mul_right _ hm_bound
        _ ≤ (3 * N + 1) ^ q₁ * m ^ q₁ := hmono
        _ < (2 ^ p₁ * N ^ q₁) * m ^ q₁ :=
          Nat.mul_lt_mul_of_pos_right hthresh (Nat.pow_pos hm)
    linarith [show 2 ^ p₁ * m ^ q₁ * N ^ q₁ = 2 ^ p₁ * N ^ q₁ * m ^ q₁ by ring]
  -- Step 3: Unimodular linear combination `k = a * q₁ + b * q₀`, `S = a * p₁ + b * p₀`.
  refine ⟨S * q₀ - k * p₀, k * p₁ - S * q₁, by omega, by omega, ?_, ?_⟩
  · zify [le_of_lt h1, le_of_lt h2] at hdet ⊢
    nlinarith
  · zify [le_of_lt h1, le_of_lt h2] at hdet ⊢
    nlinarith

/-- General Farey-sandwich lower bound for nontrivial Syracuse cycles given any verified range
`∀ x, 0 < x → x < N → ReachesOne x`. -/
theorem farey_sandwich_syracuse_cycle {p₀ q₀ p₁ q₁ N : ℕ}
    (hq₀ : 0 < q₀)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hthresh : (3 * N + 1) ^ q₁ < 2 ^ p₁ * N ^ q₁)
    (hver : ∀ x, 0 < x → x < N → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * q₁ + b * q₀ ∧ syracuseExpSum k n = a * p₁ + b * p₀) ∧
      q₁ + q₀ ≤ k ∧
      p₁ + p₀ ≤ syracuseExpSum k n ∧
      (p₁ + q₁) + (p₀ + q₀) ≤ syracuseCollatzSteps k n := by
  rcases syracuse_cycle_exists_min (by omega) hodd hk hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, _, hm_cyc, hm_exp, _, hm_min_m⟩
  set m := syracuseIter j₀ n
  have hm_ge_N : N ≤ m := by
    by_contra hlt
    push Not at hlt
    have hreach : ReachesOne m := hver m hm_pos hlt
    have hsyr : SyracuseReachesOne m :=
      (reachesOne_iff_syracuseReachesOne (Nat.odd_iff.mp hm_odd)).mp hreach
    have hm1 : m = 1 := (syracusePeriodic_reachesOne_iff ⟨k, hk, hm_cyc⟩).mp hsyr
    have hn1 : n = 1 := (syracusePeriodic_reachesOne_iff ⟨k, hk, hcyc⟩).mp ⟨j₀, hm1⟩
    omega
  have hprod : 2 ^ syracuseExpSum k m * m ^ k ≤ (3 * m + 1) ^ k :=
    syracuse_cycle_min_le hm_pos hm_cyc hm_min_m
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k m := syracuse_cycle_pow_lt hk hm_cyc
  rcases farey_sandwich_abstract hm_pos hk hq₀ hpow hprod hlow hdet hm_ge_N hthresh
    with ⟨a, b, ha, hb, hk_eq, hS_eq⟩
  rw [hm_exp] at hS_eq
  have hk_ge : q₁ + q₀ ≤ k := by nlinarith
  have hS_ge : p₁ + p₀ ≤ syracuseExpSum k n := by nlinarith
  have hL_ge : (p₁ + q₁) + (p₀ + q₀) ≤ syracuseCollatzSteps k n := by
    rw [syracuseCollatzSteps_eq_expSum_add]
    omega
  exact ⟨⟨a, b, ha, hb, hk_eq, hS_eq⟩, hk_ge, hS_ge, hL_ge⟩

end FareySandwich

/-!
## 4. Concrete Unconditional Lower Bounds (`k ≥ 253`, `S ≥ 401`, `L ≥ 654`)
and Parameterized Upgrade (`k ≥ 971`, `S ≥ 1539`, `L ≥ 2510`)
-/

section ConcreteBounds

private theorem farey_200_low : 2 ^ 84 < 3 ^ 53 := by norm_num

set_option exponentiation.threshold 2048 in
private theorem farey_200_thresh : (3 * 12825 + 1) ^ 200 < 2 ^ 317 * 12825 ^ 200 := by norm_num

/-- **Unconditional Lower Bound on All Nontrivial Collatz Cycles** (built on kernel-verified
`reachesOne_le_25000` and the semiconvergent Farey pair `(317, 200)` / `(84, 53)`):
every nontrivial odd Syracuse cycle (`n > 1`) satisfies:
- `k = 200 * a + 53 * b` and `S = 317 * a + 84 * b` for integers `a, b ≥ 1`,
- odd-step count `k ≥ 253`,
- total halvings / compressed cycle length `S ≥ 401`,
- total standard Collatz cycle length `L = S + k ≥ 654`. -/
theorem nontrivial_cycle_length_ge_253 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 200 + b * 53 ∧ syracuseExpSum k n = a * 317 + b * 84) ∧
      253 ≤ k ∧
      401 ≤ syracuseExpSum k n ∧
      654 ≤ syracuseCollatzSteps k n := by
  have hver : ∀ x, 0 < x → x < 12825 → ReachesOne x :=
    fun x hx hlt => reachesOne_le_25000 x hx (by omega)
  exact farey_sandwich_syracuse_cycle (p₀ := 84) (q₀ := 53) (p₁ := 317) (q₁ := 200) (N := 12825)
    (by omega) farey_200_low (by norm_num) farey_200_thresh hver hn hodd hk hcyc

/-- Unconditional elimination of all nontrivial Syracuse cycles with fewer than `253` odd steps. -/
theorem no_nontrivial_syracuse_cycle_lt_253 {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hlt : k < 253)
    (hcyc : syracuseIter k n = n) : n = 1 := by
  by_contra hne1
  have hgt : 1 < n := by omega
  have hge := (nontrivial_cycle_length_ge_253 hgt hodd hk hcyc).2.1
  omega

set_option exponentiation.threshold 2048 in
private theorem farey_306_low : 2 ^ 1054 < 3 ^ 665 := by norm_num

set_option exponentiation.threshold 2048 in
private theorem farey_306_thresh : (3 * 99781 + 1) ^ 306 < 2 ^ 485 * 99781 ^ 306 := by norm_num

/-- **Parameterized Eliahou-Style Upgrade** at convergent `(485, 306)` / `(1054, 665)`:
given verification of `ReachesOne` below `99781`, every nontrivial Syracuse cycle satisfies
`k = 306 * a + 665 * b ≥ 971`, `S = 485 * a + 1054 * b ≥ 1539`, and `L ≥ 2510`. -/
theorem farey_971_of_reachesOne_le_99781
    (hver : ∀ x, 0 < x → x < 99781 → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 306 + b * 665 ∧ syracuseExpSum k n = a * 485 + b * 1054) ∧
      971 ≤ k ∧
      1539 ≤ syracuseExpSum k n ∧
      2510 ≤ syracuseCollatzSteps k n :=
  farey_sandwich_syracuse_cycle (p₀ := 1054) (q₀ := 665) (p₁ := 485) (q₁ := 306) (N := 99781)
    (by omega) farey_306_low (by norm_num) farey_306_thresh hver hn hodd hk hcyc

end ConcreteBounds

end
