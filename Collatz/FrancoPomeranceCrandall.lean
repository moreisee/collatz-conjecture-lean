module

public import Collatz.Basic
public import Collatz.HalbeisenHungerbuhlerAndQMaps
public import Collatz.KrasikovCert13
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crandall (1978) & Franco–Pomerance (1995): `qx + 1` Cycle Classifications, Wieferich Depth-`1` Basin Collapse, Strong Crandall Density-`0` Theorem, & Pure-Kernel Certification of `1093` and `3511`

Building on `Collatz.Basic`, `Collatz.HalbeisenHungerbuhlerAndQMaps` (`qCollatzStep`, `qCollatzIter`,
`qSyrVal`, `qSyrStep`, `qSyrIter`), and `Collatz.KrasikovCert13`, this module formalizes the
classical Crandall (1978, *Math. Comp.* 32) and Franco–Pomerance (1995, *Math. Comp.* 64) theory
of `qx + 1` dynamics and Wieferich numbers, 100% unconditionally:

1. **§1 Exact `qx + 1` Standard & Syracuse Dynamics**:
   - Convergence predicates `qCollatzReachesOne q n` and `qSyrReachesOne q n`.
   - Exact equivalence `qCollatzReachesOne_iff_qSyrReachesOne` (`0 < n`), exact agreement at `q = 3`
     (`qCollatzStep_three`, `qSyrStep_three`, `qCollatzReachesOne_three`, `qSyrReachesOne_three`),
     and exact `2`-adic step identity `two_pow_padicValNat_mul_qSyrStep`.
2. **§2 Crandall (1978) Complete `1`-Cycle & `2`-Cycle Classifications**:
   - `qSyr_fixed_point_iff`: for odd `q ≥ 3` and odd `n`, `qSyrStep q n = n ↔ n = 1 ∧ ∃ a ≥ 2, q = 2^a - 1`
     (Mersenne `q` only).
   - `qSyr_two_cycle_eq`: exact Diophantine equations `(2^(a+b) - q^2) * n₀ = q + 2^a` and
     `(2^(a+b) - q^2) * n₁ = q + 2^b` with `a ≠ b` and `q^2 < 2^(a+b)`.
   - `threeNPlusOne_no_syr_two_cycle` (zero Syracuse `2`-cycles for `3x + 1`) and
     `fiveNPlusOne_unique_syr_two_cycle` (`{1, 3}` is the unique Syracuse `2`-cycle of `5x + 1`,
     alongside non-trivial `5x + 1` cycles `13` and `17` that never reach `1`).
3. **§3 Franco & Pomerance (1995) Theorem 1 — Exact Depth-`1` Basin Collapse & Density-`0` Strong Crandall Theorem**:
   - `IsWieferichNumber q` and exact equivalence `isWieferichNumber_iff_not_coprime`.
   - Depth-`1` collapse `wieferich_syrPreimage_one_dvd_and_no_depth_two` and exact basin of `1`
     `wieferich_syrReachesOne_iff`.
   - Polylogarithmic basin bound `wieferich_reachesOne_card_le_log_sq`
     (`≤ (Nat.log 2 (q * X + 1) + 2)^2`), exact natural density `0` (`wieferich_reachesOne_density_zero`),
     and explicit non-converging witness `wieferich_crandall_witness` (`¬ qCollatzReachesOne q (q + 2)`).
4. **§4 Elementary LTE Criterion, Infinite Positive-Density Families, & Classical Wieferich Primes `1093` & `3511`**:
   - Elementary lifting lemma `prime_pow_succ_dvd_pow_sub_one` and general criterion
     `isWieferichNumber_of_prime_pow_dvd_order`.
   - Infinite families `isWieferichNumber_mul_21`, `isWieferichNumber_mul_39`, `isWieferichNumber_mul_55`,
     `isWieferichNumber_mul_57`, `isWieferichNumber_657`, with certified positive lower density
     `≥ 1 / 63` (from `21k` alone) and `≥ 2 / 63` of all `ℕ` (`≥ 4 / 63` of odd integers, from
     disjoint families `21k, 39k, 57k, 55k`).
   - Fast binary `powMod` with `powMod_eq_mod`, prime-square criterion `isWieferichNumber_of_wieferich_prime`,
     and pure-kernel certification `isWieferichNumber_1093` and `isWieferichNumber_3511`.
5. **§5 Sharp Quantitative Contrast with `3x + 1` (`not_isWieferichNumber_three`, `wieferich_vs_collatz_basin_gap`) & Master Theorem**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact `qx + 1` Standard & Syracuse Dynamics
-/

section QCollatzDynamics

/-- `n` reaches `1` under finitely many iterations of `qCollatzStep q`. -/
def qCollatzReachesOne (q n : ℕ) : Prop :=
  ∃ k : ℕ, qCollatzIter q k n = 1

/-- `n` reaches `1` under finitely many iterations of the accelerated map `qSyrStep q`. -/
def qSyrReachesOne (q n : ℕ) : Prop :=
  ∃ k : ℕ, qSyrIter q k n = 1

/-- Exact number of uncompressed `qCollatzStep q` steps matching `k` iterations of `qSyrStep q`
from an odd starting integer `n`. -/
def qSyrCollatzSteps (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => qSyrCollatzSteps q k (qSyrStep q n) + (qSyrVal q n + 1)

theorem qCollatzStep_even {q n : ℕ} (h : n % 2 = 0) : qCollatzStep q n = n / 2 := by
  simp [qCollatzStep, h]

theorem qCollatzStep_odd {q n : ℕ} (h : n % 2 = 1) : qCollatzStep q n = q * n + 1 := by
  simp [qCollatzStep, h]

theorem qCollatzStep_pos {q n : ℕ} (hn : 0 < n) : 0 < qCollatzStep q n := by
  unfold qCollatzStep
  split <;> omega

theorem qCollatzIter_zero (q n : ℕ) : qCollatzIter q 0 n = n := rfl

theorem qCollatzIter_succ (q k n : ℕ) :
    qCollatzIter q (k + 1) n = qCollatzIter q k (qCollatzStep q n) :=
  Function.iterate_succ_apply (qCollatzStep q) k n

theorem qCollatzIter_succ' (q k n : ℕ) :
    qCollatzIter q (k + 1) n = qCollatzStep q (qCollatzIter q k n) :=
  Function.iterate_succ_apply' (qCollatzStep q) k n

theorem qCollatzIter_add (q j k n : ℕ) :
    qCollatzIter q (j + k) n = qCollatzIter q j (qCollatzIter q k n) :=
  Function.iterate_add_apply (qCollatzStep q) j k n

theorem qCollatzIter_pos {q n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < qCollatzIter q k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [qCollatzIter_succ]
    exact ih (qCollatzStep_pos hn)

theorem qCollatzStep_three : qCollatzStep 3 = collatzStep := rfl

theorem qCollatzIter_three (k n : ℕ) : qCollatzIter 3 k n = collatzIter k n := rfl

theorem qCollatzReachesOne_three (n : ℕ) : qCollatzReachesOne 3 n ↔ ReachesOne n := Iff.rfl

theorem qSyrStep_three : qSyrStep 3 = syracuseStep := rfl

theorem qSyrIter_three (k n : ℕ) : qSyrIter 3 k n = syracuseIter k n := rfl

theorem qSyrReachesOne_three (n : ℕ) : qSyrReachesOne 3 n ↔ SyracuseReachesOne n := Iff.rfl

theorem twoVal_eq_padicValNat (m : ℕ) : twoVal m = padicValNat 2 m := by
  rw [twoVal_eq_factorization, Nat.factorization_def m Nat.prime_two, Nat.padicValNat_def]

/-- Exact `2`-adic step identity in terms of `padicValNat 2`:
`2 ^ padicValNat 2 (q * n + 1) * qSyrStep q n = q * n + 1`. -/
theorem two_pow_padicValNat_mul_qSyrStep (q n : ℕ) :
    2 ^ padicValNat 2 (q * n + 1) * qSyrStep q n = q * n + 1 := by
  rw [← twoVal_eq_padicValNat (q * n + 1)]
  exact qSyrVal_mul_qSyrStep q n

theorem stripTwos_two_pow (a : ℕ) : stripTwos (2 ^ a) = 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hne : 2 ^ (a + 1) ≠ 0 := by positivity
    have heven : 2 ^ (a + 1) % 2 = 0 := by rw [pow_succ]; omega
    rw [stripTwos_even hne heven]
    have hdiv : 2 ^ (a + 1) / 2 = 2 ^ a := by rw [pow_succ]; omega
    rwa [hdiv]

theorem qCollatzIter_twoVal (q n : ℕ) : qCollatzIter q (twoVal n) n = stripTwos n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [qCollatzIter_zero]
    · by_cases heven : n % 2 = 0
      · rw [twoVal_even h0 heven, stripTwos_even h0 heven, qCollatzIter_succ,
          qCollatzStep_even heven]
        exact ih (n / 2) (by omega)
      · have hodd : n % 2 = 1 := by omega
        rw [twoVal_odd hodd, stripTwos_odd_self hodd, qCollatzIter_zero]

theorem qCollatzIter_qSyrStep {q n : ℕ} (hodd : n % 2 = 1) :
    qCollatzIter q (qSyrVal q n + 1) n = qSyrStep q n := by
  rw [qCollatzIter_succ, qCollatzStep_odd hodd]
  exact qCollatzIter_twoVal q (q * n + 1)

theorem qCollatzIter_qSyrCollatzSteps {q n : ℕ} (hodd : n % 2 = 1) (k : ℕ) :
    qCollatzIter q (qSyrCollatzSteps q k n) n = qSyrIter q k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [qSyrCollatzSteps, qSyrIter_succ]
    rw [qCollatzIter_add, qCollatzIter_qSyrStep hodd]
    exact ih (Nat.odd_iff.mp (qSyrStep_odd q n))

/-- **Exact `qx + 1` Standard / Syracuse Convergence Equivalence**:
for EVERY `q : ℕ` and EVERY positive `n > 0`, `qCollatzReachesOne q n ↔ qSyrReachesOne q (stripTwos n)`. -/
theorem qCollatzReachesOne_iff_qSyrReachesOne {q n : ℕ} (hn : 0 < n) :
    qCollatzReachesOne q n ↔ qSyrReachesOne q (stripTwos n) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero =>
      have h1 : n = 1 := hk
      subst h1
      exact ⟨0, rfl⟩
    | succ k ih =>
      rw [qCollatzIter_succ] at hk
      have hstep := ih (qCollatzStep_pos hn) hk
      by_cases heven : n % 2 = 0
      · rw [qCollatzStep_even heven] at hstep
        rwa [stripTwos_even (by omega) heven]
      · have hodd : n % 2 = 1 := by omega
        rw [qCollatzStep_odd hodd] at hstep
        rcases hstep with ⟨j, hj⟩
        refine ⟨j + 1, ?_⟩
        rw [stripTwos_odd_self hodd, qSyrIter_succ]
        exact hj
  · rintro ⟨k, hk⟩
    refine ⟨qSyrCollatzSteps q k (stripTwos n) + twoVal n, ?_⟩
    rw [qCollatzIter_add, qCollatzIter_twoVal,
      qCollatzIter_qSyrCollatzSteps (stripTwos_mod_two hn), hk]

theorem qCollatzReachesOne_iff_qSyrReachesOne_of_odd {q n : ℕ} (hodd : Odd n) :
    qCollatzReachesOne q n ↔ qSyrReachesOne q n := by
  have hm : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn : 0 < n := by omega
  simpa [stripTwos_odd_self hm] using qCollatzReachesOne_iff_qSyrReachesOne (q := q) hn

end QCollatzDynamics

/-!
## §2. Crandall (1978) Complete `1`-Cycle & `2`-Cycle Classifications
-/

section CrandallCycleClassifications

/-- **Crandall (1978) Complete `1`-Cycle (Fixed-Point) Classification**:
for every odd `q ≥ 3` and odd `n`, `qSyrStep q n = n` if and only if `n = 1` and `q = 2^a - 1`
is a Mersenne number (`a ≥ 2`). -/
theorem qSyr_fixed_point_iff {q n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : Odd n) :
    qSyrStep q n = n ↔ n = 1 ∧ ∃ a : ℕ, 2 ≤ a ∧ q = 2 ^ a - 1 := by
  constructor
  · intro hfix
    have hmul := qSyrVal_mul_qSyrStep q n
    rw [hfix] at hmul
    have hdvd : n ∣ 1 := by
      have h1 : n ∣ 2 ^ qSyrVal q n * n := dvd_mul_left n _
      rw [hmul] at h1
      exact (Nat.dvd_add_right (dvd_mul_left n q)).mp h1
    have hn1 : n = 1 := Nat.dvd_one.mp hdvd
    subst hn1
    simp only [mul_one] at hmul
    refine ⟨rfl, qSyrVal q 1, ?_, by omega⟩
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ qSyrVal q 1 ≤ 2 := by
      interval_cases (qSyrVal q 1) <;> norm_num
    omega
  · rintro ⟨rfl, a, ha2, rfl⟩
    have h2a : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
    have heq : (2 ^ a - 1) * 1 + 1 = 2 ^ a := by omega
    unfold qSyrStep
    rw [heq, stripTwos_two_pow]

/-- **Crandall (1978) Exact `2`-Cycle Diophantine Equations**:
every odd Syracuse `2`-cycle `(n₀, n₁)` (`n₀ ≠ n₁`) of `qx + 1` with valuations
`a = qSyrVal q n₀`, `b = qSyrVal q n₁` satisfies `1 ≤ a`, `1 ≤ b`, `a ≠ b`, `q ^ 2 < 2 ^ (a + b)`,
`(2 ^ (a + b) - q ^ 2) * n₀ = q + 2 ^ a`, and `(2 ^ (a + b) - q ^ 2) * n₁ = q + 2 ^ b`. -/
theorem qSyr_two_cycle_eq {q n₀ n₁ : ℕ} (hq : Odd q) (hn₀ : Odd n₀) (hn₁ : Odd n₁)
    (h01 : qSyrStep q n₀ = n₁) (h10 : qSyrStep q n₁ = n₀) (hne : n₀ ≠ n₁) :
    let a := qSyrVal q n₀
    let b := qSyrVal q n₁
    1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧ q ^ 2 < 2 ^ (a + b) ∧
    (2 ^ (a + b) - q ^ 2) * n₀ = q + 2 ^ a ∧
    (2 ^ (a + b) - q ^ 2) * n₁ = q + 2 ^ b := by
  intro a b
  have ha1 : 1 ≤ a := qSyrVal_pos hq hn₀
  have hb1 : 1 ≤ b := qSyrVal_pos hq hn₁
  have hm0 : 2 ^ a * n₁ = q * n₀ + 1 := by
    have := qSyrVal_mul_qSyrStep q n₀
    rwa [h01] at this
  have hm1 : 2 ^ b * n₀ = q * n₁ + 1 := by
    have := qSyrVal_mul_qSyrStep q n₁
    rwa [h10] at this
  have heq0_raw : 2 ^ (a + b) * n₀ = q ^ 2 * n₀ + (q + 2 ^ a) := by
    calc 2 ^ (a + b) * n₀
        = 2 ^ a * (2 ^ b * n₀) := by rw [pow_add, mul_assoc]
      _ = 2 ^ a * (q * n₁ + 1) := by rw [hm1]
      _ = q * (2 ^ a * n₁) + 2 ^ a := by ring
      _ = q * (q * n₀ + 1) + 2 ^ a := by rw [hm0]
      _ = q ^ 2 * n₀ + (q + 2 ^ a) := by ring
  have heq1_raw : 2 ^ (a + b) * n₁ = q ^ 2 * n₁ + (q + 2 ^ b) := by
    calc 2 ^ (a + b) * n₁
        = 2 ^ b * (2 ^ a * n₁) := by rw [add_comm, pow_add, mul_assoc]
      _ = 2 ^ b * (q * n₀ + 1) := by rw [hm0]
      _ = q * (2 ^ b * n₀) + 2 ^ b := by ring
      _ = q * (q * n₁ + 1) + 2 ^ b := by rw [hm1]
      _ = q ^ 2 * n₁ + (q + 2 ^ b) := by ring
  have hn₀_pos : 0 < n₀ := by obtain ⟨k, rfl⟩ := hn₀; omega
  have hlt : q ^ 2 < 2 ^ (a + b) := by
    by_contra hge
    push Not at hge
    have hmul : 2 ^ (a + b) * n₀ ≤ q ^ 2 * n₀ := Nat.mul_le_mul_right n₀ hge
    have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  have heq0 : (2 ^ (a + b) - q ^ 2) * n₀ = q + 2 ^ a := by
    rw [Nat.sub_mul, heq0_raw, Nat.add_sub_cancel_left]
  have heq1 : (2 ^ (a + b) - q ^ 2) * n₁ = q + 2 ^ b := by
    rw [Nat.sub_mul, heq1_raw, Nat.add_sub_cancel_left]
  have hab_ne : a ≠ b := by
    intro hab
    have hmul_eq : (2 ^ (a + b) - q ^ 2) * n₀ = (2 ^ (a + b) - q ^ 2) * n₁ := by
      rw [heq0, heq1, hab]
    exact hne (Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq)
  exact ⟨ha1, hb1, hab_ne, hlt, heq0, heq1⟩

/-- **Non-Existence of Syracuse `2`-Cycles for `3x + 1`**:
there exist NO distinct odd positive integers `n₀ ≠ n₁` forming a Syracuse `2`-cycle under `3x + 1`. -/
theorem threeNPlusOne_no_syr_two_cycle :
    ¬ ∃ n₀ n₁ : ℕ, Odd n₀ ∧ Odd n₁ ∧ qSyrStep 3 n₀ = n₁ ∧ qSyrStep 3 n₁ = n₀ ∧ n₀ ≠ n₁ := by
  rintro ⟨n₀, n₁, hn₀, hn₁, h01, h10, hne⟩
  have hcore : ∀ m₀ m₁ : ℕ, Odd m₀ → Odd m₁ →
      qSyrStep 3 m₀ = m₁ → qSyrStep 3 m₁ = m₀ → m₀ ≠ m₁ →
      qSyrVal 3 m₀ < qSyrVal 3 m₁ → False := by
    intro m₀ m₁ hm₀ hm₁ hstep0 hstep1 hmne hlt_ab
    have htwo := qSyr_two_cycle_eq (q := 3) (by decide) hm₀ hm₁ hstep0 hstep1 hmne
    dsimp only at htwo
    rcases htwo with ⟨ha1, hb1, _, hpow, heq0, _⟩
    set a := qSyrVal 3 m₀
    set b := qSyrVal 3 m₁
    have hm₀1 : 1 ≤ m₀ := by obtain ⟨k, rfl⟩ := hm₀; omega
    have hsum4 : 4 ≤ a + b := by
      by_contra hlt4
      push Not at hlt4
      have : 2 ^ (a + b) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hb3 : 3 ≤ b := by omega
    have h2b : 8 ≤ 2 ^ b := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
    have h2a : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
    have hprod : 8 * 2 ^ a ≤ 2 ^ (a + b) := by
      rw [pow_add, mul_comm 8]
      exact Nat.mul_le_mul_left (2 ^ a) h2b
    have hle : 2 ^ (a + b) - 9 ≤ 3 + 2 ^ a := by
      have : (2 ^ (a + b) - 3 ^ 2) * 1 ≤ (2 ^ (a + b) - 3 ^ 2) * m₀ :=
        Nat.mul_le_mul_left _ hm₀1
      rw [mul_one, heq0] at this
      norm_num at this
      omega
    omega
  have htwo := qSyr_two_cycle_eq (q := 3) (by decide) hn₀ hn₁ h01 h10 hne
  dsimp only at htwo
  rcases lt_or_gt_of_ne htwo.2.2.1 with hlt | hgt
  · exact hcore n₀ n₁ hn₀ hn₁ h01 h10 hne hlt
  · exact hcore n₁ n₀ hn₁ hn₀ h10 h01 hne.symm hgt

/-- **Exact Uniqueness of the `{1, 3}` Syracuse `2`-Cycle for `5x + 1`**:
`{1, 3}` is a Syracuse `2`-cycle of `5x + 1`, and EVERY odd Syracuse `2`-cycle `(n₀, n₁)` of
`5x + 1` satisfies `(n₀ = 1 ∧ n₁ = 3) ∨ (n₀ = 3 ∧ n₁ = 1)`. -/
theorem fiveNPlusOne_unique_syr_two_cycle :
    (qSyrStep 5 1 = 3 ∧ qSyrStep 5 3 = 1) ∧
    (∀ n₀ n₁ : ℕ, Odd n₀ → Odd n₁ →
      qSyrStep 5 n₀ = n₁ → qSyrStep 5 n₁ = n₀ → n₀ ≠ n₁ →
      (n₀ = 1 ∧ n₁ = 3) ∨ (n₀ = 3 ∧ n₁ = 1)) := by
  refine ⟨⟨by decide, by decide⟩, fun n₀ n₁ hn₀ hn₁ h01 h10 hne => ?_⟩
  have hcore : ∀ m₀ m₁ : ℕ, Odd m₀ → Odd m₁ →
      qSyrStep 5 m₀ = m₁ → qSyrStep 5 m₁ = m₀ → m₀ ≠ m₁ →
      qSyrVal 5 m₀ < qSyrVal 5 m₁ → m₀ = 1 ∧ m₁ = 3 := by
    intro m₀ m₁ hm₀ hm₁ hstep0 hstep1 hmne hlt_ab
    have htwo := qSyr_two_cycle_eq (q := 5) (by decide) hm₀ hm₁ hstep0 hstep1 hmne
    dsimp only at htwo
    rcases htwo with ⟨ha1, hb1, _, hpow, heq0, heq1⟩
    set a := qSyrVal 5 m₀
    set b := qSyrVal 5 m₁
    have hm₀1 : 1 ≤ m₀ := by obtain ⟨k, rfl⟩ := hm₀; omega
    have hsum5 : 5 ≤ a + b := by
      by_contra hlt5
      push Not at hlt5
      have : 2 ^ (a + b) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hle : 2 ^ (a + b) - 25 ≤ 5 + 2 ^ a := by
      have : (2 ^ (a + b) - 5 ^ 2) * 1 ≤ (2 ^ (a + b) - 5 ^ 2) * m₀ :=
        Nat.mul_le_mul_left _ hm₀1
      rw [mul_one, heq0] at this
      norm_num at this
      omega
    have h2a : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
    have hb_le4 : b ≤ 4 := by
      by_contra hgt4
      push Not at hgt4
      have h2b : 32 ≤ 2 ^ b := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      have hprod : 32 * 2 ^ a ≤ 2 ^ (a + b) := by
        rw [pow_add, mul_comm 32]
        exact Nat.mul_le_mul_left (2 ^ a) h2b
      omega
    have hb_ge3 : 3 ≤ b := by omega
    interval_cases b
    · -- `b = 3`, forced `a = 2`, giving `7 * m₀ = 9` (contradiction):
      have ha2 : a = 2 := by omega
      rw [ha2] at heq0
      norm_num at heq0
      omega
    · -- `b = 4`, `2 ^ a * 15 ≤ 30` forces `a = 1`, giving `m₀ = 1, m₁ = 3`:
      have ha1_eq : a = 1 := by
        by_contra ha_ne
        have ha2 : 2 ≤ a := by omega
        have h2a4 : 4 ≤ 2 ^ a := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
        have hprod : 16 * 2 ^ a = 2 ^ (a + 4) := by rw [pow_add]; ring
        omega
      rw [ha1_eq] at heq0 heq1
      norm_num at heq0 heq1
      omega
  have htwo := qSyr_two_cycle_eq (q := 5) (by decide) hn₀ hn₁ h01 h10 hne
  dsimp only at htwo
  rcases lt_or_gt_of_ne htwo.2.2.1 with hlt | hgt
  · exact Or.inl (hcore n₀ n₁ hn₀ hn₁ h01 h10 hne hlt)
  · have h := hcore n₁ n₀ hn₁ hn₀ h10 h01 hne.symm hgt
    exact Or.inr ⟨h.2, h.1⟩

/-- Helper: periodicity of iterates `f^[k] x = f^[k % p] x` when `f^[p] x = x`. -/
private theorem qSyrIter_mod_of_cycle {q p x : ℕ} (hcyc : qSyrIter q p x = x)
    (k : ℕ) : qSyrIter q k x = qSyrIter q (k % p) x := by
  have hmul : ∀ m : ℕ, qSyrIter q (m * p) x = x := by
    intro m
    induction m with
    | zero => simp [qSyrIter_zero]
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, qSyrIter_add, ih, hcyc]
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [qSyrIter_add, mul_comm p (k / p), hmul (k / p)]

/-- **Concrete Non-Trivial `5x + 1` Cycles `13` and `17` Never Reach `1`**:
both `13` (`13 → 33 → 83 → 13`) and `17` (`17 → 43 → 27 → 17`) are periodic of Syracuse period `3`
(already certified in `HalbeisenHungerbuhlerAndQMaps`) and hence fail `qCollatzReachesOne 5`. -/
theorem fiveNPlusOne_nontrivial_cycles_not_reachesOne :
    (qSyrIter 5 3 13 = 13 ∧ ¬ qSyrReachesOne 5 13 ∧ ¬ qCollatzReachesOne 5 13) ∧
    (qSyrIter 5 3 17 = 17 ∧ ¬ qSyrReachesOne 5 17 ∧ ¬ qCollatzReachesOne 5 17) := by
  have h13_cyc : qSyrIter 5 3 13 = 13 := by decide
  have h17_cyc : qSyrIter 5 3 17 = 17 := by decide
  have h13_not : ¬ qSyrReachesOne 5 13 := by
    rintro ⟨k, hk⟩
    rw [qSyrIter_mod_of_cycle h13_cyc k] at hk
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    interval_cases (k % 3) <;> revert hk <;> decide
  have h17_not : ¬ qSyrReachesOne 5 17 := by
    rintro ⟨k, hk⟩
    rw [qSyrIter_mod_of_cycle h17_cyc k] at hk
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    interval_cases (k % 3) <;> revert hk <;> decide
  exact ⟨⟨h13_cyc, h13_not, fun h => h13_not ((qCollatzReachesOne_iff_qSyrReachesOne_of_odd (by decide)).mp h)⟩,
    ⟨h17_cyc, h17_not, fun h => h17_not ((qCollatzReachesOne_iff_qSyrReachesOne_of_odd (by decide)).mp h)⟩⟩

end CrandallCycleClassifications

/-!
## §3. Franco & Pomerance (1995) Theorem 1: Depth-`1` Basin Collapse & Density-`0` Strong Crandall Theorem
-/

section FrancoPomeranceTheorem1

/-- Elementary natural-number divisibility `(x - 1) ∣ (x ^ t - 1)` for `1 ≤ x` and all `t : ℕ`. -/
theorem nat_sub_one_dvd_pow_sub_one {x : ℕ} (hx : 1 ≤ x) (t : ℕ) :
    (x - 1) ∣ (x ^ t - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨k, hk⟩
    have hxt : 1 ≤ x ^ t := Nat.one_le_pow t x (by omega)
    refine ⟨x * k + 1, ?_⟩
    have hmul : x ^ (t + 1) - 1 = x * (x ^ t - 1) + (x - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have hx_le : x ≤ x * x ^ t := Nat.le_mul_of_pos_right x (by omega)
      omega
    rw [hmul, hk]
    ring

/-- Fundamental modular-order equivalence: for `q > 1`, `q ∣ (2 ^ a - 1)` iff
`orderOf (2 : ZMod q) ∣ a`. -/
theorem dvd_two_pow_sub_one_iff_orderOf_dvd {q a : ℕ} :
    q ∣ (2 ^ a - 1) ↔ orderOf (2 : ZMod q) ∣ a := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hmod_iff : q ∣ (2 ^ a - 1) ↔ 2 ^ a ≡ 1 [MOD q] := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]
  rw [hmod_iff, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact orderOf_dvd_iff_pow_eq_one.symm

theorem orderOf_two_pos_of_odd {q : ℕ} (hq : Odd q) (hq1 : 1 < q) :
    0 < orderOf (2 : ZMod q) := by
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  have htot_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have heuler : 2 ^ Nat.totient q ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop
  have hpow : (2 : ZMod q) ^ Nat.totient q = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ Nat.totient q) 1 q).mpr heuler
    simpa using h
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.totient q, htot_pos, hpow⟩)

theorem orderOf_two_dvd_totient {q : ℕ} (hq : Odd q) :
    orderOf (2 : ZMod q) ∣ Nat.totient q := by
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  have heuler : 2 ^ Nat.totient q ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop
  have hpow : (2 : ZMod q) ^ Nat.totient q = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ Nat.totient q) 1 q).mpr heuler
    simpa using h
  exact orderOf_dvd_of_pow_eq_one hpow

theorem dvd_two_pow_orderOf_sub_one (q : ℕ) :
    q ∣ (2 ^ orderOf (2 : ZMod q) - 1) :=
  dvd_two_pow_sub_one_iff_orderOf_dvd.mpr dvd_rfl

theorem two_le_orderOf_two_of_odd {q : ℕ} (hq : Odd q) (hq1 : 1 < q) :
    2 ≤ orderOf (2 : ZMod q) := by
  have hpos := orderOf_two_pos_of_odd hq hq1
  by_contra hlt
  have h1 : orderOf (2 : ZMod q) = 1 := by omega
  have hdvd := dvd_two_pow_orderOf_sub_one q
  rw [h1] at hdvd
  norm_num at hdvd
  omega

/-- **Franco–Pomerance (1995) Wieferich Number**: an odd integer `q > 1` having a prime divisor
`p ∣ q` such that `p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)`. -/
def IsWieferichNumber (q : ℕ) : Prop :=
  Odd q ∧ 1 < q ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)

/-- **Exact Coprimality Characterization of Wieferich Numbers**:
`IsWieferichNumber q ↔ Odd q ∧ 1 < q ∧ ¬ Nat.Coprime q ((2 ^ orderOf (2 : ZMod q) - 1) / q)`. -/
theorem isWieferichNumber_iff_not_coprime (q : ℕ) :
    IsWieferichNumber q ↔
      Odd q ∧ 1 < q ∧ ¬ Nat.Coprime q ((2 ^ orderOf (2 : ZMod q) - 1) / q) := by
  constructor
  · rintro ⟨hq, hq1, p, hp, hpq, hpq_w⟩
    refine ⟨hq, hq1, ?_⟩
    set M := (2 ^ orderOf (2 : ZMod q) - 1) / q
    have hqM : q * M = 2 ^ orderOf (2 : ZMod q) - 1 :=
      Nat.mul_div_cancel' (dvd_two_pow_orderOf_sub_one q)
    rw [← hqM, mul_comm p q] at hpq_w
    have hpM : p ∣ M := (Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp hpq_w
    intro hcop
    have hp1 : p ∣ 1 := by
      have hg : p ∣ Nat.gcd q M := Nat.dvd_gcd hpq hpM
      rwa [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hp1
  · rintro ⟨hq, hq1, hncop⟩
    refine ⟨hq, hq1, ?_⟩
    set M := (2 ^ orderOf (2 : ZMod q) - 1) / q
    have hqM : q * M = 2 ^ orderOf (2 : ZMod q) - 1 :=
      Nat.mul_div_cancel' (dvd_two_pow_orderOf_sub_one q)
    set g := Nat.gcd q M
    have hg_ne1 : g ≠ 1 := hncop
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M (by omega)
    let p := g.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_left q M)
    have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_right q M)
    refine ⟨p, hp, hpq, ?_⟩
    rw [← hqM, mul_comm p q]
    exact Nat.mul_dvd_mul_left q hpM

/-- **Franco–Pomerance (1995) Theorem 1 — Exact Depth-`1` Basin Collapse**:
if `q` is odd `> 1` with prime witness `p ∣ q` satisfying `p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)`,
then EVERY odd `m` with `qSyrStep q m = 1` has the form `(2 ^ (t * orderOf (2 : ZMod q)) - 1) / q`
(`t ≥ 1`), is divisible by `p` (hence `m ≠ 1`), and has NO `qSyrStep q`-preimage `x` at all! -/
theorem wieferich_syrPreimage_one_dvd_and_no_depth_two {q p : ℕ}
    (hq : Odd q) (hq1 : 1 < q) (hp : Nat.Prime p) (hpq : p ∣ q)
    (hpq_w : p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    ∀ m : ℕ, Odd m → qSyrStep q m = 1 →
      (∃ t : ℕ, 1 ≤ t ∧ m = (2 ^ (t * orderOf (2 : ZMod q)) - 1) / q) ∧
      p ∣ m ∧ m ≠ 1 ∧ ∀ x : ℕ, qSyrStep q x ≠ m := by
  intro m hm hstep
  set ℓ := orderOf (2 : ZMod q)
  set a := qSyrVal q m
  have ha1 : 1 ≤ a := qSyrVal_pos hq hm
  have hmul : 2 ^ a = q * m + 1 := by
    have h := qSyrVal_mul_qSyrStep q m
    rw [hstep, mul_one] at h
    exact h
  have hqm : q * m = 2 ^ a - 1 := by omega
  have hq_dvd : q ∣ (2 ^ a - 1) := ⟨m, hqm.symm⟩
  have hℓ_dvd : ℓ ∣ a := dvd_two_pow_sub_one_iff_orderOf_dvd.mp hq_dvd
  rcases hℓ_dvd with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht
    omega
  have ha_eq : a = t * ℓ := by rw [ht, mul_comm]
  have hm_eq : m = (2 ^ (t * ℓ) - 1) / q := by
    rw [← ha_eq, ← hqm, Nat.mul_div_cancel_left m (by omega : 0 < q)]
  have hpow_dvd : (2 ^ ℓ - 1) ∣ (2 ^ (t * ℓ) - 1) := by
    rw [mul_comm, pow_mul]
    exact nat_sub_one_dvd_pow_sub_one Nat.one_le_two_pow t
  have hpq_dvd_qm : p * q ∣ q * m := by
    rw [hqm, ha_eq]
    exact dvd_trans hpq_w hpow_dvd
  have hpm : p ∣ m := by
    rw [mul_comm p q] at hpq_dvd_qm
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp hpq_dvd_qm
  have hm_ne1 : m ≠ 1 := by
    intro h1
    rw [h1] at hpm
    exact hp.not_dvd_one hpm
  have hno_pred : ∀ x : ℕ, qSyrStep q x ≠ m := by
    intro x hx
    have hxm := qSyrVal_mul_qSyrStep q x
    rw [hx] at hxm
    have hp_lhs : p ∣ 2 ^ qSyrVal q x * m := dvd_mul_of_dvd_right hpm _
    rw [hxm] at hp_lhs
    have hp_qx : p ∣ q * x := dvd_mul_of_dvd_left hpq x
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_qx).mp hp_lhs
    exact hp.not_dvd_one hp1
  exact ⟨⟨t, ht1, hm_eq⟩, hpm, hm_ne1, hno_pred⟩

/-- **Exact Basin of `1` for Every Wieferich Number**:
an odd integer `m` reaches `1` under `qSyrStep q` if and only if `m = 1` or
`m = (2 ^ (t * orderOf (2 : ZMod q)) - 1) / q` for some `t ≥ 1` (depth `≤ 1` collapse!). -/
theorem wieferich_syrReachesOne_iff {q : ℕ} (hw : IsWieferichNumber q) {m : ℕ} (hm : Odd m) :
    qSyrReachesOne q m ↔
      m = 1 ∨ ∃ t : ℕ, 1 ≤ t ∧ m = (2 ^ (t * orderOf (2 : ZMod q)) - 1) / q := by
  rcases hw with ⟨hq, hq1, p, hp, hpq, hpq_w⟩
  set ℓ := orderOf (2 : ZMod q)
  constructor
  · rintro ⟨k, hk⟩
    match k with
    | 0 => exact Or.inl hk
    | 1 =>
      right
      exact (wieferich_syrPreimage_one_dvd_and_no_depth_two hq hq1 hp hpq hpq_w m hm hk).1
    | j + 2 =>
      exfalso
      have hmid_odd : Odd (qSyrIter q (j + 1) m) := qSyrIter_odd hm (j + 1)
      have hmid_to1 : qSyrStep q (qSyrIter q (j + 1) m) = 1 := by
        rwa [← qSyrIter_succ']
      have hcol := wieferich_syrPreimage_one_dvd_and_no_depth_two hq hq1 hp hpq hpq_w
        (qSyrIter q (j + 1) m) hmid_odd hmid_to1
      have hpred : qSyrStep q (qSyrIter q j m) = qSyrIter q (j + 1) m :=
        (qSyrIter_succ' q j m).symm
      exact hcol.2.2.2 (qSyrIter q j m) hpred
  · rintro (rfl | ⟨t, ht1, rfl⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      change qSyrStep q ((2 ^ (t * ℓ) - 1) / q) = 1
      have hpow_dvd : (2 ^ ℓ - 1) ∣ (2 ^ (t * ℓ) - 1) := by
        rw [mul_comm, pow_mul]
        exact nat_sub_one_dvd_pow_sub_one Nat.one_le_two_pow t
      have hq_dvd : q ∣ (2 ^ (t * ℓ) - 1) :=
        dvd_trans (dvd_two_pow_orderOf_sub_one q) hpow_dvd
      have hqm : q * ((2 ^ (t * ℓ) - 1) / q) = 2 ^ (t * ℓ) - 1 := Nat.mul_div_cancel' hq_dvd
      have h2pos : 1 ≤ 2 ^ (t * ℓ) := Nat.one_le_two_pow
      unfold qSyrStep
      rw [hqm, Nat.sub_add_cancel h2pos, stripTwos_two_pow]

/-- **Strong Crandall Polylogarithmic Basin Bound**:
for EVERY Wieferich number `q` and EVERY `X : ℕ`, at most `(Nat.log 2 (q * X + 1) + 2) ^ 2`
integers in `[1, X]` reach `1` under `qx + 1`. -/
theorem wieferich_reachesOne_card_le_log_sq {q : ℕ} (hw : IsWieferichNumber q) (X : ℕ) :
    ((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card ≤ (Nat.log 2 (q * X + 1) + 2) ^ 2 := by
  rcases hw with ⟨hq, hq1, p, hp, hpq, hpq_w⟩
  have hw' : IsWieferichNumber q := ⟨hq, hq1, p, hp, hpq, hpq_w⟩
  set ℓ := orderOf (2 : ZMod q)
  have hℓ1 : 1 ≤ ℓ := orderOf_two_pos_of_odd hq hq1
  set B := Nat.log 2 (q * X + 1) + 2
  let tag : ℕ → ℕ := fun n =>
    if h : ∃ t : ℕ, 1 ≤ t ∧ stripTwos n = (2 ^ (t * ℓ) - 1) / q then Classical.choose h else 0
  have hpow_eq : ∀ t : ℕ, 1 ≤ t → q * ((2 ^ (t * ℓ) - 1) / q) + 1 = 2 ^ (t * ℓ) := by
    intro t _
    have hpow_dvd : (2 ^ ℓ - 1) ∣ (2 ^ (t * ℓ) - 1) := by
      rw [mul_comm, pow_mul]
      exact nat_sub_one_dvd_pow_sub_one Nat.one_le_two_pow t
    have hq_dvd : q ∣ (2 ^ (t * ℓ) - 1) :=
      dvd_trans (dvd_two_pow_orderOf_sub_one q) hpow_dvd
    have hqm := Nat.mul_div_cancel' hq_dvd
    have h2pos : 1 ≤ 2 ^ (t * ℓ) := Nat.one_le_two_pow
    omega
  let f : ℕ → ℕ × ℕ := fun n => (twoVal n, tag n)
  have hinj : ((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card ≤
      (Finset.range B ×ˢ Finset.range B).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnX⟩, hreach⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, f]
      constructor
      · have h2v_le : 2 ^ twoVal n ≤ q * X + 1 := by
          have hmpos : 1 ≤ stripTwos n := stripTwos_pos (by omega)
          have hmul := twoVal_mul_stripTwos n
          have hle_n : 2 ^ twoVal n ≤ n := by
            calc 2 ^ twoVal n = 2 ^ twoVal n * 1 := (mul_one _).symm
              _ ≤ 2 ^ twoVal n * stripTwos n := Nat.mul_le_mul_left _ hmpos
              _ = n := hmul
          have hX_le : X ≤ q * X := Nat.le_mul_of_pos_left X (by omega)
          omega
        have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2v_le
        dsimp only [B]; omega
      · dsimp only [tag]
        split_ifs with hex
        · set t := Classical.choose hex
          have ht_spec := Classical.choose_spec hex
          have hm_le_n : stripTwos n ≤ n := by
            have hmul := twoVal_mul_stripTwos n
            have h2pos : 1 ≤ 2 ^ twoVal n := Nat.one_le_two_pow
            calc stripTwos n = 1 * stripTwos n := (one_mul _).symm
              _ ≤ 2 ^ twoVal n * stripTwos n := Nat.mul_le_mul_right _ h2pos
              _ = n := hmul
          have h2t_le : 2 ^ t ≤ q * X + 1 := by
            calc 2 ^ t ≤ 2 ^ (t * ℓ) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right t hℓ1)
              _ = q * ((2 ^ (t * ℓ) - 1) / q) + 1 := (hpow_eq t ht_spec.1).symm
              _ = q * stripTwos n + 1 := by rw [← ht_spec.2]
              _ ≤ q * X + 1 := by
                  have := Nat.mul_le_mul_left q (le_trans hm_le_n hnX)
                  omega
          have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2t_le
          dsimp only [B]; omega
        · dsimp only [B]; omega
    · intro n₁ hn₁ n₂ hn₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hv_eq : twoVal n₁ = twoVal n₂ := congrArg Prod.fst hfeq
      have ht_eq : tag n₁ = tag n₂ := congrArg Prod.snd hfeq
      have hsyr1 : qSyrReachesOne q (stripTwos n₁) :=
        (qCollatzReachesOne_iff_qSyrReachesOne (by omega)).mp hn₁.2
      have hsyr2 : qSyrReachesOne q (stripTwos n₂) :=
        (qCollatzReachesOne_iff_qSyrReachesOne (by omega)).mp hn₂.2
      have hodd1 : Odd (stripTwos n₁) := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
      have hodd2 : Odd (stripTwos n₂) := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
      have hchar1 := (wieferich_syrReachesOne_iff hw' hodd1).mp hsyr1
      have hchar2 := (wieferich_syrReachesOne_iff hw' hodd2).mp hsyr2
      have hstrip_eq : stripTwos n₁ = stripTwos n₂ := by
        dsimp only [tag] at ht_eq
        by_cases hex1 : ∃ t : ℕ, 1 ≤ t ∧ stripTwos n₁ = (2 ^ (t * ℓ) - 1) / q
        · by_cases hex2 : ∃ t : ℕ, 1 ≤ t ∧ stripTwos n₂ = (2 ^ (t * ℓ) - 1) / q
          · simp only [hex1, hex2, ↓reduceDIte] at ht_eq
            have hs1 := (Classical.choose_spec hex1).2
            have hs2 := (Classical.choose_spec hex2).2
            rw [hs1, hs2, ht_eq]
          · simp only [hex1, hex2, ↓reduceDIte] at ht_eq
            have ht1 := (Classical.choose_spec hex1).1
            omega
        · by_cases hex2 : ∃ t : ℕ, 1 ≤ t ∧ stripTwos n₂ = (2 ^ (t * ℓ) - 1) / q
          · simp only [hex1, hex2, ↓reduceDIte] at ht_eq
            have ht2 := (Classical.choose_spec hex2).1
            omega
          · have h1 : stripTwos n₁ = 1 := hchar1.resolve_right hex1
            have h2 : stripTwos n₂ = 1 := hchar2.resolve_right hex2
            rw [h1, h2]
      rw [← twoVal_mul_stripTwos n₁, ← twoVal_mul_stripTwos n₂, hv_eq, hstrip_eq]
  rw [Finset.card_product, Finset.card_range, ← sq] at hinj
  exact hinj

/-- Helper: `(Nat.log 2 (q * X + 1) + 2) ^ 2 / X ^ α → 0` for any `q ≥ 1` and `α > 0`. -/
theorem tendsto_log_sq_div_rpow_zero {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun X : ℕ => (((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) / (X : ℝ) ^ α)
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set β : ℝ := α / 4
  have hβ : 0 < β := by dsimp only [β]; linarith only [hα]
  have htop_half : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (α / 2)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp ((max M 0) / (α / 2)))
    refine ⟨max N₀ 1, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_gt : Real.exp ((max M 0) / (α / 2)) < (X : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
    have hlog_gt : (max M 0) / (α / 2) < Real.log (X : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hX_gt
      rwa [Real.log_exp] at h
    have hmul : max M 0 < Real.log (X : ℝ) * (α / 2) := by
      have := (div_lt_iff₀ (half_pos hα)).mp hlog_gt
      linarith only [this]
    rw [Real.rpow_def_of_pos hX_pos]
    linarith only [le_max_left M 0, hmul, Real.add_one_le_exp (Real.log (X : ℝ) * (α / 2))]
  have hinv_zero : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-(α / 2))) Filter.atTop (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp htop_half).congr fun X => ?_
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg X)]
  set C : ℝ := ((q + 1 : ℝ) ^ β / (β * Real.log 2) + 2) ^ 2
  have hhi : Filter.Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-(α / 2))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hqX_pos : (0 : ℝ) < ((q * X + 1 : ℕ) : ℝ) := by positivity
  have h2pow : (2 : ℝ) ^ Nat.log 2 (q * X + 1) ≤ ((q * X + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_nat : (Nat.log 2 (q * X + 1) : ℝ) ≤ Real.log ((q * X + 1 : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h := Real.log_le_log (by positivity) h2pow
    rwa [Real.log_pow] at h
  have hlog_rpow : Real.log ((q * X + 1 : ℕ) : ℝ) ≤ ((q * X + 1 : ℕ) : ℝ) ^ β / β := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hqX_pos β)
    rw [Real.log_rpow hqX_pos] at h1
    rw [le_div_iff₀ hβ]
    linarith only [h1]
  have hqX_le : ((q * X + 1 : ℕ) : ℝ) ≤ (q + 1 : ℝ) * (X : ℝ) := by
    push_cast
    linarith only [hX_ge1]
  have hrpow_le : ((q * X + 1 : ℕ) : ℝ) ^ β ≤ (q + 1 : ℝ) ^ β * (X : ℝ) ^ β := by
    calc ((q * X + 1 : ℕ) : ℝ) ^ β
        ≤ ((q + 1 : ℝ) * (X : ℝ)) ^ β := Real.rpow_le_rpow hqX_pos.le hqX_le hβ.le
      _ = (q + 1 : ℝ) ^ β * (X : ℝ) ^ β := Real.mul_rpow (by positivity) hX_pos.le
  have hXβ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ β := Real.one_le_rpow hX_ge1 hβ.le
  have hbase_le : ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ≤
      ((q + 1 : ℝ) ^ β / (β * Real.log 2) + 2) * (X : ℝ) ^ β := by
    have h1 : (Nat.log 2 (q * X + 1) : ℝ) ≤
        ((q + 1 : ℝ) ^ β / (β * Real.log 2)) * (X : ℝ) ^ β := by
      have ha : Real.log ((q * X + 1 : ℕ) : ℝ) / Real.log 2 ≤
          (((q + 1 : ℝ) ^ β * (X : ℝ) ^ β) / β) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (le_trans hlog_rpow (div_le_div_of_nonneg_right hrpow_le hβ.le)) hlog2.le
      have hrew : (((q + 1 : ℝ) ^ β * (X : ℝ) ^ β) / β) / Real.log 2 =
          ((q + 1 : ℝ) ^ β / (β * Real.log 2)) * (X : ℝ) ^ β := by ring
      linarith only [hlog_nat, ha, hrew]
    push_cast
    nlinarith only [h1, hXβ_ge1]
  have hsq_le : ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2 ≤ C * (X : ℝ) ^ (α / 2) := by
    have hpow := pow_le_pow_left₀ (by positivity) hbase_le 2
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ β) 2, ← Real.rpow_mul hX_pos.le] at hpow
    have h2β : β * (2 : ℕ) = α / 2 := by dsimp only [β]; norm_num; ring
    rwa [h2β] at hpow
  calc (((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) / (X : ℝ) ^ α
      ≤ (C * (X : ℝ) ^ (α / 2)) / (X : ℝ) ^ α :=
        div_le_div_of_nonneg_right hsq_le (Real.rpow_nonneg hX_pos.le α)
    _ = C * ((X : ℝ) ^ (α / 2) * ((X : ℝ) ^ α)⁻¹) := by rw [div_eq_mul_inv, mul_assoc]
    _ = C * ((X : ℝ) ^ (α / 2) * (X : ℝ) ^ (-α)) := by rw [Real.rpow_neg hX_pos.le]
    _ = C * (X : ℝ) ^ (-(α / 2)) := by
        rw [← Real.rpow_add hX_pos]; congr 2; ring

/-- **Franco–Pomerance (1995) Density-`0` Strong Crandall Theorem**:
for EVERY Wieferich number `q`, the set of positive integers reaching `1` under `qx + 1` has
EXACT natural asymptotic density `0`! -/
theorem wieferich_reachesOne_density_zero {q : ℕ} (hw : IsWieferichNumber q) :
    Filter.Tendsto
      (fun X : ℕ => (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  have hq1 : 1 ≤ q := by have := hw.2.1; omega
  have hhi : Filter.Tendsto
      (fun X : ℕ => (((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) / (X : ℝ))
      Filter.atTop (nhds 0) := by
    refine (tendsto_log_sq_div_rpow_zero hq1 one_pos).congr fun X => ?_
    simp only [Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun _ => by positivity) (fun X => ?_)
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast wieferich_reachesOne_card_le_log_sq hw X) (Nat.cast_nonneg X)

/-- Every odd `m > 1` not divisible by the Wieferich prime witness `p ∣ q` NEVER reaches `1`. -/
theorem wieferich_not_reachesOne_of_not_dvd {q p m : ℕ}
    (hq : Odd q) (hq1 : 1 < q) (hp : Nat.Prime p) (hpq : p ∣ q)
    (hpq_w : p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hm : Odd m) (hm1 : 1 < m) (hndvd : ¬ p ∣ m) :
    ¬ qSyrReachesOne q m ∧ ¬ qCollatzReachesOne q m := by
  have hw : IsWieferichNumber q := ⟨hq, hq1, p, hp, hpq, hpq_w⟩
  have hnsyr : ¬ qSyrReachesOne q m := by
    intro hreach
    rcases (wieferich_syrReachesOne_iff hw hm).mp hreach with rfl | ⟨t, ht1, hm_eq⟩
    · omega
    · have hstep1 : qSyrStep q m = 1 := by
        have hpow_dvd : (2 ^ orderOf (2 : ZMod q) - 1) ∣ (2 ^ (t * orderOf (2 : ZMod q)) - 1) := by
          rw [mul_comm, pow_mul]
          exact nat_sub_one_dvd_pow_sub_one Nat.one_le_two_pow t
        have hq_dvd : q ∣ (2 ^ (t * orderOf (2 : ZMod q)) - 1) :=
          dvd_trans (dvd_two_pow_orderOf_sub_one q) hpow_dvd
        have hqm : q * m = 2 ^ (t * orderOf (2 : ZMod q)) - 1 := by
          rw [hm_eq]; exact Nat.mul_div_cancel' hq_dvd
        have h2pos : 1 ≤ 2 ^ (t * orderOf (2 : ZMod q)) := Nat.one_le_two_pow
        unfold qSyrStep
        rw [hqm, Nat.sub_add_cancel h2pos, stripTwos_two_pow]
      have hpm := (wieferich_syrPreimage_one_dvd_and_no_depth_two hq hq1 hp hpq hpq_w m hm hstep1).2.1
      exact hndvd hpm
  exact ⟨hnsyr, fun h => hnsyr ((qCollatzReachesOne_iff_qSyrReachesOne_of_odd hm).mp h)⟩

/-- **Explicit Crandall Non-Converging Witness for Every Wieferich Number**:
for EVERY Wieferich number `q`, the integer `q + 2` NEVER reaches `1` under `qx + 1`! -/
theorem wieferich_crandall_witness {q : ℕ} (hw : IsWieferichNumber q) :
    ¬ qSyrReachesOne q (q + 2) ∧ ¬ qCollatzReachesOne q (q + 2) := by
  rcases hw with ⟨hq, hq1, p, hp, hpq, hpq_w⟩
  have hodd : Odd (q + 2) := by rcases hq with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpq
    rcases hpq with ⟨k, rfl⟩
    rcases hq with ⟨m, hm⟩
    omega
  have hndvd : ¬ p ∣ (q + 2) := by
    intro h
    have hp2 : p ∣ 2 := (Nat.dvd_add_right hpq).mp h
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hp_ge2 : 2 ≤ p := hp.two_le
    omega
  exact wieferich_not_reachesOne_of_not_dvd hq hq1 hp hpq hpq_w hodd (by omega) hndvd

end FrancoPomeranceTheorem1

/-!
## §4. Elementary LTE Criterion, Infinite Positive-Density Families, & Classical Wieferich Primes `1093` & `3511`
-/

section LTEAndWieferichFamilies

private theorem nat_pow_sub_one_eq_mul_geom_sum {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    a ^ k - 1 = (a - 1) * ∑ i ∈ Finset.range k, a ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have hmul : (a - 1) * a ^ k = a ^ (k + 1) - a ^ k := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [hmul]
    have hle : a ^ k ≤ a ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left (a ^ k) (by omega)
    omega

private theorem geom_sum_modEq_card {p a : ℕ} (hmod : a ≡ 1 [MOD p]) (k : ℕ) :
    (∑ i ∈ Finset.range k, a ^ i) ≡ k [MOD p] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : a ^ k ≡ 1 [MOD p] := by
      simpa only [one_pow] using hmod.pow k
    exact ih.add hpow

/-- **Elementary Lifting-the-Exponent Divisibility Lemma**:
for every prime `p`, exponent `e ≥ 1`, and `a ≥ 1`, if `p ^ e ∣ (a - 1)` then
`p ^ (e + 1) ∣ (a ^ p - 1)`. -/
theorem prime_pow_succ_dvd_pow_sub_one {p e a : ℕ}
    (he : 1 ≤ e) (ha : 1 ≤ a) (hdvd : p ^ e ∣ (a - 1)) :
    p ^ (e + 1) ∣ (a ^ p - 1) := by
  have hp_dvd : p ∣ (a - 1) := dvd_trans (dvd_pow_self p (by omega)) hdvd
  have hmod : a ≡ 1 [MOD p] := (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' ha)).mpr hp_dvd
  have hsum_mod : (∑ i ∈ Finset.range p, a ^ i) ≡ p [MOD p] := geom_sum_modEq_card hmod p
  have hp_sum : p ∣ ∑ i ∈ Finset.range p, a ^ i := by
    have h0 : (∑ i ∈ Finset.range p, a ^ i) ≡ 0 [MOD p] :=
      hsum_mod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact Nat.modEq_zero_iff_dvd.mp h0
  rw [nat_pow_sub_one_eq_mul_geom_sum ha p, pow_succ]
  exact Nat.mul_dvd_mul hdvd hp_sum

/-- Iterated LTE lifting: `p ^ e ∣ (a - 1) → p ^ (e + r) ∣ (a ^ (p ^ r) - 1)` for all `r : ℕ`. -/
theorem prime_pow_add_dvd_pow_prime_pow_sub_one {p e a : ℕ}
    (he : 1 ≤ e) (ha : 1 ≤ a) (hdvd : p ^ e ∣ (a - 1)) (r : ℕ) :
    p ^ (e + r) ∣ (a ^ (p ^ r) - 1) := by
  induction r with
  | zero => simpa using hdvd
  | succ r ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    have ha_pow : 1 ≤ a ^ (p ^ r) := Nat.one_le_pow _ a (by omega)
    exact prime_pow_succ_dvd_pow_sub_one (by omega) ha_pow ih

theorem orderOf_two_dvd_of_dvd {d m : ℕ} (hdm : d ∣ m) :
    orderOf (2 : ZMod d) ∣ orderOf (2 : ZMod m) :=
  dvd_two_pow_sub_one_iff_orderOf_dvd.mp (dvd_trans hdm (dvd_two_pow_orderOf_sub_one m))

/-- **General LTE Criterion for Wieferich Numbers**:
if `q = p ^ e * m` where `p` is an odd prime, `e ≥ 1`, `m` is odd, `¬ p ∣ m`, and
`p ^ e ∣ orderOf (2 : ZMod m)`, then `IsWieferichNumber (p ^ e * m)`! -/
theorem isWieferichNumber_of_prime_pow_dvd_order {p e m : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (he : 1 ≤ e) (hm : Odd m)
    (hndvd : ¬ p ∣ m) (hord : p ^ e ∣ orderOf (2 : ZMod m)) :
    IsWieferichNumber (p ^ e * m) := by
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨k, rfl⟩; omega
  have hm_pos : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hpe_ge3 : 3 ≤ p ^ e := by
    calc 3 ≤ p := hp_ge3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  set q := p ^ e * m
  have hq_odd : Odd q := Odd.mul (Odd.pow hp_odd) hm
  have hq1 : 1 < q := by
    calc 1 < 3 := by decide
      _ ≤ p ^ e := hpe_ge3
      _ = p ^ e * 1 := (mul_one _).symm
      _ ≤ p ^ e * m := Nat.mul_le_mul_left _ hm_pos
  set ℓ := orderOf (2 : ZMod q)
  set ℓ_p := orderOf (2 : ZMod p)
  have hpe_dvd_ℓ : p ^ e ∣ ℓ :=
    dvd_trans hord (orderOf_two_dvd_of_dvd (dvd_mul_left m (p ^ e)))
  have hℓp_dvd_ℓ : ℓ_p ∣ ℓ :=
    orderOf_two_dvd_of_dvd (dvd_trans (dvd_pow_self p (by omega)) (dvd_mul_right (p ^ e) m))
  have hℓp_dvd_p1 : ℓ_p ∣ p - 1 := by
    have h := orderOf_two_dvd_totient hp_odd
    rwa [Nat.totient_prime hp] at h
  have hcop_pe_ℓp : Nat.Coprime (p ^ e) ℓ_p := by
    refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
    intro hp_dvd_ℓp
    have hp_dvd_p1 : p ∣ p - 1 := dvd_trans hp_dvd_ℓp hℓp_dvd_p1
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hp_dvd_p1
    omega
  have hmul_dvd_ℓ : p ^ e * ℓ_p ∣ ℓ :=
    hcop_pe_ℓp.mul_dvd_of_dvd_of_dvd hpe_dvd_ℓ hℓp_dvd_ℓ
  rcases hmul_dvd_ℓ with ⟨u, hu⟩
  have hbase : p ^ 1 ∣ (2 ^ ℓ_p - 1) := by
    rw [pow_one]; exact dvd_two_pow_orderOf_sub_one p
  have hlifted : p ^ (1 + e) ∣ ((2 ^ ℓ_p) ^ (p ^ e) - 1) :=
    prime_pow_add_dvd_pow_prime_pow_sub_one le_rfl Nat.one_le_two_pow hbase e
  have hpe1_dvd_ℓ : p ^ (e + 1) ∣ (2 ^ ℓ - 1) := by
    rw [add_comm 1 e, ← pow_mul] at hlifted
    have hstep : (2 ^ (ℓ_p * p ^ e) - 1) ∣ (2 ^ ℓ - 1) := by
      have hrew : ℓ = (ℓ_p * p ^ e) * u := by rw [hu, mul_comm (p ^ e) ℓ_p]
      rw [hrew, pow_mul 2 (ℓ_p * p ^ e) u]
      exact nat_sub_one_dvd_pow_sub_one (x := 2 ^ (ℓ_p * p ^ e)) Nat.one_le_two_pow u
    exact dvd_trans hlifted hstep
  have hm_dvd_ℓ : m ∣ (2 ^ ℓ - 1) :=
    dvd_trans (dvd_mul_left m (p ^ e)) (dvd_two_pow_orderOf_sub_one q)
  have hcop_pm : Nat.Coprime (p ^ (e + 1)) m :=
    Nat.Coprime.pow_left (e + 1) (hp.coprime_iff_not_dvd.mpr hndvd)
  have hprod_dvd : p ^ (e + 1) * m ∣ (2 ^ ℓ - 1) :=
    hcop_pm.mul_dvd_of_dvd_of_dvd hpe1_dvd_ℓ hm_dvd_ℓ
  have hpq_eq : p * q = p ^ (e + 1) * m := by
    dsimp only [q]; rw [pow_succ', mul_assoc]
  refine ⟨hq_odd, hq1, p, hp, dvd_trans (dvd_pow_self p (by omega)) (dvd_mul_right (p ^ e) m), ?_⟩
  rwa [hpq_eq]

/-! ### Exact Small Multiplicative Orders & Infinite Positive-Density Families -/

private theorem orderOf_two_eq_of_bounds {m d : ℕ} (hd : 0 < d)
    (hpow : (2 : ZMod m) ^ d = 1)
    (hmin : ∀ k : ℕ, 0 < k → k < d → (2 : ZMod m) ^ k ≠ 1) :
    orderOf (2 : ZMod m) = d :=
  (orderOf_eq_iff hd).mpr ⟨hpow, fun k hkd hk0 => hmin k hk0 hkd⟩

theorem orderOf_two_mod_7 : orderOf (2 : ZMod 7) = 3 := by
  refine orderOf_two_eq_of_bounds (by decide) (by decide) fun k hk0 hkd => ?_
  interval_cases k <;> decide

theorem orderOf_two_mod_11 : orderOf (2 : ZMod 11) = 10 := by
  refine orderOf_two_eq_of_bounds (by decide) (by decide) fun k hk0 hkd => ?_
  interval_cases k <;> decide

theorem orderOf_two_mod_13 : orderOf (2 : ZMod 13) = 12 := by
  refine orderOf_two_eq_of_bounds (by decide) (by decide) fun k hk0 hkd => ?_
  interval_cases k <;> decide

theorem orderOf_two_mod_19 : orderOf (2 : ZMod 19) = 18 := by
  refine orderOf_two_eq_of_bounds (by decide) (by decide) fun k hk0 hkd => ?_
  interval_cases k <;> decide

theorem orderOf_two_mod_73 : orderOf (2 : ZMod 73) = 9 := by
  refine orderOf_two_eq_of_bounds (by decide) (by decide) fun k hk0 hkd => ?_
  interval_cases k <;> decide

/-- **Infinite Family `21 * k`**: for EVERY odd `k` not divisible by `3`, `21 * k` is a
Wieferich number (hence `21k·x + 1` has `O((log X)^2)` density-`0` basin of `1`). -/
theorem isWieferichNumber_mul_21 {k : ℕ} (hk : Odd k) (h3 : ¬ 3 ∣ k) :
    IsWieferichNumber (21 * k) := by
  have hrew : 21 * k = 3 ^ 1 * (7 * k) := by ring
  rw [hrew]
  refine isWieferichNumber_of_prime_pow_dvd_order (by decide) (by decide) le_rfl
    (Odd.mul (by decide) hk) ?_ ?_
  · intro h
    rcases (Nat.prime_three.dvd_mul).mp h with h7 | hk3
    · exact absurd h7 (by decide)
    · exact h3 hk3
  · rw [pow_one, ← orderOf_two_mod_7]
    exact orderOf_two_dvd_of_dvd (dvd_mul_right 7 k)

/-- **Infinite Family `39 * k`**: for EVERY odd `k` not divisible by `3`, `39 * k` is a
Wieferich number. -/
theorem isWieferichNumber_mul_39 {k : ℕ} (hk : Odd k) (h3 : ¬ 3 ∣ k) :
    IsWieferichNumber (39 * k) := by
  have hrew : 39 * k = 3 ^ 1 * (13 * k) := by ring
  rw [hrew]
  refine isWieferichNumber_of_prime_pow_dvd_order (by decide) (by decide) le_rfl
    (Odd.mul (by decide) hk) ?_ ?_
  · intro h
    rcases (Nat.prime_three.dvd_mul).mp h with h13 | hk3
    · exact absurd h13 (by decide)
    · exact h3 hk3
  · rw [pow_one]
    have h3_12 : 3 ∣ orderOf (2 : ZMod 13) := by rw [orderOf_two_mod_13]; decide
    exact dvd_trans h3_12 (orderOf_two_dvd_of_dvd (dvd_mul_right 13 k))

/-- **Infinite Family `55 * k`**: for EVERY odd `k` not divisible by `5`, `55 * k` is a
Wieferich number. -/
theorem isWieferichNumber_mul_55 {k : ℕ} (hk : Odd k) (h5 : ¬ 5 ∣ k) :
    IsWieferichNumber (55 * k) := by
  have hrew : 55 * k = 5 ^ 1 * (11 * k) := by ring
  rw [hrew]
  refine isWieferichNumber_of_prime_pow_dvd_order (by decide) (by decide) le_rfl
    (Odd.mul (by decide) hk) ?_ ?_
  · intro h
    rcases (Nat.prime_five.dvd_mul).mp h with h11 | hk5
    · exact absurd h11 (by decide)
    · exact h5 hk5
  · rw [pow_one]
    have h5_10 : 5 ∣ orderOf (2 : ZMod 11) := by rw [orderOf_two_mod_11]; decide
    exact dvd_trans h5_10 (orderOf_two_dvd_of_dvd (dvd_mul_right 11 k))

/-- **Infinite Family `57 * k`**: for EVERY odd `k` not divisible by `3`, `57 * k` is a
Wieferich number. -/
theorem isWieferichNumber_mul_57 {k : ℕ} (hk : Odd k) (h3 : ¬ 3 ∣ k) :
    IsWieferichNumber (57 * k) := by
  have hrew : 57 * k = 3 ^ 1 * (19 * k) := by ring
  rw [hrew]
  refine isWieferichNumber_of_prime_pow_dvd_order (by decide) (by decide) le_rfl
    (Odd.mul (by decide) hk) ?_ ?_
  · intro h
    rcases (Nat.prime_three.dvd_mul).mp h with h19 | hk3
    · exact absurd h19 (by decide)
    · exact h3 hk3
  · rw [pow_one]
    have h3_18 : 3 ∣ orderOf (2 : ZMod 19) := by rw [orderOf_two_mod_19]; decide
    exact dvd_trans h3_18 (orderOf_two_dvd_of_dvd (dvd_mul_right 19 k))

/-- Higher-exponent (`e = 2`) LTE witness: `657 = 3^2 * 73` is a Wieferich number. -/
theorem isWieferichNumber_657 : IsWieferichNumber 657 := by
  have hrew : (657 : ℕ) = 3 ^ 2 * 73 := by norm_num
  rw [hrew]
  refine isWieferichNumber_of_prime_pow_dvd_order (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_
  rw [orderOf_two_mod_73]
  decide

/-! ### Certified Positive Lower Densities of Wieferich Numbers (`≥ 1/63` and `≥ 2/63`) -/

private theorem card_Icc_mod_ge {M r : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) (X : ℕ) :
    X / M ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
  have hinj : (Finset.range (X / M)).card ≤
      ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
    refine Finset.card_le_card_of_injOn (fun j => M * j + r) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]⟩
      have h1 : M * (j + 1) ≤ M * (X / M) := Nat.mul_le_mul_left M hj
      have h2 : M * (X / M) ≤ X := Nat.mul_div_le X M
      rw [Nat.mul_succ] at h1
      omega
    · intro j₁ _ j₂ _ h
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) (by omega)
  simpa using hinj

private theorem card_Icc_mod_le {M r : ℕ} (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ X / M + 1 := by
  have hinj : ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤
      (Finset.range (X / M + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / M) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at hdiv
      have h1 := Nat.div_add_mod n₁ M
      have h2 := Nat.div_add_mod n₂ M
      rw [← h1, ← h2, hdiv, hn₁.2, hn₂.2]
  simpa using hinj

/-- **Exact Single-Family Lower Bound (`21 * k`, density `≥ 1 / 63` of `ℕ`, `≥ 2 / 63` of odd integers)**:
for EVERY `X : ℕ`, at least `2 * (X / 126)` integers in `[1, X]` are Wieferich numbers. -/
theorem wieferich_card_ge_two_mul_div_126 (X : ℕ) :
    2 * (X / 126) ≤ ((Finset.Icc 1 X).filter IsWieferichNumber).card := by
  let A := (Finset.Icc 1 X).filter (fun n => n % 126 = 21)
  let B := (Finset.Icc 1 X).filter (fun n => n % 126 = 105)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2
    omega
  have hsub : A ∪ B ⊆ (Finset.Icc 1 X).filter IsWieferichNumber := by
    intro n hn
    simp only [A, B, Finset.mem_union, Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hIcc, hmod⟩ | ⟨hIcc, hmod⟩
    · refine ⟨hIcc, ?_⟩
      have hrew : n = 21 * (6 * (n / 126) + 1) := by omega
      rw [hrew]
      exact isWieferichNumber_mul_21 ⟨3 * (n / 126), by ring⟩ (by omega)
    · refine ⟨hIcc, ?_⟩
      have hrew : n = 21 * (6 * (n / 126) + 5) := by omega
      rw [hrew]
      exact isWieferichNumber_mul_21 ⟨3 * (n / 126) + 2, by ring⟩ (by omega)
  have hA : X / 126 ≤ A.card := card_Icc_mod_ge (M := 126) (r := 21) (by decide) (by decide) X
  have hB : X / 126 ≤ B.card := card_Icc_mod_ge (M := 126) (r := 105) (by decide) (by decide) X
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- **Certified Positive Lower Density `≥ 2 / 63` of `ℕ` (and `≥ 4 / 63` of Odd Integers)**:
combining the four pairwise-disjoint infinite families `21k`, `39k` (`7 ∤ k`), `57k` (`7, 13 ∤ k`),
and `55k` (`3 ∤ k`), for all sufficiently large `X`, at least `(2 / 63) * X` integers in `[1, X]`
are Wieferich numbers (and at least `(4 / 63)` of all odd integers in `[1, X]`). -/
theorem wieferich_lower_density_ge_two_div_63 :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (2 : ℝ) / 63 * (X : ℝ) ≤ (((Finset.Icc 1 X).filter IsWieferichNumber).card : ℝ) ∧
      (4 : ℝ) / 63 * ((((Finset.Icc 1 X).filter Odd).card : ℝ)) ≤
        (((Finset.Icc 1 X).filter IsWieferichNumber).card : ℝ) := by
  refine ⟨100000, fun X hX => ?_⟩
  let S1 := (Finset.Icc 1 X).filter (fun n => n % 126 = 21 ∨ n % 126 = 105)
  let K2 := (Finset.Icc 1 (X / 39)).filter (fun k => (k % 6 = 1 ∨ k % 6 = 5) ∧ k % 7 ≠ 0)
  let S2 := K2.image (fun k => 39 * k)
  let K3 := (Finset.Icc 1 (X / 57)).filter
    (fun k => (k % 6 = 1 ∨ k % 6 = 5) ∧ k % 7 ≠ 0 ∧ k % 13 ≠ 0)
  let S3 := K3.image (fun k => 57 * k)
  let K4 := (Finset.Icc 1 (X / 55)).filter
    (fun k => k % 30 = 1 ∨ k % 30 = 7 ∨ k % 30 = 11 ∨ k % 30 = 13 ∨
      k % 30 = 17 ∨ k % 30 = 19 ∨ k % 30 = 23 ∨ k % 30 = 29)
  let S4 := K4.image (fun k => 55 * k)
  -- Membership in `(Icc 1 X).filter IsWieferichNumber`:
  have hS1_sub : S1 ⊆ (Finset.Icc 1 X).filter IsWieferichNumber := by
    intro n hn
    simp only [S1, Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rcases hn.2 with h21 | h105
    · rw [show n = 21 * (6 * (n / 126) + 1) by omega]
      exact isWieferichNumber_mul_21 ⟨3 * (n / 126), by ring⟩ (by omega)
    · rw [show n = 21 * (6 * (n / 126) + 5) by omega]
      exact isWieferichNumber_mul_21 ⟨3 * (n / 126) + 2, by ring⟩ (by omega)
  have hS2_sub : S2 ⊆ (Finset.Icc 1 X).filter IsWieferichNumber := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [K2, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hle : 39 * k ≤ X := le_trans (Nat.mul_le_mul_left 39 hk.1.2) (Nat.mul_div_le X 39)
    refine ⟨⟨by omega, hle⟩, isWieferichNumber_mul_39 ?_ ?_⟩
    · exact Nat.odd_iff.mpr (by omega)
    · omega
  have hS3_sub : S3 ⊆ (Finset.Icc 1 X).filter IsWieferichNumber := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [K3, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hle : 57 * k ≤ X := le_trans (Nat.mul_le_mul_left 57 hk.1.2) (Nat.mul_div_le X 57)
    refine ⟨⟨by omega, hle⟩, isWieferichNumber_mul_57 ?_ ?_⟩
    · exact Nat.odd_iff.mpr (by omega)
    · omega
  have hS4_sub : S4 ⊆ (Finset.Icc 1 X).filter IsWieferichNumber := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [K4, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hle : 55 * k ≤ X := le_trans (Nat.mul_le_mul_left 55 hk.1.2) (Nat.mul_div_le X 55)
    refine ⟨⟨by omega, hle⟩, isWieferichNumber_mul_55 ?_ ?_⟩
    · exact Nat.odd_iff.mpr (by omega)
    · omega
  -- Pairwise disjointness via divisibility by `3, 7, 13`:
  have hS1_mod7 : ∀ n ∈ S1, n % 7 = 0 := by intro n hn; simp only [S1, Finset.mem_filter] at hn; omega
  have hS1_mod3 : ∀ n ∈ S1, n % 3 = 0 := by intro n hn; simp only [S1, Finset.mem_filter] at hn; omega
  have hS2_props : ∀ n ∈ S2, n % 3 = 0 ∧ n % 7 ≠ 0 ∧ n % 13 = 0 := by
    intro n hn; rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [K2, Finset.mem_filter] at hk; omega
  have hS3_props : ∀ n ∈ S3, n % 3 = 0 ∧ n % 7 ≠ 0 ∧ n % 13 ≠ 0 := by
    intro n hn; rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [K3, Finset.mem_filter] at hk; omega
  have hS4_mod3 : ∀ n ∈ S4, n % 3 ≠ 0 := by
    intro n hn; rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [K4, Finset.mem_filter] at hk; omega
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun n h1 h2 => (hS2_props n h2).2.1 (hS1_mod7 n h1)
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun n h1 h3 => (hS3_props n h3).2.1 (hS1_mod7 n h1)
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun n h2 h3 => (hS3_props n h3).2.2 (hS2_props n h2).2.2
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro n h123 h4
    simp only [Finset.mem_union] at h123
    rcases h123 with (h1 | h2) | h3
    · exact hS4_mod3 n h4 (hS1_mod3 n h1)
    · exact hS4_mod3 n h4 (hS2_props n h2).1
    · exact hS4_mod3 n h4 (hS3_props n h3).1
  have htotal_card : S1.card + S2.card + S3.card + S4.card ≤
      ((Finset.Icc 1 X).filter IsWieferichNumber).card := by
    have hunion : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ (Finset.Icc 1 X).filter IsWieferichNumber := by
      intro n hn
      simp only [Finset.mem_union] at hn
      rcases hn with ((h1 | h2) | h3) | h4
      · exact hS1_sub h1
      · exact hS2_sub h2
      · exact hS3_sub h3
      · exact hS4_sub h4
    have hcard := Finset.card_le_card hunion
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
    rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hd12] at hcard
    exact hcard
  -- Lower bounds on `S1.card, S2.card, S3.card, S4.card`:
  have hS1_lb : 2 * (X / 126) ≤ S1.card := by
    let A := (Finset.Icc 1 X).filter (fun n => n % 126 = 21)
    let B := (Finset.Icc 1 X).filter (fun n => n % 126 = 105)
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun n h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hsub : A ∪ B ⊆ S1 := by
      intro n hn; simp only [A, B, S1, Finset.mem_union, Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hI, hm⟩ | ⟨hI, hm⟩ <;> [exact ⟨hI, Or.inl hm⟩; exact ⟨hI, Or.inr hm⟩]
    have hA : X / 126 ≤ A.card := card_Icc_mod_ge (M := 126) (r := 21) (by decide) (by decide) X
    have hB : X / 126 ≤ B.card := card_Icc_mod_ge (M := 126) (r := 105) (by decide) (by decide) X
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hc
    omega
  have hmod6_lb : ∀ Y : ℕ, 2 * (Y / 6) ≤
      ((Finset.Icc 1 Y).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)).card := by
    intro Y
    let A := (Finset.Icc 1 Y).filter (fun k => k % 6 = 1)
    let B := (Finset.Icc 1 Y).filter (fun k => k % 6 = 5)
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hsub : A ∪ B ⊆ (Finset.Icc 1 Y).filter (fun k => k % 6 = 1 ∨ k % 6 = 5) := by
      intro k hk; simp only [A, B, Finset.mem_union, Finset.mem_filter] at hk ⊢
      rcases hk with ⟨hI, hm⟩ | ⟨hI, hm⟩ <;> [exact ⟨hI, Or.inl hm⟩; exact ⟨hI, Or.inr hm⟩]
    have hA : Y / 6 ≤ A.card := card_Icc_mod_ge (M := 6) (r := 1) (by decide) (by decide) Y
    have hB : Y / 6 ≤ B.card := card_Icc_mod_ge (M := 6) (r := 5) (by decide) (by decide) Y
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hc
    omega
  have hS2_lb : 2 * ((X / 39) / 6) ≤ S2.card + 2 * ((X / 39) / 42 + 1) := by
    have hinj2 : S2.card = K2.card :=
      Finset.card_image_of_injective K2 fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) h
    rw [hinj2]
    let Y := X / 39
    let base := (Finset.Icc 1 Y).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)
    let bad7a := (Finset.Icc 1 Y).filter (fun k => k % 42 = 7)
    let bad7b := (Finset.Icc 1 Y).filter (fun k => k % 42 = 35)
    have hcov : base ⊆ K2 ∪ bad7a ∪ bad7b := by
      intro k hk
      simp only [base, K2, bad7a, bad7b, Finset.mem_filter, Finset.mem_union] at hk ⊢
      by_cases h7 : k % 7 = 0
      · have h42 : k % 42 = 7 ∨ k % 42 = 35 := by omega
        rcases h42 with h | h
        · exact Or.inl (Or.inr ⟨hk.1, h⟩)
        · exact Or.inr ⟨hk.1, h⟩
      · exact Or.inl (Or.inl ⟨hk.1, hk.2, h7⟩)
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (K2 ∪ bad7a) bad7b
    have h3 := Finset.card_union_le K2 bad7a
    have hb : 2 * (Y / 6) ≤ base.card := hmod6_lb Y
    have h7a : bad7a.card ≤ Y / 42 + 1 := card_Icc_mod_le (M := 42) (r := 7) Y
    have h7b : bad7b.card ≤ Y / 42 + 1 := card_Icc_mod_le (M := 42) (r := 35) Y
    dsimp only [Y] at hb h7a h7b
    omega
  have hS3_lb : 2 * ((X / 57) / 6) ≤
      S3.card + 2 * ((X / 57) / 42 + 1) + 2 * ((X / 57) / 78 + 1) := by
    have hinj3 : S3.card = K3.card :=
      Finset.card_image_of_injective K3 fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) h
    rw [hinj3]
    let Y := X / 57
    let base := (Finset.Icc 1 Y).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)
    let b7a := (Finset.Icc 1 Y).filter (fun k => k % 42 = 7)
    let b7b := (Finset.Icc 1 Y).filter (fun k => k % 42 = 35)
    let b13a := (Finset.Icc 1 Y).filter (fun k => k % 78 = 13)
    let b13b := (Finset.Icc 1 Y).filter (fun k => k % 78 = 65)
    have hcov : base ⊆ K3 ∪ b7a ∪ b7b ∪ b13a ∪ b13b := by
      intro k hk
      simp only [base, K3, b7a, b7b, b13a, b13b, Finset.mem_filter, Finset.mem_union] at hk ⊢
      by_cases h7 : k % 7 = 0
      · have : k % 42 = 7 ∨ k % 42 = 35 := by omega
        rcases this with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hk.1, h⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hk.1, h⟩))
      · by_cases h13 : k % 13 = 0
        · have : k % 78 = 13 ∨ k % 78 = 65 := by omega
          rcases this with h | h
          · exact Or.inl (Or.inr ⟨hk.1, h⟩)
          · exact Or.inr ⟨hk.1, h⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hk.1, hk.2, h7, h13⟩)))
    have h1 := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le (K3 ∪ b7a ∪ b7b ∪ b13a) b13b
    have hu2 := Finset.card_union_le (K3 ∪ b7a ∪ b7b) b13a
    have hu3 := Finset.card_union_le (K3 ∪ b7a) b7b
    have hu4 := Finset.card_union_le K3 b7a
    have hb : 2 * (Y / 6) ≤ base.card := hmod6_lb Y
    have h7a : b7a.card ≤ Y / 42 + 1 := card_Icc_mod_le (M := 42) (r := 7) Y
    have h7b : b7b.card ≤ Y / 42 + 1 := card_Icc_mod_le (M := 42) (r := 35) Y
    have h13a : b13a.card ≤ Y / 78 + 1 := card_Icc_mod_le (M := 78) (r := 13) Y
    have h13b : b13b.card ≤ Y / 78 + 1 := card_Icc_mod_le (M := 78) (r := 65) Y
    dsimp only [Y] at hb h7a h7b h13a h13b
    omega
  have hS4_lb : 8 * ((X / 55) / 30) ≤ S4.card := by
    have hinj4 : S4.card = K4.card :=
      Finset.card_image_of_injective K4 fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) h
    rw [hinj4]
    let Y := X / 55
    let R : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
    have hbi : K4 = R.biUnion (fun r => (Finset.Icc 1 Y).filter (fun k => k % 30 = r)) := by
      ext k
      simp only [K4, R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hI, hm⟩
        rcases hm with h | h | h | h | h | h | h | h <;>
          [exact ⟨1, by simp, hI, h⟩; exact ⟨7, by simp, hI, h⟩;
           exact ⟨11, by simp, hI, h⟩; exact ⟨13, by simp, hI, h⟩;
           exact ⟨17, by simp, hI, h⟩; exact ⟨19, by simp, hI, h⟩;
           exact ⟨23, by simp, hI, h⟩; exact ⟨29, by simp, hI, h⟩]
      · rintro ⟨r, hr, hI, hm⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨hI, by omega⟩
    have hdisjR : Set.PairwiseDisjoint (↑R : Set ℕ)
        (fun r => (Finset.Icc 1 Y).filter (fun k => k % 30 = r)) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hbi, Finset.card_biUnion hdisjR]
    calc 8 * (Y / 30) = ∑ _r ∈ R, (Y / 30) := by
          rw [Finset.sum_const, smul_eq_mul, show R.card = 8 by decide]
      _ ≤ ∑ r ∈ R, ((Finset.Icc 1 Y).filter (fun k => k % 30 = r)).card := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_bounds : 1 ≤ r ∧ r < 30 := by
            simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
            omega
          exact card_Icc_mod_ge hr_bounds.1 hr_bounds.2 Y
  -- Combine bounds in `ℝ` using `a / d - 1 ≤ (a / d : ℕ) ≤ a / d` (fast linear arithmetic):
  have hdiv_ge : ∀ (a d : ℕ), 0 < d → (a : ℝ) / (d : ℝ) - 1 ≤ ((a / d : ℕ) : ℝ) := by
    intro a d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hnat : a < d * (a / d) + d := by
      have hdm := Nat.div_add_mod a d
      have hmod := Nat.mod_lt a hd
      omega
    have hR : (a : ℝ) < (d : ℝ) * ((a / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hnat
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith only [hR]
  have hdiv_le : ∀ (a d : ℕ), 0 < d → ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
    intro a d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hR : (d : ℝ) * ((a / d : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.mul_div_le a d
    rw [le_div_iff₀ hd_pos]
    linarith only [hR]
  have hS1_R : (2 : ℝ) * ((X : ℝ) / 126 - 1) ≤ (S1.card : ℝ) := by
    have hcast : (2 : ℝ) * ((X / 126 : ℕ) : ℝ) ≤ (S1.card : ℝ) := by exact_mod_cast hS1_lb
    have hd := hdiv_ge X 126 (by decide)
    linarith only [hcast, hd]
  have hS2_R : (2 : ℝ) * (((X : ℝ) / 234 - 2) - ((X : ℝ) / 1638 + 1)) ≤ (S2.card : ℝ) := by
    have hcast : (2 : ℝ) * (((X / 39 / 6 : ℕ) : ℝ)) ≤
        (S2.card : ℝ) + 2 * (((X / 39 / 42 : ℕ) : ℝ) + 1) := by exact_mod_cast hS2_lb
    have h1 : (X : ℝ) / 234 - 2 ≤ ((X / 39 / 6 : ℕ) : ℝ) := by
      rw [Nat.div_div_eq_div_mul]
      have := hdiv_ge X (39 * 6) (by decide)
      norm_num at this ⊢; linarith only [this]
    have h2 : ((X / 39 / 42 : ℕ) : ℝ) ≤ (X : ℝ) / 1638 := by
      rw [Nat.div_div_eq_div_mul]
      have := hdiv_le X (39 * 42) (by decide)
      norm_num at this ⊢; exact this
    linarith only [hcast, h1, h2]
  have hS3_R : (2 : ℝ) * (((X : ℝ) / 342 - 2) - ((X : ℝ) / 2394 + 1) - ((X : ℝ) / 4446 + 1)) ≤
      (S3.card : ℝ) := by
    have hcast : (2 : ℝ) * (((X / 57 / 6 : ℕ) : ℝ)) ≤
        (S3.card : ℝ) + 2 * (((X / 57 / 42 : ℕ) : ℝ) + 1) + 2 * (((X / 57 / 78 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hS3_lb
    have h1 : (X : ℝ) / 342 - 2 ≤ ((X / 57 / 6 : ℕ) : ℝ) := by
      rw [Nat.div_div_eq_div_mul]
      have := hdiv_ge X (57 * 6) (by decide)
      norm_num at this ⊢; linarith only [this]
    have h2 : ((X / 57 / 42 : ℕ) : ℝ) ≤ (X : ℝ) / 2394 := by
      rw [Nat.div_div_eq_div_mul]
      have := hdiv_le X (57 * 42) (by decide)
      norm_num at this ⊢; exact this
    have h3 : ((X / 57 / 78 : ℕ) : ℝ) ≤ (X : ℝ) / 4446 := by
      rw [Nat.div_div_eq_div_mul]
      have := hdiv_le X (57 * 78) (by decide)
      norm_num at this ⊢; exact this
    linarith only [hcast, h1, h2, h3]
  have hS4_R : (8 : ℝ) * ((X : ℝ) / 1650 - 1) ≤ (S4.card : ℝ) := by
    have hcast : (8 : ℝ) * (((X / 55 / 30 : ℕ) : ℝ)) ≤ (S4.card : ℝ) := by exact_mod_cast hS4_lb
    have h1 : (X : ℝ) / 1650 - 1 ≤ ((X / 55 / 30 : ℕ) : ℝ) := by
      rw [Nat.div_div_eq_div_mul]
      have := hdiv_ge X (55 * 30) (by decide)
      norm_num at this ⊢; exact this
    linarith only [hcast, h1]
  have htot_R : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) ≤
      (((Finset.Icc 1 X).filter IsWieferichNumber).card : ℝ) := by
    exact_mod_cast htotal_card
  have hX_R : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hodd_card_le : ((Finset.Icc 1 X).filter Odd).card ≤ X / 2 + 1 := by
    have hsub : (Finset.Icc 1 X).filter Odd ⊆ (Finset.Icc 1 X).filter (fun n => n % 2 = 1) := by
      intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, Nat.odd_iff.mp hn.2⟩
    exact le_trans (Finset.card_le_card hsub) (card_Icc_mod_le (M := 2) (r := 1) X)
  have hR_odd : ((((Finset.Icc 1 X).filter Odd).card : ℝ)) ≤ (X : ℝ) / 2 + 1 := by
    have h1 : ((((Finset.Icc 1 X).filter Odd).card : ℝ)) ≤ ((X / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hodd_card_le
    have h2 := hdiv_le X 2 (by decide)
    linarith only [h1, h2]
  constructor
  · linarith only [hS1_R, hS2_R, hS3_R, hS4_R, htot_R, hX_R]
  · linarith only [hS1_R, hS2_R, hS3_R, hS4_R, htot_R, hX_R, hR_odd]

/-! ### Pure-Kernel Certification of Both Known Classical Wieferich Primes (`1093` & `3511`) -/

/-- Fuel-bounded structurally recursive fast binary modular exponentiation `base ^ exp % mod`
(reduces in pure kernel by `rfl` in `O(log exp)` multiplications). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, mod => 1 % mod
  | fuel + 1, base, exp, mod =>
    if exp = 0 then 1 % mod
    else
      let half := powModAux fuel base (exp / 2) mod
      let sq := (half * half) % mod
      if exp % 2 = 0 then sq else (sq * (base % mod)) % mod

/-- Fast binary modular exponentiation `base ^ exp % mod`. -/
def powMod (base exp mod : ℕ) : ℕ :=
  powModAux (Nat.log 2 exp + 1) base exp mod

/-- Soundness of fuel-bounded binary modular exponentiation whenever `exp < 2 ^ fuel`. -/
theorem powModAux_eq_mod {fuel base exp mod : ℕ} (hfuel : exp < 2 ^ fuel) :
    powModAux fuel base exp mod = base ^ exp % mod := by
  induction fuel generalizing exp with
  | zero =>
    have h0 : exp = 0 := by simp at hfuel; omega
    subst h0; simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hhalf_lt : exp / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hfuel; omega
      have hih := ih hhalf_lt
      rw [hih, ← Nat.mul_mod, ← pow_add]
      by_cases heven : exp % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hexp : exp / 2 + exp / 2 = exp := by omega
        rw [hexp]
      · simp only [heven, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_succ]
        have hexp : exp / 2 + exp / 2 + 1 = exp := by omega
        rw [hexp]

/-- Soundness of fast binary modular exponentiation: `powMod base exp mod = base ^ exp % mod`. -/
theorem powMod_eq_mod (base exp mod : ℕ) : powMod base exp mod = base ^ exp % mod := by
  unfold powMod
  by_cases h0 : exp = 0
  · subst h0; exact powModAux_eq_mod (by decide)
  · exact powModAux_eq_mod (Nat.lt_pow_succ_log_self (by decide : 1 < 2) exp)

/-- Pure-kernel `rfl` certification that `2 ^ 1092 ≡ 1 (mod 1093^2)`. -/
theorem powModAux_two_1092_eq_one : powModAux 12 2 1092 (1093 * 1093) = 1 := rfl

/-- Pure-kernel `rfl` certification that `2 ^ 3510 ≡ 1 (mod 3511^2)`. -/
theorem powModAux_two_3510_eq_one : powModAux 12 2 3510 (3511 * 3511) = 1 := rfl

theorem powMod_two_1092_eq_one : powMod 2 1092 (1093 * 1093) = 1 :=
  (powMod_eq_mod 2 1092 (1093 * 1093)).trans
    ((powModAux_eq_mod (fuel := 12) (base := 2) (exp := 1092) (mod := 1093 * 1093)
      (by decide)).symm.trans powModAux_two_1092_eq_one)

theorem powMod_two_3510_eq_one : powMod 2 3510 (3511 * 3511) = 1 :=
  (powMod_eq_mod 2 3510 (3511 * 3511)).trans
    ((powModAux_eq_mod (fuel := 12) (base := 2) (exp := 3510) (mod := 3511 * 3511)
      (by decide)).symm.trans powModAux_two_3510_eq_one)

/-- **Classical Wieferich Prime → Franco–Pomerance Wieferich Number**:
for EVERY odd prime `p`, if `2 ^ (p - 1) % (p * p) = 1`, then automatically
`p * p ∣ (2 ^ orderOf (2 : ZMod p) - 1)` — hence `IsWieferichNumber p`! -/
theorem isWieferichNumber_of_wieferich_prime {p : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hw : 2 ^ (p - 1) % (p * p) = 1) :
    IsWieferichNumber p := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set ℓ := orderOf (2 : ZMod p)
  have hℓ_pos : 0 < ℓ := orderOf_two_pos_of_odd hp_odd (by omega)
  have hℓ_dvd : ℓ ∣ p - 1 := by
    have h := orderOf_two_dvd_totient hp_odd
    rwa [Nat.totient_prime hp] at h
  rcases hℓ_dvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hk_lt_p : k < p := by
    have hle : k ≤ ℓ * k := Nat.le_mul_of_pos_left k hℓ_pos
    omega
  have hp_ndvd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hk_lt_p
  set a := 2 ^ ℓ
  have ha1 : 1 ≤ a := Nat.one_le_two_pow
  have hp_dvd_a1 : p ∣ (a - 1) := dvd_two_pow_orderOf_sub_one p
  rcases hp_dvd_a1 with ⟨u, hu⟩
  have hmod_a : a ≡ 1 [MOD p] := (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' ha1)).mpr ⟨u, hu⟩
  have hsum_mod : (∑ i ∈ Finset.range k, a ^ i) ≡ k [MOD p] := geom_sum_modEq_card hmod_a k
  have hp_ndvd_sum : ¬ p ∣ ∑ i ∈ Finset.range k, a ^ i := by
    intro hd
    have h0 : (∑ i ∈ Finset.range k, a ^ i) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
    exact hp_ndvd_k (Nat.modEq_zero_iff_dvd.mp (hsum_mod.symm.trans h0))
  have hpp_dvd : p * p ∣ (2 ^ (p - 1) - 1) := by
    have hmod_pp : 2 ^ (p - 1) ≡ 1 [MOD (p * p)] := by
      rw [Nat.ModEq, hw, Nat.mod_eq_of_lt (by nlinarith : 1 < p * p)]
    exact (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' Nat.one_le_two_pow)).mp hmod_pp
  rw [hk, pow_mul, nat_pow_sub_one_eq_mul_geom_sum ha1 k, hu, mul_assoc] at hpp_dvd
  have hp_dvd_prod : p ∣ u * ∑ i ∈ Finset.range k, a ^ i :=
    (Nat.mul_dvd_mul_iff_left (by omega : 0 < p)).mp hpp_dvd
  have hp_dvd_u : p ∣ u := (hp.dvd_mul.mp hp_dvd_prod).resolve_right hp_ndvd_sum
  refine ⟨hp_odd, by omega, p, hp, dvd_rfl, ?_⟩
  rw [hu]
  exact Nat.mul_dvd_mul_left p hp_dvd_u

/-- Fast pure-kernel trial-division primality checker: checks `n % d ≠ 0` for all `2 ≤ d ≤ k`. -/
def noDvdUpTo (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (n % (d + 2) != 0) && noDvdUpTo n (d + 1)

private theorem noDvdUpTo_sound {n k : ℕ} (h : noDvdUpTo n k = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k → ¬ d ∣ n := by
  induction k with
  | zero => intro d hd1 hd2; omega
  | succ k ih =>
    cases k with
    | zero => intro d hd1 hd2; omega
    | succ m =>
      simp only [noDvdUpTo, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro d hd1 hd2
      rcases eq_or_lt_of_le hd2 with rfl | hlt
      · exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h.2 d hd1 (by omega)

private theorem prime_of_noDvdUpTo {p s : ℕ} (hp2 : 2 ≤ p) (hs : p < (s + 1) * (s + 1))
    (hchk : noDvdUpTo p s = true) : Nat.Prime p := by
  by_contra hnp
  have hmf_ge2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa only [sq] using this
  have hmf_le_s : p.minFac ≤ s := by
    by_contra hgt
    have hge : s + 1 ≤ p.minFac := by omega
    have hmul : (s + 1) * (s + 1) ≤ p.minFac * p.minFac := Nat.mul_le_mul hge hge
    omega
  exact noDvdUpTo_sound hchk p.minFac hmf_ge2 hmf_le_s hmf_dvd

/-- **Pure-Kernel Certification of the First Classical Wieferich Prime (`1093`, Meissner 1913)**:
`1093` is a Franco–Pomerance Wieferich number, so `1093x + 1` has an `O((log X)^2)` density-`0`
basin of `1` and `1095` never reaches `1`! -/
theorem isWieferichNumber_1093 : IsWieferichNumber 1093 := by
  have hp : Nat.Prime 1093 := prime_of_noDvdUpTo (s := 33) (by decide) (by decide) rfl
  have hw : 2 ^ (1093 - 1) % (1093 * 1093) = 1 := by
    rw [show 1093 - 1 = 1092 from rfl]
    exact (powModAux_eq_mod (fuel := 12) (base := 2) (exp := 1092) (mod := 1093 * 1093)
      (by decide)).symm.trans powModAux_two_1092_eq_one
  exact isWieferichNumber_of_wieferich_prime hp (by decide) hw

/-- **Pure-Kernel Certification of the Second Classical Wieferich Prime (`3511`, Beeger 1922)**:
`3511` is a Franco–Pomerance Wieferich number, so `3511x + 1` has an `O((log X)^2)` density-`0`
basin of `1` and `3513` never reaches `1`! -/
theorem isWieferichNumber_3511 : IsWieferichNumber 3511 := by
  have hp : Nat.Prime 3511 := prime_of_noDvdUpTo (s := 59) (by decide) (by decide) rfl
  have hw : 2 ^ (3511 - 1) % (3511 * 3511) = 1 := by
    rw [show 3511 - 1 = 3510 from rfl]
    exact (powModAux_eq_mod (fuel := 12) (base := 2) (exp := 3510) (mod := 3511 * 3511)
      (by decide)).symm.trans powModAux_two_3510_eq_one
  exact isWieferichNumber_of_wieferich_prime hp (by decide) hw

theorem wieferich_1093_strong_crandall :
    (∀ X : ℕ, ((Finset.Icc 1 X).filter (qCollatzReachesOne 1093)).card ≤
      (Nat.log 2 (1093 * X + 1) + 2) ^ 2) ∧
    Filter.Tendsto
      (fun X : ℕ => (((Finset.Icc 1 X).filter (qCollatzReachesOne 1093)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) ∧
    ¬ qCollatzReachesOne 1093 1095 :=
  ⟨wieferich_reachesOne_card_le_log_sq isWieferichNumber_1093,
   wieferich_reachesOne_density_zero isWieferichNumber_1093,
   (wieferich_crandall_witness isWieferichNumber_1093).2⟩

theorem wieferich_3511_strong_crandall :
    (∀ X : ℕ, ((Finset.Icc 1 X).filter (qCollatzReachesOne 3511)).card ≤
      (Nat.log 2 (3511 * X + 1) + 2) ^ 2) ∧
    Filter.Tendsto
      (fun X : ℕ => (((Finset.Icc 1 X).filter (qCollatzReachesOne 3511)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) ∧
    ¬ qCollatzReachesOne 3511 3513 :=
  ⟨wieferich_reachesOne_card_le_log_sq isWieferichNumber_3511,
   wieferich_reachesOne_density_zero isWieferichNumber_3511,
   (wieferich_crandall_witness isWieferichNumber_3511).2⟩

end LTEAndWieferichFamilies

/-!
## §5. Sharp Quantitative Contrast with `q = 3` (`3x + 1`) & Master Theorem
-/

section ContrastWithThreeNPlusOne

theorem orderOf_two_mod_3 : orderOf (2 : ZMod 3) = 2 := by
  refine orderOf_two_eq_of_bounds (by decide) (by decide) fun k hk0 hkd => ?_
  have hk1 : k = 1 := by omega
  subst hk1
  decide

/-- **`3` Is NOT a Wieferich Number**: `orderOf (2 : ZMod 3) = 2`, `(2^2 - 1) / 3 = 1` is
coprime to `3`, so `3x + 1` completely escapes Franco–Pomerance depth-`1` collapse! -/
theorem not_isWieferichNumber_three : ¬ IsWieferichNumber 3 := by
  rw [isWieferichNumber_iff_not_coprime, orderOf_two_mod_3]
  norm_num

/-- **Sharp Quantitative Basin Gap (`O((log X)^2)` vs `Ω(X^{43/50})`)**:
while EVERY Wieferich number `q` collapses to at most `(Nat.log 2 (q * X + 1) + 2)^2` convergent
integers in `[1, X]` (natural density `0`), the canonical `3x + 1` map unconditionally achieves
`≥ (1000 / (32 * 217621)) * X^(43/50)` (`KrasikovCert13`), so the basin ratio
`#{n ≤ X | qCollatzReachesOne q n} / #{n ≤ X | qCollatzReachesOne 3 n} → 0`! -/
theorem wieferich_vs_collatz_basin_gap {q : ℕ} (hw : IsWieferichNumber q) :
    ¬ IsWieferichNumber 3 ∧
    (∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ)) ∧
    (∀ X : ℕ,
      (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) ≤
        ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) /
        (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hcol_lb : ∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ) := by
    intro X hX
    have hcard_eq :
        ((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card = reachesOneCount X := by
      unfold reachesOneCount
      congr 1
    rw [hcard_eq]
    exact reachesOneCount_crisp_lower_bound_086 X hX
  have hq_ub : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) ≤
        ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2 := fun X => by
    exact_mod_cast wieferich_reachesOne_card_le_log_sq hw X
  have hq1 : 1 ≤ q := by have := hw.2.1; omega
  set c : ℝ := (1000 : ℝ) / (32 * 217621)
  have hc_pos : 0 < c := by dsimp only [c]; norm_num
  have hratio : Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) /
        (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ))
      Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto
        (fun X : ℕ =>
          (1 / c) * ((((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) /
            (X : ℝ) ^ ((43 : ℝ) / 50)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_log_sq_div_rpow_zero hq1 (by norm_num : (0 : ℝ) < 43 / 50))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hden_lb : c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ) := hcol_lb X hX1
    have hden_pos : 0 < c * (X : ℝ) ^ ((43 : ℝ) / 50) :=
      mul_pos hc_pos (Real.rpow_pos_of_pos hX_pos _)
    calc (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) /
          (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ)
        ≤ (((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) /
          (c * (X : ℝ) ^ ((43 : ℝ) / 50)) :=
          div_le_div₀ (by positivity) (hq_ub X) hden_pos hden_lb
      _ = (1 / c) * ((((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) /
            (X : ℝ) ^ ((43 : ℝ) / 50)) := by ring
  exact ⟨not_isWieferichNumber_three, hcol_lb, hq_ub, hratio⟩

/-- **Master Theorem (`franco_pomerance_crandall_master`)**:
bundles all five pillars of Crandall (1978) and Franco–Pomerance (1995):
(1) exact `qx + 1` standard/Syracuse equivalence,
(2) complete `1`-cycle and `2`-cycle classifications (`3x + 1` zero `2`-cycles, `5x + 1` unique
    `{1, 3}` `2`-cycle + non-converging cycles `13, 17`),
(3) depth-`1` collapse, exact basin of `1`, `O((log X)^2)` density-`0` Strong Crandall theorem,
    and witness `q + 2` for ALL Wieferich numbers,
(4) LTE positive-density infinite families (`≥ 2 / 63` of `ℕ`, `≥ 4 / 63` of odd integers) and
    pure-kernel certification of both classical Wieferich primes `1093` and `3511`,
(5) sharp `O((log X)^2)` vs `Ω(X^{43/50})` quantitative contrast against `3x + 1`. -/
theorem franco_pomerance_crandall_master :
    -- 1. Complete 1-cycle classification & 3x+1 / 5x+1 2-cycle classifications:
    (∀ q n : ℕ, Odd q → 3 ≤ q → Odd n →
      (qSyrStep q n = n ↔ n = 1 ∧ ∃ a : ℕ, 2 ≤ a ∧ q = 2 ^ a - 1)) ∧
    (¬ ∃ n₀ n₁ : ℕ, Odd n₀ ∧ Odd n₁ ∧ qSyrStep 3 n₀ = n₁ ∧ qSyrStep 3 n₁ = n₀ ∧ n₀ ≠ n₁) ∧
    ((qSyrStep 5 1 = 3 ∧ qSyrStep 5 3 = 1) ∧
      (∀ n₀ n₁ : ℕ, Odd n₀ → Odd n₁ →
        qSyrStep 5 n₀ = n₁ → qSyrStep 5 n₁ = n₀ → n₀ ≠ n₁ →
        (n₀ = 1 ∧ n₁ = 3) ∨ (n₀ = 3 ∧ n₁ = 1))) ∧
    -- 2. Franco–Pomerance Theorem 1 (all Wieferich numbers → O((log X)^2), density 0, witness q+2):
    (∀ q : ℕ, IsWieferichNumber q →
      (∀ X : ℕ, ((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card ≤
        (Nat.log 2 (q * X + 1) + 2) ^ 2) ∧
      Filter.Tendsto
        (fun X : ℕ => (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 0) ∧
      ¬ qCollatzReachesOne q (q + 2)) ∧
    -- 3. Positive-density infinite families (≥ 2/63 of ℕ, ≥ 4/63 of odd) & classical Wieferich primes:
    (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (2 : ℝ) / 63 * (X : ℝ) ≤ (((Finset.Icc 1 X).filter IsWieferichNumber).card : ℝ) ∧
      (4 : ℝ) / 63 * ((((Finset.Icc 1 X).filter Odd).card : ℝ)) ≤
        (((Finset.Icc 1 X).filter IsWieferichNumber).card : ℝ)) ∧
    (IsWieferichNumber 1093 ∧ IsWieferichNumber 3511 ∧ IsWieferichNumber 657) ∧
    -- 4. Sharp contrast with 3x + 1:
    (¬ IsWieferichNumber 3 ∧
      ∀ q : ℕ, IsWieferichNumber q →
        Filter.Tendsto
          (fun X : ℕ =>
            (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) /
            (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ))
          Filter.atTop (nhds 0)) :=
  ⟨fun _ _ hq hq3 hn => qSyr_fixed_point_iff hq hq3 hn,
   threeNPlusOne_no_syr_two_cycle,
   fiveNPlusOne_unique_syr_two_cycle,
   fun _ hw =>
     ⟨wieferich_reachesOne_card_le_log_sq hw,
      wieferich_reachesOne_density_zero hw,
      (wieferich_crandall_witness hw).2⟩,
   wieferich_lower_density_ge_two_div_63,
   ⟨isWieferichNumber_1093, isWieferichNumber_3511, isWieferichNumber_657⟩,
   ⟨not_isWieferichNumber_three, fun _ hw => (wieferich_vs_collatz_basin_gap hw).2.2.2⟩⟩

end ContrastWithThreeNPlusOne

end
