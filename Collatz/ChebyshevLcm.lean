module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary 5-Term Chebyshev-30 Bound: `lcm(1, …, N) ≤ exp((108/100) * N)`

This module formalizes **Theorem C** (§4 of `research/rhin_log2_log3_blueprint.md`) using purely
elementary number theory, Robbins' Stirling bounds (from `Mathlib.Analysis.SpecialFunctions.Stirling`),
the Mean Value Theorem, and a pure-kernel `rfl` finite base verification on `1 ≤ N < 8192` — with
**zero Prime Number Theorem**, **zero complex analysis**, and strictly standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`):

1. **`lcmUpTo` & Exact Prime-Power Characterization (§1)**:
   - `lcmUpTo N := (Finset.Icc 1 N).lcm id`
   - `lcmUpTo_pos`, `dvd_lcmUpTo`, `lcmUpTo_mono`, `factorization_lcmUpTo` (`= Nat.log p N`).
2. **Exact 5-Term Chebyshev-30 Divisibilities (§2)**:
   - `cheb30 N := (N! * (N/30)!) / ((N/2)! * (N/3)! * (N/5)!)`
   - `cheb30Den_dvd_cheb30Num`, `cheb30_dvd_lcmUpTo`, and
     `lcmUpTo_mul_dvd_cheb30_mul : lcmUpTo N * lcmUpTo (N / 7) ∣ cheb30 N * lcmUpTo (N / 6) * lcmUpTo (N / 10)`
     proved directly prime-by-prime via `multiplicity_factorial`.
3. **Robbins Upper Stirling Bound & Zero-`π` Analytic Chebyshev-30 Bounds (§3)**:
   - `log_factorial_le_stirling`: telescoping `Stirling.log_stirlingSeq_sdiff_le` +
     `Stirling.tendsto_stirlingSeq_sqrt_pi` yields `log(n!) ≤ n log n - n + (1/2) log n + L₀ + 1/(12n)`.
   - Exact MVT brackets on `log((1+u)/(1-u))` and `stirlingG(t) = (t + 1/2) log t - t` give
     `log (cheb30 N) + L₀ ≤ chebA30 * N + (1/2) log N + 3.61` (`N ≥ 210`) and
     `log (cheb30 M) + L₀ ≥ chebA30 * M - (1/2) log M - 2.77` (`M ≥ 60`), where
     `L₀ = (1/2) log (2π)` cancels identically in the Chebyshev-30 induction step.
4. **Pure-Kernel `rfl` Finite Base Verification on `[1, 8191]` (§4)**:
   - Elementary prime-power step factorization `lcmUpTo m ∣ chebStepFactor m * lcmUpTo (m - 1)`
     combined with the universal rational `log` upper bound `10000 * log p ≤ chebLogBoundScaled p`
     and a depth-13 binary-tree checker verified by pure kernel `rfl`.
5. **Theorem C (§5)**:
   - `chebyshev30_log_lcm_le : ∀ N : ℕ, 1 ≤ N → Real.log (lcmUpTo N : ℝ) ≤ (108 / 100 : ℝ) * N`
   - `chebyshev30_lcm_le_exp : ∀ N : ℕ, 1 ≤ N → (lcmUpTo N : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N)`
-/

@[expose] public section

/-!
## 1. `lcmUpTo` and Exact Prime-Power Characterization
-/

/-- The least common multiple `d_N = lcm(1, 2, …, N)`. -/
def lcmUpTo (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).lcm id

section LcmUpToBasics

theorem lcmUpTo_zero : lcmUpTo 0 = 1 := by
  unfold lcmUpTo
  simp

theorem lcmUpTo_one : lcmUpTo 1 = 1 := by
  unfold lcmUpTo
  simp

private theorem finset_lcm_ne_zero {s : Finset ℕ} (hs : ∀ x ∈ s, x ≠ 0) :
    s.lcm id ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (hs a (Finset.mem_insert_self a s))
      (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

theorem lcmUpTo_ne_zero (N : ℕ) : lcmUpTo N ≠ 0 :=
  finset_lcm_ne_zero fun x hx => by
    have h1 := (Finset.mem_Icc.mp hx).1
    omega

theorem lcmUpTo_pos (N : ℕ) : 0 < lcmUpTo N :=
  Nat.pos_of_ne_zero (lcmUpTo_ne_zero N)

theorem dvd_lcmUpTo {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) : k ∣ lcmUpTo N :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)

theorem lcmUpTo_mono {M N : ℕ} (h : M ≤ N) : lcmUpTo M ∣ lcmUpTo N :=
  Finset.lcm_dvd fun _ hk =>
    dvd_lcmUpTo (Finset.mem_Icc.mp hk).1 (le_trans (Finset.mem_Icc.mp hk).2 h)

theorem lcmUpTo_le_of_le {M N : ℕ} (h : M ≤ N) : lcmUpTo M ≤ lcmUpTo N :=
  Nat.le_of_dvd (lcmUpTo_pos N) (lcmUpTo_mono h)

theorem lcmUpTo_succ (N : ℕ) : lcmUpTo (N + 1) = Nat.lcm (lcmUpTo N) (N + 1) := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun k hk => ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    rcases lt_or_eq_of_le hkN with hlt | rfl
    · exact dvd_trans (dvd_lcmUpTo hk1 (Nat.le_of_lt_succ hlt)) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _
  · exact Nat.lcm_dvd (lcmUpTo_mono (Nat.le_succ N)) (dvd_lcmUpTo (by omega) le_rfl)

private theorem finset_lcm_factorization_le {s : Finset ℕ} {p b : ℕ}
    (hs : ∀ x ∈ s, x ≠ 0) (hb : ∀ x ∈ s, x.factorization p ≤ b) :
    (s.lcm id).factorization p ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    have hs0 : s.lcm id ≠ 0 := finset_lcm_ne_zero fun x hx => hs x (Finset.mem_insert_of_mem hx)
    change (Nat.lcm a (s.lcm id)).factorization p ≤ b
    rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply]
    exact sup_le (hb a (Finset.mem_insert_self a s))
      (ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
          (fun x hx => hb x (Finset.mem_insert_of_mem hx)))

/-- Exact prime-power exponent in `lcmUpTo N`: `(lcmUpTo N).factorization p = Nat.log p N`. -/
theorem factorization_lcmUpTo (N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (lcmUpTo N).factorization p = Nat.log p N := by
  apply le_antisymm
  · refine finset_lcm_factorization_le
      (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega)
      (fun x hx => ?_)
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hxN⟩
    have hpow_dvd : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
    have hpow_le : p ^ (x.factorization p) ≤ N :=
      le_trans (Nat.le_of_dvd (by omega) hpow_dvd) hxN
    exact Nat.le_log_of_pow_le hp.one_lt hpow_le
  · rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hpow_pos : 1 ≤ p ^ (Nat.log p N) := Nat.one_le_pow _ _ hp.pos
      have hpow_le : p ^ (Nat.log p N) ≤ N := Nat.pow_log_le_self p hN0
      have hdvd : p ^ (Nat.log p N) ∣ lcmUpTo N := dvd_lcmUpTo hpow_pos hpow_le
      exact (hp.pow_dvd_iff_le_factorization (lcmUpTo_ne_zero N)).mp hdvd

private theorem nat_log_eq_sum_indicator {p N b : ℕ} (hp : Nat.Prime p) (hb : Nat.log p N < b) :
    Nat.log p N = ∑ k ∈ Finset.Ico 1 b, (if 1 ≤ N / p ^ k then 1 else 0) := by
  have hiff : ∀ k ∈ Finset.Ico 1 b, (1 ≤ N / p ^ k) ↔ k ≤ Nat.log p N := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    rw [Nat.le_div_iff_mul_le hpk_pos, one_mul]
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.log_zero_right]
      constructor
      · intro h; omega
      · intro h; omega
    · exact (Nat.le_log_iff_pow_le hp.one_lt hN0).symm
  rw [Finset.sum_congr rfl (fun k hk => if_congr (hiff k hk) rfl rfl)]
  rw [Finset.sum_boole]
  have hfilt : (Finset.Ico 1 b).filter (fun k => k ≤ Nat.log p N) =
      Finset.Ico 1 (Nat.log p N + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]
  simp

end LcmUpToBasics

/-!
## 2. Exact 5-Term Chebyshev-30 Divisibilities (`cheb30`)
-/

/-- Numerator `N! * ⌊N/30⌋!` of Chebyshev's 5-term factorial ratio. -/
def cheb30Num (N : ℕ) : ℕ :=
  N.factorial * (N / 30).factorial

/-- Denominator `⌊N/2⌋! * ⌊N/3⌋! * ⌊N/5⌋!` of Chebyshev's 5-term factorial ratio. -/
def cheb30Den (N : ℕ) : ℕ :=
  (N / 2).factorial * (N / 3).factorial * (N / 5).factorial

/-- Chebyshev's 5-term factorial ratio `N_{30}(N) = (N! * ⌊N/30⌋!) / (⌊N/2⌋! * ⌊N/3⌋! * ⌊N/5⌋!)`. -/
def cheb30 (N : ℕ) : ℕ :=
  cheb30Num N / cheb30Den N

section Chebyshev30Divisibility

private theorem chebS30_nonneg (y : ℕ) : y / 2 + y / 3 + y / 5 ≤ y + y / 30 := by
  omega

private theorem chebS30_le_indicator (y : ℕ) :
    y + y / 30 ≤ y / 2 + y / 3 + y / 5 + (if 1 ≤ y then 1 else 0) := by
  split_ifs <;> omega

private theorem chebS30_ge_indicators (y : ℕ) :
    (if 1 ≤ y then 1 else 0) + (if 7 ≤ y then 1 else 0) + (y / 2 + y / 3 + y / 5) ≤
      (y + y / 30) + (if 6 ≤ y then 1 else 0) + (if 10 ≤ y then 1 else 0) := by
  split_ifs <;> omega

private theorem factorization_factorial_eq_sum {p n b : ℕ} (hp : Nat.Prime p)
    (hb : Nat.log p n < b) :
    n.factorial.factorization p = ∑ k ∈ Finset.Ico 1 b, n / p ^ k := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Nat.factorization_def _ hp, multiplicity_factorial hb]

private theorem factorization_div_factorial_eq_sum {p N d b : ℕ} (hp : Nat.Prime p)
    (hb : Nat.log p N < b) :
    (N / d).factorial.factorization p = ∑ k ∈ Finset.Ico 1 b, (N / p ^ k) / d := by
  have hlog : Nat.log p (N / d) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self N d)) hb
  rw [factorization_factorial_eq_sum hp hlog]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d (p ^ k)]

private theorem factorization_lcmUpTo_div_eq_sum {p N d b : ℕ} (hp : Nat.Prime p)
    (hd : 0 < d) (hb : Nat.log p N < b) :
    (lcmUpTo (N / d)).factorization p = ∑ k ∈ Finset.Ico 1 b, (if d ≤ N / p ^ k then 1 else 0) := by
  have hlog : Nat.log p (N / d) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self N d)) hb
  rw [factorization_lcmUpTo (N / d) hp, nat_log_eq_sum_indicator hp hlog]
  apply Finset.sum_congr rfl
  intro k _
  have hiff : (1 ≤ (N / d) / p ^ k) ↔ d ≤ N / p ^ k := by
    rw [Nat.div_div_eq_div_mul, mul_comm d (p ^ k), ← Nat.div_div_eq_div_mul,
        Nat.le_div_iff_mul_le hd, one_mul]
  exact if_congr hiff rfl rfl

private theorem cheb30Num_ne_zero (N : ℕ) : cheb30Num N ≠ 0 := by
  unfold cheb30Num
  exact mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)

private theorem cheb30Den_ne_zero (N : ℕ) : cheb30Den N ≠ 0 := by
  unfold cheb30Den
  exact mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)

/-- `cheb30Den N ∣ cheb30Num N` for every `N : ℕ` (so `N_{30}(N)` is an exact integer). -/
theorem cheb30Den_dvd_cheb30Num (N : ℕ) : cheb30Den N ∣ cheb30Num N := by
  rw [← Nat.factorization_le_iff_dvd (cheb30Den_ne_zero N) (cheb30Num_ne_zero N)]
  intro p
  by_cases hp : Nat.Prime p
  · set b : ℕ := Nat.log p N + 1
    have hb : Nat.log p N < b := Nat.lt_succ_self _
    unfold cheb30Den cheb30Num
    rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    rw [factorization_factorial_eq_sum hp hb,
        factorization_div_factorial_eq_sum hp hb,
        factorization_div_factorial_eq_sum hp hb,
        factorization_div_factorial_eq_sum hp hb,
        factorization_div_factorial_eq_sum hp hb]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => chebS30_nonneg (N / p ^ k)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem cheb30_mul_den (N : ℕ) : cheb30 N * cheb30Den N = cheb30Num N :=
  Nat.div_mul_cancel (cheb30Den_dvd_cheb30Num N)

theorem cheb30_pos (N : ℕ) : 0 < cheb30 N := by
  have hmul := cheb30_mul_den N
  have hne : cheb30Num N ≠ 0 := cheb30Num_ne_zero N
  by_contra h0
  push Not at h0
  have hz : cheb30 N = 0 := Nat.le_zero.mp h0
  rw [hz, zero_mul] at hmul
  exact hne hmul.symm

/-- **Lower Chebyshev-30 Divisibility**: `cheb30 N ∣ lcmUpTo N` for every `N : ℕ`. -/
theorem cheb30_dvd_lcmUpTo (N : ℕ) : cheb30 N ∣ lcmUpTo N := by
  have hdvd_mul : cheb30Num N ∣ lcmUpTo N * cheb30Den N := by
    rw [← Nat.factorization_le_iff_dvd (cheb30Num_ne_zero N)
          (mul_ne_zero (lcmUpTo_ne_zero N) (cheb30Den_ne_zero N))]
    intro p
    by_cases hp : Nat.Prime p
    · set b : ℕ := Nat.log p N + 1
      have hb : Nat.log p N < b := Nat.lt_succ_self _
      rw [Nat.factorization_mul (lcmUpTo_ne_zero N) (cheb30Den_ne_zero N)]
      unfold cheb30Num cheb30Den
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
          Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
            (Nat.factorial_ne_zero _),
          Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      rw [factorization_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_lcmUpTo N hp, nat_log_eq_sum_indicator hp hb]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h := chebS30_le_indicator (N / p ^ k)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [← cheb30_mul_den N] at hdvd_mul
  exact (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (cheb30Den_ne_zero N))).mp hdvd_mul

/-- **Upper Chebyshev-30 Divisibility (5-Term with `(7, 10)` Pair)**:
`lcmUpTo N * lcmUpTo (N / 7) ∣ cheb30 N * lcmUpTo (N / 6) * lcmUpTo (N / 10)` for every `N : ℕ`. -/
theorem lcmUpTo_mul_dvd_cheb30_mul (N : ℕ) :
    lcmUpTo N * lcmUpTo (N / 7) ∣ cheb30 N * lcmUpTo (N / 6) * lcmUpTo (N / 10) := by
  have hdvd_mul :
      lcmUpTo N * lcmUpTo (N / 7) * cheb30Den N ∣
        cheb30Num N * lcmUpTo (N / 6) * lcmUpTo (N / 10) := by
    have hlhs_ne : lcmUpTo N * lcmUpTo (N / 7) * cheb30Den N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (lcmUpTo_ne_zero _) (lcmUpTo_ne_zero _)) (cheb30Den_ne_zero _)
    have hrhs_ne : cheb30Num N * lcmUpTo (N / 6) * lcmUpTo (N / 10) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (cheb30Num_ne_zero _) (lcmUpTo_ne_zero _)) (lcmUpTo_ne_zero _)
    rw [← Nat.factorization_le_iff_dvd hlhs_ne hrhs_ne]
    intro p
    by_cases hp : Nat.Prime p
    · set b : ℕ := Nat.log p N + 1
      have hb : Nat.log p N < b := Nat.lt_succ_self _
      rw [Nat.factorization_mul (mul_ne_zero (lcmUpTo_ne_zero _) (lcmUpTo_ne_zero _))
            (cheb30Den_ne_zero _),
          Nat.factorization_mul (lcmUpTo_ne_zero _) (lcmUpTo_ne_zero _),
          Nat.factorization_mul (mul_ne_zero (cheb30Num_ne_zero _) (lcmUpTo_ne_zero _))
            (lcmUpTo_ne_zero _),
          Nat.factorization_mul (cheb30Num_ne_zero _) (lcmUpTo_ne_zero _)]
      unfold cheb30Num cheb30Den
      rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
            (Nat.factorial_ne_zero _),
          Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
          Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      rw [factorization_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_div_factorial_eq_sum hp hb,
          factorization_lcmUpTo N hp, nat_log_eq_sum_indicator hp hb,
          factorization_lcmUpTo_div_eq_sum hp (by decide) hb,
          factorization_lcmUpTo_div_eq_sum hp (by decide) hb,
          factorization_lcmUpTo_div_eq_sum hp (by decide) hb]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h := chebS30_ge_indicators (N / p ^ k)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hrew : cheb30Num N * lcmUpTo (N / 6) * lcmUpTo (N / 10) =
      (cheb30 N * lcmUpTo (N / 6) * lcmUpTo (N / 10)) * cheb30Den N := by
    rw [← cheb30_mul_den N]; ring
  rw [hrew] at hdvd_mul
  exact (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (cheb30Den_ne_zero N))).mp hdvd_mul

theorem log_cheb30_le_log_lcmUpTo (N : ℕ) :
    Real.log (cheb30 N : ℝ) ≤ Real.log (lcmUpTo N : ℝ) := by
  apply Real.log_le_log (Nat.cast_pos.mpr (cheb30_pos N))
  exact_mod_cast Nat.le_of_dvd (lcmUpTo_pos N) (cheb30_dvd_lcmUpTo N)

theorem log_lcmUpTo_le_cheb30_rec (N : ℕ) :
    Real.log (lcmUpTo N : ℝ) + Real.log (lcmUpTo (N / 7) : ℝ) ≤
      Real.log (cheb30 N : ℝ) + Real.log (lcmUpTo (N / 6) : ℝ) + Real.log (lcmUpTo (N / 10) : ℝ) := by
  have h1 : lcmUpTo N * lcmUpTo (N / 7) ≤ cheb30 N * lcmUpTo (N / 6) * lcmUpTo (N / 10) :=
    Nat.le_of_dvd (mul_pos (mul_pos (cheb30_pos N) (lcmUpTo_pos _)) (lcmUpTo_pos _))
      (lcmUpTo_mul_dvd_cheb30_mul N)
  have h1r : ((lcmUpTo N : ℝ) * (lcmUpTo (N / 7) : ℝ)) ≤
      ((cheb30 N : ℝ) * (lcmUpTo (N / 6) : ℝ) * (lcmUpTo (N / 10) : ℝ)) := by
    exact_mod_cast h1
  have hlog := Real.log_le_log
    (mul_pos (Nat.cast_pos.mpr (lcmUpTo_pos N)) (Nat.cast_pos.mpr (lcmUpTo_pos _))) h1r
  rw [Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (lcmUpTo_pos N)))
        (ne_of_gt (Nat.cast_pos.mpr (lcmUpTo_pos _))),
      Real.log_mul (ne_of_gt (mul_pos (Nat.cast_pos.mpr (cheb30_pos N)) (Nat.cast_pos.mpr (lcmUpTo_pos _))))
        (ne_of_gt (Nat.cast_pos.mpr (lcmUpTo_pos _))),
      Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (cheb30_pos N)))
        (ne_of_gt (Nat.cast_pos.mpr (lcmUpTo_pos _)))] at hlog
  exact hlog

end Chebyshev30Divisibility

/-!
## 3. Robbins Upper Stirling Bound & Zero-`π` Analytic Chebyshev-30 Bounds
-/

/-- The Chebyshev-30 constant `A_{30} = (7/15) log 2 + (3/10) log 3 + (1/6) log 5`. -/
noncomputable def chebA30 : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

section AnalyticBounds

/-- **Robbins' Upper Stirling Bound**: for every `n ≥ 1`,
`log (n!) ≤ n log n - n + (1/2) log n + (1/2) log (2π) + 1 / (12 n)`. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 +
        Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  -- Step 1: telescope `log (stirlingSeq n) - log (stirlingSeq (n + m)) ≤ 1/(12 n)`.
  have htelesc : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) := by
    intro m
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ Finset.range m, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have hs := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
      have hnk1_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
      have hdiff : g k - g (k + 1) = 1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) := by
        dsimp only [g]
        push_cast
        field_simp [ne_of_gt hnk_pos, ne_of_gt hnk1_pos]
        ring
      rw [hdiff]
      simpa only [f, add_assoc] using hs
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    dsimp only [f, g] at hsum
    simp only [add_zero] at hsum
    have hgm_nn : 0 ≤ 1 / (12 * ((n + m : ℕ) : ℝ)) := by positivity
    linarith
  -- Step 2: take `m → ∞` using `Stirling.tendsto_stirlingSeq_sqrt_pi`.
  have hlim_seq :
      Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (n + m)) Filter.atTop
        (nhds (Real.sqrt Real.pi)) := by
    have hshift : Filter.Tendsto (fun m : ℕ => m + n) Filter.atTop Filter.atTop :=
      Filter.tendsto_add_atTop_nat n
    have hcomp := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift
    exact hcomp.congr fun m => by simp [add_comm]
  have hlim_log :
      Filter.Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq n) -
          Real.log (Stirling.stirlingSeq (n + m))) Filter.atTop
        (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub
      ((Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))).tendsto.comp hlim_seq)
  have hbound : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) :=
    le_of_tendsto hlim_log (Filter.Eventually.of_forall htelesc)
  -- Step 3: unfold `Stirling.log_stirlingSeq_formula n`.
  rw [Stirling.log_stirlingSeq_formula n, Real.log_sqrt (le_of_lt Real.pi_pos),
      Real.log_mul (by norm_num) (ne_of_gt hn_pos),
      Real.log_div (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hbound
  rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)]
  linarith

/-- Exact elementary lower bound `2 u + (2/3) u^3 ≤ log ((1 + u)/(1 - u))` for `0 ≤ u < 1`. -/
theorem atanh_log_lower {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + (2 / 3 : ℝ) * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - (2 * x + (2 / 3 : ℝ) * x ^ 3)
  let f' : ℝ → ℝ := fun x => 2 / (1 - x ^ 2) - (2 + 2 * x ^ 2)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (f' x) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) (ne_of_gt h1m)
    have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
        (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
      hdiv.log (ne_of_gt (div_pos h1p h1m))
    have hlog_simp : ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) =
        2 / (1 - x ^ 2) := by
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [h1p, h1m]
      field_simp [ne_of_gt h1p, ne_of_gt h1m, h1x2]
      ring
    rw [hlog_simp] at hlog
    have hpoly : HasDerivAt (fun t : ℝ => 2 * t + (2 / 3 : ℝ) * t ^ 3) (2 + 2 * x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) ((2 / 3 : ℝ) * (3 * x ^ 2)) x :=
        (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
      have hsum := h1.add h2
      convert hsum using 1; ring
    exact hlog.sub hpoly
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hu_pos hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hf'_nn : 0 ≤ f' c := by
    dsimp only [f']
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    rw [sub_nonneg, le_div_iff₀ h1c2]
    have hc4 : 0 ≤ c ^ 4 := by positivity
    nlinarith
  have hfz : f 0 = 0 := by dsimp only [f]; simp
  rw [hfz, sub_zero, sub_zero, eq_div_iff (ne_of_gt hu_pos)] at hslope
  have hfu : 0 ≤ f u := by nlinarith [hf'_nn, hu_pos, hslope]
  dsimp only [f] at hfu
  linarith

/-- Exact elementary upper bound `log ((1 + u)/(1 - u)) ≤ 2 u + (3/4) u^3` for `0 ≤ u ≤ 1/3`. -/
theorem atanh_log_upper {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + (3 / 4 : ℝ) * u ^ 3 := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  let f : ℝ → ℝ := fun x => (2 * x + (3 / 4 : ℝ) * x ^ 3) - Real.log ((1 + x) / (1 - x))
  let f' : ℝ → ℝ := fun x => (2 + (9 / 4 : ℝ) * x ^ 2) - 2 / (1 - x ^ 2)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (f' x) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) (ne_of_gt h1m)
    have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
        (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
      hdiv.log (ne_of_gt (div_pos h1p h1m))
    have hlog_simp : ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) =
        2 / (1 - x ^ 2) := by
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [h1p, h1m]
      field_simp [ne_of_gt h1p, ne_of_gt h1m, h1x2]
      ring
    rw [hlog_simp] at hlog
    have hpoly : HasDerivAt (fun t : ℝ => 2 * t + (3 / 4 : ℝ) * t ^ 3) (2 + (9 / 4 : ℝ) * x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * t ^ 3) ((3 / 4 : ℝ) * (3 * x ^ 2)) x :=
        (hasDerivAt_pow 3 x).const_mul (3 / 4 : ℝ)
      have hsum := h1.add h2
      convert hsum using 1; ring
    exact hpoly.sub hlog
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hu_pos hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hf'_nn : 0 ≤ f' c := by
    dsimp only [f']
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    rw [sub_nonneg, div_le_iff₀ h1c2]
    have hc2_le : 9 * c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hprod : 0 ≤ c ^ 2 * (1 - 9 * c ^ 2) := mul_nonneg (sq_nonneg c) (by linarith)
    linarith
  have hfz : f 0 = 0 := by dsimp only [f]; simp
  rw [hfz, sub_zero, sub_zero, eq_div_iff (ne_of_gt hu_pos)] at hslope
  have hfu : 0 ≤ f u := by nlinarith [hf'_nn, hu_pos, hslope]
  dsimp only [f] at hfu
  linarith

private theorem log_three_lt : Real.log 3 < (10987 / 10000 : ℝ) := by
  have h98 : Real.log (9 / 8 : ℝ) ≤ 2 * (1 / 17 : ℝ) + (3 / 4 : ℝ) * (1 / 17 : ℝ) ^ 3 := by
    have h := atanh_log_upper (u := 1 / 17) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog98 : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog98] at h98
  linarith [Real.log_two_lt_d9]

private theorem log_five_lt : Real.log 5 < (16096 / 10000 : ℝ) := by
  have h54 : Real.log (5 / 4 : ℝ) ≤ 2 * (1 / 9 : ℝ) + (3 / 4 : ℝ) * (1 / 9 : ℝ) ^ 3 := by
    have h := atanh_log_upper (u := 1 / 9) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog54] at h54
  linarith [Real.log_two_lt_d9]

private theorem log_seven_gt : (19458 / 10000 : ℝ) < Real.log 7 := by
  have h87 : Real.log (8 / 7 : ℝ) ≤ 2 * (1 / 15 : ℝ) + (3 / 4 : ℝ) * (1 / 15 : ℝ) ^ 3 := by
    have h := atanh_log_upper (u := 1 / 15) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog87 : Real.log (8 / 7 : ℝ) = 3 * Real.log 2 - Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog87] at h87
  linarith [Real.log_two_gt_d9]

private theorem chebA30_lt : chebA30 < (9214 / 10000 : ℝ) := by
  unfold chebA30
  linarith [Real.log_two_lt_d9, log_three_lt, log_five_lt]

private noncomputable def stirlingG (t : ℝ) : ℝ :=
  (t + 1 / 2) * Real.log t - t

private theorem hasDerivAt_stirlingG {t : ℝ} (ht : 0 < t) :
    HasDerivAt stirlingG (Real.log t + 1 / (2 * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 t := (hasDerivAt_id t).add_const (1 / 2 : ℝ)
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht)
  have hsub : HasDerivAt stirlingG (1 * Real.log t + (t + 1 / 2) * t⁻¹ - 1) t :=
    (h1.mul h2).sub (hasDerivAt_id t)
  convert hsub using 1
  field_simp [ne_of_gt ht]
  ring

private theorem stirlingG_deriv_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log a + 1 / (2 * a) ≤ Real.log b + 1 / (2 * b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  let g' : ℝ → ℝ := fun x => Real.log x + 1 / (2 * x)
  let g'' : ℝ → ℝ := fun x => 1 / x - 1 / (2 * x ^ 2)
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx_pos)
    have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) ((1 / 2 : ℝ) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv (ne_of_gt hx_pos)).const_mul (1 / 2 : ℝ)
    have hsum : HasDerivAt (fun t : ℝ => Real.log t + (1 / 2 : ℝ) * t⁻¹)
        (x⁻¹ + (1 / 2 : ℝ) * -(x ^ 2)⁻¹) x := h1.add h2
    have hsum' : HasDerivAt g' (x⁻¹ + (1 / 2 : ℝ) * -(x ^ 2)⁻¹) x := by
      have heq : (fun t : ℝ => Real.log t + (1 / 2 : ℝ) * t⁻¹) = g' := by
        funext t; dsimp only [g']; ring
      rwa [heq] at hsum
    convert hsum' using 1
    dsimp only [g'']
    field_simp [ne_of_gt hx_pos]
    ring
  have hcont : ContinuousOn g' (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope g' g'' hlt hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hg''_nn : 0 ≤ g'' c := by
    dsimp only [g'']
    have hc1 : 1 ≤ c := le_of_lt (lt_of_le_of_lt ha hc.1)
    have hc_pos : 0 < c := by linarith
    have hc2_pos : 0 < 2 * c ^ 2 := by positivity
    rw [sub_nonneg, div_le_div_iff₀ hc2_pos hc_pos]
    nlinarith
  rw [eq_div_iff (by linarith : b - a ≠ 0)] at hslope
  dsimp only [g'] at hslope
  nlinarith

private theorem stirlingG_diff_bounds {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * (Real.log a + 1 / (2 * a)) ≤ stirlingG b - stirlingG a ∧
      stirlingG b - stirlingG a ≤ (b - a) * (Real.log b + 1 / (2 * b)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn stirlingG (Set.Icc a b) :=
    fun x hx => (hasDerivAt_stirlingG (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope stirlingG (fun x => Real.log x + 1 / (2 * x)) hlt hcont
      (fun x hx => hasDerivAt_stirlingG (by linarith [hx.1]))
  have hlo := stirlingG_deriv_mono ha (le_of_lt hc.1)
  have hhi := stirlingG_deriv_mono (le_trans ha (le_of_lt hc.1)) (le_of_lt hc.2)
  rw [eq_div_iff (by linarith : b - a ≠ 0)] at hslope
  constructor <;> nlinarith

private theorem stirlingG_cheb30_exact {x : ℝ} (hx : 0 < x) :
    stirlingG x + stirlingG (x / 30) - stirlingG (x / 2) - stirlingG (x / 3) - stirlingG (x / 5) =
      chebA30 * x - (1 / 2 : ℝ) * Real.log x := by
  unfold stirlingG chebA30
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_div (ne_of_gt hx) (by norm_num),
      Real.log_div (ne_of_gt hx) (by norm_num),
      Real.log_div (ne_of_gt hx) (by norm_num),
      Real.log_div (ne_of_gt hx) (by norm_num), h30]
  ring

private theorem floor_shift_bounds (N d : ℕ) (hd : 0 < d) :
    0 ≤ (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ∧
      (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdm : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hdm_r : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdm
  have hrem_r : ((N % d : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have : (N % d : ℕ) + 1 ≤ d := Nat.mod_lt N hd
    have hcast : ((N % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have hr_eq : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) = ((N % d : ℕ) : ℝ) / (d : ℝ) := by
    field_simp [ne_of_gt hd_pos]
    linarith
  rw [hr_eq]
  exact ⟨by positivity, div_le_div_of_nonneg_right hrem_r (le_of_lt hd_pos)⟩

private theorem floor_shift_sum_bounds (N : ℕ) :
    0 ≤ ((N : ℝ) / 2 - ((N / 2 : ℕ) : ℝ)) + ((N : ℝ) / 3 - ((N / 3 : ℕ) : ℝ)) +
          ((N : ℝ) / 5 - ((N / 5 : ℕ) : ℝ)) - ((N : ℝ) / 30 - ((N / 30 : ℕ) : ℝ)) ∧
      ((N : ℝ) / 2 - ((N / 2 : ℕ) : ℝ)) + ((N : ℝ) / 3 - ((N / 3 : ℕ) : ℝ)) +
          ((N : ℝ) / 5 - ((N / 5 : ℕ) : ℝ)) - ((N : ℝ) / 30 - ((N / 30 : ℕ) : ℝ)) ≤ 1 := by
  have hlo : N / 2 + N / 3 + N / 5 ≤ N + N / 30 := chebS30_nonneg N
  have hhi : N + N / 30 ≤ N / 2 + N / 3 + N / 5 + 1 := by
    have := chebS30_le_indicator N
    split_ifs at this <;> omega
  have hlo_r : ((N / 2 : ℕ) : ℝ) + ((N / 3 : ℕ) : ℝ) + ((N / 5 : ℕ) : ℝ) ≤
      (N : ℝ) + ((N / 30 : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhi_r : (N : ℝ) + ((N / 30 : ℕ) : ℝ) ≤
      ((N / 2 : ℕ) : ℝ) + ((N / 3 : ℕ) : ℝ) + ((N / 5 : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  constructor <;> linarith

/-- **Analytic Upper Bound on `log (cheb30 N) + (1/2) log (2π)`** for all `N ≥ 210`
(zero `π` numerical bound and zero 30-residue case split!). -/
theorem log_cheb30_add_L0_le {N : ℕ} (hN : 210 ≤ N) :
    Real.log (cheb30 N : ℝ) + Real.log (2 * Real.pi) / 2 ≤
      chebA30 * (N : ℝ) + (1 / 2 : ℝ) * Real.log (N : ℝ) + (361 / 100 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : (210 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm2_ge : 1 ≤ N / 2 := by omega
  have hm3_ge : 1 ≤ N / 3 := by omega
  have hm5_ge : 1 ≤ N / 5 := by omega
  have hm30_ge : 7 ≤ N / 30 := by omega
  have hm30_r : (7 : ℝ) ≤ ((N / 30 : ℕ) : ℝ) := by exact_mod_cast hm30_ge
  -- Unfold `log (cheb30 N)` into the 5 factorial logs.
  have hcheb_eq : Real.log (cheb30 N : ℝ) =
      Real.log (N.factorial : ℝ) + Real.log ((N / 30).factorial : ℝ) -
        Real.log ((N / 2).factorial : ℝ) - Real.log ((N / 3).factorial : ℝ) -
        Real.log ((N / 5).factorial : ℝ) := by
    have hmul := cheb30_mul_den N
    have hmul_r : (cheb30 N : ℝ) * (((N / 2).factorial : ℝ) * ((N / 3).factorial : ℝ) *
        ((N / 5).factorial : ℝ)) = (N.factorial : ℝ) * ((N / 30).factorial : ℝ) := by
      unfold cheb30Num cheb30Den at hmul; exact_mod_cast hmul
    have hlog := congrArg Real.log hmul_r
    rw [Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (cheb30_pos N))) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    linarith
  -- Apply Robbins' Stirling upper bound to `N!, (N/30)!` and Mathlib's lower bound to `(N/2)!, (N/3)!, (N/5)!`.
  have hU_N := log_factorial_le_stirling (n := N) (by omega)
  have hU_30 := log_factorial_le_stirling (n := N / 30) (by omega)
  have hL_2 := Stirling.le_log_factorial_stirling (n := N / 2) (by omega)
  have hL_3 := Stirling.le_log_factorial_stirling (n := N / 3) (by omega)
  have hL_5 := Stirling.le_log_factorial_stirling (n := N / 5) (by omega)
  have hstirling :
      Real.log (cheb30 N : ℝ) + Real.log (2 * Real.pi) / 2 ≤
        stirlingG (N : ℝ) + stirlingG ((N / 30 : ℕ) : ℝ) -
          stirlingG ((N / 2 : ℕ) : ℝ) - stirlingG ((N / 3 : ℕ) : ℝ) -
          stirlingG ((N / 5 : ℕ) : ℝ) +
        1 / (12 * (N : ℝ)) + 1 / (12 * ((N / 30 : ℕ) : ℝ)) := by
    unfold stirlingG
    linarith
  -- Apply MVT to `stirlingG` at `d ∈ {2, 3, 5, 30}`.
  set r2 : ℝ := (N : ℝ) / 2 - ((N / 2 : ℕ) : ℝ) with hr2_def
  set r3 : ℝ := (N : ℝ) / 3 - ((N / 3 : ℕ) : ℝ) with hr3_def
  set r5 : ℝ := (N : ℝ) / 5 - ((N / 5 : ℕ) : ℝ) with hr5_def
  set r30 : ℝ := (N : ℝ) / 30 - ((N / 30 : ℕ) : ℝ) with hr30_def
  have hr2 : 0 ≤ r2 ∧ r2 ≤ 1 / 2 := by
    have h := floor_shift_bounds N 2 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr2_def], by linarith only [h.2, hr2_def]⟩
  have hr3 : 0 ≤ r3 ∧ r3 ≤ 2 / 3 := by
    have h := floor_shift_bounds N 3 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr3_def], by linarith only [h.2, hr3_def]⟩
  have hr5 : 0 ≤ r5 ∧ r5 ≤ 4 / 5 := by
    have h := floor_shift_bounds N 5 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr5_def], by linarith only [h.2, hr5_def]⟩
  have hr30 : 0 ≤ r30 ∧ r30 ≤ 29 / 30 := by
    have h := floor_shift_bounds N 30 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr30_def], by linarith only [h.2, hr30_def]⟩
  have hrsum : 0 ≤ r2 + r3 + r5 - r30 ∧ r2 + r3 + r5 - r30 ≤ 1 := floor_shift_sum_bounds N
  have hm2_r : (1 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hm2_ge
  have hm3_r : (1 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hm3_ge
  have hm5_r : (1 : ℝ) ≤ ((N / 5 : ℕ) : ℝ) := by exact_mod_cast hm5_ge
  have hd2 := (stirlingG_diff_bounds (a := ((N / 2 : ℕ) : ℝ)) (b := (N : ℝ) / 2) hm2_r
    (by linarith only [hr2.1, hr2_def])).2
  have hd3 := (stirlingG_diff_bounds (a := ((N / 3 : ℕ) : ℝ)) (b := (N : ℝ) / 3) hm3_r
    (by linarith only [hr3.1, hr3_def])).2
  have hd5 := (stirlingG_diff_bounds (a := ((N / 5 : ℕ) : ℝ)) (b := (N : ℝ) / 5) hm5_r
    (by linarith only [hr5.1, hr5_def])).2
  have hd30 := (stirlingG_diff_bounds (a := ((N / 30 : ℕ) : ℝ)) (b := (N : ℝ) / 30)
    (by linarith only [hm30_r]) (by linarith only [hr30.1, hr30_def])).1
  rw [← hr2_def] at hd2; rw [← hr3_def] at hd3; rw [← hr5_def] at hd5; rw [← hr30_def] at hd30
  have hexact := stirlingG_cheb30_exact hN_pos
  -- Bound each error piece cleanly.
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith only [hN_ge])
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlog30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hlog30_lt : Real.log 30 < (3402 / 1000 : ℝ) := by
    rw [hlog30_eq]; linarith only [Real.log_two_lt_d9, log_three_lt, log_five_lt]
  have hr30_log30 : r30 * Real.log 30 ≤ Real.log 30 := by
    have hlog30_nn : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
    nlinarith only [hr30.2, hlog30_nn]
  have hlog_ratio30 : Real.log ((N : ℝ) / 30) - Real.log ((N / 30 : ℕ) : ℝ) ≤ (1 / 7 : ℝ) := by
    have hm30_pos : (0 : ℝ) < ((N / 30 : ℕ) : ℝ) := by linarith only [hm30_r]
    rw [← Real.log_div (by positivity) (ne_of_gt hm30_pos)]
    have hle1 : Real.log (((N : ℝ) / 30) / ((N / 30 : ℕ) : ℝ)) ≤
        ((N : ℝ) / 30) / ((N / 30 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by positivity) hm30_pos)
    have hsub : ((N : ℝ) / 30) / ((N / 30 : ℕ) : ℝ) - 1 = r30 / ((N / 30 : ℕ) : ℝ) := by
      dsimp only [r30]; field_simp [ne_of_gt hm30_pos]
    have hdiv_le : r30 / ((N / 30 : ℕ) : ℝ) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ hm30_pos (by norm_num)]
      nlinarith only [hr30.2, hm30_r]
    linarith only [hle1, hsub, hdiv_le]
  have hterm_log :
      r2 * Real.log ((N : ℝ) / 2) + r3 * Real.log ((N : ℝ) / 3) +
        r5 * Real.log ((N : ℝ) / 5) - r30 * Real.log ((N / 30 : ℕ) : ℝ) ≤
      Real.log (N : ℝ) + Real.log 30 + (1 / 7 : ℝ) := by
    rw [Real.log_div (ne_of_gt hN_pos) (by norm_num),
        Real.log_div (ne_of_gt hN_pos) (by norm_num),
        Real.log_div (ne_of_gt hN_pos) (by norm_num)]
    have hlog_m30_rew :
        Real.log ((N / 30 : ℕ) : ℝ) =
          Real.log (N : ℝ) - Real.log 30 - (Real.log ((N : ℝ) / 30) - Real.log ((N / 30 : ℕ) : ℝ)) := by
      rw [Real.log_div (ne_of_gt hN_pos) (by norm_num)]; ring
    rw [hlog_m30_rew]
    have h1 : (r2 + r3 + r5 - r30) * Real.log (N : ℝ) ≤ Real.log (N : ℝ) := by
      nlinarith only [hrsum.2, hlogN_nn]
    have h2 : r30 * (Real.log ((N : ℝ) / 30) - Real.log ((N / 30 : ℕ) : ℝ)) ≤ 1 / 7 := by
      have hrat_nn : 0 ≤ Real.log ((N : ℝ) / 30) - Real.log ((N / 30 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by linarith only [hm30_r]) (by linarith only [hr30.1, hr30_def]))
      nlinarith only [hr30.1, hr30.2, hrat_nn, hlog_ratio30]
    have h3 : 0 ≤ r2 * Real.log 2 + r3 * Real.log 3 + r5 * Real.log 5 := by
      nlinarith only [hr2.1, hr3.1, hr5.1, hlog2_nn, hlog3_nn, hlog5_nn]
    have hexp :
        r2 * (Real.log (N : ℝ) - Real.log 2) + r3 * (Real.log (N : ℝ) - Real.log 3) +
          r5 * (Real.log (N : ℝ) - Real.log 5) -
          r30 * (Real.log (N : ℝ) - Real.log 30 - (Real.log ((N : ℝ) / 30) - Real.log ((N / 30 : ℕ) : ℝ))) =
        (r2 + r3 + r5 - r30) * Real.log (N : ℝ) + r30 * Real.log 30 +
          r30 * (Real.log ((N : ℝ) / 30) - Real.log ((N / 30 : ℕ) : ℝ)) -
          (r2 * Real.log 2 + r3 * Real.log 3 + r5 * Real.log 5) := by ring
    linarith only [hexp, h1, h2, h3, hr30_log30]
  have hterm_inv :
      r2 * (1 / (2 * ((N : ℝ) / 2))) + r3 * (1 / (2 * ((N : ℝ) / 3))) +
        r5 * (1 / (2 * ((N : ℝ) / 5))) - r30 * (1 / (2 * ((N / 30 : ℕ) : ℝ))) +
        1 / (12 * (N : ℝ)) + 1 / (12 * ((N / 30 : ℕ) : ℝ)) ≤ (4 / 100 : ℝ) := by
    have hN_inv : 1 / (N : ℝ) ≤ 1 / 210 := one_div_le_one_div_of_le (by norm_num) hN_ge
    have h1 : r2 * (1 / (2 * ((N : ℝ) / 2))) ≤ 1 / (2 * (210 : ℝ)) := by
      have : 1 / (2 * ((N : ℝ) / 2)) = 1 / (N : ℝ) := by field_simp [ne_of_gt hN_pos]
      rw [this]; nlinarith only [hr2.1, hr2.2, hN_inv]
    have h2 : r3 * (1 / (2 * ((N : ℝ) / 3))) ≤ 1 / (210 : ℝ) := by
      have : 1 / (2 * ((N : ℝ) / 3)) = (3 / 2 : ℝ) * (1 / (N : ℝ)) := by
        field_simp [ne_of_gt hN_pos]
      rw [this]; nlinarith only [hr3.1, hr3.2, hN_inv]
    have h3 : r5 * (1 / (2 * ((N : ℝ) / 5))) ≤ 2 / (210 : ℝ) := by
      have : 1 / (2 * ((N : ℝ) / 5)) = (5 / 2 : ℝ) * (1 / (N : ℝ)) := by
        field_simp [ne_of_gt hN_pos]
      rw [this]; nlinarith only [hr5.1, hr5.2, hN_inv]
    have h4 : 0 ≤ r30 * (1 / (2 * ((N / 30 : ℕ) : ℝ))) :=
      mul_nonneg hr30.1 (by positivity)
    have h5 : 1 / (12 * (N : ℝ)) ≤ 1 / (12 * (210 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hN_ge])
    have h6 : 1 / (12 * ((N / 30 : ℕ) : ℝ)) ≤ 1 / (12 * (7 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hm30_r])
    linarith only [h1, h2, h3, h4, h5, h6]
  have hd_comb :
      stirlingG (N : ℝ) + stirlingG ((N / 30 : ℕ) : ℝ) -
        stirlingG ((N / 2 : ℕ) : ℝ) - stirlingG ((N / 3 : ℕ) : ℝ) -
        stirlingG ((N / 5 : ℕ) : ℝ) ≤
      (chebA30 * (N : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ)) +
        (r2 * (Real.log ((N : ℝ) / 2) + 1 / (2 * ((N : ℝ) / 2))) +
         r3 * (Real.log ((N : ℝ) / 3) + 1 / (2 * ((N : ℝ) / 3))) +
         r5 * (Real.log ((N : ℝ) / 5) + 1 / (2 * ((N : ℝ) / 5))) -
         r30 * (Real.log ((N / 30 : ℕ) : ℝ) + 1 / (2 * ((N / 30 : ℕ) : ℝ)))) := by
    linarith only [hd2, hd3, hd5, hd30, hexact]
  have hmul_expand :
      r2 * (Real.log ((N : ℝ) / 2) + 1 / (2 * ((N : ℝ) / 2))) +
        r3 * (Real.log ((N : ℝ) / 3) + 1 / (2 * ((N : ℝ) / 3))) +
        r5 * (Real.log ((N : ℝ) / 5) + 1 / (2 * ((N : ℝ) / 5))) -
        r30 * (Real.log ((N / 30 : ℕ) : ℝ) + 1 / (2 * ((N / 30 : ℕ) : ℝ))) =
      (r2 * Real.log ((N : ℝ) / 2) + r3 * Real.log ((N : ℝ) / 3) +
        r5 * Real.log ((N : ℝ) / 5) - r30 * Real.log ((N / 30 : ℕ) : ℝ)) +
      (r2 * (1 / (2 * ((N : ℝ) / 2))) + r3 * (1 / (2 * ((N : ℝ) / 3))) +
        r5 * (1 / (2 * ((N : ℝ) / 5))) - r30 * (1 / (2 * ((N / 30 : ℕ) : ℝ)))) := by ring
  linarith only [hstirling, hd_comb, hmul_expand, hterm_log, hterm_inv, hlog30_lt]

/-- **Analytic Lower Bound on `log (cheb30 M) + (1/2) log (2π)`** for all `M ≥ 60`
(zero `π` numerical bound and zero 30-residue case split!). -/
theorem log_cheb30_add_L0_ge {M : ℕ} (hM : 60 ≤ M) :
    chebA30 * (M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ) - (277 / 100 : ℝ) ≤
      Real.log (cheb30 M : ℝ) + Real.log (2 * Real.pi) / 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge : (60 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hm2_ge : 30 ≤ M / 2 := by omega
  have hm3_ge : 20 ≤ M / 3 := by omega
  have hm5_ge : 12 ≤ M / 5 := by omega
  have hm30_ge : 2 ≤ M / 30 := by omega
  have hm2_r : (30 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hm2_ge
  have hm3_r : (20 : ℝ) ≤ ((M / 3 : ℕ) : ℝ) := by exact_mod_cast hm3_ge
  have hm5_r : (12 : ℝ) ≤ ((M / 5 : ℕ) : ℝ) := by exact_mod_cast hm5_ge
  have hm30_r : (2 : ℝ) ≤ ((M / 30 : ℕ) : ℝ) := by exact_mod_cast hm30_ge
  have hcheb_eq : Real.log (cheb30 M : ℝ) =
      Real.log (M.factorial : ℝ) + Real.log ((M / 30).factorial : ℝ) -
        Real.log ((M / 2).factorial : ℝ) - Real.log ((M / 3).factorial : ℝ) -
        Real.log ((M / 5).factorial : ℝ) := by
    have hmul := cheb30_mul_den M
    have hmul_r : (cheb30 M : ℝ) * (((M / 2).factorial : ℝ) * ((M / 3).factorial : ℝ) *
        ((M / 5).factorial : ℝ)) = (M.factorial : ℝ) * ((M / 30).factorial : ℝ) := by
      unfold cheb30Num cheb30Den at hmul; exact_mod_cast hmul
    have hlog := congrArg Real.log hmul_r
    rw [Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (cheb30_pos M))) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    linarith
  have hL_M := Stirling.le_log_factorial_stirling (n := M) (by omega)
  have hL_30 := Stirling.le_log_factorial_stirling (n := M / 30) (by omega)
  have hU_2 := log_factorial_le_stirling (n := M / 2) (by omega)
  have hU_3 := log_factorial_le_stirling (n := M / 3) (by omega)
  have hU_5 := log_factorial_le_stirling (n := M / 5) (by omega)
  have hstirling :
      stirlingG (M : ℝ) + stirlingG ((M / 30 : ℕ) : ℝ) -
          stirlingG ((M / 2 : ℕ) : ℝ) - stirlingG ((M / 3 : ℕ) : ℝ) -
          stirlingG ((M / 5 : ℕ) : ℝ) -
        1 / (12 * ((M / 2 : ℕ) : ℝ)) - 1 / (12 * ((M / 3 : ℕ) : ℝ)) -
        1 / (12 * ((M / 5 : ℕ) : ℝ)) ≤
      Real.log (cheb30 M : ℝ) + Real.log (2 * Real.pi) / 2 := by
    unfold stirlingG
    linarith
  set r2 : ℝ := (M : ℝ) / 2 - ((M / 2 : ℕ) : ℝ) with hr2_def
  set r3 : ℝ := (M : ℝ) / 3 - ((M / 3 : ℕ) : ℝ) with hr3_def
  set r5 : ℝ := (M : ℝ) / 5 - ((M / 5 : ℕ) : ℝ) with hr5_def
  set r30 : ℝ := (M : ℝ) / 30 - ((M / 30 : ℕ) : ℝ) with hr30_def
  have hr2 : 0 ≤ r2 ∧ r2 ≤ 1 / 2 := by
    have h := floor_shift_bounds M 2 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr2_def], by linarith only [h.2, hr2_def]⟩
  have hr3 : 0 ≤ r3 ∧ r3 ≤ 2 / 3 := by
    have h := floor_shift_bounds M 3 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr3_def], by linarith only [h.2, hr3_def]⟩
  have hr5 : 0 ≤ r5 ∧ r5 ≤ 4 / 5 := by
    have h := floor_shift_bounds M 5 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr5_def], by linarith only [h.2, hr5_def]⟩
  have hr30 : 0 ≤ r30 ∧ r30 ≤ 29 / 30 := by
    have h := floor_shift_bounds M 30 (by decide); norm_num at h
    exact ⟨by linarith only [h.1, hr30_def], by linarith only [h.2, hr30_def]⟩
  have hrsum : 0 ≤ r2 + r3 + r5 - r30 ∧ r2 + r3 + r5 - r30 ≤ 1 := floor_shift_sum_bounds M
  have hd2 := (stirlingG_diff_bounds (a := ((M / 2 : ℕ) : ℝ)) (b := (M : ℝ) / 2)
    (by linarith only [hm2_r]) (by linarith only [hr2.1, hr2_def])).1
  have hd3 := (stirlingG_diff_bounds (a := ((M / 3 : ℕ) : ℝ)) (b := (M : ℝ) / 3)
    (by linarith only [hm3_r]) (by linarith only [hr3.1, hr3_def])).1
  have hd5 := (stirlingG_diff_bounds (a := ((M / 5 : ℕ) : ℝ)) (b := (M : ℝ) / 5)
    (by linarith only [hm5_r]) (by linarith only [hr5.1, hr5_def])).1
  have hd30 := (stirlingG_diff_bounds (a := ((M / 30 : ℕ) : ℝ)) (b := (M : ℝ) / 30)
    (by linarith only [hm30_r]) (by linarith only [hr30.1, hr30_def])).2
  rw [← hr2_def] at hd2; rw [← hr3_def] at hd3; rw [← hr5_def] at hd5; rw [← hr30_def] at hd30
  have hexact := stirlingG_cheb30_exact hM_pos
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith only [hM_ge])
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlog30_nn : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  -- Helper: `log (M/d) - log (M/d : ℕ) ≤ r_d / (M/d : ℕ)`.
  have hlog_gap : ∀ (d : ℕ) (hd : 0 < d) (hm_pos : 0 < ((M / d : ℕ) : ℝ)),
      Real.log ((M : ℝ) / (d : ℝ)) - Real.log ((M / d : ℕ) : ℝ) ≤
        ((M : ℝ) / (d : ℝ) - ((M / d : ℕ) : ℝ)) / ((M / d : ℕ) : ℝ) := by
    intro d hd hm_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [← Real.log_div (by positivity) (ne_of_gt hm_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hM_pos hd_pos) hm_pos)
    have h2 : ((M : ℝ) / (d : ℝ)) / ((M / d : ℕ) : ℝ) - 1 =
        ((M : ℝ) / (d : ℝ) - ((M / d : ℕ) : ℝ)) / ((M / d : ℕ) : ℝ) := by
      field_simp [ne_of_gt hm_pos]
    linarith only [h1, h2]
  have hgap2 : Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ) ≤ (1 / 60 : ℝ) := by
    have h1 := hlog_gap 2 (by decide) (by linarith only [hm2_r])
    norm_num at h1
    have h2 : r2 / ((M / 2 : ℕ) : ℝ) ≤ 1 / 60 := by
      rw [div_le_div_iff₀ (by linarith only [hm2_r]) (by norm_num)]
      nlinarith only [hr2.2, hm2_r]
    linarith only [h1, h2]
  have hgap3 : Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ) ≤ (1 / 30 : ℝ) := by
    have h1 := hlog_gap 3 (by decide) (by linarith only [hm3_r])
    norm_num at h1
    have h2 : r3 / ((M / 3 : ℕ) : ℝ) ≤ 1 / 30 := by
      rw [div_le_div_iff₀ (by linarith only [hm3_r]) (by norm_num)]
      nlinarith only [hr3.2, hm3_r]
    linarith only [h1, h2]
  have hgap5 : Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ) ≤ (1 / 15 : ℝ) := by
    have h1 := hlog_gap 5 (by decide) (by linarith only [hm5_r])
    norm_num at h1
    have h2 : r5 / ((M / 5 : ℕ) : ℝ) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ (by linarith only [hm5_r]) (by norm_num)]
      nlinarith only [hr5.2, hm5_r]
    linarith only [h1, h2]
  have hterm_log :
      -(237 / 100 : ℝ) - (1 / 10 : ℝ) ≤
        r2 * Real.log ((M / 2 : ℕ) : ℝ) + r3 * Real.log ((M / 3 : ℕ) : ℝ) +
          r5 * Real.log ((M / 5 : ℕ) : ℝ) - r30 * Real.log ((M : ℝ) / 30) := by
    have hr2_rew : Real.log ((M / 2 : ℕ) : ℝ) =
        Real.log (M : ℝ) - Real.log 2 - (Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ)) := by
      rw [Real.log_div (ne_of_gt hM_pos) (by norm_num)]; ring
    have hr3_rew : Real.log ((M / 3 : ℕ) : ℝ) =
        Real.log (M : ℝ) - Real.log 3 - (Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ)) := by
      rw [Real.log_div (ne_of_gt hM_pos) (by norm_num)]; ring
    have hr5_rew : Real.log ((M / 5 : ℕ) : ℝ) =
        Real.log (M : ℝ) - Real.log 5 - (Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ)) := by
      rw [Real.log_div (ne_of_gt hM_pos) (by norm_num)]; ring
    have hr30_rew : Real.log ((M : ℝ) / 30) = Real.log (M : ℝ) - Real.log 30 :=
      Real.log_div (ne_of_gt hM_pos) (by norm_num)
    rw [hr2_rew, hr3_rew, hr5_rew, hr30_rew]
    have h1 : 0 ≤ (r2 + r3 + r5 - r30) * Real.log (M : ℝ) := mul_nonneg hrsum.1 hlogM_nn
    have h2 : 0 ≤ r30 * Real.log 30 := mul_nonneg hr30.1 hlog30_nn
    have h3 : r2 * Real.log 2 + r3 * Real.log 3 + r5 * Real.log 5 ≤ (237 / 100 : ℝ) := by
      have ha : r2 * Real.log 2 ≤ (1 / 2) * Real.log 2 := by nlinarith only [hr2.2, hlog2_nn]
      have hb : r3 * Real.log 3 ≤ (2 / 3) * Real.log 3 := by nlinarith only [hr3.2, hlog3_nn]
      have hc : r5 * Real.log 5 ≤ (4 / 5) * Real.log 5 := by nlinarith only [hr5.2, hlog5_nn]
      linarith only [ha, hb, hc, Real.log_two_lt_d9, log_three_lt, log_five_lt]
    have h4 :
        r2 * (Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ)) +
          r3 * (Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ)) +
          r5 * (Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ)) ≤ (1 / 10 : ℝ) := by
      have ha : r2 * (Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ)) ≤ (1 / 2) * (1 / 60) := by
        have hnn : 0 ≤ Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log (by linarith only [hm2_r]) (by linarith only [hr2.1, hr2_def]))
        nlinarith only [hr2.1, hr2.2, hnn, hgap2]
      have hb : r3 * (Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ)) ≤ (2 / 3) * (1 / 30) := by
        have hnn : 0 ≤ Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log (by linarith only [hm3_r]) (by linarith only [hr3.1, hr3_def]))
        nlinarith only [hr3.1, hr3.2, hnn, hgap3]
      have hc : r5 * (Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ)) ≤ (4 / 5) * (1 / 15) := by
        have hnn : 0 ≤ Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log (by linarith only [hm5_r]) (by linarith only [hr5.1, hr5_def]))
        nlinarith only [hr5.1, hr5.2, hnn, hgap5]
      linarith only [ha, hb, hc]
    have hexp :
        r2 * (Real.log (M : ℝ) - Real.log 2 - (Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ))) +
          r3 * (Real.log (M : ℝ) - Real.log 3 - (Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ))) +
          r5 * (Real.log (M : ℝ) - Real.log 5 - (Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ))) -
          r30 * (Real.log (M : ℝ) - Real.log 30) =
        (r2 + r3 + r5 - r30) * Real.log (M : ℝ) + r30 * Real.log 30 -
          (r2 * Real.log 2 + r3 * Real.log 3 + r5 * Real.log 5) -
          (r2 * (Real.log ((M : ℝ) / 2) - Real.log ((M / 2 : ℕ) : ℝ)) +
           r3 * (Real.log ((M : ℝ) / 3) - Real.log ((M / 3 : ℕ) : ℝ)) +
           r5 * (Real.log ((M : ℝ) / 5) - Real.log ((M / 5 : ℕ) : ℝ))) := by ring
    linarith only [hexp, h1, h2, h3, h4]
  have hterm_inv :
      -(30 / 100 : ℝ) ≤
        r2 * (1 / (2 * ((M / 2 : ℕ) : ℝ))) + r3 * (1 / (2 * ((M / 3 : ℕ) : ℝ))) +
          r5 * (1 / (2 * ((M / 5 : ℕ) : ℝ))) - r30 * (1 / (2 * ((M : ℝ) / 30))) -
          1 / (12 * ((M / 2 : ℕ) : ℝ)) - 1 / (12 * ((M / 3 : ℕ) : ℝ)) -
          1 / (12 * ((M / 5 : ℕ) : ℝ)) := by
    have hnn2 : 0 ≤ r2 * (1 / (2 * ((M / 2 : ℕ) : ℝ))) := mul_nonneg hr2.1 (by positivity)
    have hnn3 : 0 ≤ r3 * (1 / (2 * ((M / 3 : ℕ) : ℝ))) := mul_nonneg hr3.1 (by positivity)
    have hnn5 : 0 ≤ r5 * (1 / (2 * ((M / 5 : ℕ) : ℝ))) := mul_nonneg hr5.1 (by positivity)
    have h30 : r30 * (1 / (2 * ((M : ℝ) / 30))) ≤ 1 / 4 := by
      have : 1 / (2 * ((M : ℝ) / 30)) = 15 / (M : ℝ) := by field_simp [ne_of_gt hM_pos]; ring
      rw [this]
      have h15 : 15 / (M : ℝ) ≤ 15 / 60 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_ge
      nlinarith only [hr30.1, hr30.2, h15]
    have hs2 : 1 / (12 * ((M / 2 : ℕ) : ℝ)) ≤ 1 / (12 * (30 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hm2_r])
    have hs3 : 1 / (12 * ((M / 3 : ℕ) : ℝ)) ≤ 1 / (12 * (20 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hm3_r])
    have hs5 : 1 / (12 * ((M / 5 : ℕ) : ℝ)) ≤ 1 / (12 * (12 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hm5_r])
    linarith only [hnn2, hnn3, hnn5, h30, hs2, hs3, hs5]
  have hd_comb :
      (chebA30 * (M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ)) +
        (r2 * (Real.log ((M / 2 : ℕ) : ℝ) + 1 / (2 * ((M / 2 : ℕ) : ℝ))) +
         r3 * (Real.log ((M / 3 : ℕ) : ℝ) + 1 / (2 * ((M / 3 : ℕ) : ℝ))) +
         r5 * (Real.log ((M / 5 : ℕ) : ℝ) + 1 / (2 * ((M / 5 : ℕ) : ℝ))) -
         r30 * (Real.log ((M : ℝ) / 30) + 1 / (2 * ((M : ℝ) / 30)))) ≤
      stirlingG (M : ℝ) + stirlingG ((M / 30 : ℕ) : ℝ) -
        stirlingG ((M / 2 : ℕ) : ℝ) - stirlingG ((M / 3 : ℕ) : ℝ) -
        stirlingG ((M / 5 : ℕ) : ℝ) := by
    linarith only [hd2, hd3, hd5, hd30, hexact]
  have hmul_expand :
      r2 * (Real.log ((M / 2 : ℕ) : ℝ) + 1 / (2 * ((M / 2 : ℕ) : ℝ))) +
        r3 * (Real.log ((M / 3 : ℕ) : ℝ) + 1 / (2 * ((M / 3 : ℕ) : ℝ))) +
        r5 * (Real.log ((M / 5 : ℕ) : ℝ) + 1 / (2 * ((M / 5 : ℕ) : ℝ))) -
        r30 * (Real.log ((M : ℝ) / 30) + 1 / (2 * ((M : ℝ) / 30))) =
      (r2 * Real.log ((M / 2 : ℕ) : ℝ) + r3 * Real.log ((M / 3 : ℕ) : ℝ) +
        r5 * Real.log ((M / 5 : ℕ) : ℝ) - r30 * Real.log ((M : ℝ) / 30)) +
      (r2 * (1 / (2 * ((M / 2 : ℕ) : ℝ))) + r3 * (1 / (2 * ((M / 3 : ℕ) : ℝ))) +
        r5 * (1 / (2 * ((M / 5 : ℕ) : ℝ))) - r30 * (1 / (2 * ((M : ℝ) / 30)))) := by ring
  linarith only [hstirling, hd_comb, hmul_expand, hterm_log, hterm_inv]

end AnalyticBounds

/-!
## 4. Pure-Kernel `rfl` Finite Base Verification on `[1, 8191]`
-/

section FiniteBaseVerification

private def chebStripPow (d : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if r % d == 0 then chebStripPow d fuel (r / d) else r

private def chebFindSmallDiv (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => m
  | fuel + 1, d =>
      if d * d > m then m
      else if m % d == 0 then d
      else chebFindSmallDiv m fuel (d + 2)

private def chebStepFactorWithDiv (m d : ℕ) : ℕ :=
  if d < 2 || m ≤ d || m % d != 0 then m
  else
    let r := chebStripPow d 14 m
    if r == 1 then d
    else if Nat.gcd d r == 1 then 1
    else m

private def chebStepFactor (m : ℕ) : ℕ :=
  if m ≤ 1 then 1
  else if m % 2 == 0 then chebStepFactorWithDiv m 2
  else if m % 3 == 0 then chebStepFactorWithDiv m 3
  else if m % 5 == 0 then chebStepFactorWithDiv m 5
  else chebStepFactorWithDiv m (chebFindSmallDiv m 45 7)

private def chebFloorLog2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + chebFloorLog2Aux fuel (n / 2)

private def chebLogBoundScaled (p : ℕ) : ℕ :=
  if p ≤ 1 then 0
  else
    let b := chebFloorLog2Aux 15 p
    let a := 2 ^ b
    if p < 2 * a then
      let num := p - a
      let den := p + a
      b * 6932 + (20000 * num) / den + (7500 * num * num * num) / (den * den * den) + 2
    else
      10000 * p

private def chebStepAdd (n : ℕ) : ℕ :=
  let sf := chebStepFactor n
  if sf ≤ 1 then 0 else chebLogBoundScaled sf

private def chebCheckTree : ℕ → ℕ → ℕ → Option ℕ
  | 0, n, acc =>
      let acc' := acc + chebStepAdd n
      if acc' ≤ 10800 * n then some acc' else none
  | d + 1, lo, acc =>
      match chebCheckTree d lo acc with
      | none => none
      | some mid => chebCheckTree d (lo + 2 ^ d) mid

private theorem chebStripPow_spec (d : ℕ) (fuel r : ℕ) :
    ∃ k : ℕ, d ^ k * chebStripPow d fuel r = r := by
  induction fuel generalizing r with
  | zero => exact ⟨0, by simp [chebStripPow]⟩
  | succ fuel ih =>
    unfold chebStripPow
    by_cases h : r % d == 0
    · simp only [h, ↓reduceIte]
      have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      obtain ⟨k, hk⟩ := ih (r / d)
      refine ⟨k + 1, ?_⟩
      calc d ^ (k + 1) * chebStripPow d fuel (r / d)
          = d * (d ^ k * chebStripPow d fuel (r / d)) := by rw [pow_succ']; ring
        _ = d * (r / d) := by rw [hk]
        _ = r := Nat.mul_div_cancel' hdvd
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, by simp⟩

private theorem chebStripPow_pos_exp {d fuel m : ℕ} (hfuel : 1 ≤ fuel) (hdvd : d ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ d ^ k * chebStripPow d fuel m = m := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    unfold chebStripPow
    have hbeq : (m % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
    simp only [hbeq, ↓reduceIte]
    obtain ⟨k, hk⟩ := chebStripPow_spec d fuel (m / d)
    refine ⟨k + 1, by omega, ?_⟩
    calc d ^ (k + 1) * chebStripPow d fuel (m / d)
        = d * (d ^ k * chebStripPow d fuel (m / d)) := by rw [pow_succ']; ring
      _ = d * (m / d) := by rw [hk]
      _ = m := Nat.mul_div_cancel' hdvd

private theorem lcmUpTo_dvd_stepFactorWithDiv_mul {m d : ℕ} (hm : 2 ≤ m) :
    lcmUpTo m ∣ chebStepFactorWithDiv m d * lcmUpTo (m - 1) := by
  have hm_succ : m = (m - 1) + 1 := by omega
  have hlcm_eq : lcmUpTo m = Nat.lcm (lcmUpTo (m - 1)) m := by
    conv_lhs => rw [hm_succ]
    rw [lcmUpTo_succ, ← hm_succ]
  have htriv : lcmUpTo m ∣ m * lcmUpTo (m - 1) := by
    rw [hlcm_eq]
    exact Nat.lcm_dvd (dvd_mul_left _ _) (dvd_mul_right _ _)
  unfold chebStepFactorWithDiv
  by_cases hcond : (d < 2 || m ≤ d || m % d != 0) = true
  · simp only [hcond, ↓reduceIte]; exact htriv
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hd2 : 2 ≤ d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_le,
        not_not] at hcond
      exact hcond.1.1
    have hdm : d < m := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_le,
        not_not] at hcond
      exact hcond.1.2
    have hmod : m % d = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_le,
        not_not] at hcond
      exact hcond.2
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    set r := chebStripPow d 14 m with hr_def
    obtain ⟨k, hk1, hkr⟩ := chebStripPow_pos_exp (d := d) (fuel := 14) (m := m) (by decide) hdvd
    rw [← hr_def] at hkr
    by_cases hr1 : (r == 1) = true
    · simp only [hr1, ↓reduceIte]
      have hr_eq : r = 1 := beq_iff_eq.mp hr1
      rw [hr_eq, mul_one] at hkr
      have hpow_pos : 1 ≤ d ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      have hpow_mul : d * d ^ (k - 1) = m := by
        rw [← pow_succ', show k - 1 + 1 = k by omega, hkr]
      have hpow_le : d ^ (k - 1) ≤ m - 1 := by
        have : d ^ (k - 1) < m := by nlinarith
        omega
      have hprev_dvd : d ^ (k - 1) ∣ lcmUpTo (m - 1) := dvd_lcmUpTo hpow_pos hpow_le
      have hm_dvd : m ∣ d * lcmUpTo (m - 1) := by
        conv_lhs => rw [← hpow_mul]
        exact Nat.mul_dvd_mul_left d hprev_dvd
      rw [hlcm_eq]
      exact Nat.lcm_dvd (dvd_mul_left _ _) hm_dvd
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
      have hr_ne1 : r ≠ 1 := fun h => hr1 (beq_iff_eq.mpr h)
      have hr_ne0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hkr; omega
      have hr2 : 2 ≤ r := by omega
      by_cases hgcd : (Nat.gcd d r == 1) = true
      · simp only [hgcd, ↓reduceIte, one_mul]
        have hcop : Nat.Coprime d r := beq_iff_eq.mp hgcd
        have hcop_pow : Nat.Coprime (d ^ k) r := hcop.pow_left k
        have hdk2 : 2 ≤ d ^ k := by
          calc 2 ≤ d := hd2
            _ = d ^ 1 := (pow_one d).symm
            _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hk1
        have hdk_lt : d ^ k < m := by nlinarith
        have hr_lt : r < m := by nlinarith
        have hdk_dvd : d ^ k ∣ lcmUpTo (m - 1) := dvd_lcmUpTo (by omega) (by omega)
        have hr_dvd : r ∣ lcmUpTo (m - 1) := dvd_lcmUpTo (by omega) (by omega)
        have hm_dvd : m ∣ lcmUpTo (m - 1) := by
          conv_lhs => rw [← hkr]
          exact hcop_pow.mul_dvd_of_dvd_of_dvd hdk_dvd hr_dvd
        rw [hlcm_eq]
        exact Nat.lcm_dvd dvd_rfl hm_dvd
      · simp only [hgcd, Bool.false_eq_true, ↓reduceIte]
        exact htriv

private theorem lcmUpTo_dvd_stepFactor_mul (m : ℕ) (hm : 1 ≤ m) :
    lcmUpTo m ∣ chebStepFactor m * lcmUpTo (m - 1) := by
  unfold chebStepFactor
  by_cases hm1 : m ≤ 1
  · simp only [hm1, ↓reduceIte, one_mul]
    have : m = 1 := by omega
    subst this; simp [lcmUpTo_one, lcmUpTo_zero]
  · simp only [hm1, ↓reduceIte]
    have hm2 : 2 ≤ m := by omega
    split_ifs <;> exact lcmUpTo_dvd_stepFactorWithDiv_mul hm2

private theorem chebStepFactor_pos (m : ℕ) : 1 ≤ chebStepFactor m := by
  have hwd : ∀ d, 2 ≤ m → 1 ≤ chebStepFactorWithDiv m d := by
    intro d hm2
    dsimp only [chebStepFactorWithDiv]
    split_ifs with h1
    · omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_le,
        not_not] at h1
      have hd2 : 2 ≤ d := h1.1.1
      omega
    · omega
    · omega
  unfold chebStepFactor
  split_ifs with hm1
  · omega
  · exact hwd 2 (by omega)
  · exact hwd 3 (by omega)
  · exact hwd 5 (by omega)
  · exact hwd _ (by omega)

private theorem chebFloorLog2Aux_pow_le (fuel n : ℕ) (hn : 1 ≤ n) :
    2 ^ chebFloorLog2Aux fuel n ≤ n := by
  induction fuel generalizing n with
  | zero => simp [chebFloorLog2Aux]; exact hn
  | succ fuel ih =>
    unfold chebFloorLog2Aux
    split_ifs with hlt
    · simp; exact hn
    · have hdiv_pos : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) hdiv_pos
      rw [add_comm, pow_succ']
      omega

private theorem scaled_log_le_logBoundScaled (p : ℕ) (hp : 1 ≤ p) :
    (10000 : ℝ) * Real.log (p : ℝ) ≤ (chebLogBoundScaled p : ℝ) := by
  unfold chebLogBoundScaled
  by_cases hp1 : p ≤ 1
  · simp only [hp1, ↓reduceIte]
    have : p = 1 := by omega
    subst this; simp
  · simp only [hp1, ↓reduceIte]
    set b := chebFloorLog2Aux 15 p
    set a := 2 ^ b
    have ha_pos : 0 < a := pow_pos (by decide) b
    have ha_le : a ≤ p := chebFloorLog2Aux_pow_le 15 p hp
    split_ifs with hlt
    · -- `a ≤ p < 2 * a`: apply `atanh_log_upper` to `u = (p - a) / (p + a) ∈ [0, 1/3]`.
      set num := p - a
      set den := p + a
      have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
      have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp only [den]; positivity
      have hnum_r : (num : ℝ) = (p : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
      have hden_r : (den : ℝ) = (p : ℝ) + (a : ℝ) := Nat.cast_add p a
      set u : ℝ := (num : ℝ) / (den : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu3 : u ≤ 1 / 3 := by
        dsimp only [u]
        rw [div_le_div_iff₀ hden_pos (by norm_num), hnum_r, hden_r]
        have hlt_r : (p : ℝ) < 2 * (a : ℝ) := by exact_mod_cast hlt
        linarith
      have hrat : (1 + u) / (1 - u) = (p : ℝ) / (a : ℝ) := by
        dsimp only [u]
        rw [hnum_r, hden_r]
        have hne1 : (p : ℝ) + (a : ℝ) ≠ 0 := by linarith
        have hne2 : (a : ℝ) ≠ 0 := ne_of_gt ha_r
        field_simp [hne1, hne2]
        ring
      have hatanh := atanh_log_upper hu0 hu3
      rw [hrat, Real.log_div (ne_of_gt hp_r) (ne_of_gt ha_r)] at hatanh
      have hloga : Real.log (a : ℝ) = (b : ℝ) * Real.log 2 := by
        dsimp only [a]; push_cast; rw [Real.log_pow]
      have hlogp : Real.log (p : ℝ) ≤ (b : ℝ) * Real.log 2 + 2 * u + (3 / 4 : ℝ) * u ^ 3 := by
        linarith
      have h10000_log2 : (10000 : ℝ) * ((b : ℝ) * Real.log 2) ≤ ((b * 6932 : ℕ) : ℝ) := by
        push_cast
        have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith [Real.log_two_lt_d9]
      have h10000_u : (10000 : ℝ) * (2 * u) ≤ (((20000 * num) / den : ℕ) : ℝ) + 1 := by
        have hdiv := Nat.div_add_mod (20000 * num) den
        have hmod_lt : (20000 * num) % den < den := Nat.mod_lt _ (by omega)
        have hlt_nat : 20000 * num < ((20000 * num) / den + 1) * den := by nlinarith
        have hlt_r : (20000 : ℝ) * (num : ℝ) < ((((20000 * num) / den : ℕ) : ℝ) + 1) * (den : ℝ) := by
          exact_mod_cast hlt_nat
        dsimp only [u]
        have hmul : (10000 : ℝ) * (2 * ((num : ℝ) / (den : ℝ))) = ((20000 : ℝ) * (num : ℝ)) / (den : ℝ) := by
          ring
        rw [hmul, div_le_iff₀ hden_pos]
        linarith
      have h10000_u3 : (10000 : ℝ) * ((3 / 4 : ℝ) * u ^ 3) ≤
          (((7500 * num * num * num) / (den * den * den) : ℕ) : ℝ) + 1 := by
        have hden3_pos : 0 < den * den * den := by positivity
        have hden3_r : (0 : ℝ) < ((den * den * den : ℕ) : ℝ) := Nat.cast_pos.mpr hden3_pos
        have hdiv := Nat.div_add_mod (7500 * num * num * num) (den * den * den)
        have hmod_lt : (7500 * num * num * num) % (den * den * den) < den * den * den :=
          Nat.mod_lt _ hden3_pos
        have hlt_nat : 7500 * num * num * num <
            ((7500 * num * num * num) / (den * den * den) + 1) * (den * den * den) := by nlinarith
        have hlt_r : (7500 : ℝ) * (num : ℝ) ^ 3 <
            ((((7500 * num * num * num) / (den * den * den) : ℕ) : ℝ) + 1) * (den : ℝ) ^ 3 := by
          have hc : ((7500 * num * num * num : ℕ) : ℝ) <
              ((((7500 * num * num * num) / (den * den * den) : ℕ) : ℝ) + 1) * ((den * den * den : ℕ) : ℝ) := by
            exact_mod_cast hlt_nat
          push_cast at hc
          linarith [show (num : ℝ) * (num : ℝ) * (num : ℝ) = (num : ℝ) ^ 3 by ring,
                    show (den : ℝ) * (den : ℝ) * (den : ℝ) = (den : ℝ) ^ 3 by ring]
        dsimp only [u]
        have hmul : (10000 : ℝ) * ((3 / 4 : ℝ) * ((num : ℝ) / (den : ℝ)) ^ 3) =
            ((7500 : ℝ) * (num : ℝ) ^ 3) / (den : ℝ) ^ 3 := by ring
        rw [hmul, div_le_iff₀ (pow_pos hden_pos 3)]
        linarith
      push_cast at h10000_log2 ⊢
      linarith only [hlogp, h10000_log2, h10000_u, h10000_u3]
    · -- Fallback branch `2 * a ≤ p`: use `log p ≤ p`.
      have hle : Real.log (p : ℝ) ≤ (p : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))) (by linarith)
      push_cast
      linarith only [hle]

private theorem scaled_log_lcmUpTo_le_sum_stepAdd (N : ℕ) :
    (10000 : ℝ) * Real.log (lcmUpTo N : ℝ) ≤
      ((∑ k ∈ Finset.range (N + 1), chebStepAdd k : ℕ) : ℝ) := by
  induction N with
  | zero =>
    simp [lcmUpTo_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_add]
    have hdvd : lcmUpTo (N + 1) ∣ chebStepFactor (N + 1) * lcmUpTo N :=
      lcmUpTo_dvd_stepFactor_mul (N + 1) (by omega)
    have hle_nat : lcmUpTo (N + 1) ≤ chebStepFactor (N + 1) * lcmUpTo N :=
      Nat.le_of_dvd (mul_pos (chebStepFactor_pos _) (lcmUpTo_pos N)) hdvd
    have hle_r : (lcmUpTo (N + 1) : ℝ) ≤ (chebStepFactor (N + 1) : ℝ) * (lcmUpTo N : ℝ) := by
      exact_mod_cast hle_nat
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (lcmUpTo_pos (N + 1))) hle_r
    rw [Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (chebStepFactor_pos _)))
          (ne_of_gt (Nat.cast_pos.mpr (lcmUpTo_pos N)))] at hlog
    have hstep : (10000 : ℝ) * Real.log (chebStepFactor (N + 1) : ℝ) ≤
        (chebStepAdd (N + 1) : ℝ) := by
      unfold chebStepAdd
      by_cases hsf1 : chebStepFactor (N + 1) ≤ 1
      · simp only [hsf1, ↓reduceIte]
        have h1 : chebStepFactor (N + 1) = 1 := le_antisymm hsf1 (chebStepFactor_pos _)
        rw [h1]; simp
      · simp only [hsf1, ↓reduceIte]
        exact scaled_log_le_logBoundScaled _ (chebStepFactor_pos _)
    linarith

private theorem chebCheckTree_sound :
    ∀ (d lo acc out : ℕ), chebCheckTree d lo acc = some out →
      out = acc + ∑ k ∈ Finset.range (2 ^ d), chebStepAdd (lo + k) ∧
      ∀ k < 2 ^ d, acc + ∑ j ∈ Finset.range (k + 1), chebStepAdd (lo + j) ≤ 10800 * (lo + k) := by
  intro d
  induction d with
  | zero =>
    intro lo acc out h
    dsimp only [chebCheckTree] at h
    split_ifs at h with hle
    · injection h with hout
      refine ⟨by rw [← hout]; simp, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hle
  | succ d ih =>
    intro lo acc out h
    unfold chebCheckTree at h
    cases hleft : chebCheckTree d lo acc with
    | none => rw [hleft] at h; cases h
    | some mid =>
      rw [hleft] at h
      obtain ⟨hmid_eq, hmid_le⟩ := ih lo acc mid hleft
      obtain ⟨hout_eq, hout_le⟩ := ih (lo + 2 ^ d) mid out h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      constructor
      · rw [hout_eq, hmid_eq, add_assoc, hpow, Finset.sum_range_add]
        congr 1; congr 1
        apply Finset.sum_congr rfl
        intro k _; rw [add_assoc]
      · intro k hk
        by_cases hkl : k < 2 ^ d
        · exact hmid_le k hkl
        · set k' := k - 2 ^ d
          have hk' : k' < 2 ^ d := by omega
          have hk_eq : k + 1 = 2 ^ d + (k' + 1) := by omega
          have hlo_eq : lo + k = (lo + 2 ^ d) + k' := by omega
          rw [hk_eq, Finset.sum_range_add, ← add_assoc, ← hmid_eq, hlo_eq]
          have hgoal := hout_le k' hk'
          have hcongr : ∑ j ∈ Finset.range (k' + 1), chebStepAdd (lo + (2 ^ d + j)) =
              ∑ j ∈ Finset.range (k' + 1), chebStepAdd (lo + 2 ^ d + j) :=
            Finset.sum_congr rfl fun j _ => by rw [add_assoc]
          rw [hcongr]
          exact hgoal

private theorem cheb_base_check_8192 : (chebCheckTree 13 0 0).isSome = true := rfl

/-- **Finite Base Case (`1 ≤ N < 8192`)**: verified by pure-kernel `rfl` on `chebCheckTree 13 0 0`. -/
theorem chebyshev30_log_lcm_le_base {N : ℕ} (hN : N < 8192) :
    Real.log (lcmUpTo N : ℝ) ≤ (108 / 100 : ℝ) * (N : ℝ) := by
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp cheb_base_check_8192
  have hsound := (chebCheckTree_sound 13 0 0 out hout).2 N (by simpa using hN)
  simp only [zero_add] at hsound
  have hlog := scaled_log_lcmUpTo_le_sum_stepAdd N
  have hsound_r : ((∑ j ∈ Finset.range (N + 1), chebStepAdd j : ℕ) : ℝ) ≤ (10800 : ℝ) * (N : ℝ) := by
    exact_mod_cast hsound
  linarith

end FiniteBaseVerification

/-!
## 5. Theorem C — Unconditional Elementary Chebyshev-30 Bound for All `N ≥ 1`
-/

section MainTheoremC

private theorem linear_beats_log_add_const {x : ℝ} (hx : (8192 : ℝ) ≤ x) :
    Real.log x + (625 / 100 : ℝ) ≤ (22 / 10000 : ℝ) * x := by
  have hx_pos : 0 < x := by linarith
  have hlog_split : Real.log x = 13 * Real.log 2 + Real.log (x / 8192) := by
    have h8192 : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
      rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, Real.log_pow]; push_cast; ring
    rw [← h8192, ← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hlog_ratio : Real.log (x / 8192) ≤ x / 8192 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [hlog_split]
  linarith [Real.log_two_lt_d9]

/-- **Theorem C (Unconditional Elementary Chebyshev-30 Logarithmic Bound)**:
for every `N ≥ 1`, `Real.log (lcmUpTo N : ℝ) ≤ (108 / 100 : ℝ) * N`. -/
theorem chebyshev30_log_lcm_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (lcmUpTo N : ℝ) ≤ (108 / 100 : ℝ) * (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hsmall : N < 8192
    · exact chebyshev30_log_lcm_le_base hsmall
    · push Not at hsmall
      have hN210 : 210 ≤ N := by omega
      have hN7_60 : 60 ≤ N / 7 := by omega
      have hN6_pos : 1 ≤ N / 6 := by omega
      have hN6_lt : N / 6 < N := Nat.div_lt_self (by omega) (by decide)
      have hN10_pos : 1 ≤ N / 10 := by omega
      have hN10_lt : N / 10 < N := Nat.div_lt_self (by omega) (by decide)
      have hih6 := ih (N / 6) hN6_lt hN6_pos
      have hih10 := ih (N / 10) hN10_lt hN10_pos
      have hrec := log_lcmUpTo_le_cheb30_rec N
      have hlow := log_cheb30_le_log_lcmUpTo (N / 7)
      have hhi := log_cheb30_add_L0_le hN210
      have hlo := log_cheb30_add_L0_ge hN7_60
      -- Convert integer floor divisions `(N/6), (N/10), (N/7)` to real inequalities.
      have h6_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self N 6
      have h10_le : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self N 10
      have h7_le : ((N / 7 : ℕ) : ℝ) ≤ (N : ℝ) / 7 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self N 7
      have h7_ge : ((N : ℝ) - 6) / 7 ≤ ((N / 7 : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod N 7
        have hmod : N % 7 ≤ 6 := Nat.le_pred_of_lt (Nat.mod_lt N (by decide))
        have hnat : N ≤ 7 * (N / 7) + 6 := by omega
        have hr : (N : ℝ) ≤ 7 * ((N / 7 : ℕ) : ℝ) + 6 := by exact_mod_cast hnat
        linarith
      have hlog7_le : Real.log ((N / 7 : ℕ) : ℝ) ≤ Real.log (N : ℝ) - Real.log 7 := by
        calc Real.log ((N / 7 : ℕ) : ℝ)
            ≤ Real.log ((N : ℝ) / 7) := Real.log_le_log (by positivity) h7_le
          _ = Real.log (N : ℝ) - Real.log 7 := Real.log_div (by positivity) (by norm_num)
      have hcheb_diff :
          Real.log (cheb30 N : ℝ) - Real.log (cheb30 (N / 7) : ℝ) ≤
            (6 / 7 : ℝ) * chebA30 * (N : ℝ) + Real.log (N : ℝ) +
              (638 / 100 : ℝ) + (6 / 7 : ℝ) * chebA30 - (1 / 2 : ℝ) * Real.log 7 := by
        have hA_nn : 0 ≤ chebA30 := by
          unfold chebA30
          have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
          positivity
        have hAmul : chebA30 * (((N : ℝ) - 6) / 7) ≤ chebA30 * ((N / 7 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h7_ge hA_nn
        linarith
      have hC_le : (638 / 100 : ℝ) + (6 / 7 : ℝ) * chebA30 - (1 / 2 : ℝ) * Real.log 7 ≤
          (625 / 100 : ℝ) := by
        linarith [chebA30_lt, log_seven_gt]
      have hslope :
          (108 / 100 : ℝ) * ((N : ℝ) / 6 + (N : ℝ) / 10) + (6 / 7 : ℝ) * chebA30 * (N : ℝ) ≤
            (108 / 100 : ℝ) * (N : ℝ) - (22 / 10000 : ℝ) * (N : ℝ) := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hcoef : (6 / 7 : ℝ) * chebA30 ≤ (108 / 100 : ℝ) * (11 / 15 : ℝ) - (22 / 10000 : ℝ) := by
          linarith [chebA30_lt]
        nlinarith
      have hbeats := linear_beats_log_add_const (x := (N : ℝ)) (by exact_mod_cast hsmall)
      linarith

/-- **Theorem C (Exponential Form)**:
for every `N ≥ 1`, `(lcmUpTo N : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N)`. -/
theorem chebyshev30_lcm_le_exp (N : ℕ) (hN : 1 ≤ N) :
    (lcmUpTo N : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * (N : ℝ)) := by
  have hpos : (0 : ℝ) < (lcmUpTo N : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos N)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (chebyshev30_log_lcm_le N hN)

end MainTheoremC

end
