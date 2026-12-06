module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

/-!
# Phase 25 Pillar 2 Wave 9: ALL-`K` `3`-Adic Pure-Valuation Conservation Tower (`mod 3, 9, 27`),
# Arbitrary-`v` Polynomial Moment Tower & Shifted-Monomial `(x ± 1)^k` Duality, Quadratic Variance
# & Amplitude Floors, and Two-Sided `(2, 3)`-Adic Window Rigidity / Super-Quadratic Diameter Floors
# (ZERO Sieves, ZERO Baker, ZERO Necklaces, ZERO PNT!)

This standalone pure-theory module develops four unified ALL-`K` (`∀ K ≥ 1`) global cycle
obstruction theories generalizing Report JF (`[JF2B]`):

1. **§1. ALL-`K` `3`-Adic Elementary-Symmetric & Pure-Valuation Conservation Tower (`mod 3, 9, 27`)**:
   - `all_K_three_adic_mod3_and_mod9_pure_v_conservation`: for EVERY odd `3x + 1` cycle (`∀ K ≥ 1`,
     arbitrary unbounded valuations `v_j ≥ 1`), setting `c_odd = #{j < K : v_j % 2 = 1}` and
     `S = syracuseExpSum K n₀`:
     * `(2^S * ∏ x_j) % 3 = 1`,
     * `(∑ x_j) % 3 = (K + c_odd) % 3`,
     * **`(2^S * ∏ x_j) % 9 = (1 + 3 * (K + c_odd)) % 9`** (ZERO `x_j` on RHS!),
     * **`((2^S * ∏ x_j - 1) / 3) % 3 = (∑ x_j) % 3 = (K + c_odd) % 3`**,
     * **`(∏ x_j) % 9 = (5^S * (1 + 3 * (K + c_odd))) % 9`** (the product `∏ x_j mod 9` is 100%
       locked by `(K, c_odd, S)` alone!).
   - `all_K_three_adic_mod27_pure_v_conservation`: proves the exact pointwise `2`-gram mod-`9` lock
     `x_{j+2} % 9 = (5^{v_{j+1}} * (if v_j % 2 = 0 then 4 else 7)) % 9` AND the exact mod-`27`
     pure-valuation conservation law locking `(2^S * ∏ x_j) % 27` purely in terms of the valuation
     `2`-grams (ZERO `x_j` on RHS!).

2. **§2. Arbitrary-`v` Polynomial Moment Tower (`∀ k ≥ 1`), Shifted-Monomial `(x + 1)^k / (x - 1)^k`
   Duality, & Quadratic Variance / Bhatia–Davis / Amplitude Floors**:
   - `all_K_arbitrary_v_polynomial_moments`: exact ALL-`k` identity
     `∑ 2^{k v_j} x_{j+1}^k = ∑ (3 x_j + 1)^k`, instantiating `k = 1` (`∑ (2^{v_j} - 3) x_{j+1} = K`),
     `k = 2` (`∑ (4^{v_j} - 9) x_{j+1}^2 = 6 ∑ x_j + K`), and `k = 3`, PLUS the exact arbitrary-`v`
     `2`-adic integer balance `∑_{v_j = 1} (x_j + 1)/4 = ∑_{v_j ≥ 2} ((2^{v_j} - 3) x_j - 1) / 2^{v_j + 1}`.
   - `one_two_cycle_shifted_monomial_duality`: on EVERY `{1, 2}`-cycle (`∀ K ≥ 1`, `∀ k ≥ 1`),
     setting `u_j = (x_j + 1)/4` (`v_j = 1`) and `s_j = (x_j - 1)/8` (`v_j = 2`):
     * `(3^k - 2^k) * ∑_{v_j = 1} u_j^k = ∑_{v_j = 2} ((4 s_j + 1)^k - (3 s_j + 1)^k)`,
     * `(4^k - 3^k) * ∑_{v_j = 2} s_j^k = ∑_{v_j = 1} ((3 u_j - 1)^k - (2 u_j - 1)^k)`,
     giving `k = 1` (`∑ u_j = ∑ s_j = M` & `∑_{v=2} x_j = 2 ∑_{v=1} x_j + 2a + b`), `k = 2`
     (`5 ∑ u_j^2 = 7 ∑ s_j^2 + 2 M`, `10 ∣ ∑ s_j(s_j + 1)`, `14 ∣ ∑ u_j(u_j + 1)`), and `k = 3`
     (`19 ∑ u_j^3 = 37 ∑ s_j^3 + 21 ∑ s_j^2 + 3 M`)!
   - `one_two_cycle_quadratic_variance_bhatia_davis_and_amp_floors`: proves `7 a < 5 b` (from
     `2^{19} < 3^{12}`, ZERO sieve!), the exact quadratic `v = 2`-sector variance floor
     `(5b - 7a) M^2 ≤ 7a (b ∑ s_j^2 - M^2) + 2ab M`, exact Bhatia–Davis & Popoviciu `v = 2`-sector
     spread floors `4 (5b - 7a) M^2 ≤ 7 a b^2 (s_max - s_min)^2 + 8 a b M`, AND the zero-sieve
     linear amplitude floor `4 x_min + 7 < 3 x_max` (from `{3..31}` alone!).

3. **§3. Two-Sided `(2, 3)`-Adic Window Rigidity & Super-Polynomial / Super-Quadratic Diameter Floors**:
   - `two_sided_two_three_adic_window_rigidity`: if any two orbit positions `p, q` share `m`
     preceding valuations and `t` following valuations (sum `s_t`), then
     `2^{s_t + 1} · 3^m ∣ (x_{p + m} - x_{q + m})`, forcing `2^{s_t + 1} · 3^m ≤ x_max - x_min`
     whenever `x_{p + m} ≠ x_{q + m}`!
   - `primitive_one_two_cycle_superpoly_diameter_floor`: for EVERY primitive `{1, 2}`-cycle with
     `2^L < K`, Pigeonhole forces **`2 · 3^L ≤ x_max - x_min`** (`≳ K^{\log_2 3} = K^{1.585}`)!
   - `primitive_no_one_one_cycle_fibonacci_superquad_diameter_floor`: for EVERY primitive
     `no-(1, 1)` `{1, 2}`-cycle with `w9Fib (L + 2) < K`, Pigeonhole on the exact `w9Fib (L + 2)`
     `no-(1, 1)` binary words forces **`2 · 3^L ≤ x_max - x_min`** (`≳ K^{\log_φ 3} = K^{2.283}`,
     SUPER-QUADRATIC in `K`!) — and automatically **`8 · 3^L < 5 · x_min`** under `4 x_max + 5 < 9 x_min`!

4. **§4. Mandatory Double Brutal Falsification (`3x - 1` & `ℤ_{(2)}` Cycles) + Master Capstone**:
   - `3x - 1` `{5, 7}` and `{17..91}` violate the `k = 1` balance, `2`-adic balance, and mod-`3`/mod-`9`
     conservation laws.
   - Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles satisfy the local mod-`9`, mod-`27`, and
     shifted-monomial laws while `v = [1,2,1,2,2, 2,1,2,1,2]` (`K = 10 > F_6 = 8`, `D = 6,487`)
     strictly VIOLATES the archimedean diameter floor (`(x_max - x_min) = 182410/6487 < 29 < 162 = 2 · 3^4`),
     proving our diameter floor genuinely captures global `ℕ`-integrality!
-/

@[expose] public section

namespace ThreeAdicMomentWindowRigidity

/-!
## §0. Self-Contained Orbit, Modular, Sum/Product Shift, and Divisibility Primitives
-/

section Primitives

theorem w9_iter_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter (j + K) n₀ = syracuseIter j n₀ := by
  rw [syracuseIter_add, hcyc]

theorem w9_iter_mul_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) :
    syracuseIter (t * K) n₀ = n₀ := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, syracuseIter_add, hcyc, ih]

theorem w9_iter_mod_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter (j % K) n₀ = syracuseIter j n₀ := by
  have hdiv : j % K + (j / K) * K = j := by have := Nat.mod_add_div j K; linarith
  have hmul : ∀ q, syracuseIter (j % K + q * K) n₀ = syracuseIter (j % K) n₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, w9_iter_periodic hcyc, ih]
  conv_rhs => rw [← hdiv]
  exact (hmul (j / K)).symm

theorem w9_val_ge_one {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    1 ≤ syracuseVal (syracuseIter j n₀) := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  by_contra h0
  have hv0 : syracuseVal (syracuseIter j n₀) = 0 := by omega
  rw [hv0, pow_zero, one_mul] at hmul
  have hs := syracuseStep_mod_two (syracuseIter j n₀)
  omega

theorem w9_val_eq_one_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    syracuseVal (syracuseIter j n₀) = 1 ↔ syracuseIter j n₀ % 4 = 3 := by
  set x := syracuseIter j n₀
  have hx : x % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul := syracuseVal_mul_syracuseStep x
  have hs := syracuseStep_mod_two x
  have hv1 : 1 ≤ syracuseVal x := w9_val_ge_one hodd j
  constructor
  · intro hv; rw [hv, pow_one] at hmul; omega
  · intro h4
    by_contra hne
    have hv2 : 2 ≤ syracuseVal x := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hv2
    rw [ht, pow_add] at hmul
    have : 4 ∣ 3 * x + 1 := ⟨2 ^ t * syracuseStep x, by linarith⟩
    omega

theorem w9_val_eq_two_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    syracuseVal (syracuseIter j n₀) = 2 ↔ syracuseIter j n₀ % 8 = 1 := by
  set x := syracuseIter j n₀
  have hx : x % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul := syracuseVal_mul_syracuseStep x
  have hs := syracuseStep_mod_two x
  have hv1 : 1 ≤ syracuseVal x := w9_val_ge_one hodd j
  constructor
  · intro hv; rw [hv] at hmul; omega
  · intro h8
    have hv2 : 2 ≤ syracuseVal x := by
      by_contra hlt
      have hv1' : syracuseVal x = 1 := by omega
      have h4 := (w9_val_eq_one_iff hodd j).mp hv1'
      omega
    by_contra hne
    have hv3 : 3 ≤ syracuseVal x := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hv3
    rw [ht, pow_add] at hmul
    have : 8 ∣ 3 * x + 1 := ⟨2 ^ t * syracuseStep x, by linarith⟩
    omega

theorem w9_two_pow_mod_three (v : ℕ) :
    2 ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num
    split_ifs <;> omega

theorem w9_five_mul_two_pow_mod_nine (v : ℕ) :
    (5 ^ v * 2 ^ v) % 9 = 1 := by
  rw [← mul_pow]
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

theorem w9_cycle_not_div_three {K n₀ : ℕ} (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter j n₀ % 3 ≠ 0 := by
  have hper := w9_iter_periodic hcyc j
  have hprev : j + K = (j + K - 1) + 1 := by omega
  rw [hprev, syracuseIter_succ'] at hper
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter (j + K - 1) n₀)
  rw [hper] at hmul
  intro h3
  have hd : 3 ∣ 2 ^ syracuseVal (syracuseIter (j + K - 1) n₀) * syracuseIter j n₀ :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  rw [hmul] at hd
  omega

theorem w9_syracuseStep_one : syracuseStep 1 = 1 := by
  have h := syracuseVal_mul_syracuseStep 1
  have ho := syracuseStep_mod_two 1
  have hpos := syracuseStep_pos 1
  have hle : syracuseStep 1 ≤ 4 := by
    have : 1 ≤ 2 ^ syracuseVal 1 := Nat.one_le_two_pow
    nlinarith
  have h3 : syracuseStep 1 ≠ 3 := by intro h3; rw [h3] at h; omega
  omega

theorem w9_syracuseIter_one (t : ℕ) : syracuseIter t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [syracuseIter_succ', ih, w9_syracuseStep_one]

theorem w9_cycle_gt_one {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    1 < syracuseIter j n₀ := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  by_contra hle
  have heq : syracuseIter j n₀ = 1 := by omega
  have hbig : syracuseIter ((j + 1) * K) n₀ = n₀ := w9_iter_mul_periodic hcyc (j + 1)
  have hleK : j ≤ (j + 1) * K := by nlinarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hleK
  rw [hr, Nat.add_comm, syracuseIter_add, heq, w9_syracuseIter_one] at hbig
  omega

theorem w9_sum_range_shift_nat {K : ℕ} (f : ℕ → ℕ) (hper : f K = f 0) :
    ∑ j ∈ Finset.range K, f (j + 1) = ∑ j ∈ Finset.range K, f j := by
  have h1 := Finset.sum_range_succ f K
  have h2 := Finset.sum_range_succ' f K
  rw [hper] at h1
  omega

theorem w9_sum_range_shift_int {K : ℕ} (f : ℕ → ℤ) (hper : f K = f 0) :
    ∑ j ∈ Finset.range K, f (j + 1) = ∑ j ∈ Finset.range K, f j := by
  have h1 := Finset.sum_range_succ f K
  have h2 := Finset.sum_range_succ' f K
  rw [hper] at h1
  linarith

theorem w9_prod_range_shift_nat {K : ℕ} (f : ℕ → ℕ) (h0 : 0 < f 0) (hper : f K = f 0) :
    ∏ j ∈ Finset.range K, f (j + 1) = ∏ j ∈ Finset.range K, f j := by
  have h1 := Finset.prod_range_succ f K
  have h2 := Finset.prod_range_succ' f K
  rw [hper] at h1
  have heq : (∏ j ∈ Finset.range K, f (j + 1)) * f 0 = (∏ j ∈ Finset.range K, f j) * f 0 :=
    h2.symm.trans h1
  exact Nat.eq_of_mul_eq_mul_right h0 heq

theorem w9_int_dvd_of_nat_coprime {a b : ℕ} {z : ℤ}
    (hcop : Nat.Coprime a b) (hdvd : (a : ℤ) ∣ (b : ℤ) * z) :
    (a : ℤ) ∣ z := by
  rw [Int.natCast_dvd] at hdvd ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem w9_int_mul_dvd_of_nat_coprime {a b : ℕ} {z : ℤ}
    (hcop : Nat.Coprime a b) (ha : (a : ℤ) ∣ z) (hb : (b : ℤ) ∣ z) :
    ((a * b : ℕ) : ℤ) ∣ z := by
  rw [Int.natCast_dvd] at ha hb ⊢
  exact hcop.mul_dvd_of_dvd_of_dvd ha hb

theorem w9_prod_two_pow_range (f : ℕ → ℕ) (k : ℕ) :
    2 ^ (∑ j ∈ Finset.range k, f j) = ∏ j ∈ Finset.range k, 2 ^ f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_add, ih]

theorem w9_cycle_prod_eq {K n₀ : ℕ} (hodd : n₀ % 2 = 1)
    (hcyc : syracuseIter K n₀ = n₀) :
    2 ^ syracuseExpSum K n₀ * (∏ j ∈ Finset.range K, syracuseIter j n₀) =
      ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) := by
  have hshift : ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∏ j ∈ Finset.range K, syracuseIter j n₀ :=
    w9_prod_range_shift_nat (fun j => syracuseIter j n₀) (by simp; omega) (by simpa using hcyc)
  rw [← hshift, syracuseExpSum_eq_sum, w9_prod_two_pow_range, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [syracuseIter_succ', syracuseVal_mul_syracuseStep]

end Primitives

/-!
## §1. ALL-`K` `3`-Adic Pure-Valuation Conservation Tower (`mod 3`, `mod 9`, `mod 27`)
-/

section ThreeAdicConservationTower

/-- Exact universal product expansion `mod 9`: for ANY sequence `f : ℕ → ℕ`,
`∏_{j < k} (3 * f j + 1) ≡ 1 + 3 * ∑_{j < k} f j (mod 9)`. -/
theorem prod_three_mul_add_one_mod_nine (f : ℕ → ℕ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (3 * f j + 1)) % 9 = (1 + 3 * ∑ j ∈ Finset.range k, f j) % 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Nat.mul_mod, ih]
    set S := ∑ j ∈ Finset.range k, f j
    set x := f k
    have hmul : (1 + 3 * S) * (3 * x + 1) = (1 + 3 * (S + x)) + 9 * (S * x) := by ring
    rw [← Nat.mul_mod, hmul, Nat.add_mul_mod_self_left]

/-- Exact universal product expansion `mod 27` for sequences coprime to `3`:
whenever `∀ j < k, f j % 3 ≠ 0`, `f j ^ 2 ≡ 1 (mod 3)`, so
`∏_{j < k} (3 * f j + 1) ≡ 1 + 3 * S_f + 18 * (S_f ^ 2 + 2 * k) (mod 27)`. -/
theorem prod_three_mul_add_one_mod_twenty_seven (f : ℕ → ℕ) (k : ℕ)
    (hnd : ∀ j < k, f j % 3 ≠ 0) :
    (∏ j ∈ Finset.range k, (3 * f j + 1)) % 27 =
      (1 + 3 * (∑ j ∈ Finset.range k, f j) +
        18 * ((∑ j ∈ Finset.range k, f j) ^ 2 + 2 * k)) % 27 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Nat.mul_mod,
      ih (fun j hj => hnd j (by omega)), ← Nat.mul_mod]
    set S := ∑ j ∈ Finset.range k, f j
    set x := f k
    have hx3 : x % 3 ≠ 0 := hnd k (Nat.lt_succ_self k)
    have hx2 : (x ^ 2 + 2) % 3 = 0 := by
      have h1 : x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hsq : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Nat.mul_mod]
      rcases h1 with h | h <;> rw [h] at hsq <;> omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hx2
    have hdiff : (1 + 3 * (S + x) + 18 * ((S + x) ^ 2 + 2 * (k + 1))) +
        27 * (2 * x * (S ^ 2 + 2 * k)) =
        (1 + 3 * S + 18 * (S ^ 2 + 2 * k)) * (3 * x + 1) +
        27 * (S * x + 2 * q) := by
      have hx2' : x ^ 2 + 2 = 3 * q := hq
      nlinarith
    have hmod := congrArg (· % 27) hdiff
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
    exact hmod.symm

/-- Pointwise `mod 3` lock on EVERY step of any odd `3x + 1` orbit:
`x_{j + 1} % 3 = if v_j % 2 = 0 then 1 else 2` (equivalently `1 + v_j % 2`). -/
theorem w9_step_mod_three (n₀ j : ℕ) :
    syracuseIter (j + 1) n₀ % 3 = 1 + syracuseVal (syracuseIter j n₀) % 2 := by
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  rw [← syracuseIter_succ'] at hmul
  have h3 : (2 ^ syracuseVal (syracuseIter j n₀) % 3) * (syracuseIter (j + 1) n₀ % 3) % 3 = 1 := by
    have := congrArg (· % 3) hmul
    rw [Nat.mul_mod] at this
    omega
  rw [w9_two_pow_mod_three] at h3
  split_ifs at h3 <;> omega

/-- Pointwise `2`-gram `mod 9` lock on EVERY `2` steps of any odd `3x + 1` orbit:
`x_{j + 2} % 9 = (5 ^ v_{j+1} * (4 + 3 * (v_j % 2))) % 9` (ZERO dependence on `x_0`!). -/
theorem w9_two_gram_mod_nine (n₀ j : ℕ) :
    syracuseIter (j + 2) n₀ % 9 =
      (5 ^ syracuseVal (syracuseIter (j + 1) n₀) *
        (4 + 3 * (syracuseVal (syracuseIter j n₀) % 2))) % 9 := by
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter (j + 1) n₀)
  rw [← syracuseIter_succ', show j + 1 + 1 = j + 2 by rfl] at hmul
  set v1 := syracuseVal (syracuseIter (j + 1) n₀)
  set x1 := syracuseIter (j + 1) n₀
  set x2 := syracuseIter (j + 2) n₀
  have hx1_mod3 : x1 % 3 = 1 + syracuseVal (syracuseIter j n₀) % 2 := w9_step_mod_three n₀ j
  have hrhs9 : (3 * x1 + 1) % 9 = (4 + 3 * (syracuseVal (syracuseIter j n₀) % 2)) % 9 := by
    omega
  have hmul5 : 5 ^ v1 * (2 ^ v1 * x2) = 5 ^ v1 * (3 * x1 + 1) := congrArg (5 ^ v1 * ·) hmul
  have h9 := congrArg (· % 9) hmul5
  rw [← mul_assoc, Nat.mul_mod (5 ^ v1 * 2 ^ v1) x2 9, w9_five_mul_two_pow_mod_nine v1,
    one_mul, Nat.mod_mod] at h9
  rw [Nat.mul_mod, hrhs9, ← Nat.mul_mod] at h9
  exact h9

/-- **ALL-`K` `3`-Adic Pure-Valuation Conservation Theorem (`mod 3` & `mod 9`, ZERO `x_j` on RHS!)**:
on EVERY odd `3x + 1` cycle (`∀ K ≥ 1`, arbitrary valuations `v_j ≥ 1`), setting
`c_odd = #{j < K : v_j % 2 = 1}`, `S = syracuseExpSum K n₀`, and `P = ∏_{j < K} x_j`:
1. `(∑_{j < K} x_j) % 3 = (K + c_odd) % 3`,
2. `(2^S * P) % 3 = 1`,
3. `(2^S * P) % 9 = (1 + 3 * (K + c_odd)) % 9` (ZERO `x_j` on RHS!),
4. `((2^S * P - 1) / 3) % 3 = (∑_{j < K} x_j) % 3 = (K + c_odd) % 3`,
5. **`P % 9 = (5^S * (1 + 3 * (K + c_odd))) % 9`** (`∏ x_j mod 9` locked by `(K, c_odd, S)` alone!). -/
theorem all_K_three_adic_mod3_and_mod9_pure_v_conservation {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hcyc : syracuseIter K n₀ = n₀) :
    let S := syracuseExpSum K n₀
    let c_odd := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card
    let sumX := ∑ j ∈ Finset.range K, syracuseIter j n₀
    let prodX := ∏ j ∈ Finset.range K, syracuseIter j n₀
    sumX % 3 = (K + c_odd) % 3 ∧
    (2 ^ S * prodX) % 3 = 1 ∧
    (2 ^ S * prodX) % 9 = (1 + 3 * (K + c_odd)) % 9 ∧
    ((2 ^ S * prodX - 1) / 3) % 3 = sumX % 3 ∧
    prodX % 9 = (5 ^ S * (1 + 3 * (K + c_odd))) % 9 := by
  dsimp only
  set S := syracuseExpSum K n₀
  set c_odd := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card
  set sumX := ∑ j ∈ Finset.range K, syracuseIter j n₀
  set prodX := ∏ j ∈ Finset.range K, syracuseIter j n₀
  have hsum_shift : ∑ j ∈ Finset.range K, syracuseIter (j + 1) n₀ = sumX :=
    w9_sum_range_shift_nat (fun j => syracuseIter j n₀) (by simpa using hcyc)
  have hsum_mod3 : sumX % 3 = (K + c_odd) % 3 := by
    have hmod_sum : ∀ k, (∑ j ∈ Finset.range k, syracuseIter (j + 1) n₀) % 3 =
        (k + ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card) % 3 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, w9_step_mod_three n₀ k]
        have hnot : k ∉ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1) := by
          intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h1
        · rw [Finset.card_insert_of_notMem hnot, h1]
          omega
        · have h0 : syracuseVal (syracuseIter k n₀) % 2 = 0 := by omega
          rw [h0]
          omega
    rw [← hsum_shift]
    exact hmod_sum K
  have hprod_eq : 2 ^ S * prodX = ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) :=
    w9_cycle_prod_eq hodd hcyc
  have hmod9_sum : (2 ^ S * prodX) % 9 = (1 + 3 * sumX) % 9 := by
    rw [hprod_eq]
    exact prod_three_mul_add_one_mod_nine (fun j => syracuseIter j n₀) K
  have hmod9_pure : (2 ^ S * prodX) % 9 = (1 + 3 * (K + c_odd)) % 9 := by
    omega
  have hmod3 : (2 ^ S * prodX) % 3 = 1 := by omega
  have hdiv3 : ((2 ^ S * prodX - 1) / 3) % 3 = sumX % 3 := by
    have hpos : 1 ≤ 2 ^ S * prodX := by omega
    omega
  have hprod9 : prodX % 9 = (5 ^ S * (1 + 3 * (K + c_odd))) % 9 := by
    have h5 : (5 ^ S * (2 ^ S * prodX)) % 9 = (5 ^ S * (1 + 3 * (K + c_odd))) % 9 := by
      rw [Nat.mul_mod, hmod9_pure, ← Nat.mul_mod]
    rw [← mul_assoc, Nat.mul_mod (5 ^ S * 2 ^ S) prodX 9, w9_five_mul_two_pow_mod_nine S,
      one_mul, Nat.mod_mod] at h5
    exact h5
  exact ⟨hsum_mod3, hmod3, hmod9_pure, hdiv3, hprod9⟩

/-- **ALL-`K` `3`-Adic Pure-Valuation Conservation Theorem (`mod 27`, ZERO `x_j` on RHS!)**:
on EVERY odd `3x + 1` cycle (`∀ K ≥ 1`, arbitrary `v_j ≥ 1`), `(2^S * ∏ x_j) % 27` is 100% locked
both in terms of `∑ x_j` AND purely in terms of the valuation `2`-gram sum
`G₂ := ∑_{j < K} 5^{v_{j+1}} * (4 + 3 * (v_j % 2))`! -/
theorem all_K_three_adic_mod27_pure_v_conservation {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    let S := syracuseExpSum K n₀
    let c_odd := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card
    let sumX := ∑ j ∈ Finset.range K, syracuseIter j n₀
    let prodX := ∏ j ∈ Finset.range K, syracuseIter j n₀
    let twoGramSum := ∑ j ∈ Finset.range K,
      5 ^ syracuseVal (syracuseIter (j + 1) n₀) *
        (4 + 3 * (syracuseVal (syracuseIter j n₀) % 2))
    sumX % 9 = twoGramSum % 9 ∧
    (2 ^ S * prodX) % 27 = (1 + 3 * sumX + 18 * ((K + c_odd) ^ 2 + 2 * K)) % 27 ∧
    (2 ^ S * prodX) % 27 = (1 + 3 * twoGramSum + 18 * ((K + c_odd) ^ 2 + 2 * K)) % 27 := by
  dsimp only
  set S := syracuseExpSum K n₀
  set c_odd := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card
  set sumX := ∑ j ∈ Finset.range K, syracuseIter j n₀
  set prodX := ∏ j ∈ Finset.range K, syracuseIter j n₀
  set twoGramSum := ∑ j ∈ Finset.range K,
    5 ^ syracuseVal (syracuseIter (j + 1) n₀) *
      (4 + 3 * (syracuseVal (syracuseIter j n₀) % 2))
  have hsum_shift1 : ∑ j ∈ Finset.range K, syracuseIter (j + 1) n₀ = sumX :=
    w9_sum_range_shift_nat (fun j => syracuseIter j n₀) (by simpa using hcyc)
  have hsum_shift2 : ∑ j ∈ Finset.range K, syracuseIter (j + 2) n₀ = sumX := by
    have h1 := w9_sum_range_shift_nat (fun j => syracuseIter (j + 1) n₀)
      (by rw [show K + 1 = 1 + K by omega, w9_iter_periodic hcyc])
    simpa [Nat.add_assoc] using h1.trans hsum_shift1
  have hsum9 : sumX % 9 = twoGramSum % 9 := by
    have haux : ∀ k, (∑ j ∈ Finset.range k, syracuseIter (j + 2) n₀) % 9 =
        (∑ j ∈ Finset.range k, 5 ^ syracuseVal (syracuseIter (j + 1) n₀) *
          (4 + 3 * (syracuseVal (syracuseIter j n₀) % 2))) % 9 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih, w9_two_gram_mod_nine,
          ← Nat.add_mod]
    rw [← hsum_shift2]
    exact haux K
  have hprod_eq := w9_cycle_prod_eq hodd hcyc
  have hmod27_raw : (2 ^ S * prodX) % 27 = (1 + 3 * sumX + 18 * (sumX ^ 2 + 2 * K)) % 27 := by
    rw [hprod_eq]
    exact prod_three_mul_add_one_mod_twenty_seven (fun j => syracuseIter j n₀) K
      (fun j _ => w9_cycle_not_div_three hK hcyc j)
  have hsum3 : sumX % 3 = (K + c_odd) % 3 :=
    (all_K_three_adic_mod3_and_mod9_pure_v_conservation hodd hcyc).1
  have hsq3 : sumX ^ 2 % 3 = (K + c_odd) ^ 2 % 3 := by
    rw [sq, sq, Nat.mul_mod, Nat.mul_mod (K + c_odd), hsum3]
  have h18 : (18 * (sumX ^ 2 + 2 * K)) % 27 = (18 * ((K + c_odd) ^ 2 + 2 * K)) % 27 := by
    have : 18 * (sumX ^ 2 + 2 * K) % 27 = (18 * ((sumX ^ 2 + 2 * K) % 3)) % 27 := by omega
    have : 18 * ((K + c_odd) ^ 2 + 2 * K) % 27 =
        (18 * (((K + c_odd) ^ 2 + 2 * K) % 3)) % 27 := by omega
    omega
  have hmod27_sum : (2 ^ S * prodX) % 27 =
      (1 + 3 * sumX + 18 * ((K + c_odd) ^ 2 + 2 * K)) % 27 := by
    rw [hmod27_raw, Nat.add_mod, h18, ← Nat.add_mod]
  have hmod27_pure : (2 ^ S * prodX) % 27 =
      (1 + 3 * twoGramSum + 18 * ((K + c_odd) ^ 2 + 2 * K)) % 27 := by
    rw [hmod27_sum]
    omega
  exact ⟨hsum9, hmod27_sum, hmod27_pure⟩

end ThreeAdicConservationTower

/-!
## §2. Arbitrary-`v` Polynomial Moment Tower (`∀ k ≥ 1`), Shifted-Monomial `(x ± 1)^k` Duality,
## and Quadratic Variance / Bhatia–Davis / Linear Amplitude Floors
-/

section PolynomialMomentsAndShiftedDuality

/-- **ALL-`K`, ALL-`k` Arbitrary-`v` Polynomial Moment Identity (`∀ K ≥ 1, ∀ k : ℕ`)**:
on EVERY odd `3x + 1` cycle with arbitrary unbounded valuations `v_j ≥ 1`:
`∑_{j < K} 2^{k v_j} x_{j + 1}^k = ∑_{j < K} (3 x_j + 1)^k`,
instantiating exact `k = 1, 2, 3` integer conservation laws! -/
theorem all_K_arbitrary_v_polynomial_moments {K n₀ : ℕ}
    (hcyc : syracuseIter K n₀ = n₀) :
    (∀ k : ℕ, ∑ j ∈ Finset.range K,
        2 ^ (k * syracuseVal (syracuseIter j n₀)) * (syracuseIter (j + 1) n₀) ^ k =
      ∑ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) ^ k) ∧
    (∑ j ∈ Finset.range K,
        (((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) - 3) *
          (syracuseIter (j + 1) n₀ : ℤ) = (K : ℤ)) ∧
    (∑ j ∈ Finset.range K,
        (((4 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) - 9) *
          (syracuseIter (j + 1) n₀ : ℤ) ^ 2 =
      6 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ)) + (K : ℤ)) ∧
    (∑ j ∈ Finset.range K,
        (((8 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) - 27) *
          (syracuseIter (j + 1) n₀ : ℤ) ^ 3 =
      27 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ) ^ 2) +
      9 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ)) + (K : ℤ)) := by
  have hall : ∀ k : ℕ, ∑ j ∈ Finset.range K,
      2 ^ (k * syracuseVal (syracuseIter j n₀)) * (syracuseIter (j + 1) n₀) ^ k =
      ∑ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) ^ k := by
    intro k
    apply Finset.sum_congr rfl
    intro j _
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hmul
    have hpow := congrArg (· ^ k) hmul
    rw [mul_pow, ← pow_mul, mul_comm (syracuseVal _) k] at hpow
    exact hpow
  have hsh : ∀ r : ℕ, ∑ j ∈ Finset.range K, (syracuseIter (j + 1) n₀ : ℤ) ^ r =
      ∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ) ^ r := by
    intro r
    exact w9_sum_range_shift_int (fun j => (syracuseIter j n₀ : ℤ) ^ r)
      (by simp [hcyc])
  refine ⟨hall, ?_, ?_, ?_⟩
  · have h1 : (∑ j ∈ Finset.range K,
        ((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ)) =
        ∑ j ∈ Finset.range K, (3 * (syracuseIter j n₀ : ℤ) + 1) := by
      have := hall 1
      simp only [one_mul, pow_one] at this
      exact_mod_cast this
    have hs1 := hsh 1
    simp only [pow_one] at hs1
    calc
      ∑ j ∈ Finset.range K,
          (((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) - 3) * (syracuseIter (j + 1) n₀ : ℤ)
          = (∑ j ∈ Finset.range K,
              ((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ)) -
            3 * (∑ j ∈ Finset.range K, (syracuseIter (j + 1) n₀ : ℤ)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j ∈ Finset.range K, (3 * (syracuseIter j n₀ : ℤ) + 1)) -
            3 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ)) := by rw [h1, hs1]
      _ = (K : ℤ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
  · have h2 : (∑ j ∈ Finset.range K,
        ((4 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ) ^ 2) =
        ∑ j ∈ Finset.range K, (3 * (syracuseIter j n₀ : ℤ) + 1) ^ 2 := by
      have := hall 2
      have h4 : ∀ v : ℕ, 2 ^ (2 * v) = 4 ^ v := fun v => by rw [pow_mul]; norm_num
      simp only [h4] at this
      exact_mod_cast this
    have hs2 := hsh 2
    calc
      ∑ j ∈ Finset.range K,
          (((4 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) - 9) *
            (syracuseIter (j + 1) n₀ : ℤ) ^ 2
          = (∑ j ∈ Finset.range K,
              ((4 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ) ^ 2) -
            9 * (∑ j ∈ Finset.range K, (syracuseIter (j + 1) n₀ : ℤ) ^ 2) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j ∈ Finset.range K, (9 * (syracuseIter j n₀ : ℤ) ^ 2 +
            6 * (syracuseIter j n₀ : ℤ) + 1)) -
            9 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ) ^ 2) := by
              rw [h2, hs2]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      _ = 6 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ)) + (K : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
            simp; ring
  · have h3 : (∑ j ∈ Finset.range K,
        ((8 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ) ^ 3) =
        ∑ j ∈ Finset.range K, (3 * (syracuseIter j n₀ : ℤ) + 1) ^ 3 := by
      have := hall 3
      have h8 : ∀ v : ℕ, 2 ^ (3 * v) = 8 ^ v := fun v => by rw [pow_mul]; norm_num
      simp only [h8] at this
      exact_mod_cast this
    have hs3 := hsh 3
    calc
      ∑ j ∈ Finset.range K,
          (((8 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) - 27) *
            (syracuseIter (j + 1) n₀ : ℤ) ^ 3
          = (∑ j ∈ Finset.range K,
              ((8 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ) ^ 3) -
            27 * (∑ j ∈ Finset.range K, (syracuseIter (j + 1) n₀ : ℤ) ^ 3) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j ∈ Finset.range K, (27 * (syracuseIter j n₀ : ℤ) ^ 3 +
            27 * (syracuseIter j n₀ : ℤ) ^ 2 + 9 * (syracuseIter j n₀ : ℤ) + 1)) -
            27 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ) ^ 3) := by
              rw [h3, hs3]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      _ = 27 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ) ^ 2) +
            9 * (∑ j ∈ Finset.range K, (syracuseIter j n₀ : ℤ)) + (K : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            simp; ring

/-- **ALL-`K` Arbitrary-`v` Exact `2`-Adic Integer Balance (`∀ K ≥ 1`, arbitrary `v_j ≥ 1`)**:
every ascending step (`v_j = 1`) has exact integer increment `2 * ((x_j + 1) / 4)` with
`4 ∣ (x_j + 1)`, every descending step (`v_j ≥ 2`) has exact integer drop
`2 * (((2^{v_j} - 3) * x_j - 1) / 2^{v_j + 1})` with `2^{v_j + 1} ∣ ((2^{v_j} - 3) * x_j - 1)`,
and summing over the cycle gives the exact pure-`ℕ` balance:
`∑_{v_j = 1} (x_j + 1) / 4 = ∑_{v_j ≥ 2} ((2^{v_j} - 3) * x_j - 1) / 2^{v_j + 1}`! -/
theorem all_K_arbitrary_v_two_adic_integer_balance {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hcyc : syracuseIter K n₀ = n₀) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))
    (∀ j ∈ I₁, 4 ∣ syracuseIter j n₀ + 1) ∧
    (∀ j ∈ I₂, 2 ^ (syracuseVal (syracuseIter j n₀) + 1) ∣
      ((2 ^ syracuseVal (syracuseIter j n₀) - 3) * syracuseIter j n₀ - 1)) ∧
    ∑ j ∈ I₁, (syracuseIter j n₀ + 1) / 4 =
      ∑ j ∈ I₂, ((2 ^ syracuseVal (syracuseIter j n₀) - 3) * syracuseIter j n₀ - 1) /
        2 ^ (syracuseVal (syracuseIter j n₀) + 1) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))
  have hdvd1 : ∀ j ∈ I₁, 4 ∣ syracuseIter j n₀ + 1 := by
    intro j hj
    have hv1 : syracuseVal (syracuseIter j n₀) = 1 := (Finset.mem_filter.mp hj).2
    have h4 := (w9_val_eq_one_iff hodd j).mp hv1
    omega
  have hstep1 : ∀ j ∈ I₁, syracuseIter (j + 1) n₀ =
      syracuseIter j n₀ + 2 * ((syracuseIter j n₀ + 1) / 4) := by
    intro j hj
    have hv1 : syracuseVal (syracuseIter j n₀) = 1 := (Finset.mem_filter.mp hj).2
    have h4 := (w9_val_eq_one_iff hodd j).mp hv1
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ', hv1, pow_one] at hmul
    omega
  have hstep2_aux : ∀ j ∈ I₂,
      syracuseIter (j + 1) n₀ ≤ syracuseIter j n₀ ∧
      2 ^ (syracuseVal (syracuseIter j n₀) + 1) ∣
        ((2 ^ syracuseVal (syracuseIter j n₀) - 3) * syracuseIter j n₀ - 1) ∧
      syracuseIter j n₀ = syracuseIter (j + 1) n₀ +
        2 * (((2 ^ syracuseVal (syracuseIter j n₀) - 3) * syracuseIter j n₀ - 1) /
          2 ^ (syracuseVal (syracuseIter j n₀) + 1)) := by
    intro j hj
    have hv2 : 2 ≤ syracuseVal (syracuseIter j n₀) := (Finset.mem_filter.mp hj).2
    set x := syracuseIter j n₀
    set y := syracuseIter (j + 1) n₀
    set v := syracuseVal x
    have hxodd : x % 2 = 1 := syracuseIter_mod_two hodd j
    have hyodd : y % 2 = 1 := syracuseIter_mod_two hodd (j + 1)
    have hmul : 2 ^ v * y = 3 * x + 1 := by
      have h := syracuseVal_mul_syracuseStep x; rw [← syracuseIter_succ'] at h; exact h
    have h4v : 4 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hle : y ≤ x := by nlinarith
    have heven : 2 ∣ x - y := by omega
    obtain ⟨k, hk⟩ := heven
    have hnum_eq : (2 ^ v - 3) * x - 1 = 2 ^ (v + 1) * k := by
      have h3le : 3 ≤ 2 ^ v := by omega
      have hxge : 1 ≤ x := by omega
      have h1le : 1 ≤ (2 ^ v - 3) * x := Nat.mul_pos (by omega) hxge
      zify [h3le, h1le, hle] at hmul hk ⊢
      rw [pow_succ']
      nlinarith
    have hdvd : 2 ^ (v + 1) ∣ ((2 ^ v - 3) * x - 1) := ⟨k, hnum_eq⟩
    have hdiv : ((2 ^ v - 3) * x - 1) / 2 ^ (v + 1) = k := by
      rw [hnum_eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    exact ⟨hle, hdvd, by omega⟩
  have hpart : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range K, f j = (∑ j ∈ I₁, f j) + ∑ j ∈ I₂, f j := by
    intro f
    have hunion : I₁ ∪ I₂ = Finset.range K := by
      ext j
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hv := w9_val_ge_one hodd j
        by_cases h1 : syracuseVal (syracuseIter j n₀) = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_eq : ∑ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∑ j ∈ Finset.range K, syracuseIter j n₀ :=
    w9_sum_range_shift_nat (fun j => syracuseIter j n₀) (by simpa using hcyc)
  rw [hpart (fun j => syracuseIter (j + 1) n₀), hpart (fun j => syracuseIter j n₀)] at hsum_eq
  have hI1_sum : ∑ j ∈ I₁, syracuseIter (j + 1) n₀ =
      (∑ j ∈ I₁, syracuseIter j n₀) + 2 * ∑ j ∈ I₁, (syracuseIter j n₀ + 1) / 4 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hstep1
  have hI2_sum : ∑ j ∈ I₂, syracuseIter j n₀ =
      (∑ j ∈ I₂, syracuseIter (j + 1) n₀) +
      2 * ∑ j ∈ I₂, ((2 ^ syracuseVal (syracuseIter j n₀) - 3) * syracuseIter j n₀ - 1) /
        2 ^ (syracuseVal (syracuseIter j n₀) + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => (hstep2_aux j hj).2.2)
  rw [hI1_sum, hI2_sum] at hsum_eq
  exact ⟨hdvd1, fun j hj => (hstep2_aux j hj).2.1, by omega⟩

/-- **Shifted-Monomial `(x + 1)^k` and `(x - 1)^k` Exact Duality on `{1, 2}`-Cycles (`∀ K ≥ 1, ∀ k ≥ 1`)**:
setting `u_j = (x_j + 1) / 4` on `I₁ = {v_j = 1}` and `s_j = (x_j - 1) / 8` on `I₂ = {v_j = 2}`:
1. `(3^k - 2^k) * ∑_{j ∈ I₁} u_j^k = ∑_{j ∈ I₂} ((4 * s_j + 1)^k - (3 * s_j + 1)^k)` (`∀ k ≥ 1`),
2. `(4^k - 3^k) * ∑_{j ∈ I₂} s_j^k = ∑_{j ∈ I₁} ((3 * u_j - 1)^k - (2 * u_j - 1)^k)` (`∀ k ≥ 1`),
3. **`k = 1`**: `∑_{j ∈ I₁} u_j = ∑_{j ∈ I₂} s_j` AND
   `∑_{j ∈ I₂} x_j = 2 * ∑_{j ∈ I₁} x_j + (2 * I₁.card + I₂.card)`,
4. **`k = 2`**: `5 * ∑_{j ∈ I₁} u_j^2 = 7 * ∑_{j ∈ I₂} s_j^2 + 2 * M`, forcing
   `10 ∣ ∑_{j ∈ I₂} s_j * (s_j + 1)` AND `14 ∣ ∑_{j ∈ I₁} u_j * (u_j + 1)`,
5. **`k = 3`**: `19 * ∑_{j ∈ I₁} u_j^3 = 37 * ∑_{j ∈ I₂} s_j^3 + 21 * ∑_{j ∈ I₂} s_j^2 + 3 * M`! -/
theorem one_two_cycle_shifted_monomial_duality {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
    let u := fun j => (syracuseIter j n₀ + 1) / 4
    let s := fun j => (syracuseIter j n₀ - 1) / 8
    (∀ k : ℕ, (3 ^ k - 2 ^ k) * (∑ j ∈ I₁, u j ^ k) =
      ∑ j ∈ I₂, ((4 * s j + 1) ^ k - (3 * s j + 1) ^ k)) ∧
    (∀ k : ℕ, (4 ^ k - 3 ^ k) * (∑ j ∈ I₂, s j ^ k) =
      ∑ j ∈ I₁, ((3 * u j - 1) ^ k - (2 * u j - 1) ^ k)) ∧
    (∑ j ∈ I₁, u j = ∑ j ∈ I₂, s j) ∧
    (∑ j ∈ I₂, syracuseIter j n₀ =
      2 * (∑ j ∈ I₁, syracuseIter j n₀) + (2 * I₁.card + I₂.card)) ∧
    (5 * (∑ j ∈ I₁, u j ^ 2) = 7 * (∑ j ∈ I₂, s j ^ 2) + 2 * (∑ j ∈ I₂, s j)) ∧
    (10 ∣ ∑ j ∈ I₂, s j * (s j + 1)) ∧
    (14 ∣ ∑ j ∈ I₁, u j * (u j + 1)) ∧
    (19 * (∑ j ∈ I₁, u j ^ 3) =
      37 * (∑ j ∈ I₂, s j ^ 3) + 21 * (∑ j ∈ I₂, s j ^ 2) + 3 * (∑ j ∈ I₂, s j)) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
  let u := fun j => (syracuseIter j n₀ + 1) / 4
  let s := fun j => (syracuseIter j n₀ - 1) / 8
  have hpart : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range K, f j = (∑ j ∈ I₁, f j) + ∑ j ∈ I₂, f j := by
    intro f
    have hunion : I₁ ∪ I₂ = Finset.range K := by
      ext j
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hv1 := w9_val_ge_one hodd j
        have hv2 := h12 j
        by_cases h1 : syracuseVal (syracuseIter j n₀) = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hu_eq : ∀ j ∈ I₁,
      syracuseIter j n₀ + 1 = 4 * u j ∧ syracuseIter (j + 1) n₀ + 1 = 6 * u j ∧
      syracuseIter j n₀ - 1 = 2 * (2 * u j - 1) ∧
      syracuseIter (j + 1) n₀ - 1 = 2 * (3 * u j - 1) ∧ 1 ≤ u j := by
    intro j hj
    have hv1 : syracuseVal (syracuseIter j n₀) = 1 := (Finset.mem_filter.mp hj).2
    have h4 := (w9_val_eq_one_iff hodd j).mp hv1
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ', hv1, pow_one] at hmul
    dsimp only [u]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hs_eq : ∀ j ∈ I₂,
      syracuseIter j n₀ - 1 = 8 * s j ∧ syracuseIter (j + 1) n₀ - 1 = 6 * s j ∧
      syracuseIter j n₀ + 1 = 2 * (4 * s j + 1) ∧
      syracuseIter (j + 1) n₀ + 1 = 2 * (3 * s j + 1) := by
    intro j hj
    have hv2 : syracuseVal (syracuseIter j n₀) = 2 := (Finset.mem_filter.mp hj).2
    have h8 := (w9_val_eq_two_iff hodd j).mp hv2
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ', hv2] at hmul
    dsimp only [s]
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- 1. Plus-shifted (x + 1)^k duality:
  have hplus : ∀ k : ℕ, (3 ^ k - 2 ^ k) * (∑ j ∈ I₁, u j ^ k) =
      ∑ j ∈ I₂, ((4 * s j + 1) ^ k - (3 * s j + 1) ^ k) := by
    intro k
    have htel := w9_sum_range_shift_nat (fun j => (syracuseIter j n₀ + 1) ^ k)
      (by rw [hcyc, syracuseIter_zero])
    rw [hpart (fun j => (syracuseIter (j + 1) n₀ + 1) ^ k),
        hpart (fun j => (syracuseIter j n₀ + 1) ^ k)] at htel
    have h1a : ∑ j ∈ I₁, (syracuseIter (j + 1) n₀ + 1) ^ k =
        2 ^ k * (3 ^ k * ∑ j ∈ I₁, u j ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hu_eq j hj).2.1, show 6 * u j = 2 * (3 * u j) by ring, mul_pow, mul_pow]
    have h1b : ∑ j ∈ I₁, (syracuseIter j n₀ + 1) ^ k =
        2 ^ k * (2 ^ k * ∑ j ∈ I₁, u j ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hu_eq j hj).1, show 4 * u j = 2 * (2 * u j) by ring, mul_pow, mul_pow]
    have h2a : ∑ j ∈ I₂, (syracuseIter j n₀ + 1) ^ k =
        2 ^ k * ∑ j ∈ I₂, (4 * s j + 1) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hs_eq j hj).2.2.1, mul_pow]
    have h2b : ∑ j ∈ I₂, (syracuseIter (j + 1) n₀ + 1) ^ k =
        2 ^ k * ∑ j ∈ I₂, (3 * s j + 1) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hs_eq j hj).2.2.2, mul_pow]
    rw [h1a, h1b, h2a, h2b] at htel
    have hcancel : 3 ^ k * (∑ j ∈ I₁, u j ^ k) + (∑ j ∈ I₂, (3 * s j + 1) ^ k) =
        2 ^ k * (∑ j ∈ I₁, u j ^ k) + (∑ j ∈ I₂, (4 * s j + 1) ^ k) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      linarith
    have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have h34_sum : ∑ j ∈ I₂, (3 * s j + 1) ^ k +
        ∑ j ∈ I₂, ((4 * s j + 1) ^ k - (3 * s j + 1) ^ k) =
        ∑ j ∈ I₂, (4 * s j + 1) ^ k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hle : (3 * s j + 1) ^ k ≤ (4 * s j + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    have hmul_sub : 2 ^ k * (∑ j ∈ I₁, u j ^ k) + (3 ^ k - 2 ^ k) * (∑ j ∈ I₁, u j ^ k) =
        3 ^ k * (∑ j ∈ I₁, u j ^ k) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' h23]
    omega
  -- 2. Minus-shifted (x - 1)^k duality:
  have hminus : ∀ k : ℕ, (4 ^ k - 3 ^ k) * (∑ j ∈ I₂, s j ^ k) =
      ∑ j ∈ I₁, ((3 * u j - 1) ^ k - (2 * u j - 1) ^ k) := by
    intro k
    have htel := w9_sum_range_shift_nat (fun j => (syracuseIter j n₀ - 1) ^ k)
      (by rw [hcyc, syracuseIter_zero])
    rw [hpart (fun j => (syracuseIter (j + 1) n₀ - 1) ^ k),
        hpart (fun j => (syracuseIter j n₀ - 1) ^ k)] at htel
    have h2a : ∑ j ∈ I₂, (syracuseIter j n₀ - 1) ^ k =
        2 ^ k * (4 ^ k * ∑ j ∈ I₂, s j ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hs_eq j hj).1, show 8 * s j = 2 * (4 * s j) by ring, mul_pow, mul_pow]
    have h2b : ∑ j ∈ I₂, (syracuseIter (j + 1) n₀ - 1) ^ k =
        2 ^ k * (3 ^ k * ∑ j ∈ I₂, s j ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hs_eq j hj).2.1, show 6 * s j = 2 * (3 * s j) by ring, mul_pow, mul_pow]
    have h1a : ∑ j ∈ I₁, (syracuseIter (j + 1) n₀ - 1) ^ k =
        2 ^ k * ∑ j ∈ I₁, (3 * u j - 1) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hu_eq j hj).2.2.2.1, mul_pow]
    have h1b : ∑ j ∈ I₁, (syracuseIter j n₀ - 1) ^ k =
        2 ^ k * ∑ j ∈ I₁, (2 * u j - 1) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hu_eq j hj).2.2.1, mul_pow]
    rw [h1a, h1b, h2a, h2b] at htel
    have hcancel : (∑ j ∈ I₁, (3 * u j - 1) ^ k) + 3 ^ k * (∑ j ∈ I₂, s j ^ k) =
        (∑ j ∈ I₁, (2 * u j - 1) ^ k) + 4 ^ k * (∑ j ∈ I₂, s j ^ k) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      linarith
    have h34 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
    have h23_sum : ∑ j ∈ I₁, (2 * u j - 1) ^ k +
        ∑ j ∈ I₁, ((3 * u j - 1) ^ k - (2 * u j - 1) ^ k) =
        ∑ j ∈ I₁, (3 * u j - 1) ^ k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hle : (2 * u j - 1) ^ k ≤ (3 * u j - 1) ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    have hmul_sub : 3 ^ k * (∑ j ∈ I₂, s j ^ k) + (4 ^ k - 3 ^ k) * (∑ j ∈ I₂, s j ^ k) =
        4 ^ k * (∑ j ∈ I₂, s j ^ k) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' h34]
    omega
  -- 3. k = 1, 2, 3 specializations & divisibilities:
  have hk1 : ∑ j ∈ I₁, u j = ∑ j ∈ I₂, s j := by
    have h := hplus 1
    simp only [pow_one] at h
    rw [show 3 - 2 = 1 by rfl, one_mul] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j _; omega
  have hsum_x : ∑ j ∈ I₂, syracuseIter j n₀ =
      2 * (∑ j ∈ I₁, syracuseIter j n₀) + (2 * I₁.card + I₂.card) := by
    have h1x : ∑ j ∈ I₁, syracuseIter j n₀ + I₁.card = 4 * ∑ j ∈ I₁, u j := by
      rw [Finset.mul_sum, show I₁.card = ∑ _j ∈ I₁, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j hj => (hu_eq j hj).1)
    have h2x : ∑ j ∈ I₂, syracuseIter j n₀ = 8 * (∑ j ∈ I₂, s j) + I₂.card := by
      rw [Finset.mul_sum, show I₂.card = ∑ _j ∈ I₂, 1 by simp, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hge1 : 1 ≤ syracuseIter j n₀ := by have := syracuseIter_mod_two hodd j; omega
      have := (hs_eq j hj).1
      omega
    omega
  have hk2 : 5 * (∑ j ∈ I₁, u j ^ 2) = 7 * (∑ j ∈ I₂, s j ^ 2) + 2 * (∑ j ∈ I₂, s j) := by
    have h := hplus 2
    rw [show 3 ^ 2 - 2 ^ 2 = 5 by decide] at h
    rw [h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hle : (3 * s j + 1) ^ 2 ≤ (4 * s j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    zify [hle]; ring
  have hdvd10 : 10 ∣ ∑ j ∈ I₂, s j * (s j + 1) := by
    have heven : 2 ∣ ∑ j ∈ I₂, s j * (s j + 1) := by
      have : ∀ S : Finset ℕ, 2 ∣ ∑ j ∈ S, s j * (s j + 1) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih =>
          rw [Finset.sum_cons]
          have h2a : 2 ∣ s a * (s a + 1) := by
            rcases Nat.even_or_odd (s a) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k * (s a + 1), by nlinarith⟩
            · exact ⟨s a * (k + 1), by nlinarith⟩
          exact dvd_add h2a ih
      exact this I₂
    have h5 : 5 ∣ ∑ j ∈ I₂, s j * (s j + 1) := by
      have hsum_eq : ∑ j ∈ I₂, s j * (s j + 1) = (∑ j ∈ I₂, s j ^ 2) + ∑ j ∈ I₂, s j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have h5' : (7 * (∑ j ∈ I₂, s j ^ 2) + 2 * (∑ j ∈ I₂, s j)) % 5 = 0 := by omega
      rw [hsum_eq]; omega
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) heven h5
  have hdvd14 : 14 ∣ ∑ j ∈ I₁, u j * (u j + 1) := by
    have heven : 2 ∣ ∑ j ∈ I₁, u j * (u j + 1) := by
      have : ∀ S : Finset ℕ, 2 ∣ ∑ j ∈ S, u j * (u j + 1) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih =>
          rw [Finset.sum_cons]
          have h2a : 2 ∣ u a * (u a + 1) := by
            rcases Nat.even_or_odd (u a) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k * (u a + 1), by nlinarith⟩
            · exact ⟨u a * (k + 1), by nlinarith⟩
          exact dvd_add h2a ih
      exact this I₁
    have h7 : 7 ∣ ∑ j ∈ I₁, u j * (u j + 1) := by
      have hsum_eq : ∑ j ∈ I₁, u j * (u j + 1) = (∑ j ∈ I₁, u j ^ 2) + ∑ j ∈ I₁, u j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsum_eq]; omega
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 7) heven h7
  have hk3 : 19 * (∑ j ∈ I₁, u j ^ 3) =
      37 * (∑ j ∈ I₂, s j ^ 3) + 21 * (∑ j ∈ I₂, s j ^ 2) + 3 * (∑ j ∈ I₂, s j) := by
    have h := hplus 3
    rw [show 3 ^ 3 - 2 ^ 3 = 19 by decide] at h
    rw [h, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hle : (3 * s j + 1) ^ 3 ≤ (4 * s j + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    zify [hle]; ring
  exact ⟨hplus, hminus, hk1, hsum_x, hk2, hdvd10, hdvd14, hk3⟩

/-!
### Archimedean Quadratic Variance, Bhatia–Davis, Popoviciu, & Zero-Sieve Amplitude Floors
-/

/-- Pure-`ℕ` Cauchy–Schwarz inequality on any finite set `S : Finset ℕ`. -/
theorem w9_finset_cauchy_schwarz (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ S, f i) ^ 2 ≤ S.card * ∑ i ∈ S, f i ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i ∈ S, ∑ j ∈ S, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((S.card : ℤ) * (∑ i ∈ S, (f i : ℤ) ^ 2) - (∑ i ∈ S, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i ∈ S, ∑ j ∈ S, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (S.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ S, (f j : ℤ)) +
        ∑ j ∈ S, (f j : ℤ) ^ 2 := by
      intro i _
      calc
        ∑ j ∈ S, ((f i : ℤ) - (f j : ℤ)) ^ 2
            = ∑ j ∈ S, ((f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2) := by
              apply Finset.sum_congr rfl; intro j _; ring
        _ = (∑ _j ∈ S, (f i : ℤ) ^ 2) - (∑ j ∈ S, 2 * (f i : ℤ) * (f j : ℤ)) +
              ∑ j ∈ S, (f j : ℤ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (S.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ S, (f j : ℤ)) +
              ∑ j ∈ S, (f j : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ S, 2 * (f i : ℤ) * (∑ j ∈ S, (f j : ℤ)) =
        2 * (∑ i ∈ S, (f i : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  have hz : (∑ i ∈ S, (f i : ℤ)) ^ 2 ≤ (S.card : ℤ) * (∑ i ∈ S, (f i : ℤ) ^ 2) := by linarith
  exact_mod_cast hz

/-- Pure-`ℕ` Bhatia–Davis & Popoviciu variance upper bounds on any finite set `S : Finset ℕ`. -/
theorem w9_finset_bhatia_davis_and_popoviciu (S : Finset ℕ) (f : ℕ → ℕ) (m M_hi : ℕ)
    (hlo : ∀ i ∈ S, m ≤ f i) (hhi : ∀ i ∈ S, f i ≤ M_hi) :
    let sumF := ∑ i ∈ S, f i
    S.card * m ≤ sumF ∧ sumF ≤ S.card * M_hi ∧
    S.card * (∑ i ∈ S, f i ^ 2) - sumF ^ 2 ≤ (S.card * M_hi - sumF) * (sumF - S.card * m) ∧
    4 * (S.card * (∑ i ∈ S, f i ^ 2) - sumF ^ 2) ≤ S.card ^ 2 * (M_hi - m) ^ 2 := by
  dsimp only
  set sumF := ∑ i ∈ S, f i
  have hloS : S.card * m ≤ sumF := by
    have : ∑ _i ∈ S, m ≤ sumF := Finset.sum_le_sum hlo
    simpa [Finset.sum_const, smul_eq_mul] using this
  have hhiS : sumF ≤ S.card * M_hi := by
    have : sumF ≤ ∑ _i ∈ S, M_hi := Finset.sum_le_sum hhi
    simpa [Finset.sum_const, smul_eq_mul] using this
  have hcs := w9_finset_cauchy_schwarz S f
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ S, ((M_hi : ℤ) - (f i : ℤ)) * ((f i : ℤ) - (m : ℤ)) := by
    apply Finset.sum_nonneg
    intro i hi
    have h1 : (m : ℤ) ≤ (f i : ℤ) := by exact_mod_cast hlo i hi
    have h2 : (f i : ℤ) ≤ (M_hi : ℤ) := by exact_mod_cast hhi i hi
    nlinarith
  have hexp : ∑ i ∈ S, ((M_hi : ℤ) - (f i : ℤ)) * ((f i : ℤ) - (m : ℤ)) =
      ((M_hi : ℤ) + (m : ℤ)) * (sumF : ℤ) - (S.card : ℤ) * (M_hi : ℤ) * (m : ℤ) -
      ∑ i ∈ S, (f i : ℤ) ^ 2 := by
    calc
      ∑ i ∈ S, ((M_hi : ℤ) - (f i : ℤ)) * ((f i : ℤ) - (m : ℤ))
          = ∑ i ∈ S, (((M_hi : ℤ) + (m : ℤ)) * (f i : ℤ) -
              (M_hi : ℤ) * (m : ℤ) - (f i : ℤ) ^ 2) := by
            apply Finset.sum_congr rfl; intro i _; ring
      _ = (∑ i ∈ S, ((M_hi : ℤ) + (m : ℤ)) * (f i : ℤ)) -
            (∑ _i ∈ S, (M_hi : ℤ) * (m : ℤ)) - ∑ i ∈ S, (f i : ℤ) ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = ((M_hi : ℤ) + (m : ℤ)) * (sumF : ℤ) - (S.card : ℤ) * (M_hi : ℤ) * (m : ℤ) -
            ∑ i ∈ S, (f i : ℤ) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            push_cast [sumF]
            ring
  have hbd_z : (S.card : ℤ) * (∑ i ∈ S, (f i : ℤ) ^ 2) - (sumF : ℤ) ^ 2 ≤
      ((S.card : ℤ) * (M_hi : ℤ) - (sumF : ℤ)) * ((sumF : ℤ) - (S.card : ℤ) * (m : ℤ)) := by
    have hc : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
    have hmul : (0 : ℤ) ≤ (S.card : ℤ) * (((M_hi : ℤ) + (m : ℤ)) * (sumF : ℤ) -
        (S.card : ℤ) * (M_hi : ℤ) * (m : ℤ) - ∑ i ∈ S, (f i : ℤ) ^ 2) :=
      mul_nonneg hc (by linarith)
    nlinarith
  have hcs' : sumF ^ 2 ≤ S.card * ∑ i ∈ S, f i ^ 2 := hcs
  have hbd : S.card * (∑ i ∈ S, f i ^ 2) - sumF ^ 2 ≤
      (S.card * M_hi - sumF) * (sumF - S.card * m) := by
    zify [hcs', hloS, hhiS]
    exact hbd_z
  have hpop : 4 * (S.card * (∑ i ∈ S, f i ^ 2) - sumF ^ 2) ≤ S.card ^ 2 * (M_hi - m) ^ 2 := by
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hmM : m ≤ M_hi :=
        Nat.le_of_mul_le_mul_left (le_trans hloS hhiS) (Nat.pos_of_ne_zero hS0)
      zify [hcs', hmM]
      have h4ab : ∀ A B : ℤ, 4 * (A * B) ≤ (A + B) ^ 2 := fun A B => by nlinarith [sq_nonneg (A - B)]
      have := h4ab ((S.card : ℤ) * M_hi - sumF) ((sumF : ℤ) - S.card * m)
      nlinarith [hbd_z]
  exact ⟨hloS, hhiS, hbd, hpop⟩

/-- Self-contained zero-sieve drop trace checker for odd `3..31` (yielding `5 * S < 8 * K`). -/
private def w9CheckTrace : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | x, [], target => x == target
  | x, (v, y) :: rest, target =>
      (2 ^ v * y == 3 * x + 1) && (y % 2 == 1) && w9CheckTrace y rest target

private theorem w9_syracuseStep_eq_of_mul {x v y : ℕ}
    (hmul : 2 ^ v * y = 3 * x + 1) (hy : y % 2 = 1) : syracuseStep x = y := by
  have hs := syracuseVal_mul_syracuseStep x
  have hso := syracuseStep_mod_two x
  have heq : 2 ^ v * y = 2 ^ syracuseVal x * syracuseStep x := by omega
  rcases lt_trichotomy v (syracuseVal x) with hlt | hveq | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [hk, Nat.succ_add, pow_succ', pow_add] at heq
    have heq' : 2 ^ v * y = 2 ^ v * (2 * 2 ^ k * syracuseStep x) := by linarith
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) heq'
    rw [mul_assoc] at hc; omega
  · rw [hveq] at heq; exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) heq).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    rw [hk, Nat.succ_add, pow_succ', pow_add] at heq
    have heq' : 2 ^ syracuseVal x * (2 * 2 ^ k * y) = 2 ^ syracuseVal x * syracuseStep x := by
      linarith
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (syracuseVal x)) heq'
    rw [mul_assoc] at hc; omega

private theorem w9CheckTrace_sound (x : ℕ) (tr : List (ℕ × ℕ)) (target : ℕ)
    (h : w9CheckTrace x tr target = true) : syracuseIter tr.length x = target := by
  induction tr generalizing x with
  | nil => simp only [w9CheckTrace, beq_iff_eq] at h; simpa using h
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    simp only [w9CheckTrace, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hmul, hy⟩, hrest⟩
    simp only [List.length_cons, syracuseIter_succ, w9_syracuseStep_eq_of_mul hmul hy]
    exact ih y hrest

private def w9Trace31 : List (ℕ × ℕ) :=
  [(1, 47), (1, 71), (1, 107), (1, 161), (2, 121), (2, 91), (1, 137), (2, 103),
   (1, 155), (1, 233), (2, 175), (1, 263), (1, 395), (1, 593), (2, 445), (3, 167),
   (1, 251), (1, 377), (2, 283), (1, 425), (2, 319), (1, 479), (1, 719), (1, 1079),
   (1, 1619), (1, 2429), (3, 911), (1, 1367), (1, 2051), (1, 3077), (4, 577),
   (2, 433), (2, 325), (4, 61), (3, 23)]

private theorem w9_reachesOne_le_31 {n : ℕ} (hodd : n % 2 = 1) (hle : n ≤ 31) :
    SyracuseReachesOne n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; exact syracuseReachesOne_one
    · by_cases h4 : n % 4 = 1
      · have hv2 : 2 ≤ syracuseVal n := by
          have hv1 := w9_val_ge_one hodd 0; simp only [syracuseIter_zero] at hv1
          have hne1 : syracuseVal n ≠ 1 := fun h => by
            have := (w9_val_eq_one_iff hodd 0).mp (by simpa using h)
            simp only [syracuseIter_zero] at this
            omega
          omega
        have hmul := syracuseVal_mul_syracuseStep n
        have hpow : 4 ≤ 2 ^ syracuseVal n := Nat.pow_le_pow_right (by decide : 0 < 2) hv2
        have hlt : syracuseStep n < n := by
          have h4le : 4 * syracuseStep n ≤ 3 * n + 1 := by nlinarith
          omega
        exact syracuseReachesOne_of_syracuseIter (k := 1)
          (ih (syracuseStep n) hlt (syracuseStep_mod_two n) (by omega))
      · have hcases : n = 3 ∨ n = 7 ∨ n = 11 ∨ n = 15 ∨ n = 19 ∨ n = 23 ∨ n = 27 ∨ n = 31 := by
          omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, w9CheckTrace_sound 3 [(1, 5), (4, 1)] 1 (by decide)⟩
        · have h := w9CheckTrace_sound 7 [(1, 11), (1, 17), (2, 13), (3, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 4)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := w9CheckTrace_sound 11 [(1, 17), (2, 13), (3, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 3)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := w9CheckTrace_sound 15 [(1, 23), (1, 35), (1, 53), (5, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 4)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := w9CheckTrace_sound 19 [(1, 29), (3, 11)] 11 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 2)
            (h.symm ▸ ih 11 (by decide) (by decide) (by decide))
        · have h := w9CheckTrace_sound 23 [(1, 35), (1, 53), (5, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 3)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := w9CheckTrace_sound 27 ((1, 41) :: (2, 31) :: w9Trace31) 23 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 37)
            (h.symm ▸ ih 23 (by decide) (by decide) (by decide))
        · have h := w9CheckTrace_sound 31 w9Trace31 23 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 35)
            (h.symm ▸ ih 23 (by decide) (by decide) (by decide))

private theorem w9_five_S_lt_eight_K {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    5 * syracuseExpSum K n₀ < 8 * K := by
  have hge33 : ∀ j, 33 ≤ syracuseIter j n₀ := by
    intro j
    have hjo := syracuseIter_mod_two hodd j
    by_contra hlt
    obtain ⟨t, ht⟩ := w9_reachesOne_le_31 hjo (by omega)
    rw [← syracuseIter_add] at ht
    have := w9_cycle_gt_one hodd hgt hK hcyc (t + j)
    omega
  set S := syracuseExpSum K n₀
  set P := ∏ j ∈ Finset.range K, syracuseIter j n₀
  have hprod_eq := w9_cycle_prod_eq hodd hcyc
  have hP_pos : 0 < P := by
    have : ∀ k, 0 < ∏ j ∈ Finset.range k, syracuseIter j n₀ := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ]; exact Nat.mul_pos ih (by have := hge33 k; omega)
    exact this K
  have hprod_const : ∀ (c k : ℕ), ∏ _j ∈ Finset.range k, c = c ^ k := fun c k => by simp
  have h33_le : 33 ^ K * (2 ^ S * P) ≤ 100 ^ K * P := by
    rw [hprod_eq, ← hprod_const 33 K, ← hprod_const 100 K,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro j _; have := hge33 j; omega
  have h33_2 : 33 ^ K * 2 ^ S ≤ 100 ^ K :=
    Nat.le_of_mul_le_mul_right (by linarith) hP_pos
  have hpow5 := Nat.pow_le_pow_left h33_2 5
  have hpow_lt := Nat.pow_lt_pow_left (by decide : (100 ^ 5 : ℕ) < 33 ^ 5 * 2 ^ 8) (by omega : K ≠ 0)
  have h1 : (33 ^ K * 2 ^ S) ^ 5 = (33 ^ 5) ^ K * 2 ^ (5 * S) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm K 5, mul_comm S 5]
  have h2 : (100 ^ K) ^ 5 = (100 ^ 5) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm K 5]
  have h3 : (33 ^ 5 * 2 ^ 8) ^ K = (33 ^ 5) ^ K * 2 ^ (8 * K) := by
    rw [mul_pow, ← pow_mul]; rw [← pow_mul]
  rw [h1, h2] at hpow5; rw [h3] at hpow_lt
  have h2lt : 2 ^ (5 * S) < 2 ^ (8 * K) := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hpow5 hpow_lt)
  by_contra hge
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 * K ≤ 5 * S)
  omega

/-- **ALL-`K` Quadratic Variance, Bhatia–Davis, Popoviciu, & Zero-Sieve Linear Amplitude Floors on
`{1, 2}`-Cycles (`∀ K ≥ 1`, ZERO Valley Sieves, ZERO Baker!)**:
for EVERY nontrivial `{1, 2}`-cycle with `a = I₁.card`, `b = I₂.card`, `M = ∑_{j ∈ I₂} s_j`:
1. **`7 * a < 5 * b`** (from `2^{19} < 3^{12}`, ZERO sieve!) AND **`2 * b < 3 * a`** (from `{3..31}` alone!),
2. **Exact `v = 2`-sector quadratic variance floor**:
   `(5 * b - 7 * a) * M^2 ≤ 7 * a * (b * ∑_{j ∈ I₂} s_j^2 - M^2) + 2 * a * b * M`,
3. **Exact Bhatia–Davis & Popoviciu `v = 2`-sector spread floors**:
   `(5 * b - 7 * a) * M^2 ≤ 7 * a * (b * s_max - M) * (M - b * s_min) + 2 * a * b * M` AND
   `4 * (5 * b - 7 * a) * M^2 ≤ 7 * a * b^2 * (s_max - s_min)^2 + 8 * a * b * M`,
4. **Zero-sieve linear amplitude floor**: `2 * a * x_min + (2 * a + b) ≤ b * x_max` AND
   **`4 * x_min + 7 < 3 * x_max`**! -/
theorem one_two_cycle_quadratic_variance_bhatia_davis_and_amp_floors
    {K n₀ s_min s_max x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hsmin : ∀ j < K, syracuseVal (syracuseIter j n₀) = 2 → s_min ≤ (syracuseIter j n₀ - 1) / 8)
    (hsmax : ∀ j < K, syracuseVal (syracuseIter j n₀) = 2 → (syracuseIter j n₀ - 1) / 8 ≤ s_max)
    (hxmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hxmax : ∀ j, syracuseIter j n₀ ≤ x_max) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
    let a := I₁.card
    let b := I₂.card
    let s := fun j => (syracuseIter j n₀ - 1) / 8
    let M := ∑ j ∈ I₂, s j
    7 * a < 5 * b ∧ 2 * b < 3 * a ∧
    (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * (b * (∑ j ∈ I₂, s j ^ 2) - M ^ 2) + 2 * a * b * M ∧
    (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * (b * s_max - M) * (M - b * s_min) + 2 * a * b * M ∧
    4 * (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * b ^ 2 * (s_max - s_min) ^ 2 + 8 * a * b * M ∧
    2 * a * x_min + (2 * a + b) ≤ b * x_max ∧
    4 * x_min + 7 < 3 * x_max := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
  set a := I₁.card
  set b := I₂.card
  let u := fun j => (syracuseIter j n₀ + 1) / 4
  let s := fun j => (syracuseIter j n₀ - 1) / 8
  set M := ∑ j ∈ I₂, s j
  have hunion : I₁ ∪ I₂ = Finset.range K := by
    ext j; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have := w9_val_ge_one hodd j; have := h12 j
      by_cases h1 : syracuseVal (syracuseIter j n₀) = 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hab_K : a + b = K := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range] at this; exact this.symm
  have hab_S : a + 2 * b = syracuseExpSum K n₀ := by
    rw [syracuseExpSum_eq_sum, ← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = a := by
      calc ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₁, 1 :=
            Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = a := by simp [a]
    have h2 : ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) = 2 * b := by
      calc ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₂, 2 :=
            Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = 2 * b := by simp [b, mul_comm]
    rw [h1, h2]
  -- 1. 7 * a < 5 * b from 2^19 < 3^12 & 3^K < 2^S!
  have h75 : 7 * a < 5 * b := by
    have hpow := syracuse_cycle_pow_lt hK hcyc
    have h19_12 : 19 * K < 12 * syracuseExpSum K n₀ := by
      by_contra hle
      have h12 : 12 * syracuseExpSum K n₀ ≤ 19 * K := by omega
      have h2_le : 2 ^ (12 * syracuseExpSum K n₀) ≤ 2 ^ (19 * K) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) h12
      have h2_19 : (2 ^ 19) ^ K < (3 ^ 12) ^ K :=
        Nat.pow_lt_pow_left (by decide : (2 ^ 19 : ℕ) < 3 ^ 12) (by omega)
      have h3_12 : (3 ^ K) ^ 12 < (2 ^ syracuseExpSum K n₀) ^ 12 :=
        Nat.pow_lt_pow_left hpow (by decide)
      rw [← pow_mul, ← pow_mul, mul_comm K 12, mul_comm (syracuseExpSum K n₀) 12] at h3_12
      rw [← pow_mul, ← pow_mul] at h2_19
      omega
    omega
  -- 2. 2 * b < 3 * a from 5 * S < 8 * K!
  have h23 : 2 * b < 3 * a := by
    have h58 := w9_five_S_lt_eight_K hodd hgt hK hcyc
    omega
  have hdual := one_two_cycle_shifted_monomial_duality hodd hcyc h12
  have hM_eq : ∑ j ∈ I₁, u j = M := hdual.2.2.1
  have hsum_x : ∑ j ∈ I₂, syracuseIter j n₀ =
      2 * (∑ j ∈ I₁, syracuseIter j n₀) + (2 * a + b) := hdual.2.2.2.1
  have hk2 : 5 * (∑ j ∈ I₁, u j ^ 2) = 7 * (∑ j ∈ I₂, s j ^ 2) + 2 * M := hdual.2.2.2.2.1
  -- 3. Cauchy-Schwarz on u gives exact variance floor on s!
  have hcs_u : M ^ 2 ≤ a * ∑ j ∈ I₁, u j ^ 2 := by
    rw [← hM_eq]; exact w9_finset_cauchy_schwarz I₁ u
  have hcs_s : M ^ 2 ≤ b * ∑ j ∈ I₂, s j ^ 2 := w9_finset_cauchy_schwarz I₂ s
  have hvar : (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * (b * (∑ j ∈ I₂, s j ^ 2) - M ^ 2) + 2 * a * b * M := by
    have h5b : 5 * b * M ^ 2 ≤ b * a * (5 * ∑ j ∈ I₁, u j ^ 2) := by
      have h := Nat.mul_le_mul_left (5 * b) hcs_u
      linarith
    rw [hk2] at h5b
    zify [le_of_lt h75, hcs_s]
    have hz : ((5 * b * M ^ 2 : ℕ) : ℤ) ≤
        ((b * a * (7 * (∑ j ∈ I₂, s j ^ 2) + 2 * M) : ℕ) : ℤ) := by exact_mod_cast h5b
    push_cast at hz ⊢
    nlinarith
  -- 4. Bhatia-Davis & Popoviciu on s!
  have hbdp := w9_finset_bhatia_davis_and_popoviciu I₂ s s_min s_max
    (fun j hj => hsmin j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2)
    (fun j hj => hsmax j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2)
  have hbd : (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * (b * s_max - M) * (M - b * s_min) + 2 * a * b * M := by
    have h1 : b * (∑ j ∈ I₂, s j ^ 2) - M ^ 2 ≤ (b * s_max - M) * (M - b * s_min) := hbdp.2.2.1
    have h2 := Nat.mul_le_mul_left (7 * a) h1
    rw [← mul_assoc] at h2
    omega
  have hpop : 4 * (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * b ^ 2 * (s_max - s_min) ^ 2 + 8 * a * b * M := by
    have h1 := Nat.mul_le_mul_left 4 hvar
    have h2 : 4 * (b * (∑ j ∈ I₂, s j ^ 2) - M ^ 2) ≤ b ^ 2 * (s_max - s_min) ^ 2 := hbdp.2.2.2
    have h3 := Nat.mul_le_mul_left (7 * a) h2
    linarith
  -- 5. Linear amplitude floor: 2*a*x_min + (2*a+b) <= b*x_max and 4*x_min + 7 < 3*x_max!
  have hlin_lo : a * x_min ≤ ∑ j ∈ I₁, syracuseIter j n₀ := by
    have : ∑ _j ∈ I₁, x_min ≤ ∑ j ∈ I₁, syracuseIter j n₀ :=
      Finset.sum_le_sum (fun j _ => hxmin j)
    simpa [Finset.sum_const, smul_eq_mul, a] using this
  have hlin_hi : ∑ j ∈ I₂, syracuseIter j n₀ ≤ b * x_max := by
    have : ∑ j ∈ I₂, syracuseIter j n₀ ≤ ∑ _j ∈ I₂, x_max :=
      Finset.sum_le_sum (fun j _ => hxmax j)
    simpa [Finset.sum_const, smul_eq_mul, b] using this
  have hlin : 2 * a * x_min + (2 * a + b) ≤ b * x_max := by nlinarith
  have hamp43 : 4 * x_min + 7 < 3 * x_max := by
    have hb_pos : 0 < b := by omega
    have hmul : b * (4 * x_min + 7) < b * (3 * x_max) := by
      have hx_ge1 : 1 ≤ x_min ∨ x_min = 0 := by omega
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h75, h23, hvar, hbd, hpop, hlin, hamp43⟩

end PolynomialMomentsAndShiftedDuality

/-!
## §3. Two-Sided `(2, 3)`-Adic Window Rigidity & Super-Polynomial / Super-Quadratic Diameter Floors
-/

section TwoSidedWindowRigidityAndDiameterFloors

/-- Equal valuation prefix of length `m` locks both `syracuseExpSum m` and `syracuseNum m`. -/
theorem w9_equal_vals_eq_expSum_and_num {n₀ p q m : ℕ}
    (heq : ∀ i < m, syracuseVal (syracuseIter (p + i) n₀) = syracuseVal (syracuseIter (q + i) n₀)) :
    syracuseExpSum m (syracuseIter p n₀) = syracuseExpSum m (syracuseIter q n₀) ∧
    syracuseNum m (syracuseIter p n₀) = syracuseNum m (syracuseIter q n₀) := by
  induction m with
  | zero => simp [syracuseExpSum, syracuseNum]
  | succ m ih =>
    obtain ⟨hS, hN⟩ := ih (fun i hi => heq i (by omega))
    have hlast : syracuseVal (syracuseIter m (syracuseIter p n₀)) =
        syracuseVal (syracuseIter m (syracuseIter q n₀)) := by
      rw [← syracuseIter_add, ← syracuseIter_add, Nat.add_comm m p, Nat.add_comm m q]
      exact heq m (Nat.lt_succ_self m)
    exact ⟨by simp [syracuseExpSum, hS, hlast], by simp [syracuseNum, hN, hS]⟩

/-- **Two-Sided `(2, 3)`-Adic Window Rigidity (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`!)**:
if ANY two positions `p, q` on an odd Syracuse orbit share BOTH:
- `m` matching preceding valuations (`∀ i < m, v_{p + i} = v_{q + i}`), AND
- `t` matching following valuations (`∀ j < t, v_{p + m + j} = v_{q + m + j}`) with sum
  `s_t = syracuseExpSum t (syracuseIter (p + m) n₀)`,
then **`2^{s_t + 1} · 3^m ∣ (x_{p + m} - x_{q + m})`**, forcing
**`2^{s_t + 1} · 3^m ≤ x_max - x_min`** whenever `x_{p + m} ≠ x_{q + m}`! -/
theorem two_sided_two_three_adic_window_rigidity {n₀ p q m t : ℕ}
    (hodd : n₀ % 2 = 1)
    (hleft : ∀ i < m, syracuseVal (syracuseIter (p + i) n₀) =
      syracuseVal (syracuseIter (q + i) n₀))
    (hright : ∀ j < t, syracuseVal (syracuseIter (p + m + j) n₀) =
      syracuseVal (syracuseIter (q + m + j) n₀)) :
    let s_t := syracuseExpSum t (syracuseIter (p + m) n₀)
    ((2 ^ (s_t + 1) * 3 ^ m : ℕ) : ℤ) ∣
      ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)) ∧
    (syracuseIter (p + m) n₀ ≠ syracuseIter (q + m) n₀ →
      ∀ x_min x_max : ℕ,
        x_min ≤ syracuseIter (p + m) n₀ → syracuseIter (p + m) n₀ ≤ x_max →
        x_min ≤ syracuseIter (q + m) n₀ → syracuseIter (q + m) n₀ ≤ x_max →
        2 ^ (s_t + 1) * 3 ^ m ≤ x_max - x_min) := by
  dsimp only
  set s_t := syracuseExpSum t (syracuseIter (p + m) n₀)
  -- 1. Left m steps -> 3^m ∣ (x_{p+m} - x_{q+m}):
  have hdvd3 : ((3 ^ m : ℕ) : ℤ) ∣
      ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)) := by
    obtain ⟨hSm, hNm⟩ := w9_equal_vals_eq_expSum_and_num hleft
    have hp := syracuse_affine m (syracuseIter p n₀)
    have hq := syracuse_affine m (syracuseIter q n₀)
    rw [← syracuseIter_add, Nat.add_comm m p] at hp
    rw [← syracuseIter_add, Nat.add_comm m q, ← hSm, ← hNm] at hq
    have hdiff : ((2 ^ syracuseExpSum m (syracuseIter p n₀) : ℕ) : ℤ) *
        ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)) =
        ((3 ^ m : ℕ) : ℤ) * ((syracuseIter p n₀ : ℤ) - (syracuseIter q n₀ : ℤ)) := by
      have hpz : ((2 ^ syracuseExpSum m (syracuseIter p n₀) : ℕ) : ℤ) *
          (syracuseIter (p + m) n₀ : ℤ) =
          ((3 ^ m : ℕ) : ℤ) * (syracuseIter p n₀ : ℤ) +
          (syracuseNum m (syracuseIter p n₀) : ℤ) := by exact_mod_cast hp
      have hqz : ((2 ^ syracuseExpSum m (syracuseIter p n₀) : ℕ) : ℤ) *
          (syracuseIter (q + m) n₀ : ℤ) =
          ((3 ^ m : ℕ) : ℤ) * (syracuseIter q n₀ : ℤ) +
          (syracuseNum m (syracuseIter p n₀) : ℤ) := by exact_mod_cast hq
      linarith
    have hcop : Nat.Coprime (3 ^ m) (2 ^ syracuseExpSum m (syracuseIter p n₀)) :=
      Nat.Coprime.pow_left m (Nat.Coprime.pow_right _ (by decide))
    exact w9_int_dvd_of_nat_coprime hcop ⟨(syracuseIter p n₀ : ℤ) - syracuseIter q n₀, hdiff⟩
  -- 2. Right t steps -> 2^(s_t + 1) ∣ (x_{p+m} - x_{q+m}):
  have hdvd2 : ((2 ^ (s_t + 1) : ℕ) : ℤ) ∣
      ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)) := by
    obtain ⟨hSt, hNt⟩ := w9_equal_vals_eq_expSum_and_num hright
    have hp := syracuse_affine t (syracuseIter (p + m) n₀)
    have hq := syracuse_affine t (syracuseIter (q + m) n₀)
    rw [← syracuseIter_add, Nat.add_comm t (p + m)] at hp
    rw [← syracuseIter_add, Nat.add_comm t (q + m), ← hSt, ← hNt] at hq
    have hpo : syracuseIter (p + m + t) n₀ % 2 = 1 := syracuseIter_mod_two hodd _
    have hqo : syracuseIter (q + m + t) n₀ % 2 = 1 := syracuseIter_mod_two hodd _
    have h2end : (2 : ℤ) ∣ ((syracuseIter (p + m + t) n₀ : ℤ) - (syracuseIter (q + m + t) n₀ : ℤ)) := by
      omega
    obtain ⟨k, hk⟩ := h2end
    have hdiff : ((3 ^ t : ℕ) : ℤ) *
        ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)) =
        ((2 ^ (s_t + 1) : ℕ) : ℤ) * k := by
      have hpz : ((2 ^ s_t : ℕ) : ℤ) * (syracuseIter (p + m + t) n₀ : ℤ) =
          ((3 ^ t : ℕ) : ℤ) * (syracuseIter (p + m) n₀ : ℤ) +
          (syracuseNum t (syracuseIter (p + m) n₀) : ℤ) := by exact_mod_cast hp
      have hqz : ((2 ^ s_t : ℕ) : ℤ) * (syracuseIter (q + m + t) n₀ : ℤ) =
          ((3 ^ t : ℕ) : ℤ) * (syracuseIter (q + m) n₀ : ℤ) +
          (syracuseNum t (syracuseIter (p + m) n₀) : ℤ) := by exact_mod_cast hq
      rw [pow_succ']
      push_cast at hpz hqz ⊢
      have hmul_k := congrArg ((2 : ℤ) ^ s_t * ·) hk
      linarith
    have hcop : Nat.Coprime (2 ^ (s_t + 1)) (3 ^ t) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
    exact w9_int_dvd_of_nat_coprime hcop ⟨k, hdiff⟩
  have hcop23 : Nat.Coprime (2 ^ (s_t + 1)) (3 ^ m) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
  have hdvd : ((2 ^ (s_t + 1) * 3 ^ m : ℕ) : ℤ) ∣
      ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)) :=
    w9_int_mul_dvd_of_nat_coprime hcop23 hdvd2 hdvd3
  refine ⟨hdvd, fun hne x_min x_max hpl hph hql hqh => ?_⟩
  rw [Int.natCast_dvd] at hdvd
  have hpos : 0 < ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)).natAbs := by
    omega
  have hle_abs : 2 ^ (s_t + 1) * 3 ^ m ≤
      ((syracuseIter (p + m) n₀ : ℤ) - (syracuseIter (q + m) n₀ : ℤ)).natAbs :=
    Nat.le_of_dvd hpos hdvd
  omega

/-- Valuation window word of length `L` starting at position `p`. -/
def w9ValWord (n₀ p : ℕ) : ℕ → List ℕ
  | 0 => []
  | L + 1 => syracuseVal (syracuseIter p n₀) :: w9ValWord n₀ (p + 1) L

theorem w9ValWord_length (n₀ p L : ℕ) : (w9ValWord n₀ p L).length = L := by
  induction L generalizing p with
  | zero => rfl
  | succ L ih => simp [w9ValWord, ih]

theorem w9ValWord_eq_iff {n₀ p q L : ℕ} :
    w9ValWord n₀ p L = w9ValWord n₀ q L ↔
      ∀ i < L, syracuseVal (syracuseIter (p + i) n₀) = syracuseVal (syracuseIter (q + i) n₀) := by
  induction L generalizing p q with
  | zero => simp [w9ValWord]
  | succ L ih =>
    simp only [w9ValWord, List.cons.injEq, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := hrest i (by omega)
        rwa [show p + 1 + i = p + (i + 1) by omega, show q + 1 + i = q + (i + 1) by omega] at this
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ L), fun i hi => ?_⟩
      have := hall (i + 1) (by omega)
      rwa [show p + (i + 1) = p + 1 + i by omega, show q + (i + 1) = q + 1 + i by omega] at this

/-- Binary encoding of `{1, 2}`-words into `Finset.range (2 ^ L)`. -/
def w9BinEnc : List ℕ → ℕ
  | [] => 0
  | v :: rest => (v - 1) + 2 * w9BinEnc rest

theorem w9BinEnc_lt {vs : List ℕ} (h12 : ∀ v ∈ vs, v = 1 ∨ v = 2) :
    w9BinEnc vs < 2 ^ vs.length := by
  induction vs with
  | nil => simp [w9BinEnc]
  | cons v rest ih =>
    have hv := h12 v (List.mem_cons_self ..)
    have hr := ih (fun w hw => h12 w (List.mem_cons_of_mem v hw))
    simp only [w9BinEnc, List.length_cons, pow_succ']
    omega

theorem w9BinEnc_inj {us vs : List ℕ}
    (hlen : us.length = vs.length)
    (hu : ∀ v ∈ us, v = 1 ∨ v = 2) (hv : ∀ v ∈ vs, v = 1 ∨ v = 2)
    (heq : w9BinEnc us = w9BinEnc vs) : us = vs := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all
  | cons a as ih =>
    cases vs with
    | nil => simp at hlen
    | cons b bs =>
      have ha := hu a (List.mem_cons_self ..)
      have hb := hv b (List.mem_cons_self ..)
      simp only [w9BinEnc] at heq
      have hab : a = b := by omega
      have hrest : w9BinEnc as = w9BinEnc bs := by omega
      have htail := ih (by simp at hlen; omega)
        (fun w hw => hu w (List.mem_cons_of_mem a hw))
        (fun w hw => hv w (List.mem_cons_of_mem b hw)) hrest
      rw [hab, htail]

/-- **Super-Polynomial Diameter Floor for ALL Primitive `{1, 2}`-Cycles (`∀ K ≥ 1`, ZERO Baker,
ZERO Sieves!)**:
for EVERY primitive `{1, 2}`-cycle of length `K` (`∀ i < K, ∀ j < K, i ≠ j → x_i ≠ x_j`) and EVERY
`L : ℕ` with `2^L < K`, Pigeonhole on the `2^L` binary words of length `L` + Two-Sided `(2, 3)`-Adic
Window Rigidity forces **`2 · 3^L ≤ x_max - x_min`** (`≳ K^{\log_2 3} = K^{1.585}`)! -/
theorem primitive_one_two_cycle_superpoly_diameter_floor {K n₀ L x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (hprim : ∀ i < K, ∀ j < K, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hL : 2 ^ L < K) :
    2 * 3 ^ L ≤ x_max - x_min := by
  let f : ℕ → ℕ := fun p => w9BinEnc (w9ValWord n₀ p L)
  have h12_word : ∀ p, ∀ v ∈ w9ValWord n₀ p L, v = 1 ∨ v = 2 := by
    have haux : ∀ k p, ∀ v ∈ w9ValWord n₀ p k, v = 1 ∨ v = 2 := by
      intro k
      induction k with
      | zero => intro p v hv; simp [w9ValWord] at hv
      | succ k ih =>
        intro p v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · have := w9_val_ge_one hodd p; have := h12 p; omega
        · exact ih (p + 1) v hv
    exact haux L
  have hmaps : ∀ p ∈ Finset.range K, f p ∈ Finset.range (2 ^ L) := by
    intro p _
    rw [Finset.mem_range]
    have hlt := w9BinEnc_lt (h12_word p)
    rwa [w9ValWord_length] at hlt
  have hcard : (Finset.range (2 ^ L)).card < (Finset.range K).card := by
    simp [hL]
  obtain ⟨p, hpK, q, hqK, hpq, hf_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hword_eq : w9ValWord n₀ p L = w9ValWord n₀ q L :=
    w9BinEnc_inj (by rw [w9ValWord_length, w9ValWord_length]) (h12_word p) (h12_word q) hf_eq
  have hleft := w9ValWord_eq_iff.mp hword_eq
  have hp_lt : p < K := Finset.mem_range.mp hpK
  have hq_lt : q < K := Finset.mem_range.mp hqK
  have hne_end : syracuseIter (p + L) n₀ ≠ syracuseIter (q + L) n₀ := by
    rw [← w9_iter_mod_periodic hcyc (p + L), ← w9_iter_mod_periodic hcyc (q + L)]
    apply hprim _ (Nat.mod_lt _ hK) _ (Nat.mod_lt _ hK)
    intro hmod
    have h1 : (p + L) % K = (q + L) % K := hmod
    have hpq' : p % K = q % K := by
      have hsub : ∀ a b, a < K → b < K → (a + L) % K = (b + L) % K → a = b := by
        intro a b ha hb heq
        have hda := Nat.mod_add_div (a + L) K
        have hdb := Nat.mod_add_div (b + L) K
        have : K * ((a + L) / K) + b = K * ((b + L) / K) + a := by linarith
        rcases lt_trichotomy ((a + L) / K) ((b + L) / K) with hlt | he | hgt
        · have : K * ((a + L) / K + 1) ≤ K * ((b + L) / K) := Nat.mul_le_mul_left K (by omega)
          rw [mul_add, mul_one] at this; omega
        · rw [he] at this; omega
        · have : K * ((b + L) / K + 1) ≤ K * ((a + L) / K) := Nat.mul_le_mul_left K (by omega)
          rw [mul_add, mul_one] at this; omega
      rw [Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hq_lt]
      exact hsub p q hp_lt hq_lt h1
    rw [Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hq_lt] at hpq'
    exact hpq hpq'
  have hrig := (two_sided_two_three_adic_window_rigidity (t := 0) hodd hleft
    (fun j hj => False.elim (Nat.not_lt_zero j hj))).2 hne_end x_min x_max
    (hmin _) (hmax _) (hmin _) (hmax _)
  simpa [syracuseExpSum] using hrig

/-- Self-contained Fibonacci numbers `w9Fib 0 = 0, w9Fib 1 = 1, w9Fib (n+2) = w9Fib (n+1) + w9Fib n`. -/
def w9Fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => w9Fib (n + 1) + w9Fib n

/-- Complete list of all `no-(1, 1)` `{1, 2}`-words of length `L` (exact cardinality `w9Fib (L + 2)`!). -/
def w9NoOneOneWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1], [2]]
  | L + 2 => (w9NoOneOneWords (L + 1)).map (2 :: ·) ++ (w9NoOneOneWords L).map (1 :: 2 :: ·)

theorem w9NoOneOneWords_length (L : ℕ) : (w9NoOneOneWords L).length = w9Fib (L + 2) := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    match L with
    | 0 => rfl
    | 1 => rfl
    | L + 2 =>
      simp only [w9NoOneOneWords, List.length_append, List.length_map, w9Fib]
      rw [ih (L + 1) (by omega), ih L (by omega)]
      rfl

theorem w9ValWord_mem_noOneOneWords {n₀ p L : ℕ}
    (hodd : n₀ % 2 = 1)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) :
    w9ValWord n₀ p L ∈ w9NoOneOneWords L := by
  induction L using Nat.strongRecOn generalizing p with
  | ind L ih =>
    match L with
    | 0 => simp [w9ValWord, w9NoOneOneWords]
    | 1 =>
      have hv1 := w9_val_ge_one hodd p
      have hv2 := h12 p
      have h1or2 : syracuseVal (syracuseIter p n₀) = 1 ∨ syracuseVal (syracuseIter p n₀) = 2 := by
        omega
      rcases h1or2 with h1 | h2
      · simp [w9ValWord, w9NoOneOneWords, h1]
      · simp [w9ValWord, w9NoOneOneWords, h2]
    | L + 2 =>
      have hv1 := w9_val_ge_one hodd p
      have hv2 := h12 p
      have h1or2 : syracuseVal (syracuseIter p n₀) = 1 ∨ syracuseVal (syracuseIter p n₀) = 2 := by
        omega
      simp only [w9NoOneOneWords, List.mem_append, List.mem_map]
      rcases h1or2 with h1 | h2
      · right
        have hnext2 : syracuseVal (syracuseIter (p + 1) n₀) = 2 := hno p h1
        refine ⟨w9ValWord n₀ (p + 2) L, ih L (by omega) (p := p + 2), ?_⟩
        simp only [w9ValWord, h1, hnext2, show p + 1 + 1 = p + 2 by rfl]
      · left
        refine ⟨w9ValWord n₀ (p + 1) (L + 1), ih (L + 1) (by omega) (p := p + 1), ?_⟩
        simp only [w9ValWord, h2]

/-- **Super-Quadratic Fibonacci Diameter Floor for ALL Primitive `no-(1, 1)` `{1, 2}`-Cycles
(`∀ K ≥ 1`, ZERO Baker, ZERO Sieves!)**:
since there are ONLY `w9Fib (L + 2)` `no-(1, 1)` binary words of length `L`, whenever
**`w9Fib (L + 2) < K`**, Pigeonhole + Two-Sided `(2, 3)`-Adic Window Rigidity forces:
1. **`2 · 3^L ≤ x_max - x_min`** (`≳ K^{\log_φ 3} = K^{2.283}` SUPER-QUADRATIC in `K`!), AND
2. Under `4 * x_max + 5 < 9 * x_min`, **`8 · 3^L < 5 * x_min`** (SUPER-QUADRATIC lower bound on
   the cycle MINIMUM `x_min` itself!)! -/
theorem primitive_no_one_one_cycle_fibonacci_superquad_diameter_floor
    {K n₀ L x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (hprim : ∀ i < K, ∀ j < K, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hL : w9Fib (L + 2) < K) :
    2 * 3 ^ L ≤ x_max - x_min ∧
    (4 * x_max + 5 < 9 * x_min → 8 * 3 ^ L < 5 * x_min) := by
  let S : Finset (List ℕ) := (w9NoOneOneWords L).toFinset
  have hmaps : ∀ p ∈ Finset.range K, w9ValWord n₀ p L ∈ S := by
    intro p _
    exact List.mem_toFinset.mpr (w9ValWord_mem_noOneOneWords hodd h12 hno)
  have hcard : S.card < (Finset.range K).card := by
    have hle : S.card ≤ (w9NoOneOneWords L).length := List.toFinset_card_le _
    rw [w9NoOneOneWords_length] at hle
    simp only [Finset.card_range]
    omega
  obtain ⟨p, hpK, q, hqK, hpq, hword_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hleft := w9ValWord_eq_iff.mp hword_eq
  have hp_lt : p < K := Finset.mem_range.mp hpK
  have hq_lt : q < K := Finset.mem_range.mp hqK
  have hne_end : syracuseIter (p + L) n₀ ≠ syracuseIter (q + L) n₀ := by
    rw [← w9_iter_mod_periodic hcyc (p + L), ← w9_iter_mod_periodic hcyc (q + L)]
    apply hprim _ (Nat.mod_lt _ hK) _ (Nat.mod_lt _ hK)
    intro hmod
    have hda := Nat.mod_add_div (p + L) K
    have hdb := Nat.mod_add_div (q + L) K
    have hlin : K * ((p + L) / K) + q = K * ((q + L) / K) + p := by linarith
    rcases lt_trichotomy ((p + L) / K) ((q + L) / K) with hlt | he | hgt
    · have : K * ((p + L) / K + 1) ≤ K * ((q + L) / K) := Nat.mul_le_mul_left K (by omega)
      rw [mul_add, mul_one] at this; omega
    · rw [he] at hlin; exact hpq (by omega)
    · have : K * ((q + L) / K + 1) ≤ K * ((p + L) / K) := Nat.mul_le_mul_left K (by omega)
      rw [mul_add, mul_one] at this; omega
  have hrig := (two_sided_two_three_adic_window_rigidity (t := 0) hodd hleft
    (fun j hj => False.elim (Nat.not_lt_zero j hj))).2 hne_end x_min x_max
    (hmin _) (hmax _) (hmin _) (hmax _)
  have hdiam : 2 * 3 ^ L ≤ x_max - x_min := by simpa [syracuseExpSum] using hrig
  refine ⟨hdiam, fun hamp => ?_⟩
  have hle : x_min ≤ x_max := le_trans (hmin 0) (hmax 0)
  omega

end TwoSidedWindowRigidityAndDiameterFloors

/-!
## §4. Mandatory Double Brutal Falsification (`3x - 1` & Primitive Positive `ℤ_{(2)}` Cycles)
## and Master Capstone Theorem
-/

section DoubleFalsificationAndCapstone

/-- **Brutal Falsification #1 (`3x - 1` Cycles Violate BOTH Conservation Towers)**:
1. `3x - 1` `{5, 7}` (`K = 2, S = 3`) violates `k = 1` moment balance (`-2 ≠ +2`) AND `{1, 2}`
   balance (`(5 + 1)/4 = 3/2` not even an integer, `2*(5+1) = 12 ≠ 6 = 7 - 1`).
2. `3x - 1` `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`) violates `mod 3` & `mod 9`
   conservation (`2^{11} ∏ x_j ≡ 8 ≢ 1 mod 9`, `≡ 2 ≢ 1 mod 3`!) AND `k = 1` balance (`-7 ≠ +7`)! -/
theorem falsification_three_x_minus_one_conservation_violations :
    -- {5, 7} (K = 2):
    (2 ^ 1 * 7 = 3 * 5 - 1 ∧ 2 ^ 2 * 5 = 3 * 7 - 1 ∧
     ((2 ^ 1 : ℤ) - 3) * 7 + ((2 ^ 2 : ℤ) - 3) * 5 = -2 ∧
     ¬ (4 ∣ (5 + 1)) ∧ ¬ (8 ∣ (7 - 1))) ∧
    -- {17, 25, 37, 55, 41, 61, 91} (K = 7, S = 11, c_odd = 5):
    (2 ^ 1 * 25 = 3 * 17 - 1 ∧ 2 ^ 1 * 37 = 3 * 25 - 1 ∧ 2 ^ 1 * 55 = 3 * 37 - 1 ∧
     2 ^ 2 * 41 = 3 * 55 - 1 ∧ 2 ^ 1 * 61 = 3 * 41 - 1 ∧ 2 ^ 1 * 91 = 3 * 61 - 1 ∧
     2 ^ 4 * 17 = 3 * 91 - 1 ∧
     (2 ^ 11 * (17 * 25 * 37 * 55 * 41 * 61 * 91)) % 3 = 2 ∧
     (2 ^ 11 * (17 * 25 * 37 * 55 * 41 * 61 * 91)) % 9 = 8 ∧
     ((2 ^ 1 : ℤ) - 3) * 25 + ((2 ^ 1 : ℤ) - 3) * 37 + ((2 ^ 1 : ℤ) - 3) * 55 +
       ((2 ^ 2 : ℤ) - 3) * 41 + ((2 ^ 1 : ℤ) - 3) * 61 + ((2 ^ 1 : ℤ) - 3) * 91 +
       ((2 ^ 4 : ℤ) - 3) * 17 = -7) := by
  decide

/-- **Brutal Falsification #2 (Primitive Positive `ℤ_{(2)}` `3x + 1` Cycles: Local Congruence
Confirmation + Archimedean Diameter-Floor Integrality Separation!)**:
1. On `C₁ = (5/7, 11/7)` (`K = 2, S = 4, D = 7, c_odd = 2`), `C₂ = (23/5, 37/5, 29/5)`
   (`K = 3, S = 5, D = 5, c_odd = 1`), and `C₁₀` (`v = [1,2,1,2,2, 2,1,2,1,2]`, `K = 10, S = 16,
   D = 6,487, c_odd = 4`): our exact `mod 9` & `mod 27` pure-`v` laws and `k = 1, 2, 3` shifted
   monomial identities hold verbatim in `ℤ_{(2)} × ℤ_{(3)}`.
2. **Global `ℕ`-Integrality Separation of `primitive_no_one_one_cycle_fibonacci_superquad_diameter_floor`**:
   on the primitive `no-(1, 1)` `{1, 2}` `ℤ_{(2)}` cycle `C₁₀` (`K = 10 > w9Fib 6 = 8`, `L = 4`,
   `D = 6,487`), the `4`-letter word `[1, 2, 1, 2]` repeats before indices `0` (`num = 185,293`)
   and `4` (`num = 243,127`), locking `162 ∣ (243,127 - 185,293)` in `ℤ`, YET the archimedean
   diameter `(322,007 - 139,597) / 6,487 = 182,410 / 6,487 < 29 < 162 = 2 · 3^4` strictly VIOLATES
   the `ℕ` diameter floor (`182,410 < 1,050,894 = 2 · 3^4 · 6,487`)! -/
theorem falsification_z2_local_laws_and_diameter_integrality_separation :
    -- (1) C₂ = (23/5, 37/5, 29/5) (D = 5, K = 3, S = 5, c_odd = 1):
    -- Exact mod 9 & mod 27 (using 5^{-1} ≡ 11 mod 27):
    ((2 ^ 5 * (23 * 37 * 29) * 11 ^ 3) % 9 = (1 + 3 * (3 + 1)) % 9 ∧
     (2 ^ 5 * (23 * 37 * 29) * 11 ^ 3) % 27 =
       (1 + 3 * ((23 + 37 + 29) * 11) + 18 * ((3 + 1) ^ 2 + 2 * 3)) % 27 ∧
     -- Exact shifted-monomial k=1, k=2 on C₂ (u_0 = (23+5)/(4*5) = 7/5, s_1 = (37-5)/(8*5) = 4/5, s_2 = (29-5)/(8*5) = 3/5):
     (7 : ℕ) = 4 + 3 ∧ 5 * 7 ^ 2 = 7 * (4 ^ 2 + 3 ^ 2) + 2 * 5 * (4 + 3) ∧
     19 * 7 ^ 3 = 37 * (4 ^ 3 + 3 ^ 3) + 21 * 5 * (4 ^ 2 + 3 ^ 2) + 3 * 5 ^ 2 * (4 + 3)) ∧
    -- (2) C₁₀ (K = 10 > w9Fib 6 = 8, L = 4, D = 6,487): valid primitive Z_(2) no-(1,1) cycle
    --     obeying 162 ∣ (num[4] - num[0]) YET strictly violating 2 * 3^4 <= x_max - x_min!
    (w9Fib (4 + 2) = 8 ∧ 8 < 10 ∧
     let D := 6487
     let xs : List ℕ := [185293, 281183, 212509, 322007, 243127, 183967, 139597, 212639, 161101, 244895]
     let vs : List ℕ := [1, 2, 1, 2, 2, 2, 1, 2, 1, 2]
     ((List.range 10).all fun i =>
       2 ^ (vs.getD i 0) * xs.getD ((i + 1) % 10) 0 == 3 * xs.getD i 0 + D) = true ∧
     (162 ∣ (243127 - 185293)) ∧
     (322007 - 139597 < 2 * 3 ^ 4 * D)) := by
  decide

/-- **Phase 25 Pillar 2 Wave 9 Master Capstone**:
bundles ALL FOUR ALL-`K` global cycle obstruction theories:
1. Pure-valuation `3`-adic conservation tower (`mod 3`, `mod 9` locking `∏ x_j mod 9` by
   `(K, c_odd, S)` alone, and `mod 27` locking `2^S ∏ x_j mod 27` purely by valuation `2`-grams!),
2. Arbitrary-`v` exact polynomial moment tower (`∀ k ≥ 1`) & arbitrary-`v` `2`-adic integer balance,
3. `{1, 2}`-cycle shifted-monomial `(x ± 1)^k` duality (`∀ k ≥ 1`, `10 ∣ ∑ s(s+1)`, `14 ∣ ∑ u(u+1)`),
   exact quadratic `v = 2`-sector variance / Bhatia–Davis / Popoviciu floors, & zero-sieve linear
   amplitude floor `4 x_min + 7 < 3 x_max`,
4. Two-sided `(2, 3)`-adic window rigidity `2^{s_t + 1} · 3^m ∣ (x_{p+m} - x_{q+m})` + Pigeonhole
   super-polynomial (`2^L < K ⇒ 2 · 3^L ≤ x_max - x_min`) and super-quadratic Fibonacci
   (`w9Fib (L + 2) < K ⇒ 2 · 3^L ≤ x_max - x_min ∧ (4 x_max + 5 < 9 x_min → 8 · 3^L < 5 x_min)`)
   diameter floors,
5. Full `3x - 1` & `ℤ_{(2)}` double brutal falsification! -/
theorem three_adic_symmetric_tower_shifted_monomial_balance_and_two_sided_window_rigidity_master :
    -- (1) ALL-K 3-adic pure-v conservation tower (mod 3, 9, 27) & arbitrary-v 2-adic balance:
    (∀ K n₀ : ℕ, n₀ % 2 = 1 → 0 < K → syracuseIter K n₀ = n₀ →
      let S := syracuseExpSum K n₀
      let c_odd := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card
      let prodX := ∏ j ∈ Finset.range K, syracuseIter j n₀
      let twoGramSum := ∑ j ∈ Finset.range K,
        5 ^ syracuseVal (syracuseIter (j + 1) n₀) *
          (4 + 3 * (syracuseVal (syracuseIter j n₀) % 2))
      (2 ^ S * prodX) % 9 = (1 + 3 * (K + c_odd)) % 9 ∧
      prodX % 9 = (5 ^ S * (1 + 3 * (K + c_odd))) % 9 ∧
      (2 ^ S * prodX) % 27 = (1 + 3 * twoGramSum + 18 * ((K + c_odd) ^ 2 + 2 * K)) % 27 ∧
      ∑ j ∈ (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1),
        (syracuseIter j n₀ + 1) / 4 =
      ∑ j ∈ (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀)),
        ((2 ^ syracuseVal (syracuseIter j n₀) - 3) * syracuseIter j n₀ - 1) /
          2 ^ (syracuseVal (syracuseIter j n₀) + 1)) ∧
    -- (2) {1, 2}-cycle ALL-k shifted-monomial duality + quadratic variance & amplitude floors:
    (∀ K n₀ s_min s_max x_min x_max : ℕ, n₀ % 2 = 1 → 1 < n₀ → 0 < K →
      syracuseIter K n₀ = n₀ → (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      (∀ j < K, syracuseVal (syracuseIter j n₀) = 2 → s_min ≤ (syracuseIter j n₀ - 1) / 8) →
      (∀ j < K, syracuseVal (syracuseIter j n₀) = 2 → (syracuseIter j n₀ - 1) / 8 ≤ s_max) →
      (∀ j, x_min ≤ syracuseIter j n₀) → (∀ j, syracuseIter j n₀ ≤ x_max) →
      let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
      let I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
      let a := I₁.card
      let b := I₂.card
      let M := ∑ j ∈ I₂, (syracuseIter j n₀ - 1) / 8
      7 * a < 5 * b ∧ 2 * b < 3 * a ∧
      4 * (5 * b - 7 * a) * M ^ 2 ≤ 7 * a * b ^ 2 * (s_max - s_min) ^ 2 + 8 * a * b * M ∧
      4 * x_min + 7 < 3 * x_max) ∧
    -- (3) Super-polynomial {1, 2} & super-quadratic Fibonacci no-(1, 1) diameter floors:
    (∀ K n₀ L x_min x_max : ℕ, n₀ % 2 = 1 → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ i < K, ∀ j < K, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀) →
      (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      (∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) →
      (∀ j, x_min ≤ syracuseIter j n₀) → (∀ j, syracuseIter j n₀ ≤ x_max) →
      w9Fib (L + 2) < K →
      2 * 3 ^ L ≤ x_max - x_min ∧ (4 * x_max + 5 < 9 * x_min → 8 * 3 ^ L < 5 * x_min)) ∧
    -- (4) Full 3x - 1 + Z_(2) double brutal falsification:
    ((2 ^ 11 * (17 * 25 * 37 * 55 * 41 * 61 * 91)) % 9 = 8 ∧
     w9Fib (4 + 2) = 8 ∧ (162 ∣ (243127 - 185293)) ∧ 322007 - 139597 < 2 * 3 ^ 4 * 6487) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K n₀ hodd hK hcyc
    have h9 := all_K_three_adic_mod3_and_mod9_pure_v_conservation hodd hcyc
    have h27 := all_K_three_adic_mod27_pure_v_conservation hodd hK hcyc
    have hbal := all_K_arbitrary_v_two_adic_integer_balance hodd hcyc
    exact ⟨h9.2.2.1, h9.2.2.2.2, h27.2.2, hbal.2.2⟩
  · intro K n₀ s_min s_max x_min x_max hodd hgt hK hcyc h12 hsmin hsmax hxmin hxmax
    have hv := one_two_cycle_quadratic_variance_bhatia_davis_and_amp_floors
      hodd hgt hK hcyc h12 hsmin hsmax hxmin hxmax
    exact ⟨hv.1, hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2⟩
  · intro K n₀ L x_min x_max hodd hK hcyc hprim h12 hno hmin hmax hL
    exact primitive_no_one_one_cycle_fibonacci_superquad_diameter_floor
      hodd hK hcyc hprim h12 hno hmin hmax hL
  · exact ⟨falsification_three_x_minus_one_conservation_violations.2.2.2.2.2.2.2.2.2.1,
      falsification_z2_local_laws_and_diameter_integrality_separation.2.1,
      falsification_z2_local_laws_and_diameter_integrality_separation.2.2.2.2.1,
      falsification_z2_local_laws_and_diameter_integrality_separation.2.2.2.2.2⟩

end DoubleFalsificationAndCapstone

end ThreeAdicMomentWindowRigidity

end
