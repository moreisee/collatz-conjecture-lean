module

public import Collatz.TwoAdicVolkenbornIntegrals
public import Collatz.CollatzTransferOperatorAndRuelleZeta
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# `2`-Adic Collatz–Bernoulli Volkenborn Moments, Cumulants, All-4 Valuation Laws, Clausen–von Staudt Denominators, & `2`-Adic Kubota–Leopoldt `C^ω` Analyticity

This module develops the complete unconditional arithmetic and `2`-adic analytic theory of the
Collatz–Bernoulli Volkenborn moments `μ_n(a, b) = ∫_{ℤ_2} (Φ_{a,b}^{-1}(w))^n dμ_{Volk}(w)`,
centered moments `μ_n^c(a, b)`, and cumulants `κ_n(a, b)` for ALL odd `a ≥ 3` and odd `b ∈ ℤ`.

## Main Results (5 Unconditional Pillars)

1. **Part 1 — Exact Moments, Centered Moments, Cumulants, Formal EGFs, & `(a^2 - 1)` Divisibility**:
   - `collatzMoment a ha b n := invFunctional ha b (X ^ n)` with direct Volkenborn integral bridge
     `hasVolkenbornIntegral_affPsi_pow`.
   - Exact linear recurrence `(2 a^n - 2^n (a^n + 1)) μ_n = ∑_{j=0}^{n-1} C(n, j) 2^j (-b)^{n-j} μ_j`,
     formal EGF equations `2 G(t) = G(2t) + e^{-bt/a} G(2t/a)` and
     `2 H(t) = e^{bt/2} H(2t) + e^{-bt/2} H(2t/a)`, exact closed forms (`μ_0..μ_3, κ_1..κ_3`),
     and universal `(a^2 - 1)` divisibility of all odd cleared-denominator moments `μ_{2m+1}, μ_{2m+1}^c, κ_{2m+1}`.
2. **Part 2 — ALL FOUR Universal `2`-Adic Valuation Laws (`v := padicValInt 2 (a^2 - 1) ≥ 3`, ALL `m ≥ 1`)**:
   - Law 1 (even raw moments): `padicValRat 2 (μ_{2m}(a, b)) = -1` and `‖(μ_{2m}(a, b) : ℚ_[2])‖ = 2`.
   - Law 2 (odd raw moments): `padicValRat 2 (μ_{2m+1}(a, b)) = v + padicValNat 2 m`.
   - Law 3 (centered even moments): `padicValRat 2 (μ_{2m}^c(a, b)) = -(2 * m : ℤ)`.
   - Law 4 (cumulants): `padicValRat 2 (κ_{2m}(a, b)) = -2 - padicValNat 2 m` AND
     `padicValRat 2 (κ_{2m+1}(a, b)) = v - 2` (CONSTANT independent of `m`!).
3. **Part 3 — Collatz Clausen–von Staudt Denominator Theorem**:
   - `D_n(a) = 2 a^n - 2^n (a^n + 1) < 0` (`D_n(a) ≠ 0`), `Nat.Coprime a |D_n(a)|` ⇒
     `0 ≤ padicValRat p (μ_n(a, b))` for every prime `p ∣ a`.
   - For every odd prime `p ∤ a`, `(p - 1) ∣ n → (p : ℤ) ∣ D_n(a)` (certified `5, 7, 13 ∣ D_{12}(3)`).
4. **Part 4 — `2`-Adic Collatz Kubota–Leopoldt `C^ω` Analyticity (Mahler Slope `3`), Mod-`32`, Mod-`256`, & Full Kummer Tower**:
   - Euler-factor-removed unit Volkenborn integral
     `f^*(m) := (2 - 2^{2m}) μ_{2m}(a, b) = 2 ∫_{ℤ_2^×} (Φ_{a,b}^{-1}(w))^{2m} dμ_{Volk}(w)`.
   - Sharp Mahler slope-`3` `C^ω` analyticity: `v_2(Δ^k f^*(0)) ≥ 3k - 1` for ALL `k ≥ 1`
     (`‖a_k(f^*)‖_2 ≤ 2 · 8^{-k}`), contrasted with exact discontinuity of raw `2 μ_{2m}`.
   - Universal Mod-`32` Kummer congruence `2 μ_{2m}(a, 1) ≡ 1 + (a^2 - 13) m (mod 32)` (`m ≥ 3`),
     exact Collatz Mod-`256` quadratic law `f^*(m) ≡ 1 + 76 m + 16 m^2 (mod 256)` (`m ≥ 0`) and
     `2 μ_{2m}(3, 1) ≡ 1 + 76 m + 16 m^2 (mod 128)` (`m ≥ 4`), and exact full `2`-adic Kummer
     step tower `v_2(f^*(m + 2^{r-1}) - f^*(m)) = r + 1` (`∀ m ≥ 0`) and
     `v_2(μ_{2m + 2^r} - μ_{2m}) = r` (`∀ 2m ≥ r + 3`).
5. **Part 5 — Master Capstone**: `collatz_bernoulli_volkenborn_moments_master`.
-/

@[expose] public section

namespace CollatzBernoulliVolkenbornMoments

open scoped BigOperators
open Polynomial Filter Topology

/-! ============================================================================
# Part 0: Elementary `2`-Adic Valuation Algebra (`v2Ge`, LTE, Binomial Absorption)
============================================================================ -/

/-- `2`-adic integrality predicate `q ∈ 2^k ℤ_{(2)}`, cleanly handling `q = 0`
(since Mathlib sets `padicValRat 2 0 = 0`). -/
def v2Ge (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat 2 q

theorem v2Ge_zero (k : ℤ) : v2Ge k 0 := Or.inl rfl

theorem v2Ge_of_eq {k : ℤ} {q : ℚ} (h : padicValRat 2 q = k) : v2Ge k q :=
  Or.inr (le_of_eq h.symm)

theorem v2Ge_mono {k₁ k₂ : ℤ} {q : ℚ} (hle : k₁ ≤ k₂) (h : v2Ge k₂ q) : v2Ge k₁ q :=
  h.elim Or.inl (fun h2 => Or.inr (le_trans hle h2))

theorem v2Ge_neg {k : ℤ} {q : ℚ} (h : v2Ge k q) : v2Ge k (-q) := by
  rcases h with rfl | hq
  · exact Or.inl (by simp)
  · right; rwa [padicValRat.neg]

theorem v2Ge_add {k : ℤ} {q r : ℚ} (hq : v2Ge k q) (hr : v2Ge k r) : v2Ge k (q + r) := by
  by_cases hqr : q + r = 0
  · exact Or.inl hqr
  · right
    rcases hq with rfl | hq'
    · simpa using hr.resolve_left (by simpa using hqr)
    · rcases hr with rfl | hr'
      · simpa using hq'
      · exact le_trans (le_min hq' hr') (padicValRat.min_le_padicValRat_add hqr)

theorem v2Ge_sub {k : ℤ} {q r : ℚ} (hq : v2Ge k q) (hr : v2Ge k r) : v2Ge k (q - r) := by
  rw [sub_eq_add_neg]; exact v2Ge_add hq (v2Ge_neg hr)

theorem v2Ge_mul {k₁ k₂ : ℤ} {q r : ℚ} (hq : v2Ge k₁ q) (hr : v2Ge k₂ r) :
    v2Ge (k₁ + k₂) (q * r) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [v2Ge_zero]
  · by_cases hr0 : r = 0
    · subst hr0; simp [v2Ge_zero]
    · right
      rw [padicValRat.mul hq0 hr0]
      exact add_le_add (hq.resolve_left hq0) (hr.resolve_left hr0)

theorem v2Ge_sum {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, v2Ge k (f i)) : v2Ge k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v2Ge_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v2Ge_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem v2Ge_intCast_zero (z : ℤ) : v2Ge 0 (z : ℚ) := by
  right; rw [padicValRat.of_int]; exact Nat.cast_nonneg _

theorem v2Ge_natCast_zero (n : ℕ) : v2Ge 0 (n : ℚ) := by
  have : (n : ℚ) = ((n : ℤ) : ℚ) := by push_cast; rfl
  rw [this]; exact v2Ge_intCast_zero (n : ℤ)

theorem v2Ge_two_pow (n : ℕ) : v2Ge (n : ℤ) ((2 : ℚ) ^ n) := by
  right
  rw [padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.self (by omega), mul_one]

theorem padicValRat_two_pow (n : ℕ) : padicValRat 2 ((2 : ℚ) ^ n) = (n : ℤ) := by
  rw [padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.self (by omega), mul_one]

theorem padicValRat_intCast_odd {z : ℤ} (hz : Odd z) : padicValRat 2 (z : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hndvd : ¬((2 : ℤ) ∣ z) := by rcases hz with ⟨k, rfl⟩; omega
  have hz0 : z ≠ 0 := by rcases hz with ⟨k, rfl⟩; omega
  have hv : padicValInt 2 z = 0 := by
    rw [padicValInt, Nat.multiplicity_eq_zero_iff]
    right; right
    intro h2
    exact hndvd (Int.natCast_dvd.mpr h2)
  simp [hv]

theorem padicValRat_natCast_odd {n : ℕ} (hn : Odd n) : padicValRat 2 (n : ℚ) = 0 := by
  have h : (n : ℚ) = ((n : ℤ) : ℚ) := by push_cast; rfl
  rw [h]
  exact padicValRat_intCast_odd (by rcases hn with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩)

theorem padicValRat_natCast_eq (n : ℕ) : padicValRat 2 (n : ℚ) = (padicValNat 2 n : ℤ) := by
  rw [padicValRat.of_nat, Nat.padicValNat_def]

theorem v2Ge_intCast_of_dvd {k : ℕ} {z : ℤ} (hdvd : (2 : ℤ) ^ k ∣ z) : v2Ge (k : ℤ) (z : ℚ) := by
  rcases hdvd with ⟨c, rfl⟩
  push_cast
  have h := v2Ge_mul (v2Ge_two_pow k) (v2Ge_intCast_zero c)
  simpa using h

/-- Strict ultrametric domination: if `q ≠ 0`, `v_2(q) = k`, and `v_2(r) ≥ k + 1`,
then `q + r ≠ 0` and `v_2(q + r) = k`. -/
theorem v2_add_of_gt {k : ℤ} {q r : ℚ} (hq0 : q ≠ 0) (hq : padicValRat 2 q = k)
    (hr : v2Ge (k + 1) r) : q + r ≠ 0 ∧ padicValRat 2 (q + r) = k := by
  rcases hr with rfl | hr'
  · simpa using ⟨hq0, hq⟩
  · by_cases hr0 : r = 0
    · subst hr0; simpa using ⟨hq0, hq⟩
    · have hne_val : padicValRat 2 q ≠ padicValRat 2 r := by omega
      have hqr0 : q + r ≠ 0 := by
        intro hsum
        have heq : r = -q := by linarith
        rw [heq, padicValRat.neg] at hne_val
        exact hne_val rfl
      refine ⟨hqr0, ?_⟩
      rw [padicValRat.add_eq_min hqr0 hq0 hr0 hne_val]
      omega

theorem v2_sub_of_gt {k : ℤ} {q r : ℚ} (hq0 : q ≠ 0) (hq : padicValRat 2 q = k)
    (hr : v2Ge (k + 1) r) : q - r ≠ 0 ∧ padicValRat 2 (q - r) = k := by
  rw [sub_eq_add_neg]
  exact v2_add_of_gt hq0 hq (v2Ge_neg hr)

theorem v2Ge_iff_norm_Q2 {k : ℤ} {q : ℚ} :
    v2Ge k q ↔ ‖(q : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-k) := by
  by_cases hq : q = 0
  · subst hq
    simp [v2Ge_zero]
    positivity
  · have hqQ : (q : ℚ_[2]) ≠ 0 := Rat.cast_ne_zero.mpr hq
    rw [Padic.norm_eq_zpow_neg_valuation hqQ, Padic.valuation_ratCast]
    unfold v2Ge
    simp only [hq, false_or]
    constructor
    · intro h
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg h)
    · intro h
      have hle := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
      omega

theorem padicValNat_two_le_sub_one {n : ℕ} (hn : 1 ≤ n) : padicValNat 2 n ≤ n - 1 := by
  rw [Nat.padicValNat_def]
  have hpow : 2 ^ multiplicity 2 n ≤ n :=
    Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 n)
  have hlt : ∀ t : ℕ, t < 2 ^ t := fun t => Nat.lt_two_pow_self
  have := hlt (multiplicity 2 n)
  omega

theorem padicValNat_two_mul {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (by omega) (by omega)]
  have hm2 : multiplicity 2 2 = 1 := by simp
  rw [hm2]

theorem padicValNat_two_odd {k : ℕ} (hk : k % 2 ≠ 0) :
    padicValNat 2 k = 0 := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  right; right; omega

theorem padicValNat_two_pow (r : ℕ) :
    padicValNat 2 (2 ^ r) = r := by
  rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- Elementary `2`-adic Lifting the Exponent (LTE) lemma:
for every odd `a ≥ 3` and every `k ≥ 1`,
`padicValInt 2 ((a : ℤ) ^ (2 * k) - 1) = padicValInt 2 ((a : ℤ) ^ 2 - 1) + padicValNat 2 k`. -/
theorem padicValInt_two_ge_three_of_odd_sq_sub_one {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) :
    3 ≤ padicValInt 2 ((a : ℤ) ^ 2 - 1) := by
  rcases ha with ⟨t, rfl⟩
  have h8 : (2 : ℤ) ^ 3 ∣ (((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1) := by
    have hfac : (((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1) = 4 * (t : ℤ) * ((t : ℤ) + 1) := by
      push_cast; ring
    rw [hfac]
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · refine ⟨(s : ℤ) * (2 * (s : ℤ) + 1), ?_⟩; push_cast; ring
    · refine ⟨(2 * (s : ℤ) + 1) * ((s : ℤ) + 1), ?_⟩; push_cast; ring
  have hne : (((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1) ≠ 0 := by
    have h3z : (3 : ℤ) ≤ ((2 * t + 1 : ℕ) : ℤ) := by exact_mod_cast ha3
    nlinarith
  have hv := v2Ge_intCast_of_dvd h8
  have hq : (((((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne
  have hle := hv.resolve_left hq
  rw [padicValRat.of_int] at hle
  exact_mod_cast hle

theorem padicValInt_pow_even_sub_one {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    padicValInt 2 ((a : ℤ) ^ (2 * k) - 1) =
      padicValInt 2 ((a : ℤ) ^ 2 - 1) + padicValNat 2 k := by
  -- Step 1: odd exponent preserves v_2
  have hodd_step : ∀ u : ℕ, Odd u →
      padicValInt 2 ((a : ℤ) ^ (2 * u) - 1) = padicValInt 2 ((a : ℤ) ^ 2 - 1) := by
    intro u hu
    have hgeom : (a : ℤ) ^ (2 * u) - 1 =
        ((a : ℤ) ^ 2 - 1) * ∑ i ∈ Finset.range u, ((a : ℤ) ^ 2) ^ i := by
      rw [pow_mul]
      exact (geom_sum_mul ((a : ℤ) ^ 2) u).symm.trans (by ring)
    have hsum_odd : Odd (∑ i ∈ Finset.range u, ((a : ℤ) ^ 2) ^ i) := by
      have hmod : (∑ i ∈ Finset.range u, ((a : ℤ) ^ 2) ^ i) % 2 = (u : ℤ) % 2 := by
        have h1 : ∀ i : ℕ, (((a : ℤ) ^ 2) ^ i) % 2 = 1 := by
          intro i
          have ha2 : ((a : ℤ) ^ 2) % 2 = 1 := by
            rcases ha with ⟨s, rfl⟩
            have hsq : ((2 * s + 1 : ℕ) : ℤ) ^ 2 = 2 * (2 * (s : ℤ) ^ 2 + 2 * (s : ℤ)) + 1 := by
              push_cast; ring
            rw [hsq]; omega
          induction i with
          | zero => simp
          | succ i ih => rw [pow_succ, Int.mul_emod, ih, ha2]; decide
        have hsum_eq : ∀ N : ℕ, (∑ i ∈ Finset.range N, ((a : ℤ) ^ 2) ^ i) % 2 =
            (∑ i ∈ Finset.range N, (((a : ℤ) ^ 2) ^ i) % 2) % 2 := by
          intro N
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Int.add_emod, ih]
            conv_rhs => rw [Int.add_emod, Int.emod_emod]
        rw [hsum_eq u]
        have hones : ∑ i ∈ Finset.range u, (((a : ℤ) ^ 2) ^ i) % 2 = (u : ℤ) := by
          simp [h1]
        rw [hones]
      rcases hu with ⟨s, rfl⟩
      have h2 : (∑ i ∈ Finset.range (2 * s + 1), ((a : ℤ) ^ 2) ^ i) % 2 = 1 := by
        rw [hmod]; omega
      exact Int.odd_iff.mpr h2
    have hne1 : (a : ℤ) ^ 2 - 1 ≠ 0 := by
      have h3z : (3 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha3
      nlinarith
    have hne2 : (∑ i ∈ Finset.range u, ((a : ℤ) ^ 2) ^ i) ≠ 0 := by
      rcases hsum_odd with ⟨s, hs⟩; omega
    have hQ : padicValRat 2 (((a : ℤ) ^ (2 * u) - 1 : ℤ) : ℚ) =
        padicValRat 2 (((a : ℤ) ^ 2 - 1 : ℤ) : ℚ) := by
      rw [hgeom, Int.cast_mul, padicValRat.mul (Int.cast_ne_zero.mpr hne1) (Int.cast_ne_zero.mpr hne2),
          padicValRat_intCast_odd hsum_odd, add_zero]
    rw [padicValRat.of_int, padicValRat.of_int] at hQ
    exact_mod_cast hQ
  -- Step 2: doubling adds exactly 1 when x ≡ 1 (mod 4)
  have hdouble : ∀ x : ℤ, x % 4 = 1 → x ≠ 1 →
      padicValInt 2 (x ^ 2 - 1) = padicValInt 2 (x - 1) + 1 := by
    intro x hx4 hne1
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hne1
    have hxp1_ne : x + 1 ≠ 0 := by omega
    have hxp1_val : padicValRat 2 ((x + 1 : ℤ) : ℚ) = 1 := by
      have heq : x + 1 = 2 * ((x + 1) / 2) := by omega
      have hodd_half : Odd ((x + 1) / 2) := Int.odd_iff.mpr (by omega)
      have hne_half : ((x + 1) / 2 : ℤ) ≠ 0 := by rcases hodd_half with ⟨s, hs⟩; omega
      conv_lhs => rw [heq]
      rw [Int.cast_mul, Int.cast_ofNat, padicValRat.mul (by norm_num) (Int.cast_ne_zero.mpr hne_half),
          padicValRat_intCast_odd hodd_half, add_zero]
      exact padicValRat.self (by omega)
    have hQ : padicValRat 2 ((x ^ 2 - 1 : ℤ) : ℚ) = padicValRat 2 ((x - 1 : ℤ) : ℚ) + 1 := by
      rw [hfac, Int.cast_mul,
          padicValRat.mul (Int.cast_ne_zero.mpr hx1_ne) (Int.cast_ne_zero.mpr hxp1_ne), hxp1_val]
    rw [padicValRat.of_int, padicValRat.of_int] at hQ
    exact_mod_cast hQ
  -- Step 3: decompose k = 2^r * u with u odd
  rw [Nat.padicValNat_def]
  have hdecomp : ∃ r u : ℕ, Odd u ∧ k = 2 ^ r * u := by
    refine ⟨multiplicity 2 k, k / 2 ^ multiplicity 2 k, ?_, ?_⟩
    · have hndvd : ¬(2 ∣ k / 2 ^ multiplicity 2 k) := by
        intro h2
        have hd : 2 ^ (multiplicity 2 k + 1) ∣ k := by
          rw [pow_succ]
          obtain ⟨c, hc⟩ := h2
          refine ⟨c, ?_⟩
          have hd0 : 2 ^ multiplicity 2 k ∣ k := pow_multiplicity_dvd 2 k
          calc k = 2 ^ multiplicity 2 k * (k / 2 ^ multiplicity 2 k) := (Nat.mul_div_cancel' hd0).symm
            _ = 2 ^ multiplicity 2 k * (2 * c) := by rw [hc]
            _ = 2 ^ multiplicity 2 k * 2 * c := by ring
        have hle := (multiplicity_dvd_iff_le (by omega : k ≠ 0)).mp hd
        omega
      exact Nat.odd_iff.mpr (by omega)
    · exact (Nat.mul_div_cancel' (pow_multiplicity_dvd 2 k)).symm
  obtain ⟨r, u, hu, hk_eq⟩ := hdecomp
  have hr_eq : multiplicity 2 k = r := by
    have hu0 : u ≠ 0 := by rcases hu with ⟨s, rfl⟩; omega
    have hu_val : multiplicity 2 u = 0 := by
      rw [Nat.multiplicity_eq_zero_iff]; right; right
      rcases hu with ⟨s, rfl⟩; omega
    rw [hk_eq, Nat.multiplicity_mul (by positivity) hu0, Nat.multiplicity_prime_pow, hu_val, add_zero]
  rw [hr_eq, hk_eq]
  clear hk_eq hr_eq hk k
  induction r with
  | zero => simpa using hodd_step u hu
  | succ r ih =>
    have hpow : (a : ℤ) ^ (2 * (2 ^ (r + 1) * u)) = ((a : ℤ) ^ (2 * (2 ^ r * u))) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow]
    have hx4 : ((a : ℤ) ^ (2 * (2 ^ r * u))) % 4 = 1 := by
      have ha2 : ((a : ℤ) ^ 2) % 4 = 1 := by
        rcases ha with ⟨s, rfl⟩
        have hsq : ((2 * s + 1 : ℕ) : ℤ) ^ 2 = 4 * ((s : ℤ) ^ 2 + (s : ℤ)) + 1 := by
          push_cast; ring
        rw [hsq]; omega
      rw [pow_mul]
      set n := 2 ^ r * u
      induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ, Int.mul_emod, ihn, ha2]; decide
    have hne1 : (a : ℤ) ^ (2 * (2 ^ r * u)) ≠ 1 := by
      have hu1 : 1 ≤ u := by rcases hu with ⟨s, rfl⟩; omega
      have he : 1 ≤ 2 * (2 ^ r * u) := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; nlinarith
      have hgt : (1 : ℤ) < (a : ℤ) ^ (2 * (2 ^ r * u)) :=
        one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
      omega
    rw [hdouble _ hx4 hne1, ih]
    omega

/-- Binomial `2`-adic absorption: for `1 ≤ r ≤ n`,
`v_2(C(n, r)) + v_2(r) ≥ v_2(n + 1 - r)`. -/
theorem choose_v2_absorption {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    padicValNat 2 (n + 1 - r) ≤ padicValNat 2 (Nat.choose n r) + padicValNat 2 r := by
  simp only [Nat.padicValNat_def]
  have hid : Nat.choose n r * r = Nat.choose n (r - 1) * (n + 1 - r) := by
    have h := Nat.choose_succ_right_eq n (r - 1)
    have hr' : r - 1 + 1 = r := by omega
    have hsub : n - (r - 1) = n + 1 - r := by omega
    rw [hr', hsub] at h
    exact h
  have hch_ne : Nat.choose n r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
  have hch1_ne : Nat.choose n (r - 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hr_ne : r ≠ 0 := by omega
  have hsub_ne : n + 1 - r ≠ 0 := by omega
  have hv := congrArg (multiplicity 2) hid
  rw [Nat.multiplicity_mul hch_ne hr_ne, Nat.multiplicity_mul hch1_ne hsub_ne] at hv
  omega

/-- Standard binomial absorption: for `1 ≤ r ≤ n`,
`v_2(n) ≤ v_2(C(n, r)) + v_2(r)`. -/
theorem choose_v2_top_absorption {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    padicValNat 2 n ≤ padicValNat 2 (Nat.choose n r) + padicValNat 2 r := by
  simp only [Nat.padicValNat_def]
  have hid : Nat.choose n r * r = n * Nat.choose (n - 1) (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    have hn' : n - 1 + 1 = n := by omega
    have hr' : r - 1 + 1 = r := by omega
    rw [hn', hr'] at h
    linarith
  have hch_ne : Nat.choose n r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
  have hch1_ne : Nat.choose (n - 1) (r - 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hv := congrArg (multiplicity 2) hid
  rw [Nat.multiplicity_mul hch_ne (by omega), Nat.multiplicity_mul (by omega) hch1_ne] at hv
  omega

/-! ============================================================================
# Part 1: Collatz–Bernoulli Moments `μ_n`, Centered Moments `μ_n^c`, Cumulants
#         `κ_n`, Formal EGFs, Exact Closed Forms, & `(a^2 - 1)` Divisibility
============================================================================ -/

/-- Exact Collatz denominator `D_n(a) = 2 a^n - 2^n (a^n + 1)` in `ℤ`. -/
def collatzDenom (a : ℤ) (n : ℕ) : ℤ :=
  2 * a ^ n - 2 ^ n * (a ^ n + 1)

theorem collatzDenom_neg {a : ℤ} (ha : 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    collatzDenom a n < 0 := by
  unfold collatzDenom
  have ha_pos : 0 < a ^ n := by positivity
  have h2n : (2 : ℤ) ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact_mod_cast this
  nlinarith

theorem collatzDenom_ne_zero {a : ℤ} (ha : 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    collatzDenom a n ≠ 0 :=
  ne_of_lt (collatzDenom_neg ha hn)

theorem collatzDenomQ_ne_zero {a : ℚ} (ha : 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    (2 * a ^ n - (2 : ℚ) ^ n * (a ^ n + 1)) ≠ 0 := by
  have ha_pos : (0 : ℚ) < a ^ n := by positivity
  have h2n : (2 : ℚ) ≤ (2 : ℚ) ^ n := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact_mod_cast this
  nlinarith

/-- Exact `2`-adic valuation of `D_n(a)` for odd `a ≥ 3` and `n ≥ 2`: `v_2(D_n(a)) = 1`. -/
theorem padicValRat_collatzDenom {a : ℕ} (ha : Odd a) {n : ℕ} (hn : 2 ≤ n) :
    padicValRat 2 ((collatzDenom (a : ℤ) n : ℤ) : ℚ) = 1 := by
  unfold collatzDenom
  push_cast
  have hq0 : (2 : ℚ) * (a : ℚ) ^ n ≠ 0 := by
    have : a ≠ 0 := by rcases ha with ⟨s, rfl⟩; omega
    positivity
  have hq_val : padicValRat 2 ((2 : ℚ) * (a : ℚ) ^ n) = 1 := by
    have ha_odd : Odd (a ^ n) := Odd.pow ha
    have ha_ne : (a : ℚ) ≠ 0 := by rcases ha with ⟨s, rfl⟩; positivity
    rw [padicValRat.mul (by norm_num) (pow_ne_zero n ha_ne),
        show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by omega),
        show ((a : ℚ) ^ n) = ((a ^ n : ℕ) : ℚ) by push_cast; rfl,
        padicValRat_natCast_odd ha_odd, add_zero]
  have hr_ge : v2Ge 2 ((2 : ℚ) ^ n * ((a : ℚ) ^ n + 1)) := by
    have h1 : v2Ge (n : ℤ) ((2 : ℚ) ^ n) := v2Ge_two_pow n
    have h2 : v2Ge 1 ((a : ℚ) ^ n + 1) := by
      have ha_odd : Odd (a ^ n) := Odd.pow ha
      have hdvd : (2 : ℤ) ^ 1 ∣ (((a : ℤ) ^ n + 1)) := by
        rcases ha_odd with ⟨s, hs⟩
        refine ⟨(s : ℤ) + 1, ?_⟩
        have hZ : (a : ℤ) ^ n = 2 * (s : ℤ) + 1 := by exact_mod_cast hs
        linarith
      simpa using v2Ge_intCast_of_dvd hdvd
    exact v2Ge_mono (by omega : (2 : ℤ) ≤ (n : ℤ) + 1) (v2Ge_mul h1 h2)
  exact (v2_sub_of_gt hq0 hq_val hr_ge).2

/-- **Collatz–Bernoulli Volkenborn Moment `μ_n(a, b)`** defined directly via the unique
`L_{a,b}`-invariant functional `invFunctional ha b` on monomials `X^n`. -/
noncomputable def collatzMoment (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) : ℚ :=
  invFunctional ha b (X ^ n)

/-- **Direct `2`-Adic Volkenborn Integral Bridge (`hasVolkenbornIntegral_affPsi_pow`)**:
for EVERY odd `a ≥ 3`, EVERY odd `b : ℤ`, and EVERY `n : ℕ`,
`∫_{ℤ_2} (Φ_{a,b}^{-1}(w))^n dμ_{Volk}(w) == collatzMoment a _ b n` in `ℚ_[2]`! -/
theorem hasVolkenbornIntegral_affPsi_pow {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) (n : ℕ) :
    HasVolkenbornIntegral
      (fun w => (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ^ n)
      (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) n : ℚ_[2]) := by
  have h := hasVolkenbornIntegral_poly_affPsi ha ha3 hb (X ^ n)
  simpa only [collatzMoment, map_pow, Polynomial.aeval_X] using h

theorem collatzMoment_zero (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    collatzMoment a ha b 0 = 1 := by
  unfold collatzMoment
  rw [pow_zero, invFunctional_one]

theorem collatzMoment_one (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    collatzMoment a ha b 1 = b / 2 := by
  unfold collatzMoment
  rw [pow_one, invFunctional_X]

theorem collatzMoment_two (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    collatzMoment a ha b 2 = b ^ 2 / (2 * (a ^ 2 + 2)) := by
  unfold collatzMoment
  exact invFunctional_X_sq ha b

/-- **Exact Linear Recurrence for `collatzMoment` (ALL `a ≥ 2`, `b : ℚ`, `n ≥ 1`)**:
`(2 * a^n - 2^n * (a^n + 1)) * μ_n = ∑_{j=0}^{n-1} C(n, j) * 2^j * (-b)^{n-j} * μ_j`. -/
theorem collatzMoment_rec (a : ℚ) (ha : 2 ≤ a) (b : ℚ) {n : ℕ} (_hn : 1 ≤ n) :
    (2 * a ^ n - (2 : ℚ) ^ n * (a ^ n + 1)) * collatzMoment a ha b n =
      ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-b) ^ (n - j) * collatzMoment a ha b j := by
  have ha_ne : a ≠ 0 := by linarith
  have hcomp1 : (X ^ n : Polynomial ℚ).comp (C 2 * X) = ((2 : ℚ) ^ n) • (X ^ n : Polynomial ℚ) := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, Polynomial.smul_eq_C_mul]
  have hcomp2 : (X ^ n : Polynomial ℚ).comp (C (2 / a) * X - C (b / a)) =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j)) • (X ^ j : Polynomial ℚ) := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, sub_eq_add_neg, ← map_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, ← map_pow, Polynomial.smul_eq_C_mul]
    simp only [map_mul, map_natCast]
    ring
  have hL : polyTransfer a b (X ^ n) =
      (1 / 2 : ℚ) • (((2 : ℚ) ^ n) • (X ^ n : Polynomial ℚ) +
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j)) • (X ^ j : Polynomial ℚ)) := by
    unfold polyTransfer
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hcomp1, hcomp2]
  have hfix := invFunctional_polyTransfer ha b (X ^ n)
  rw [hL, map_smul, map_add, map_smul, map_sum] at hfix
  simp only [map_smul, smul_eq_mul] at hfix
  change (1 / 2 : ℚ) * ((2 : ℚ) ^ n * collatzMoment a ha b n +
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j) * collatzMoment a ha b j) =
      collatzMoment a ha b n at hfix
  rw [Finset.sum_range_succ] at hfix
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hfix
  -- Multiply hfix by 2 * a^n
  have hmul := congrArg (fun x => (2 * a ^ n) * x) hfix
  have hsum_scale : a ^ n * ∑ j ∈ Finset.range n,
      (Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j) * collatzMoment a ha b j =
      ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-b) ^ (n - j) * collatzMoment a ha b j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := le_of_lt (Finset.mem_range.mp hj)
    have hpow_a : a ^ n = a ^ j * a ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj_le]
    have h1 : (2 / a) ^ j = (2 : ℚ) ^ j / a ^ j := div_pow _ _ _
    have h2 : (-(b / a)) ^ (n - j) = (-b) ^ (n - j) / a ^ (n - j) := by
      rw [← neg_div, div_pow]
    rw [hpow_a, h1, h2]
    have haj : a ^ j ≠ 0 := pow_ne_zero j ha_ne
    have hanj : a ^ (n - j) ≠ 0 := pow_ne_zero (n - j) ha_ne
    field_simp [haj, hanj]
  have h2an : (2 / a) ^ n * a ^ n = (2 : ℚ) ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n ha_ne)]
  have hsimp : (2 * a ^ n) * ((1 / 2 : ℚ) * ((2 : ℚ) ^ n * collatzMoment a ha b n +
      ((∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j) * collatzMoment a ha b j) +
        (2 / a) ^ n * collatzMoment a ha b n))) =
      (2 : ℚ) ^ n * (a ^ n + 1) * collatzMoment a ha b n +
        ∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-b) ^ (n - j) * collatzMoment a ha b j := by
    calc (2 * a ^ n) * ((1 / 2 : ℚ) * ((2 : ℚ) ^ n * collatzMoment a ha b n +
            ((∑ j ∈ Finset.range n,
                (Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j) * collatzMoment a ha b j) +
              (2 / a) ^ n * collatzMoment a ha b n)))
        = (2 : ℚ) ^ n * a ^ n * collatzMoment a ha b n +
            (a ^ n * ∑ j ∈ Finset.range n,
              (Nat.choose n j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (n - j) * collatzMoment a ha b j) +
            ((2 / a) ^ n * a ^ n) * collatzMoment a ha b n := by ring
      _ = (2 : ℚ) ^ n * a ^ n * collatzMoment a ha b n +
            (∑ j ∈ Finset.range n,
              (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-b) ^ (n - j) * collatzMoment a ha b j) +
            (2 : ℚ) ^ n * collatzMoment a ha b n := by rw [hsum_scale, h2an]
      _ = _ := by ring
  rw [hsimp] at hmul
  linarith only [hmul]

/-- Exact homogeneity in `b`: `collatzMoment a ha b n = b ^ n * collatzMoment a ha 1 n`. -/
theorem collatzMoment_scale (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) :
    collatzMoment a ha b n = b ^ n * collatzMoment a ha 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [collatzMoment_zero]
    | succ n =>
      have hne := collatzDenomQ_ne_zero ha (by omega : 1 ≤ n + 1)
      have hb_rec := collatzMoment_rec a ha b (by omega : 1 ≤ n + 1)
      have h1_rec := collatzMoment_rec a ha 1 (by omega : 1 ≤ n + 1)
      have hrhs : ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-b) ^ (n + 1 - j) * collatzMoment a ha b j =
          b ^ (n + 1) * ∑ j ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n + 1 - j) * collatzMoment a ha 1 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        rw [ih j hjlt, show -b = (-1 : ℚ) * b by ring, mul_pow]
        have hbpow : b ^ (n + 1 - j) * b ^ j = b ^ (n + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjlt)]
        calc (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * ((-1 : ℚ) ^ (n + 1 - j) * b ^ (n + 1 - j)) *
              (b ^ j * collatzMoment a ha 1 j)
            = (b ^ (n + 1 - j) * b ^ j) *
              ((Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n + 1 - j) * collatzMoment a ha 1 j) := by ring
          _ = _ := by rw [hbpow]
      rw [hrhs, ← h1_rec] at hb_rec
      have heq : (2 * a ^ (n + 1) - (2 : ℚ) ^ (n + 1) * (a ^ (n + 1) + 1)) *
          (collatzMoment a ha b (n + 1) - b ^ (n + 1) * collatzMoment a ha 1 (n + 1)) = 0 := by
        linarith only [hb_rec]
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hne)

/-- Exact closed form for `μ_3(a, b) = -(a^2 - 1) * b^3 / ((a^2 + 2) * (3 * a^3 + 4))`. -/
theorem collatzMoment_three (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    collatzMoment a ha b 3 = -(a ^ 2 - 1) * b ^ 3 / ((a ^ 2 + 2) * (3 * a ^ 3 + 4)) := by
  have hrec := collatzMoment_rec a ha b (by omega : 1 ≤ 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrec
  rw [collatzMoment_zero, collatzMoment_one, collatzMoment_two] at hrec
  have hd1 : a ^ 2 + 2 ≠ 0 := by nlinarith
  have hd2 : 3 * a ^ 3 + 4 ≠ 0 := by
    have ha2 : (4 : ℚ) ≤ a ^ 2 := by nlinarith
    have : (8 : ℚ) ≤ a ^ 3 := by nlinarith
    linarith
  have hden : 2 * a ^ 3 - (2 : ℚ) ^ 3 * (a ^ 3 + 1) = -2 * (3 * a ^ 3 + 4) := by ring
  rw [hden] at hrec
  have h1 : (Nat.choose 3 0 : ℚ) = 1 := by norm_num
  have h2 : (Nat.choose 3 1 : ℚ) = 3 := by norm_num
  have h3 : (Nat.choose 3 2 : ℚ) = 3 := by norm_num
  rw [h1, h2, h3] at hrec
  simp only [Nat.reduceSub] at hrec
  field_simp [hd1, hd2] at hrec ⊢
  ring_nf at hrec ⊢
  linarith only [hrec]

/-- **Centered Collatz–Bernoulli Moment `μ_n^c(a, b) = Λ_{a,b}((X - b/2)^n)`**. -/
noncomputable def collatzCenteredMoment (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) : ℚ :=
  invFunctional ha b ((X - C (b / 2)) ^ n)

theorem collatzCenteredMoment_eq_sum (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) :
    collatzCenteredMoment a ha b n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * (-(b / 2)) ^ (n - j) * collatzMoment a ha b j := by
  unfold collatzCenteredMoment collatzMoment
  have hexp : (X - C (b / 2) : Polynomial ℚ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose n j : ℚ) * (-(b / 2)) ^ (n - j)) • (X ^ j : Polynomial ℚ) := by
    rw [sub_eq_add_neg, ← map_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, Polynomial.smul_eq_C_mul]
    simp only [map_mul, map_natCast]
    ring
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

theorem collatzCenteredMoment_scale (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) :
    collatzCenteredMoment a ha b n = b ^ n * collatzCenteredMoment a ha 1 n := by
  rw [collatzCenteredMoment_eq_sum, collatzCenteredMoment_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [collatzMoment_scale a ha b j, show -(b / 2) = (-1 / 2 : ℚ) * b by ring, mul_pow]
  have hbpow : b ^ (n - j) * b ^ j = b ^ n := by rw [← pow_add, Nat.sub_add_cancel hjle]
  calc (Nat.choose n j : ℚ) * ((-1 / 2 : ℚ) ^ (n - j) * b ^ (n - j)) * (b ^ j * collatzMoment a ha 1 j)
      = (b ^ (n - j) * b ^ j) * ((Nat.choose n j : ℚ) * (-1 / 2 : ℚ) ^ (n - j) * collatzMoment a ha 1 j) := by ring
    _ = b ^ n * ((Nat.choose n j : ℚ) * (-(1 / 2 : ℚ)) ^ (n - j) * collatzMoment a ha 1 j) := by
        rw [hbpow, show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by ring]

/-- **Generic Moment-Cumulant Sequence** defined algebraically from any moment sequence `μ`
via the standard recursion `κ_0 = 0`, `κ_n = μ_n - ∑_{j=1}^{n-1} C(n-1, j-1) κ_j μ_{n-j}` (`n ≥ 1`). -/
def cumulantOfMoments (μ : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    μ (n + 1) -
      ∑ j ∈ (Finset.range n).attach,
        (Nat.choose n j.1 : ℚ) * cumulantOfMoments μ (j.1 + 1) * μ (n - j.1)
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp j.2
  omega

theorem cumulantOfMoments_zero (μ : ℕ → ℚ) : cumulantOfMoments μ 0 = 0 := by
  rw [cumulantOfMoments]

theorem cumulantOfMoments_succ (μ : ℕ → ℚ) (n : ℕ) :
    cumulantOfMoments μ (n + 1) =
      μ (n + 1) -
        ∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * cumulantOfMoments μ (j + 1) * μ (n - j) := by
  conv_lhs => rw [cumulantOfMoments]
  congr 1
  exact Finset.sum_attach (Finset.range n)
    (fun j => (Nat.choose n j : ℚ) * cumulantOfMoments μ (j + 1) * μ (n - j))

/-- Moment-cumulant convolution identity (assuming `μ 0 = 1`):
`μ (n + 1) = ∑_{j=0}^n C(n, j) κ_{j+1} μ_{n - j}`. -/
theorem moments_eq_sum_cumulant (μ : ℕ → ℚ) (h0 : μ 0 = 1) (n : ℕ) :
    μ (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * cumulantOfMoments μ (j + 1) * μ (n - j) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, h0, mul_one,
      cumulantOfMoments_succ]
  ring

/-- **Collatz–Bernoulli Cumulant `κ_n(a, b)`**. -/
noncomputable def collatzCumulant (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) : ℚ :=
  cumulantOfMoments (collatzMoment a ha b) n

theorem collatzCumulant_scale (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (n : ℕ) :
    collatzCumulant a ha b n = b ^ n * collatzCumulant a ha 1 n := by
  unfold collatzCumulant
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [cumulantOfMoments_zero]
    | succ n =>
      rw [cumulantOfMoments_succ, cumulantOfMoments_succ, collatzMoment_scale a ha b (n + 1),
          mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [ih (j + 1) (by omega), collatzMoment_scale a ha b (n - j)]
      have hbpow : b ^ (j + 1) * b ^ (n - j) = b ^ (n + 1) := by
        rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega]
      calc (Nat.choose n j : ℚ) * (b ^ (j + 1) * cumulantOfMoments (collatzMoment a ha 1) (j + 1)) *
            (b ^ (n - j) * collatzMoment a ha 1 (n - j))
          = (b ^ (j + 1) * b ^ (n - j)) *
            ((Nat.choose n j : ℚ) * cumulantOfMoments (collatzMoment a ha 1) (j + 1) *
              collatzMoment a ha 1 (n - j)) := by ring
        _ = _ := by rw [hbpow]

/-- Exact closed forms for `κ_1, κ_2, κ_3` and `μ_3^c`. -/
theorem collatzCumulant_small_values (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    collatzCumulant a ha b 1 = b / 2 ∧
    collatzCumulant a ha b 2 = -a ^ 2 * b ^ 2 / (4 * (a ^ 2 + 2)) ∧
    collatzCumulant a ha b 3 =
      3 * a ^ 3 * b ^ 3 * (a ^ 2 - 1) / (4 * (a ^ 2 + 2) * (3 * a ^ 3 + 4)) ∧
    collatzCenteredMoment a ha b 3 = collatzCumulant a ha b 3 := by
  have hd1 : a ^ 2 + 2 ≠ 0 := by nlinarith
  have hd2 : 3 * a ^ 3 + 4 ≠ 0 := by
    have ha2 : (4 : ℚ) ≤ a ^ 2 := by nlinarith
    have : (8 : ℚ) ≤ a ^ 3 := by nlinarith
    linarith
  have hk1 : collatzCumulant a ha b 1 = b / 2 := by
    unfold collatzCumulant; rw [cumulantOfMoments_succ]; simp [collatzMoment_one]
  have hk2 : collatzCumulant a ha b 2 = -a ^ 2 * b ^ 2 / (4 * (a ^ 2 + 2)) := by
    unfold collatzCumulant; rw [cumulantOfMoments_succ]
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    change collatzMoment a ha b 2 - collatzCumulant a ha b 1 * collatzMoment a ha b 1 = _
    rw [collatzMoment_two, hk1, collatzMoment_one]
    field_simp [hd1]; ring
  have hk3 : collatzCumulant a ha b 3 =
      3 * a ^ 3 * b ^ 3 * (a ^ 2 - 1) / (4 * (a ^ 2 + 2) * (3 * a ^ 3 + 4)) := by
    unfold collatzCumulant; rw [cumulantOfMoments_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change collatzMoment a ha b 3 -
      ((Nat.choose 2 0 : ℚ) * collatzCumulant a ha b 1 * collatzMoment a ha b 2 +
       (Nat.choose 2 1 : ℚ) * collatzCumulant a ha b 2 * collatzMoment a ha b 1) = _
    rw [collatzMoment_three, collatzMoment_two, collatzMoment_one, hk1, hk2]
    norm_num
    field_simp [hd1, hd2]; ring
  have hmc3 : collatzCenteredMoment a ha b 3 = collatzCumulant a ha b 3 := by
    rw [collatzCenteredMoment_eq_sum, hk3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [collatzMoment_zero, collatzMoment_one, collatzMoment_two, collatzMoment_three]
    have h0 : (Nat.choose 3 0 : ℚ) = 1 := by norm_num
    have h1 : (Nat.choose 3 1 : ℚ) = 3 := by norm_num
    have h2 : (Nat.choose 3 2 : ℚ) = 3 := by norm_num
    have h3 : (Nat.choose 3 3 : ℚ) = 1 := by norm_num
    rw [h0, h1, h2, h3]
    field_simp [hd1, hd2]; ring
  exact ⟨hk1, hk2, hk3, hmc3⟩

/-! ### Formal Exponential Generating Functions (`PowerSeries ℚ`) -/

/-- Formal exponential power series `exp(c * t) = ∑ c^n t^n / n!` in `PowerSeries ℚ`. -/
noncomputable def expSeries (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => c ^ n / (n.factorial : ℚ)

/-- Scaling substitution `F(c * t)` in `PowerSeries ℚ`. -/
noncomputable def scalePS (c : ℚ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => c ^ n * PowerSeries.coeff n F

/-- Exponential generating function `EGF(seq) = ∑ seq(n) t^n / n!` in `PowerSeries ℚ`. -/
noncomputable def egfOf (seq : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => seq n / (n.factorial : ℚ)

theorem coeff_expSeries (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (expSeries c) = c ^ n / (n.factorial : ℚ) := by
  simp [expSeries]

theorem coeff_scalePS (c : ℚ) (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (scalePS c F) = c ^ n * PowerSeries.coeff n F := by
  simp [scalePS]

theorem coeff_egfOf (seq : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (egfOf seq) = seq n / (n.factorial : ℚ) := by
  simp [egfOf]

theorem constantCoeff_expSeries (c : ℚ) :
    PowerSeries.constantCoeff (expSeries c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expSeries]; simp

theorem constantCoeff_scalePS (c : ℚ) (F : PowerSeries ℚ) :
    PowerSeries.constantCoeff (scalePS c F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scalePS, PowerSeries.coeff_zero_eq_constantCoeff]
  simp

theorem constantCoeff_egfOf (seq : ℕ → ℚ) :
    PowerSeries.constantCoeff (egfOf seq) = seq 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_egfOf]; simp

theorem expSeries_zero : expSeries 0 = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_expSeries]
  | succ n => simp [coeff_expSeries, PowerSeries.coeff_one]

theorem expSeries_mul (c₁ c₂ : ℚ) :
    expSeries c₁ * expSeries c₂ = expSeries (c₁ + c₂) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_expSeries,
      add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_expSeries, coeff_expSeries]
  have hfact : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have h3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2, h3]
  rw [← hfact]; ring

theorem derivative_expSeries (c : ℚ) :
    PowerSeries.derivative (expSeries c) = c • expSeries c := by
  ext n
  rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul, coeff_expSeries, coeff_expSeries,
      Nat.factorial_succ, pow_succ']
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

theorem scalePS_add (c : ℚ) (F G : PowerSeries ℚ) :
    scalePS c (F + G) = scalePS c F + scalePS c G := by
  ext n; simp [coeff_scalePS, mul_add]

theorem scalePS_sub (c : ℚ) (F G : PowerSeries ℚ) :
    scalePS c (F - G) = scalePS c F - scalePS c G := by
  ext n; simp [coeff_scalePS, mul_sub]

theorem scalePS_mul (c : ℚ) (F G : PowerSeries ℚ) :
    scalePS c (F * G) = scalePS c F * scalePS c G := by
  ext n
  rw [coeff_scalePS, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [coeff_scalePS, coeff_scalePS, ← hp_eq, pow_add]
  ring

theorem scalePS_expSeries (c₁ c₂ : ℚ) :
    scalePS c₁ (expSeries c₂) = expSeries (c₁ * c₂) := by
  ext n
  rw [coeff_scalePS, coeff_expSeries, coeff_expSeries, mul_pow]
  ring

theorem scalePS_X (c : ℚ) :
    scalePS c (PowerSeries.X : PowerSeries ℚ) = c • (PowerSeries.X : PowerSeries ℚ) := by
  ext n
  rw [coeff_scalePS, map_smul, smul_eq_mul, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem scalePS_one (c : ℚ) : scalePS c (1 : PowerSeries ℚ) = 1 := by
  ext n
  rw [coeff_scalePS, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem derivative_scalePS (c : ℚ) (F : PowerSeries ℚ) :
    PowerSeries.derivative (scalePS c F) = c • scalePS c (PowerSeries.derivative F) := by
  ext n
  rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul, coeff_scalePS, coeff_scalePS,
      PowerSeries.coeff_derivative, pow_succ']
  ring

theorem derivative_egfOf (seq : ℕ → ℚ) :
    PowerSeries.derivative (egfOf seq) = egfOf (fun n => seq (n + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_egfOf, coeff_egfOf, Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

/-- Binomial product formula for EGFs:
`coeff n (egfOf f * egfOf g) = (∑_{j=0}^n C(n, j) * f j * g (n - j)) / n!`. -/
theorem coeff_egfOf_mul (f g : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (egfOf f * egfOf g) =
      (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * f j * g (n - j)) / (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_egfOf, coeff_egfOf]
  have hfact : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have h1 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have h3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2, h3]
  rw [← hfact]; ring

theorem egfOf_mul_eq_egfOf (f g : ℕ → ℚ) :
    egfOf f * egfOf g =
      egfOf (fun n => ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * f j * g (n - j)) := by
  ext n; rw [coeff_egfOf_mul, coeff_egfOf]

theorem egfOf_eq_iff (f g : ℕ → ℚ) : egfOf f = egfOf g ↔ ∀ n, f n = g n := by
  constructor
  · intro h n
    have hc := congrArg (PowerSeries.coeff n) h
    rw [coeff_egfOf, coeff_egfOf] at hc
    have hfact : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact (div_left_inj₀ hfact).mp hc
  · intro h; ext n; rw [coeff_egfOf, coeff_egfOf, h n]

/-- **Uniqueness of First-Order Linear ODE in `PowerSeries ℚ`**:
if `F₁' = A * F₁`, `F₂' = A * F₂`, and `constantCoeff F₁ = constantCoeff F₂`, then `F₁ = F₂`. -/
theorem powerSeries_ode_unique {F₁ F₂ A : PowerSeries ℚ}
    (h1 : PowerSeries.derivative F₁ = A * F₁)
    (h2 : PowerSeries.derivative F₂ = A * F₂)
    (h0 : PowerSeries.constantCoeff F₁ = PowerSeries.constantCoeff F₂) :
    F₁ = F₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact h0
    | succ n =>
      have hc1 := congrArg (PowerSeries.coeff n) h1
      have hc2 := congrArg (PowerSeries.coeff n) h2
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hc1 hc2
      have hsum : ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 F₁ =
          ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 F₂ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp2 : p.2 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.2 (by omega)]
      have heq : PowerSeries.coeff (n + 1) F₁ * ((n : ℚ) + 1) =
          PowerSeries.coeff (n + 1) F₂ * ((n : ℚ) + 1) := by
        rw [hc1, hsum, ← hc2]
      exact mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0) heq

/-- Raw moment EGF `G(t) = ∑ μ_n(a, b) t^n / n!`. -/
noncomputable def rawEGF (a : ℚ) (ha : 2 ≤ a) (b : ℚ) : PowerSeries ℚ :=
  egfOf (collatzMoment a ha b)

/-- Centered moment EGF `H(t) = ∑ μ_n^c(a, b) t^n / n!`. -/
noncomputable def centeredEGF (a : ℚ) (ha : 2 ≤ a) (b : ℚ) : PowerSeries ℚ :=
  egfOf (collatzCenteredMoment a ha b)

/-- Cumulant EGF `K(t) = ∑ κ_n(a, b) t^n / n!`. -/
noncomputable def cumulantEGF (a : ℚ) (ha : 2 ≤ a) (b : ℚ) : PowerSeries ℚ :=
  egfOf (collatzCumulant a ha b)

/-- **Exact Raw EGF Functional Equation**:
`2 • G(t) = G(2t) + e^{-bt/a} * G(2t/a)`. -/
theorem rawEGF_functional_eq (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    (2 : ℚ) • rawEGF a ha b =
      scalePS 2 (rawEGF a ha b) + expSeries (-b / a) * scalePS (2 / a) (rawEGF a ha b) := by
  have ha_ne : a ≠ 0 := by linarith
  have h1 : expSeries (-b / a) = egfOf (fun n => (-b / a) ^ n) := rfl
  have h2 : scalePS (2 / a) (rawEGF a ha b) =
      egfOf (fun n => (2 / a) ^ n * collatzMoment a ha b n) := by
    ext n; rw [coeff_scalePS, rawEGF, coeff_egfOf, coeff_egfOf]; ring
  ext n
  rw [map_smul, smul_eq_mul, map_add, coeff_scalePS, h1, h2, coeff_egfOf_mul, rawEGF, coeff_egfOf]
  cases n with
  | zero => simp [collatzMoment_zero]; ring
  | succ n =>
    have hrec := collatzMoment_rec a ha b (by omega : 1 ≤ n + 1)
    have hfact_ne : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have han_ne : a ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ha_ne
    have hsum_conv :
        ∑ j ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) j : ℚ) * (-b / a) ^ j *
            ((2 / a) ^ (n + 1 - j) * collatzMoment a ha b (n + 1 - j)) =
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-b) ^ (n + 1 - j) * collatzMoment a ha b j) /
            a ^ (n + 1) +
        (2 : ℚ) ^ (n + 1) * collatzMoment a ha b (n + 1) / a ^ (n + 1) := by
      -- Reindex j ↦ n + 1 - j using Finset.sum_range_reflect
      have href :
          ∑ j ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) j : ℚ) * (-b / a) ^ j *
              ((2 / a) ^ (n + 1 - j) * collatzMoment a ha b (n + 1 - j)) =
          ∑ j ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) j : ℚ) * (-b / a) ^ (n + 1 - j) *
              ((2 / a) ^ j * collatzMoment a ha b j) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : n + 1 + 1 - 1 - j = n + 1 - j := by omega
        have hsub2 : n + 1 - (n + 1 - j) = j := Nat.sub_sub_self hjle
        rw [hsub, hsub2, Nat.choose_symm hjle]
      rw [href, Finset.sum_range_succ, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ n + 1 := le_of_lt (Finset.mem_range.mp hj)
        have hpow_a : a ^ (n + 1) = a ^ j * a ^ (n + 1 - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjle]
        rw [div_pow, div_pow, hpow_a]
        field_simp [pow_ne_zero j ha_ne, pow_ne_zero (n + 1 - j) ha_ne]
      · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, div_pow]
        ring
    rw [hsum_conv, ← hrec]
    field_simp [hfact_ne, han_ne]
    ring

/-- Exact centered EGF relation: `H(t) = e^{-bt/2} * G(t)`. -/
theorem centeredEGF_eq_exp_mul_rawEGF (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    centeredEGF a ha b = expSeries (-b / 2) * rawEGF a ha b := by
  have h1 : expSeries (-b / 2) = egfOf (fun n => (-b / 2) ^ n) := rfl
  rw [h1, rawEGF, centeredEGF, egfOf_mul_eq_egfOf, egfOf_eq_iff]
  intro n
  rw [collatzCenteredMoment_eq_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjle
  rw [hsub, hsub2, Nat.choose_symm hjle, neg_div]

/-- **Exact Centered EGF Functional Equation**:
`2 • H(t) = e^{bt/2} * H(2t) + e^{-bt/2} * H(2t/a)`. -/
theorem centeredEGF_functional_eq (a : ℚ) (ha : 2 ≤ a) (b : ℚ) :
    (2 : ℚ) • centeredEGF a ha b =
      expSeries (b / 2) * scalePS 2 (centeredEGF a ha b) +
        expSeries (-b / 2) * scalePS (2 / a) (centeredEGF a ha b) := by
  have ha_ne : a ≠ 0 := by linarith
  have hraw := rawEGF_functional_eq a ha b
  have hmul := congrArg (fun F => expSeries (-b / 2) * F) hraw
  rw [mul_smul_comm, mul_add, ← centeredEGF_eq_exp_mul_rawEGF] at hmul
  rw [hmul]
  congr 1
  · rw [centeredEGF_eq_exp_mul_rawEGF, scalePS_mul, scalePS_expSeries, ← mul_assoc, expSeries_mul]
    congr 2; ring
  · rw [centeredEGF_eq_exp_mul_rawEGF, scalePS_mul, scalePS_expSeries,
        ← mul_assoc, expSeries_mul, ← mul_assoc, expSeries_mul]
    congr 2; field_simp [ha_ne]

/-- **Exact Moment-Cumulant Differential Equation**:
`D(egfOf μ) = D(egfOf (cumulantOfMoments μ)) * egfOf μ` whenever `μ 0 = 1`. -/
theorem derivative_egfOf_eq_cumulant (μ : ℕ → ℚ) (h0 : μ 0 = 1) :
    PowerSeries.derivative (egfOf μ) =
      PowerSeries.derivative (egfOf (cumulantOfMoments μ)) * egfOf μ := by
  rw [derivative_egfOf, derivative_egfOf, egfOf_mul_eq_egfOf, egfOf_eq_iff]
  intro n
  exact moments_eq_sum_cumulant μ h0 n

/-! ### Classical Bernoulli EGF (`bernPrime`), Recurrence, `v_2(B_{2m}) = -1`, & Cumulants `κ_n^B` -/

/-- Signed Bernoulli numbers `B'_n = (-1)^n B_n` (`B'_0 = 1, B'_1 = 1/2, B'_{2m} = B_{2m}, B'_{2m+1} = 0`). -/
def bernPrime (n : ℕ) : ℚ := (-1 : ℚ) ^ n * bernoulli n

theorem bernPrime_zero : bernPrime 0 = 1 := by simp [bernPrime, bernoulli_zero]
theorem bernPrime_one : bernPrime 1 = 1 / 2 := by simp [bernPrime, bernoulli_one]; norm_num
theorem bernPrime_even (m : ℕ) : bernPrime (2 * m) = bernoulli (2 * m) := by
  simp [bernPrime, pow_mul]
theorem bernPrime_odd {m : ℕ} (hm : 1 ≤ m) : bernPrime (2 * m + 1) = 0 := by
  simp [bernPrime, bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)]

/-- Classical Bernoulli EGF `G_B(t) = ∑ B'_n t^n / n! = t / (1 - e^{-t})`. -/
noncomputable def bernEGF : PowerSeries ℚ := egfOf bernPrime

theorem one_sub_exp_mul_bernEGF :
    (1 - expSeries (-1)) * bernEGF = PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  have hexp : expSeries (-1) = egfOf (fun k => (-1 : ℚ) ^ k) := rfl
  rw [hexp, bernEGF, coeff_egfOf_mul, coeff_egfOf, PowerSeries.coeff_X]
  cases n with
  | zero => simp [bernPrime_zero]
  | succ n =>
    have hfact_ne : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have href :
        ∑ j ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) j : ℚ) * (-1 : ℚ) ^ j * bernPrime (n + 1 - j) =
        ∑ k ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ (n + 1 - k) * bernPrime k := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : n + 1 + 1 - 1 - k = n + 1 - k := by omega
      have h2 : n + 1 - (n + 1 - k) = k := Nat.sub_sub_self hkle
      rw [h1, h2, Nat.choose_symm hkle]
    rw [href, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
    have hsumB :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ (n + 1 - k) * bernPrime k =
        (-1 : ℚ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k : ℚ) * bernoulli k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n + 1 := le_of_lt (Finset.mem_range.mp hk)
      unfold bernPrime
      have hp : (-1 : ℚ) ^ (n + 1 - k) * (-1 : ℚ) ^ k = (-1 : ℚ) ^ (n + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      calc (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ (n + 1 - k) * ((-1 : ℚ) ^ k * bernoulli k)
          = ((-1 : ℚ) ^ (n + 1 - k) * (-1 : ℚ) ^ k) * ((Nat.choose (n + 1) k : ℚ) * bernoulli k) := by ring
        _ = _ := by rw [hp]
    rw [hsumB, sum_bernoulli (n + 1)]
    cases n with
    | zero => simp
    | succ n =>
      simp

/-- Classical Bernoulli EGF halving identity: `2 • G_B(t) = (1 + e^{-t}) * G_B(2t)`. -/
theorem bernEGF_functional_eq :
    (2 : ℚ) • bernEGF = (1 + expSeries (-1)) * scalePS 2 bernEGF := by
  have hnz : (1 : PowerSeries ℚ) - expSeries (-2) ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp [coeff_expSeries, PowerSeries.coeff_one] at hc
  apply mul_left_cancel₀ hnz
  have hfac : (1 : PowerSeries ℚ) - expSeries (-2) =
      (1 + expSeries (-1)) * (1 - expSeries (-1)) := by
    have hsq : expSeries (-1) * expSeries (-1) = expSeries (-2) := by
      rw [expSeries_mul]; norm_num
    calc (1 : PowerSeries ℚ) - expSeries (-2)
        = 1 - expSeries (-1) * expSeries (-1) := by rw [hsq]
      _ = (1 + expSeries (-1)) * (1 - expSeries (-1)) := by ring
  have hscale : (1 - expSeries (-2)) * scalePS 2 bernEGF = (2 : ℚ) • PowerSeries.X := by
    have h1 : (1 - expSeries (-2)) = scalePS 2 (1 - expSeries (-1)) := by
      rw [scalePS_sub, scalePS_one, scalePS_expSeries]; norm_num
    rw [h1, ← scalePS_mul, one_sub_exp_mul_bernEGF, scalePS_X]
  calc ((1 : PowerSeries ℚ) - expSeries (-2)) * ((2 : ℚ) • bernEGF)
      = (2 : ℚ) • ((1 + expSeries (-1)) * ((1 - expSeries (-1)) * bernEGF)) := by
          rw [hfac, mul_smul_comm, mul_assoc]
    _ = (1 + expSeries (-1)) * ((2 : ℚ) • PowerSeries.X) := by
          rw [one_sub_exp_mul_bernEGF, mul_smul_comm]
    _ = ((1 : PowerSeries ℚ) - expSeries (-2)) * ((1 + expSeries (-1)) * scalePS 2 bernEGF) := by
          rw [← hscale]; ring

/-- Exact Bernoulli recurrence matching `collatzMoment_rec` at `a = 1, b = 1`:
`(2 - 2^{n+1}) * B'_n = ∑_{j=0}^{n-1} C(n, j) * 2^j * (-1)^{n-j} * B'_j`. -/
theorem bernPrime_rec (n : ℕ) :
    (2 - (2 : ℚ) ^ (n + 1)) * bernPrime n =
      ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * bernPrime j := by
  have hc := congrArg (PowerSeries.coeff n) bernEGF_functional_eq
  rw [map_smul, smul_eq_mul, add_mul, one_mul, map_add, coeff_scalePS] at hc
  have h1 : expSeries (-1) = egfOf (fun k => (-1 : ℚ) ^ k) := rfl
  have h2 : scalePS 2 bernEGF = egfOf (fun k => (2 : ℚ) ^ k * bernPrime k) := by
    ext k; rw [coeff_scalePS, bernEGF, coeff_egfOf, coeff_egfOf]; ring
  rw [h1, h2, coeff_egfOf_mul, bernEGF, coeff_egfOf] at hc
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have href :
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * (-1 : ℚ) ^ j * ((2 : ℚ) ^ (n - j) * bernPrime (n - j)) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * bernPrime j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n + 1 - 1 - j = n - j := by omega
    have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjle
    rw [hsub, hsub2, Nat.choose_symm hjle]; ring
  rw [href, Finset.sum_range_succ] at hc
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hc
  field_simp [hfact_ne] at hc
  rw [pow_succ']
  linarith only [hc]

/-- **Elementary `2`-Adic Clausen–von Staudt for Classical Bernoulli Numbers**:
for ALL `m ≥ 1`, `bernoulli (2 * m) ≠ 0` AND `padicValRat 2 (bernoulli (2 * m)) = -1`! -/
theorem bernoulli_even_v2 {m : ℕ} (hm : 1 ≤ m) :
    bernoulli (2 * m) ≠ 0 ∧ padicValRat 2 (bernoulli (2 * m)) = -1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hrec := bernPrime_rec (2 * m)
    rw [bernPrime_even] at hrec
    -- Split sum into j = 0 (equals 1) and j = 1..2m-1 (all have v_2 ≥ 1!)
    have hsum_split :
        ∑ j ∈ Finset.range (2 * m),
          (Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * bernPrime j =
        1 + ∑ j ∈ Finset.Ico 1 (2 * m),
          (Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * bernPrime j := by
      have hrange : Finset.range (2 * m) = insert 0 (Finset.Ico 1 (2 * m)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 : (Nat.choose (2 * m) 0 : ℚ) * (2 : ℚ) ^ 0 * (-1 : ℚ) ^ (2 * m - 0) * bernPrime 0 = 1 := by
        simp [bernPrime_zero, pow_mul]
      rw [h0]
    have htail : v2Ge 1 (∑ j ∈ Finset.Ico 1 (2 * m),
        (Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * bernPrime j) := by
      apply v2Ge_sum
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjm : j < 2 * m := (Finset.mem_Ico.mp hj).2
      rcases Nat.even_or_odd j with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · have hl1 : 1 ≤ l := by omega
        have hlm : l < m := by omega
        have h2l : l + l = 2 * l := by omega
        rw [h2l, bernPrime_even]
        have hvB : v2Ge (-1) (bernoulli (2 * l)) := v2Ge_of_eq (ih l hlm hl1).2
        have h1 : v2Ge 0 (Nat.choose (2 * m) (2 * l) : ℚ) := v2Ge_natCast_zero _
        have h2 : v2Ge ((2 * l : ℕ) : ℤ) ((2 : ℚ) ^ (2 * l)) := v2Ge_two_pow (2 * l)
        have h3 : v2Ge 0 ((-1 : ℚ) ^ (2 * m - 2 * l)) := by
          have : (-1 : ℚ) ^ (2 * m - 2 * l) = (((-1 : ℤ) ^ (2 * m - 2 * l) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact v2Ge_intCast_zero _
        exact v2Ge_mono (by omega : (1 : ℤ) ≤ 0 + ((2 * l : ℕ) : ℤ) + 0 + (-1))
          (v2Ge_mul (v2Ge_mul (v2Ge_mul h1 h2) h3) hvB)
      · cases l with
        | zero =>
          simp only [mul_zero, zero_add, bernPrime_one, Nat.choose_one_right]
          have heq : ((2 * m : ℕ) : ℚ) * (2 : ℚ) ^ 1 * (-1 : ℚ) ^ (2 * m - 1) * (1 / 2) =
              ((2 * m : ℕ) : ℚ) * (-1 : ℚ) ^ (2 * m - 1) := by ring
          rw [heq]
          have h2m : v2Ge 1 ((2 * m : ℕ) : ℚ) := by
            have hdvd : (2 : ℤ) ^ 1 ∣ ((2 * m : ℕ) : ℤ) := ⟨(m : ℤ), by push_cast; ring⟩
            simpa using v2Ge_intCast_of_dvd hdvd
          have hsgn : v2Ge 0 ((-1 : ℚ) ^ (2 * m - 1)) := by
            have : (-1 : ℚ) ^ (2 * m - 1) = (((-1 : ℤ) ^ (2 * m - 1) : ℤ) : ℚ) := by push_cast; rfl
            rw [this]; exact v2Ge_intCast_zero _
          simpa using v2Ge_mul h2m hsgn
        | succ l =>
          rw [bernPrime_odd (by omega)]
          simp [v2Ge_zero]
    rw [hsum_split] at hrec
    have hrhs_v : (1 + ∑ j ∈ Finset.Ico 1 (2 * m),
        (Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * bernPrime j) ≠ 0 ∧
        padicValRat 2 (1 + ∑ j ∈ Finset.Ico 1 (2 * m),
          (Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * bernPrime j) = 0 :=
      v2_add_of_gt one_ne_zero (by simp) htail
    rw [← hrec] at hrhs_v
    have hcoeff_ne : (2 - (2 : ℚ) ^ (2 * m + 1)) ≠ 0 := by
      have : (8 : ℚ) ≤ (2 : ℚ) ^ (2 * m + 1) := by
        have : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      linarith
    have hcoeff_v : padicValRat 2 (2 - (2 : ℚ) ^ (2 * m + 1)) = 1 := by
      have h2v : padicValRat 2 (2 : ℚ) = 1 := by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; exact padicValRat.self (by omega)
      have hpow_ge : v2Ge 2 ((2 : ℚ) ^ (2 * m + 1)) :=
        v2Ge_mono (by omega : (2 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ)) (v2Ge_two_pow (2 * m + 1))
      exact (v2_sub_of_gt (by norm_num) h2v hpow_ge).2
    have hB_ne : bernoulli (2 * m) ≠ 0 := right_ne_zero_of_mul hrhs_v.1
    refine ⟨hB_ne, ?_⟩
    have hv := hrhs_v.2
    rw [padicValRat.mul hcoeff_ne hB_ne, hcoeff_v] at hv
    omega

/-- Exact classical Bernoulli cumulants:
`κ_1^B = 1/2`, `κ_{2m}^B = -B_{2m} / (2m)` (`m ≥ 1`), `κ_{2m+1}^B = 0` (`m ≥ 1`). -/
def bernCumulant (n : ℕ) : ℚ :=
  if n = 0 then 0
  else if n = 1 then 1 / 2
  else -bernPrime n / (n : ℚ)

theorem bernCumulant_eq_cumulantOfMoments (n : ℕ) :
    cumulantOfMoments bernPrime n = bernCumulant n := by
  -- Prove derivative (bernEGF) = derivative (egfOf bernCumulant) * bernEGF
  have hode : PowerSeries.derivative bernEGF =
      PowerSeries.derivative (egfOf bernCumulant) * bernEGF := by
    have hdiff := congrArg PowerSeries.derivative one_sub_exp_mul_bernEGF
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, zero_sub, derivative_expSeries,
        PowerSeries.derivative_X] at hdiff
    simp only [smul_eq_mul, neg_smul, one_smul, neg_neg] at hdiff
    -- Multiply by bernEGF and use (1 - expSeries (-1)) * bernEGF = X
    have hmul := congrArg (fun F => bernEGF * F) hdiff
    have hexpB : expSeries (-1) * bernEGF = bernEGF - PowerSeries.X := by
      have := one_sub_exp_mul_bernEGF
      linear_combination -this
    have hXode : PowerSeries.X * PowerSeries.derivative bernEGF =
        (1 + PowerSeries.X - bernEGF) * bernEGF := by
      have h1 : bernEGF * ((1 - expSeries (-1)) * PowerSeries.derivative bernEGF +
          bernEGF * expSeries (-1)) =
          PowerSeries.X * PowerSeries.derivative bernEGF + (bernEGF - PowerSeries.X) * bernEGF := by
        calc bernEGF * ((1 - expSeries (-1)) * PowerSeries.derivative bernEGF +
                bernEGF * expSeries (-1))
            = ((1 - expSeries (-1)) * bernEGF) * PowerSeries.derivative bernEGF +
                (expSeries (-1) * bernEGF) * bernEGF := by ring
          _ = PowerSeries.X * PowerSeries.derivative bernEGF + (bernEGF - PowerSeries.X) * bernEGF := by
                rw [one_sub_exp_mul_bernEGF, hexpB]
      rw [h1, mul_one] at hmul
      linear_combination hmul
    have hXfactor : (1 : PowerSeries ℚ) + PowerSeries.X - bernEGF =
        PowerSeries.X * PowerSeries.derivative (egfOf bernCumulant) := by
      ext k
      rw [derivative_egfOf]
      cases k with
      | zero =>
        simp [bernEGF, constantCoeff_egfOf, bernPrime_zero]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
            bernEGF, coeff_egfOf, coeff_egfOf]
        cases k with
        | zero =>
          simp [bernPrime_one, bernCumulant]; norm_num
        | succ k =>
          have hne : k + 1 + 1 ≠ 1 := by omega
          have hne0 : k + 1 + 1 ≠ 0 := by omega
          simp only [hne0, hne, ↓reduceIte, zero_add, zero_sub, bernCumulant]
          rw [Nat.factorial_succ]
          push_cast
          have h1 : ((k + 1 : ℚ) + 1) ≠ 0 := by positivity
          have h2 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [h1, h2]
    rw [hXfactor, mul_assoc] at hXode
    exact mul_left_cancel₀ PowerSeries.X_ne_zero hXode
  have hode2 : PowerSeries.derivative bernEGF =
      PowerSeries.derivative (egfOf (cumulantOfMoments bernPrime)) * bernEGF :=
    derivative_egfOf_eq_cumulant bernPrime bernPrime_zero
  have hunit : IsUnit bernEGF :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [bernEGF, constantCoeff_egfOf, bernPrime_zero]; exact isUnit_one)
  have hder_eq : PowerSeries.derivative (egfOf (cumulantOfMoments bernPrime)) =
      PowerSeries.derivative (egfOf bernCumulant) := by
    have hmul : PowerSeries.derivative (egfOf (cumulantOfMoments bernPrime)) * bernEGF =
        PowerSeries.derivative (egfOf bernCumulant) * bernEGF := by
      rw [← hode2, ← hode]
    exact hunit.mul_right_cancel hmul
  rw [derivative_egfOf, derivative_egfOf, egfOf_eq_iff] at hder_eq
  cases n with
  | zero => simp [cumulantOfMoments_zero, bernCumulant]
  | succ n => exact hder_eq n

/-! ### Universal `(a^2 - 1)` Divisibility of Cleared-Denominator Odd Moments in `ℤ[X]` -/

/-- Denominator polynomial `D_n(X) = 2 X^n - 2^n (X^n + 1) ∈ ℤ[X]`. -/
noncomputable def collatzDenomPoly (n : ℕ) : Polynomial ℤ :=
  C 2 * X ^ n - C ((2 : ℤ) ^ n) * (X ^ n + 1)

theorem collatzDenomPoly_eval (n : ℕ) (a : ℤ) :
    (collatzDenomPoly n).eval a = collatzDenom a n := by
  unfold collatzDenomPoly collatzDenom
  simp

/-- Cumulative denominator product `P_n(X) = ∏_{k=1}^n D_k(X) ∈ ℤ[X]`. -/
noncomputable def collatzDenomProdPoly (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 n, collatzDenomPoly k

theorem collatzDenomProdPoly_eval (n : ℕ) (a : ℤ) :
    (collatzDenomProdPoly n).eval a = ∏ k ∈ Finset.Icc 1 n, collatzDenom a k := by
  unfold collatzDenomProdPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k a

/-- Cleared-denominator integer moment polynomial `M_n(X) ∈ ℤ[X]` satisfying
`M_n(a) = (∏_{k=1}^n D_k(a)) * μ_n(a, 1)`. -/
noncomputable def collatzMomentPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 =>
    ∑ j ∈ (Finset.range (n + 1)).attach,
      C ((Nat.choose (n + 1) j.1 : ℤ) * (2 : ℤ) ^ j.1 * (-1 : ℤ) ^ (n + 1 - j.1)) *
        (∏ k ∈ Finset.Icc (j.1 + 1) n, collatzDenomPoly k) * collatzMomentPoly j.1
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp j.2
  omega

theorem collatzMomentPoly_succ (n : ℕ) :
    collatzMomentPoly (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        C ((Nat.choose (n + 1) j : ℤ) * (2 : ℤ) ^ j * (-1 : ℤ) ^ (n + 1 - j)) *
          (∏ k ∈ Finset.Icc (j + 1) n, collatzDenomPoly k) * collatzMomentPoly j := by
  conv_lhs => rw [collatzMomentPoly]
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun j => C ((Nat.choose (n + 1) j : ℤ) * (2 : ℤ) ^ j * (-1 : ℤ) ^ (n + 1 - j)) *
      (∏ k ∈ Finset.Icc (j + 1) n, collatzDenomPoly k) * collatzMomentPoly j)

theorem collatzMomentPoly_eval_eq (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    (((collatzMomentPoly n).eval (a : ℤ) : ℤ) : ℚ) =
      ((∏ k ∈ Finset.Icc 1 n, collatzDenom (a : ℤ) k : ℤ) : ℚ) *
        collatzMoment (a : ℚ) (by exact_mod_cast ha) 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [collatzMomentPoly]; simp [collatzMoment_zero]
    | succ n =>
      rw [collatzMomentPoly_succ, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have hprod_succ : ∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k =
          (∏ k ∈ Finset.Icc 1 n, collatzDenom (a : ℤ) k) * collatzDenom (a : ℤ) (n + 1) := by
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
      rw [hprod_succ, Int.cast_mul, mul_assoc]
      have hDn_cast : ((collatzDenom (a : ℤ) (n + 1) : ℤ) : ℚ) =
          2 * (a : ℚ) ^ (n + 1) - (2 : ℚ) ^ (n + 1) * ((a : ℚ) ^ (n + 1) + 1) := by
        unfold collatzDenom; push_cast; rfl
      rw [hDn_cast, collatzMoment_rec (a : ℚ) (by exact_mod_cast ha) 1 (by omega),
          Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hsplit_prod : ∏ k ∈ Finset.Icc 1 n, collatzDenom (a : ℤ) k =
          (∏ k ∈ Finset.Icc 1 j, collatzDenom (a : ℤ) k) *
            (∏ k ∈ Finset.Icc (j + 1) n, collatzDenom (a : ℤ) k) := by
        rw [← Finset.prod_union]
        · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
      have heval_p : ∏ k ∈ Finset.Icc (j + 1) n, (collatzDenomPoly k).eval (a : ℤ) =
          ∏ k ∈ Finset.Icc (j + 1) n, collatzDenom (a : ℤ) k :=
        Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k (a : ℤ)
      rw [heval_p, Int.cast_mul, Int.cast_mul, ih j (by omega), hsplit_prod, Int.cast_mul]
      push_cast; ring

theorem collatzMomentPoly_eval_pm_one (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    (((collatzMomentPoly n).eval s : ℤ) : ℚ) =
      ((∏ k ∈ Finset.Icc 1 n, collatzDenom s k : ℤ) : ℚ) * bernPrime n := by
  -- Note: bernPrime n satisfies collatzDenom s n * bernPrime n = sum_{j<n} ... for BOTH s = 1 and s = -1!
  have hbern_pm : ∀ m : ℕ, 1 ≤ m →
      ((collatzDenom s m : ℤ) : ℚ) * bernPrime m =
        ∑ j ∈ Finset.range m,
          (Nat.choose m j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (m - j) * bernPrime j := by
    intro m hm
    have h1 := bernPrime_rec m
    rcases hs with rfl | rfl
    · unfold collatzDenom; push_cast
      have hpow : (1 : ℚ) ^ m = 1 := one_pow m
      rw [hpow, ← h1]; ring_nf
    · unfold collatzDenom; push_cast
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h2r : r + r = 2 * r := by omega
        rw [h2r] at h1 ⊢
        rw [show (-1 : ℚ) ^ (2 * r) = 1 by simp [pow_mul], ← h1]; ring_nf
      · cases r with
        | zero =>
          simp [bernPrime_zero, bernPrime_one]
        | succ r =>
          have hodd : bernPrime (2 * (r + 1) + 1) = 0 := bernPrime_odd (by omega)
          rw [hodd, mul_zero]
          have h1' := bernPrime_rec (2 * (r + 1) + 1)
          rw [hodd, mul_zero] at h1'
          exact h1'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [collatzMomentPoly]; simp [bernPrime_zero]
    | succ n =>
      rw [collatzMomentPoly_succ, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have hprod_succ : ∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k =
          (∏ k ∈ Finset.Icc 1 n, collatzDenom s k) * collatzDenom s (n + 1) := by
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
      rw [hprod_succ, Int.cast_mul, mul_assoc, hbern_pm (n + 1) (by omega),
          Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hsplit_prod : ∏ k ∈ Finset.Icc 1 n, collatzDenom s k =
          (∏ k ∈ Finset.Icc 1 j, collatzDenom s k) *
            (∏ k ∈ Finset.Icc (j + 1) n, collatzDenom s k) := by
        rw [← Finset.prod_union]
        · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
      have heval_p : ∏ k ∈ Finset.Icc (j + 1) n, (collatzDenomPoly k).eval s =
          ∏ k ∈ Finset.Icc (j + 1) n, collatzDenom s k :=
        Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k s
      rw [heval_p, Int.cast_mul, Int.cast_mul, ih j (by omega), hsplit_prod, Int.cast_mul]
      push_cast; ring

private theorem sq_sub_one_dvd_of_isRoot_pm_one {P : Polynomial ℤ}
    (h1 : P.IsRoot 1) (hm1 : P.IsRoot (-1)) :
    (X ^ 2 - 1 : Polynomial ℤ) ∣ P := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hQ_root : Q.IsRoot (-1) := by
    rw [Polynomial.IsRoot] at hm1 ⊢
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hm1
    omega
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
  refine ⟨R, ?_⟩
  rw [hQ, hR]
  have hfac : (X ^ 2 - 1 : Polynomial ℤ) = (X - C 1) * (X - C (-1)) := by
    simp only [map_one, map_neg]; ring
  rw [hfac, mul_assoc]

/-- **Universal `(X^2 - 1)` Divisibility of Odd Cleared-Denominator Moment Polynomials in `ℤ[X]`**:
for EVERY `m ≥ 1`, `(X^2 - 1) ∣ collatzMomentPoly (2 * m + 1)` in `ℤ[X]`, and hence
`(a^2 - 1) ∣ (collatzMomentPoly (2 * m + 1)).eval a` for EVERY integer `a`! -/
theorem sq_sub_one_dvd_collatzMomentPoly_odd {m : ℕ} (hm : 1 ≤ m) :
    (X ^ 2 - 1 : Polynomial ℤ) ∣ collatzMomentPoly (2 * m + 1) := by
  apply sq_sub_one_dvd_of_isRoot_pm_one
  · rw [Polynomial.IsRoot]
    have hQ := collatzMomentPoly_eval_pm_one 1 (Or.inl rfl) (2 * m + 1)
    rw [bernPrime_odd hm, mul_zero] at hQ
    exact Int.cast_eq_zero.mp hQ
  · rw [Polynomial.IsRoot]
    have hQ := collatzMomentPoly_eval_pm_one (-1) (Or.inr rfl) (2 * m + 1)
    rw [bernPrime_odd hm, mul_zero] at hQ
    exact Int.cast_eq_zero.mp hQ

/-- Universal `(a^2 - 1)` divisibility of cleared-denominator odd moments in `ℤ`. -/
theorem sq_sub_one_dvd_cleared_odd_moment (a : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ 2 - 1) ∣ (collatzMomentPoly (2 * m + 1)).eval a := by
  obtain ⟨R, hR⟩ := sq_sub_one_dvd_collatzMomentPoly_odd hm
  refine ⟨R.eval a, ?_⟩
  have hev := congrArg (Polynomial.eval a) hR
  simpa using hev

/-- Classical centered Bernoulli moments `B_n^c = ∑_{j=0}^n C(n, j) (-1/2)^{n-j} B'_j`. -/
def bernCentered (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * (-(1 / 2 : ℚ)) ^ (n - j) * bernPrime j

theorem bernCentered_odd (m : ℕ) : bernCentered (2 * m + 1) = 0 := by
  have hEGF : egfOf bernCentered = expSeries (-1 / 2) * bernEGF := by
    have h1 : expSeries (-1 / 2) = egfOf (fun k => (-1 / 2 : ℚ) ^ k) := rfl
    rw [h1, bernEGF, egfOf_mul_eq_egfOf, egfOf_eq_iff]
    intro n
    unfold bernCentered
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1' : n + 1 - 1 - j = n - j := by omega
    have h2' : n - (n - j) = j := Nat.sub_sub_self hjle
    rw [h1', h2', Nat.choose_symm hjle, neg_div]
  have hscaleB : scalePS (-1) bernEGF = expSeries (-1) * bernEGF := by
    have hnz : (1 : PowerSeries ℚ) - expSeries 1 ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff 1) h0
      simp [coeff_expSeries, PowerSeries.coeff_one] at hc
    apply mul_left_cancel₀ hnz
    have hL : (1 - expSeries 1) * scalePS (-1) bernEGF = -PowerSeries.X := by
      have hs : (1 - expSeries 1) = scalePS (-1) (1 - expSeries (-1)) := by
        rw [scalePS_sub, scalePS_one, scalePS_expSeries]; norm_num
      rw [hs, ← scalePS_mul, one_sub_exp_mul_bernEGF, scalePS_X]; simp
    have hR : (1 - expSeries 1) * (expSeries (-1) * bernEGF) = -PowerSeries.X := by
      have hfac : (1 - expSeries 1) * expSeries (-1) = -(1 - expSeries (-1)) := by
        rw [sub_mul, one_mul, expSeries_mul]; simp [expSeries_zero]
      rw [← mul_assoc, hfac, neg_mul, one_sub_exp_mul_bernEGF]
    rw [hL, hR]
  have heven : scalePS (-1) (egfOf bernCentered) = egfOf bernCentered := by
    rw [hEGF, scalePS_mul, scalePS_expSeries, hscaleB, ← mul_assoc, expSeries_mul]
    congr 2; ring
  have hc := congrArg (PowerSeries.coeff (2 * m + 1)) heven
  rw [coeff_scalePS, coeff_egfOf] at hc
  have hneg : (-1 : ℚ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hneg] at hc
  have hfact_ne : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 : bernCentered (2 * m + 1) / ((2 * m + 1).factorial : ℚ) = 0 := by linarith
  exact (div_eq_zero_iff.mp h0).resolve_right hfact_ne

/-- Cleared-denominator integer centered-moment polynomial `M_n^c(X) ∈ ℤ[X]` satisfying
`M_n^c(a) = 2^n * (∏_{k=1}^n D_k(a)) * μ_n^c(a, 1)`. -/
noncomputable def collatzCenteredPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    C ((Nat.choose n j : ℤ) * (-1 : ℤ) ^ (n - j) * (2 : ℤ) ^ j) *
      (∏ k ∈ Finset.Icc (j + 1) n, collatzDenomPoly k) * collatzMomentPoly j

theorem collatzCenteredPoly_eval_eq (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    (((collatzCenteredPoly n).eval (a : ℤ) : ℤ) : ℚ) =
      (2 : ℚ) ^ n * ((∏ k ∈ Finset.Icc 1 n, collatzDenom (a : ℤ) k : ℤ) : ℚ) *
        collatzCenteredMoment (a : ℚ) (by exact_mod_cast ha) 1 n := by
  rw [collatzCenteredPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [collatzCenteredMoment_eq_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hsplit_prod : ∏ k ∈ Finset.Icc 1 n, collatzDenom (a : ℤ) k =
      (∏ k ∈ Finset.Icc 1 j, collatzDenom (a : ℤ) k) *
        (∏ k ∈ Finset.Icc (j + 1) n, collatzDenom (a : ℤ) k) := by
    rw [← Finset.prod_union]
    · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
  have heval_p : ∏ k ∈ Finset.Icc (j + 1) n, (collatzDenomPoly k).eval (a : ℤ) =
      ∏ k ∈ Finset.Icc (j + 1) n, collatzDenom (a : ℤ) k :=
    Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k (a : ℤ)
  have h2pow : (2 : ℚ) ^ n = (2 : ℚ) ^ j * (2 : ℚ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjle]
  have hhalf : (-(1 / 2 : ℚ)) ^ (n - j) * (2 : ℚ) ^ (n - j) = (-1 : ℚ) ^ (n - j) := by
    rw [← mul_pow]; norm_num
  rw [heval_p, Int.cast_mul, Int.cast_mul, collatzMomentPoly_eval_eq a ha j, hsplit_prod,
      Int.cast_mul, h2pow]
  push_cast
  calc (Nat.choose n j : ℚ) * (-1 : ℚ) ^ (n - j) * (2 : ℚ) ^ j *
        ((∏ k ∈ Finset.Icc (j + 1) n, (collatzDenom (a : ℤ) k : ℚ))) *
        ((∏ k ∈ Finset.Icc 1 j, (collatzDenom (a : ℤ) k : ℚ)) * collatzMoment (a : ℚ) (by exact_mod_cast ha) 1 j)
      = (2 : ℚ) ^ j * ((-(1 / 2 : ℚ)) ^ (n - j) * (2 : ℚ) ^ (n - j)) *
        (Nat.choose n j : ℚ) *
        ((∏ k ∈ Finset.Icc 1 j, (collatzDenom (a : ℤ) k : ℚ)) *
          (∏ k ∈ Finset.Icc (j + 1) n, (collatzDenom (a : ℤ) k : ℚ))) *
        collatzMoment (a : ℚ) (by exact_mod_cast ha) 1 j := by rw [hhalf]; ring
    _ = _ := by ring

theorem collatzCenteredPoly_eval_pm_one (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    (((collatzCenteredPoly n).eval s : ℤ) : ℚ) =
      (2 : ℚ) ^ n * ((∏ k ∈ Finset.Icc 1 n, collatzDenom s k : ℤ) : ℚ) * bernCentered n := by
  rw [collatzCenteredPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [bernCentered, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hsplit_prod : ∏ k ∈ Finset.Icc 1 n, collatzDenom s k =
      (∏ k ∈ Finset.Icc 1 j, collatzDenom s k) *
        (∏ k ∈ Finset.Icc (j + 1) n, collatzDenom s k) := by
    rw [← Finset.prod_union]
    · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
  have heval_p : ∏ k ∈ Finset.Icc (j + 1) n, (collatzDenomPoly k).eval s =
      ∏ k ∈ Finset.Icc (j + 1) n, collatzDenom s k :=
    Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k s
  have h2pow : (2 : ℚ) ^ n = (2 : ℚ) ^ j * (2 : ℚ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjle]
  have hhalf : (-(1 / 2 : ℚ)) ^ (n - j) * (2 : ℚ) ^ (n - j) = (-1 : ℚ) ^ (n - j) := by
    rw [← mul_pow]; norm_num
  rw [heval_p, Int.cast_mul, Int.cast_mul, collatzMomentPoly_eval_pm_one s hs j, hsplit_prod,
      Int.cast_mul, h2pow]
  push_cast
  calc (Nat.choose n j : ℚ) * (-1 : ℚ) ^ (n - j) * (2 : ℚ) ^ j *
        ((∏ k ∈ Finset.Icc (j + 1) n, (collatzDenom s k : ℚ))) *
        ((∏ k ∈ Finset.Icc 1 j, (collatzDenom s k : ℚ)) * bernPrime j)
      = (2 : ℚ) ^ j * ((-(1 / 2 : ℚ)) ^ (n - j) * (2 : ℚ) ^ (n - j)) *
        (Nat.choose n j : ℚ) *
        ((∏ k ∈ Finset.Icc 1 j, (collatzDenom s k : ℚ)) *
          (∏ k ∈ Finset.Icc (j + 1) n, (collatzDenom s k : ℚ))) *
        bernPrime j := by rw [hhalf]; ring
    _ = _ := by ring

/-- **Universal `(X^2 - 1)` Divisibility of Odd Cleared-Denominator Centered Moments (`μ_{2m+1}^c`)**
for EVERY `m : ℕ` (including `m = 0`), and hence `(a^2 - 1) ∣ (collatzCenteredPoly (2 * m + 1)).eval a`! -/
theorem sq_sub_one_dvd_collatzCenteredPoly_odd (m : ℕ) :
    (X ^ 2 - 1 : Polynomial ℤ) ∣ collatzCenteredPoly (2 * m + 1) := by
  apply sq_sub_one_dvd_of_isRoot_pm_one
  · rw [Polynomial.IsRoot]
    have hQ := collatzCenteredPoly_eval_pm_one 1 (Or.inl rfl) (2 * m + 1)
    rw [bernCentered_odd m, mul_zero] at hQ
    exact Int.cast_eq_zero.mp hQ
  · rw [Polynomial.IsRoot]
    have hQ := collatzCenteredPoly_eval_pm_one (-1) (Or.inr rfl) (2 * m + 1)
    rw [bernCentered_odd m, mul_zero] at hQ
    exact Int.cast_eq_zero.mp hQ

theorem sq_sub_one_dvd_cleared_odd_centered (a : ℤ) (m : ℕ) :
    (a ^ 2 - 1) ∣ (collatzCenteredPoly (2 * m + 1)).eval a := by
  obtain ⟨R, hR⟩ := sq_sub_one_dvd_collatzCenteredPoly_odd m
  refine ⟨R.eval a, ?_⟩
  have hev := congrArg (Polynomial.eval a) hR
  simpa using hev

/-- Cleared-denominator integer cumulant polynomial `K_n(X) ∈ ℤ[X]` satisfying
`K_n(a) = (∏_{k=1}^n D_k(a))^n * κ_n(a, 1)`. -/
noncomputable def collatzCumulantPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
    (collatzDenomProdPoly (n + 1)) ^ n * collatzMomentPoly (n + 1) -
      ∑ j ∈ (Finset.range n).attach,
        C (Nat.choose n j.1 : ℤ) *
          (∏ k ∈ Finset.Icc (j.1 + 2) (n + 1), collatzDenomPoly k) ^ (j.1 + 1) *
          (∏ k ∈ Finset.Icc (n - j.1 + 1) (n + 1), collatzDenomPoly k) *
          (collatzDenomProdPoly (n + 1)) ^ (n - 1 - j.1) *
          collatzCumulantPoly (j.1 + 1) * collatzMomentPoly (n - j.1)
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp j.2
  omega

theorem collatzCumulantPoly_succ (n : ℕ) :
    collatzCumulantPoly (n + 1) =
      (collatzDenomProdPoly (n + 1)) ^ n * collatzMomentPoly (n + 1) -
        ∑ j ∈ Finset.range n,
          C (Nat.choose n j : ℤ) *
            (∏ k ∈ Finset.Icc (j + 2) (n + 1), collatzDenomPoly k) ^ (j + 1) *
            (∏ k ∈ Finset.Icc (n - j + 1) (n + 1), collatzDenomPoly k) *
            (collatzDenomProdPoly (n + 1)) ^ (n - 1 - j) *
            collatzCumulantPoly (j + 1) * collatzMomentPoly (n - j) := by
  conv_lhs => rw [collatzCumulantPoly]
  congr 1
  exact Finset.sum_attach (Finset.range n)
    (fun j => C (Nat.choose n j : ℤ) *
      (∏ k ∈ Finset.Icc (j + 2) (n + 1), collatzDenomPoly k) ^ (j + 1) *
      (∏ k ∈ Finset.Icc (n - j + 1) (n + 1), collatzDenomPoly k) *
      (collatzDenomProdPoly (n + 1)) ^ (n - 1 - j) *
      collatzCumulantPoly (j + 1) * collatzMomentPoly (n - j))

theorem collatzCumulantPoly_eval_eq (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    (((collatzCumulantPoly n).eval (a : ℤ) : ℤ) : ℚ) =
      (((∏ k ∈ Finset.Icc 1 n, collatzDenom (a : ℤ) k : ℤ) : ℚ) ^ n) *
        collatzCumulant (a : ℚ) (by exact_mod_cast ha) 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [collatzCumulantPoly]; simp [collatzCumulant, cumulantOfMoments_zero]
    | succ n =>
      rw [collatzCumulantPoly_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          collatzDenomProdPoly_eval, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      unfold collatzCumulant
      rw [cumulantOfMoments_succ, mul_sub, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          collatzMomentPoly_eval_eq a ha (n + 1), Int.cast_sum, Finset.mul_sum]
      congr 1
      · rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_prod, collatzDenomProdPoly_eval]
        have hP_j1 : ∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k =
            (∏ k ∈ Finset.Icc 1 (j + 1), collatzDenom (a : ℤ) k) *
              (∏ k ∈ Finset.Icc (j + 2) (n + 1), collatzDenom (a : ℤ) k) := by
          rw [← Finset.prod_union]
          · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hP_nj : ∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k =
            (∏ k ∈ Finset.Icc 1 (n - j), collatzDenom (a : ℤ) k) *
              (∏ k ∈ Finset.Icc (n - j + 1) (n + 1), collatzDenom (a : ℤ) k) := by
          rw [← Finset.prod_union]
          · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hev1 : ∏ k ∈ Finset.Icc (j + 2) (n + 1), (collatzDenomPoly k).eval (a : ℤ) =
            ∏ k ∈ Finset.Icc (j + 2) (n + 1), collatzDenom (a : ℤ) k :=
          Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k (a : ℤ)
        have hev2 : ∏ k ∈ Finset.Icc (n - j + 1) (n + 1), (collatzDenomPoly k).eval (a : ℤ) =
            ∏ k ∈ Finset.Icc (n - j + 1) (n + 1), collatzDenom (a : ℤ) k :=
          Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k (a : ℤ)
        have hpow_split :
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k : ℤ) : ℚ) ^ (n + 1) =
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k : ℤ) : ℚ) ^ (j + 1) *
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k : ℤ) : ℚ) *
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom (a : ℤ) k : ℤ) : ℚ) ^ (n - 1 - j) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hev1, hev2]
        simp only [Int.cast_mul, Int.cast_pow]
        rw [ih (j + 1) (by omega), collatzMomentPoly_eval_eq a ha (n - j), hpow_split]
        conv_rhs =>
          arg 1; arg 1; arg 1; rw [hP_j1, Int.cast_mul, mul_pow]
        conv_rhs =>
          arg 1; arg 1; arg 2; rw [hP_nj, Int.cast_mul]
        unfold collatzCumulant
        push_cast; ring

theorem collatzCumulantPoly_eval_pm_one (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    (((collatzCumulantPoly n).eval s : ℤ) : ℚ) =
      (((∏ k ∈ Finset.Icc 1 n, collatzDenom s k : ℤ) : ℚ) ^ n) * bernCumulant n := by
  rw [← bernCumulant_eq_cumulantOfMoments]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [collatzCumulantPoly]; simp [cumulantOfMoments_zero]
    | succ n =>
      rw [collatzCumulantPoly_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          collatzDenomProdPoly_eval, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      rw [cumulantOfMoments_succ, mul_sub, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          collatzMomentPoly_eval_pm_one s hs (n + 1), Int.cast_sum, Finset.mul_sum]
      congr 1
      · rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_prod, collatzDenomProdPoly_eval]
        have hP_j1 : ∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k =
            (∏ k ∈ Finset.Icc 1 (j + 1), collatzDenom s k) *
              (∏ k ∈ Finset.Icc (j + 2) (n + 1), collatzDenom s k) := by
          rw [← Finset.prod_union]
          · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hP_nj : ∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k =
            (∏ k ∈ Finset.Icc 1 (n - j), collatzDenom s k) *
              (∏ k ∈ Finset.Icc (n - j + 1) (n + 1), collatzDenom s k) := by
          rw [← Finset.prod_union]
          · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hev1 : ∏ k ∈ Finset.Icc (j + 2) (n + 1), (collatzDenomPoly k).eval s =
            ∏ k ∈ Finset.Icc (j + 2) (n + 1), collatzDenom s k :=
          Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k s
        have hev2 : ∏ k ∈ Finset.Icc (n - j + 1) (n + 1), (collatzDenomPoly k).eval s =
            ∏ k ∈ Finset.Icc (n - j + 1) (n + 1), collatzDenom s k :=
          Finset.prod_congr rfl fun k _ => collatzDenomPoly_eval k s
        have hpow_split :
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k : ℤ) : ℚ) ^ (n + 1) =
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k : ℤ) : ℚ) ^ (j + 1) *
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k : ℤ) : ℚ) *
            ((∏ k ∈ Finset.Icc 1 (n + 1), collatzDenom s k : ℤ) : ℚ) ^ (n - 1 - j) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hev1, hev2]
        simp only [Int.cast_mul, Int.cast_pow]
        rw [ih (j + 1) (by omega), collatzMomentPoly_eval_pm_one s hs (n - j), hpow_split]
        conv_rhs =>
          arg 1; arg 1; arg 1; rw [hP_j1, Int.cast_mul, mul_pow]
        conv_rhs =>
          arg 1; arg 1; arg 2; rw [hP_nj, Int.cast_mul]
        push_cast; ring

/-- **Universal `(X^2 - 1)` Divisibility of Odd Cleared-Denominator Cumulants (`κ_{2m+1}`)**
for EVERY `m ≥ 1`, and hence `(a^2 - 1) ∣ (collatzCumulantPoly (2 * m + 1)).eval a`! -/
theorem sq_sub_one_dvd_collatzCumulantPoly_odd {m : ℕ} (hm : 1 ≤ m) :
    (X ^ 2 - 1 : Polynomial ℤ) ∣ collatzCumulantPoly (2 * m + 1) := by
  have hkB0 : bernCumulant (2 * m + 1) = 0 := by
    unfold bernCumulant
    have hm0 : m ≠ 0 := by omega
    simp [hm0, bernPrime_odd hm]
  apply sq_sub_one_dvd_of_isRoot_pm_one
  · rw [Polynomial.IsRoot]
    have hQ := collatzCumulantPoly_eval_pm_one 1 (Or.inl rfl) (2 * m + 1)
    rw [hkB0, mul_zero] at hQ
    exact Int.cast_eq_zero.mp hQ
  · rw [Polynomial.IsRoot]
    have hQ := collatzCumulantPoly_eval_pm_one (-1) (Or.inr rfl) (2 * m + 1)
    rw [hkB0, mul_zero] at hQ
    exact Int.cast_eq_zero.mp hQ

theorem sq_sub_one_dvd_cleared_odd_cumulant (a : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ 2 - 1) ∣ (collatzCumulantPoly (2 * m + 1)).eval a := by
  obtain ⟨R, hR⟩ := sq_sub_one_dvd_collatzCumulantPoly_odd hm
  refine ⟨R.eval a, ?_⟩
  have hev := congrArg (Polynomial.eval a) hR
  simpa using hev

/-! ============================================================================
# Part 2: ALL FOUR Universal `2`-Adic Valuation Laws
#         (Odd `a ≥ 3`, Odd `b : ℤ`, ALL `m ≥ 1`, `v := padicValInt 2 (a^2 - 1) ≥ 3`)
============================================================================ -/

/-- Discrepancy `δ_n(a) := μ_n(a, 1) - (-1)^n B_n`. -/
noncomputable def collatzDelta (a : ℚ) (ha : 2 ≤ a) (n : ℕ) : ℚ :=
  collatzMoment a ha 1 n - bernPrime n

theorem collatzDelta_zero (a : ℚ) (ha : 2 ≤ a) : collatzDelta a ha 0 = 0 := by
  simp [collatzDelta, collatzMoment_zero, bernPrime_zero]

theorem collatzDelta_one (a : ℚ) (ha : 2 ≤ a) : collatzDelta a ha 1 = 0 := by
  simp [collatzDelta, collatzMoment_one, bernPrime_one]

/-- **Exact Master Discrepancy Recurrence (`collatzDelta_rec`)**:
for ALL `a ≥ 2` and ALL `n ≥ 2`:
`D_n(a) * δ_n = -2 * (1 - 2^{n-1}) * (a^n - 1) * B'_n + ∑_{j=2}^{n-1} C(n, j) 2^j (-1)^{n-j} δ_j`. -/
theorem collatzDelta_rec (a : ℚ) (ha : 2 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    (2 * a ^ n - (2 : ℚ) ^ n * (a ^ n + 1)) * collatzDelta a ha n =
      -2 * (1 - (2 : ℚ) ^ (n - 1)) * (a ^ n - 1) * bernPrime n +
        ∑ j ∈ Finset.Ico 2 n,
          (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * collatzDelta a ha j := by
  have hmu := collatzMoment_rec a ha 1 (by omega : 1 ≤ n)
  have hB := bernPrime_rec n
  have hdiff : (2 * a ^ n - (2 : ℚ) ^ n * (a ^ n + 1)) * collatzDelta a ha n =
      ((2 - (2 : ℚ) ^ (n + 1)) - (2 * a ^ n - (2 : ℚ) ^ n * (a ^ n + 1))) * bernPrime n +
        ∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * collatzDelta a ha j := by
    unfold collatzDelta
    have hsum_sub :
        ∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * (collatzMoment a ha 1 j - bernPrime j) =
        (∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * collatzMoment a ha 1 j) -
        (∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * bernPrime j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_sub, ← hmu, ← hB]
    ring
  rw [hdiff]
  have hfac : (2 - (2 : ℚ) ^ (n + 1)) - (2 * a ^ n - (2 : ℚ) ^ n * (a ^ n + 1)) =
      -2 * (1 - (2 : ℚ) ^ (n - 1)) * (a ^ n - 1) := by
    have hpow1 : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow2 : (2 : ℚ) ^ (n + 1) = 4 * (2 : ℚ) ^ (n - 1) := by
      rw [pow_succ', hpow1]; ring
    rw [hpow1, hpow2]; ring
  have hsum2 :
      ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * collatzDelta a ha j =
      ∑ j ∈ Finset.Ico 2 n,
        (Nat.choose n j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) * collatzDelta a ha j := by
    have hrange : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        collatzDelta_zero, collatzDelta_one]
    simp
  rw [hfac, hsum2]

/-- **Master `2`-Adic Discrepancy Theorem (`collatzDelta_v2`)**:
for ALL odd `a ≥ 3` (`v := padicValInt 2 (a^2 - 1) ≥ 3`) and ALL `n ≥ 2`:
- if `n = 2m`: `δ_{2m} ≠ 0` and `padicValRat 2 (δ_{2m}) = v - 1 + padicValNat 2 m`,
- if `n = 2m + 1`: `δ_{2m+1} ≠ 0` and `padicValRat 2 (δ_{2m+1}) = v + padicValNat 2 m`. -/
theorem collatzDelta_v2 {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) :
    ∀ n ≥ 2,
      collatzDelta (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n ≠ 0 ∧
      padicValRat 2 (collatzDelta (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n) =
        if n % 2 = 0 then (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 1 + (padicValNat 2 (n / 2) : ℤ)
        else (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) + (padicValNat 2 (n / 2) : ℤ) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  set v : ℤ := (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ)
  have hv3 : 3 ≤ v := Int.ofNat_le.mpr (padicValInt_two_ge_three_of_odd_sq_sub_one ha ha3)
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrec := collatzDelta_rec (a : ℚ) ha2 hn
    have hDn_eq : (2 * (a : ℚ) ^ n - (2 : ℚ) ^ n * ((a : ℚ) ^ n + 1)) =
        ((collatzDenom (a : ℤ) n : ℤ) : ℚ) := by
      unfold collatzDenom; push_cast; rfl
    have hDn_ne : ((collatzDenom (a : ℤ) n : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (collatzDenom_ne_zero (by omega) (by omega))
    have hDn_v : padicValRat 2 ((collatzDenom (a : ℤ) n : ℤ) : ℚ) = 1 :=
      padicValRat_collatzDenom ha hn
    rw [hDn_eq] at hrec
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- EVEN CASE: n = 2 * m (m ≥ 1)
      have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m] at hrec hDn_ne hDn_v ⊢
      have hmod0 : (2 * m) % 2 = 0 := by omega
      have hdivm : (2 * m) / 2 = m := by omega
      simp only [hmod0, ↓reduceIte, hdivm]
      -- Forcing term F = -2 * (1 - 2^(2m-1)) * (a^(2m) - 1) * B_{2m} has exact v_2 = v + v_2(m)
      set F := -2 * (1 - (2 : ℚ) ^ (2 * m - 1)) * ((a : ℚ) ^ (2 * m) - 1) * bernPrime (2 * m)
      have hF_ne : F ≠ 0 := by
        dsimp only [F]; rw [bernPrime_even]
        have h1 : (1 - (2 : ℚ) ^ (2 * m - 1)) ≠ 0 := by
          have : (2 : ℚ) ≤ (2 : ℚ) ^ (2 * m - 1) := by
            have : 2 ^ 1 ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          linarith
        have h2 : ((a : ℚ) ^ (2 * m) - 1) ≠ 0 := by
          have : (1 : ℚ) < (a : ℚ) ^ (2 * m) := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
          linarith
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) (bernoulli_even_v2 hm).1
      have hF_v : padicValRat 2 F = v + (padicValNat 2 m : ℤ) := by
        dsimp only [F]; rw [bernPrime_even]
        have h1_ne : (1 - (2 : ℚ) ^ (2 * m - 1)) ≠ 0 := by
          have : (2 : ℚ) ≤ (2 : ℚ) ^ (2 * m - 1) := by
            have : 2 ^ 1 ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          linarith
        have h1_v : padicValRat 2 (1 - (2 : ℚ) ^ (2 * m - 1)) = 0 := by
          have hpow : v2Ge 1 ((2 : ℚ) ^ (2 * m - 1)) :=
            v2Ge_mono (by omega : (1 : ℤ) ≤ ((2 * m - 1 : ℕ) : ℤ)) (v2Ge_two_pow (2 * m - 1))
          exact (v2_sub_of_gt one_ne_zero (by simp) hpow).2
        have ha_ne : ((a : ℚ) ^ (2 * m) - 1) ≠ 0 := by
          have : (1 : ℚ) < (a : ℚ) ^ (2 * m) := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
          linarith
        have ha_v : padicValRat 2 ((a : ℚ) ^ (2 * m) - 1) = v + (padicValNat 2 m : ℤ) := by
          have hcast : ((a : ℚ) ^ (2 * m) - 1) = (((a : ℤ) ^ (2 * m) - 1 : ℤ) : ℚ) := by push_cast; rfl
          rw [hcast, padicValRat.of_int, padicValInt_pow_even_sub_one ha ha3 hm]
          push_cast; rfl
        have hneg2_v : padicValRat 2 (-2 : ℚ) = 1 := by
          rw [padicValRat.neg, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; exact padicValRat.self (by omega)
        rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) h1_ne) ha_ne) (bernoulli_even_v2 hm).1,
            padicValRat.mul (mul_ne_zero (by norm_num) h1_ne) ha_ne,
            padicValRat.mul (by norm_num) h1_ne,
            hneg2_v, h1_v, ha_v, (bernoulli_even_v2 hm).2]
        omega
      -- Every sum term j ∈ [2, 2m) has v_2 ≥ v + v_2(m) + 1
      have hsum_gt : v2Ge (v + (padicValNat 2 m : ℤ) + 1)
          (∑ j ∈ Finset.Ico 2 (2 * m),
            (Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * collatzDelta (a : ℚ) ha2 j) := by
        apply v2Ge_sum
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j < 2 * m := (Finset.mem_Ico.mp hj).2
        have hih := ih j (by omega) hj2
        have hch_v : padicValRat 2 (Nat.choose (2 * m) j : ℚ) = (padicValNat 2 (Nat.choose (2 * m) j) : ℤ) :=
          padicValRat_natCast_eq _
        have h2j_v : padicValRat 2 ((2 : ℚ) ^ j) = (j : ℤ) := padicValRat_two_pow j
        have hsgn_v : padicValRat 2 ((-1 : ℚ) ^ (2 * m - j)) = 0 := by
          have : (-1 : ℚ) ^ (2 * m - j) = (((-1 : ℤ) ^ (2 * m - j) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact padicValRat_intCast_odd (Odd.pow (by decide : Odd (-1 : ℤ)))
        have habs := choose_v2_top_absorption (n := 2 * m) (r := j) (by omega) (by omega)
        have hv2m : padicValNat 2 (2 * m) = 1 + padicValNat 2 m := padicValNat_two_mul hm
        have hterm_ge : v2Ge ((padicValNat 2 (Nat.choose (2 * m) j) : ℤ) + (j : ℤ) + 0 +
            padicValRat 2 (collatzDelta (a : ℚ) ha2 j))
            ((Nat.choose (2 * m) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m - j) * collatzDelta (a : ℚ) ha2 j) :=
          v2Ge_mul (v2Ge_mul (v2Ge_mul (v2Ge_of_eq hch_v) (v2Ge_of_eq h2j_v)) (v2Ge_of_eq hsgn_v))
            (v2Ge_of_eq rfl)
        apply v2Ge_mono _ hterm_ge
        rw [hih.2]
        by_cases hje : j % 2 = 0
        · simp only [hje, ↓reduceIte]
          have hvj : padicValNat 2 j = 1 + padicValNat 2 (j / 2) := by
            have heq : j = 2 * (j / 2) := by omega
            conv_lhs => rw [heq]
            exact padicValNat_two_mul (by omega)
          omega
        · simp only [hje, ↓reduceIte]
          have hvj : padicValNat 2 j = 0 := padicValNat_two_odd hje
          omega
      have hrhs_v := v2_add_of_gt hF_ne hF_v hsum_gt
      rw [← hrec] at hrhs_v
      have hd_ne : collatzDelta (a : ℚ) ha2 (2 * m) ≠ 0 := right_ne_zero_of_mul hrhs_v.1
      refine ⟨hd_ne, ?_⟩
      have hv := hrhs_v.2
      rw [padicValRat.mul hDn_ne hd_ne, hDn_v] at hv
      omega
    · -- ODD CASE: n = 2 * m + 1 (m ≥ 1)
      have hm : 1 ≤ m := by omega
      have hmod1 : ¬((2 * m + 1) % 2 = 0) := by omega
      have hdivm : (2 * m + 1) / 2 = m := by omega
      simp only [hmod1, ↓reduceIte, hdivm]
      rw [bernPrime_odd hm, mul_zero, zero_add] at hrec
      -- Split j = 2 term from j ∈ [3, 2m+1)
      have hsum_split :
          ∑ j ∈ Finset.Ico 2 (2 * m + 1),
            (Nat.choose (2 * m + 1) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m + 1 - j) * collatzDelta (a : ℚ) ha2 j =
          (Nat.choose (2 * m + 1) 2 : ℚ) * (2 : ℚ) ^ 2 * (-1 : ℚ) ^ (2 * m - 1) * collatzDelta (a : ℚ) ha2 2 +
          ∑ j ∈ Finset.Ico 3 (2 * m + 1),
            (Nat.choose (2 * m + 1) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m + 1 - j) * collatzDelta (a : ℚ) ha2 j := by
        have hIco : Finset.Ico 2 (2 * m + 1) = insert 2 (Finset.Ico 3 (2 * m + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
        rw [hsub]
      rw [hsum_split] at hrec
      have hih2 := ih 2 (by omega) (by omega)
      have hd2_v : padicValRat 2 (collatzDelta (a : ℚ) ha2 2) = v - 1 := by
        have h := hih2.2
        simp [padicValNat_two_odd (by decide : 1 % 2 ≠ 0)] at h
        exact h
      -- Exact valuation of j = 2 term: v + 1 + v_2(m)
      set T2 := (Nat.choose (2 * m + 1) 2 : ℚ) * (2 : ℚ) ^ 2 * (-1 : ℚ) ^ (2 * m - 1) * collatzDelta (a : ℚ) ha2 2
      have hch2_eq : Nat.choose (2 * m + 1) 2 = m * (2 * m + 1) := by
        have h := Nat.choose_two_right (2 * m + 1)
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub] at h
        have hmul : (2 * m + 1) * (2 * m) / 2 = m * (2 * m + 1) := by
          have : (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by decide)]
        omega
      have hT2_ne : T2 ≠ 0 := by
        dsimp only [T2]
        have hch_ne : (Nat.choose (2 * m + 1) 2 : ℚ) ≠ 0 := by
          rw [hch2_eq]; positivity
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hch_ne (by norm_num)) (by norm_num)) hih2.1
      have hT2_v : padicValRat 2 T2 = v + 1 + (padicValNat 2 m : ℤ) := by
        dsimp only [T2]
        have hch_ne : (Nat.choose (2 * m + 1) 2 : ℚ) ≠ 0 := by rw [hch2_eq]; positivity
        have hch_v : padicValRat 2 (Nat.choose (2 * m + 1) 2 : ℚ) = (padicValNat 2 m : ℤ) := by
          rw [hch2_eq, Nat.cast_mul, padicValRat.mul (by positivity) (by positivity),
              padicValRat_natCast_eq m, padicValRat_natCast_odd ⟨m, rfl⟩, add_zero]
        have hsgn_v : padicValRat 2 ((-1 : ℚ) ^ (2 * m - 1)) = 0 := by
          have : (-1 : ℚ) ^ (2 * m - 1) = (((-1 : ℤ) ^ (2 * m - 1) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact padicValRat_intCast_odd (Odd.pow (by decide : Odd (-1 : ℤ)))
        rw [padicValRat.mul (mul_ne_zero (mul_ne_zero hch_ne (by norm_num)) (by norm_num)) hih2.1,
            padicValRat.mul (mul_ne_zero hch_ne (by norm_num)) (by norm_num),
            padicValRat.mul hch_ne (by norm_num),
            hch_v, padicValRat_two_pow 2, hsgn_v, hd2_v]
        omega
      -- Every j ∈ [3, 2m+1) has v_2 ≥ v + 2 + v_2(m)
      have htail_gt : v2Ge (v + 1 + (padicValNat 2 m : ℤ) + 1)
          (∑ j ∈ Finset.Ico 3 (2 * m + 1),
            (Nat.choose (2 * m + 1) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m + 1 - j) * collatzDelta (a : ℚ) ha2 j) := by
        apply v2Ge_sum
        intro j hj
        have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j < 2 * m + 1 := (Finset.mem_Ico.mp hj).2
        have hih := ih j hjm (by omega)
        have hch_v : padicValRat 2 (Nat.choose (2 * m + 1) j : ℚ) = (padicValNat 2 (Nat.choose (2 * m + 1) j) : ℤ) :=
          padicValRat_natCast_eq _
        have h2j_v : padicValRat 2 ((2 : ℚ) ^ j) = (j : ℤ) := padicValRat_two_pow j
        have hsgn_v : padicValRat 2 ((-1 : ℚ) ^ (2 * m + 1 - j)) = 0 := by
          have : (-1 : ℚ) ^ (2 * m + 1 - j) = (((-1 : ℤ) ^ (2 * m + 1 - j) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact padicValRat_intCast_odd (Odd.pow (by decide : Odd (-1 : ℤ)))
        -- Two-step binomial absorption: j*(j-1)*C(2m+1, j) = (2m+1)*(2m)*C(2m-1, j-2)
        have habs2 : padicValNat 2 m ≤ padicValNat 2 (Nat.choose (2 * m + 1) j) + padicValNat 2 (j / 2) := by
          have hstep1 := Nat.add_one_mul_choose_eq (2 * m) (j - 1)
          have hstep2 := Nat.add_one_mul_choose_eq (2 * m - 1) (j - 2)
          have hj1 : j - 1 + 1 = j := by omega
          have hj2' : j - 2 + 1 = j - 1 := by omega
          have hm1 : 2 * m - 1 + 1 = 2 * m := by omega
          rw [hj1] at hstep1
          rw [hm1, hj2'] at hstep2
          have hid : Nat.choose (2 * m + 1) j * j * (j - 1) =
              (2 * m + 1) * (2 * m) * Nat.choose (2 * m - 1) (j - 2) := by
            calc Nat.choose (2 * m + 1) j * j * (j - 1)
                = ((2 * m + 1) * Nat.choose (2 * m) (j - 1)) * (j - 1) := by rw [← hstep1]
              _ = (2 * m + 1) * (Nat.choose (2 * m) (j - 1) * (j - 1)) := by ring
              _ = (2 * m + 1) * ((2 * m) * Nat.choose (2 * m - 1) (j - 2)) := by rw [← hstep2]
              _ = _ := by ring
          have hch_ne : Nat.choose (2 * m + 1) j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
          have hch2_ne : Nat.choose (2 * m - 1) (j - 2) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
          have hv := congrArg (multiplicity 2) hid
          rw [Nat.multiplicity_mul (Nat.mul_ne_zero hch_ne (by omega)) (by omega),
              Nat.multiplicity_mul hch_ne (by omega),
              Nat.multiplicity_mul (Nat.mul_ne_zero (by omega) (by omega)) hch2_ne,
              Nat.multiplicity_mul (by omega) (by omega)] at hv
          simp only [← Nat.padicValNat_def] at hv
          have h2m1_v : padicValNat 2 (2 * m + 1) = 0 := padicValNat_two_odd (by omega)
          have h2m_v : padicValNat 2 (2 * m) = 1 + padicValNat 2 m := padicValNat_two_mul hm
          have hj_pair : padicValNat 2 j + padicValNat 2 (j - 1) = 1 + padicValNat 2 (j / 2) := by
            by_cases hje : j % 2 = 0
            · have hvj1 : padicValNat 2 (j - 1) = 0 := padicValNat_two_odd (by omega)
              have hvj : padicValNat 2 j = 1 + padicValNat 2 (j / 2) := by
                have heq : j = 2 * (j / 2) := by omega
                conv_lhs => rw [heq]
                exact padicValNat_two_mul (by omega)
              omega
            · have hvj : padicValNat 2 j = 0 := padicValNat_two_odd hje
              have hvj1 : padicValNat 2 (j - 1) = 1 + padicValNat 2 (j / 2) := by
                have heq : j - 1 = 2 * (j / 2) := by omega
                conv_lhs => rw [heq]
                exact padicValNat_two_mul (by omega)
              omega
          omega
        have hterm_ge : v2Ge ((padicValNat 2 (Nat.choose (2 * m + 1) j) : ℤ) + (j : ℤ) + 0 +
            padicValRat 2 (collatzDelta (a : ℚ) ha2 j))
            ((Nat.choose (2 * m + 1) j : ℚ) * (2 : ℚ) ^ j * (-1 : ℚ) ^ (2 * m + 1 - j) * collatzDelta (a : ℚ) ha2 j) :=
          v2Ge_mul (v2Ge_mul (v2Ge_mul (v2Ge_of_eq hch_v) (v2Ge_of_eq h2j_v)) (v2Ge_of_eq hsgn_v))
            (v2Ge_of_eq rfl)
        apply v2Ge_mono _ hterm_ge
        rw [hih.2]
        by_cases hje : j % 2 = 0
        · simp only [hje, ↓reduceIte]; omega
        · simp only [hje, ↓reduceIte]; omega
      have hrhs_v := v2_add_of_gt hT2_ne hT2_v htail_gt
      rw [← hrec] at hrhs_v
      have hd_ne : collatzDelta (a : ℚ) ha2 (2 * m + 1) ≠ 0 := right_ne_zero_of_mul hrhs_v.1
      refine ⟨hd_ne, ?_⟩
      have hv := hrhs_v.2
      rw [padicValRat.mul hDn_ne hd_ne, hDn_v] at hv
      omega

/-- **Valuation Law 1 (Even Raw Moments)**:
for ALL odd `a ≥ 3`, odd `b : ℤ`, and ALL `m ≥ 1`:
`μ_{2m}(a, b) ≠ 0`, `padicValRat 2 (μ_{2m}(a, b)) = -1`, AND `‖(μ_{2m}(a, b) : ℚ_[2])‖ = 2`! -/
theorem padicValRat_collatzMoment_even {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {m : ℕ} (hm : 1 ≤ m) :
    collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) ≠ 0 ∧
    padicValRat 2 (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) = -1 ∧
    ‖(collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) : ℚ_[2])‖ = 2 := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have h1 : collatzMoment (a : ℚ) ha2 1 (2 * m) = bernoulli (2 * m) + collatzDelta (a : ℚ) ha2 (2 * m) := by
    unfold collatzDelta; rw [bernPrime_even]; ring
  have hv3 : 3 ≤ padicValInt 2 ((a : ℤ) ^ 2 - 1) := padicValInt_two_ge_three_of_odd_sq_sub_one ha ha3
  have hd := collatzDelta_v2 ha ha3 (2 * m) (by omega)
  have hd_ge : v2Ge 0 (collatzDelta (a : ℚ) ha2 (2 * m)) := by
    right; rw [hd.2]; simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte]; omega
  have hmu1 := v2_add_of_gt (bernoulli_even_v2 hm).1 (bernoulli_even_v2 hm).2 hd_ge
  rw [← h1] at hmu1
  have hb_ne : (b : ℚ) ^ (2 * m) ≠ 0 := by
    have hb0 : b ≠ 0 := by rcases hb with ⟨s, rfl⟩; omega
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr hb0)
  have hb_v : padicValRat 2 ((b : ℚ) ^ (2 * m)) = 0 := by
    rw [padicValRat.pow, padicValRat_intCast_odd hb, mul_zero]
  rw [collatzMoment_scale (a : ℚ) ha2 (b : ℚ) (2 * m)]
  have hne : (b : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 1 (2 * m) ≠ 0 := mul_ne_zero hb_ne hmu1.1
  have hv : padicValRat 2 ((b : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 1 (2 * m)) = -1 := by
    rw [padicValRat.mul hb_ne hmu1.1, hb_v, hmu1.2, zero_add]
  refine ⟨hne, hv, ?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hne), Padic.valuation_ratCast, hv]
  norm_num

/-- **Valuation Law 2 (Odd Raw Moments)**:
for ALL odd `a ≥ 3`, odd `b : ℤ`, and ALL `m ≥ 1`:
`μ_{2m+1}(a, b) ≠ 0` AND `padicValRat 2 (μ_{2m+1}(a, b)) = padicValInt 2 (a^2 - 1) + padicValNat 2 m`! -/
theorem padicValRat_collatzMoment_odd {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {m : ℕ} (hm : 1 ≤ m) :
    collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 1) ≠ 0 ∧
    padicValRat 2 (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 1)) =
      (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) + (padicValNat 2 m : ℤ) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have h1 : collatzMoment (a : ℚ) ha2 1 (2 * m + 1) = collatzDelta (a : ℚ) ha2 (2 * m + 1) := by
    unfold collatzDelta; rw [bernPrime_odd hm, sub_zero]
  have hd := collatzDelta_v2 ha ha3 (2 * m + 1) (by omega)
  have hmod1 : ¬((2 * m + 1) % 2 = 0) := by omega
  have hdivm : (2 * m + 1) / 2 = m := by omega
  simp only [hmod1, ↓reduceIte, hdivm] at hd
  have hb_ne : (b : ℚ) ^ (2 * m + 1) ≠ 0 := by
    have hb0 : b ≠ 0 := by rcases hb with ⟨s, rfl⟩; omega
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr hb0)
  have hb_v : padicValRat 2 ((b : ℚ) ^ (2 * m + 1)) = 0 := by
    rw [padicValRat.pow, padicValRat_intCast_odd hb, mul_zero]
  rw [collatzMoment_scale (a : ℚ) ha2 (b : ℚ) (2 * m + 1), h1]
  refine ⟨mul_ne_zero hb_ne hd.1, ?_⟩
  rw [padicValRat.mul hb_ne hd.1, hb_v, hd.2, zero_add]

/-- Every raw moment `μ_j(a, b)` (`odd a ≥ 3, odd b, j ≥ 0`) satisfies `v_2(μ_j) ≥ -1`. -/
theorem v2Ge_collatzMoment_neg_one {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) (j : ℕ) :
    v2Ge (-1) (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) j) := by
  cases j with
  | zero => rw [collatzMoment_zero]; right; simp
  | succ j =>
    cases j with
    | zero =>
      rw [collatzMoment_one]
      right
      have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rcases hb with ⟨s, rfl⟩; omega)
      rw [padicValRat.div hb0 (by norm_num), padicValRat_intCast_odd hb,
          show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by omega)]
      omega
    | succ j =>
      rcases Nat.even_or_odd (j + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2m : j + 2 = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        rw [h2m]
        exact v2Ge_of_eq (padicValRat_collatzMoment_even ha ha3 hb hm1).2.1
      · have hm1 : 1 ≤ m := by omega
        rw [hm]
        have h := (padicValRat_collatzMoment_odd ha ha3 hb hm1).2
        have hge : (-1 : ℤ) ≤ (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) + (padicValNat 2 m : ℤ) := by
          have h1 : (0 : ℤ) ≤ (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) := Nat.cast_nonneg _
          have h2 : (0 : ℤ) ≤ (padicValNat 2 m : ℤ) := Nat.cast_nonneg _
          linarith
        exact v2Ge_mono hge (v2Ge_of_eq h)

/-- **Valuation Law 3 (Centered Even Moments)**:
for ALL odd `a ≥ 3`, odd `b : ℤ`, and ALL `m ≥ 1`:
`μ_{2m}^c(a, b) ≠ 0` AND `padicValRat 2 (μ_{2m}^c(a, b)) = -(2 * m : ℤ)`! -/
theorem padicValRat_collatzCenteredMoment_even {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {m : ℕ} (hm : 1 ≤ m) :
    collatzCenteredMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) ≠ 0 ∧
    padicValRat 2 (collatzCenteredMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) =
      -(2 * (m : ℤ)) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hb_ne : (b : ℚ) ^ (2 * m) ≠ 0 := by
    have hb0 : b ≠ 0 := by rcases hb with ⟨s, rfl⟩; omega
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr hb0)
  have hb_v : padicValRat 2 ((b : ℚ) ^ (2 * m)) = 0 := by
    rw [padicValRat.pow, padicValRat_intCast_odd hb, mul_zero]
  rw [collatzCenteredMoment_scale (a : ℚ) ha2 (b : ℚ) (2 * m)]
  -- Prove for b = 1: j = 0 term (-1/2)^(2m) dominates all j >= 1!
  have h1 : collatzCenteredMoment (a : ℚ) ha2 1 (2 * m) ≠ 0 ∧
      padicValRat 2 (collatzCenteredMoment (a : ℚ) ha2 1 (2 * m)) = -(2 * (m : ℤ)) := by
    rw [collatzCenteredMoment_eq_sum]
    have hrange : Finset.range (2 * m + 1) = insert 0 (Finset.Ico 1 (2 * m + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have h0_eq : (Nat.choose (2 * m) 0 : ℚ) * (-(1 / 2 : ℚ)) ^ (2 * m - 0) * collatzMoment (a : ℚ) ha2 1 0 =
        (1 : ℚ) / (2 : ℚ) ^ (2 * m) := by
      simp [collatzMoment_zero, pow_mul]
    rw [h0_eq]
    have h0_ne : (1 : ℚ) / (2 : ℚ) ^ (2 * m) ≠ 0 := by positivity
    have h0_v : padicValRat 2 ((1 : ℚ) / (2 : ℚ) ^ (2 * m)) = -(2 * (m : ℤ)) := by
      rw [padicValRat.div one_ne_zero (by positivity), padicValRat.one, padicValRat_two_pow]
      push_cast; ring
    have htail : v2Ge (-(2 * (m : ℤ)) + 1)
        (∑ j ∈ Finset.Ico 1 (2 * m + 1),
          (Nat.choose (2 * m) j : ℚ) * (-(1 / 2 : ℚ)) ^ (2 * m - j) * collatzMoment (a : ℚ) ha2 1 j) := by
      apply v2Ge_sum
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjm : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hhalf_v : padicValRat 2 ((-(1 / 2 : ℚ)) ^ (2 * m - j)) = -((2 * m - j : ℕ) : ℤ) := by
        rw [padicValRat.pow, padicValRat.neg, padicValRat.div one_ne_zero (by norm_num),
            padicValRat.one, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by omega)]
        ring
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          -- j = 1: C(2m, 1) * (-1/2)^(2m-1) * (1/2) has v_2 = 1 + v_2(m) - (2m - 1) - 1 = -2m + 1 + v_2(m)
          rw [Nat.choose_one_right, collatzMoment_one]
          have h2m_v : v2Ge 1 ((2 * m : ℕ) : ℚ) := by
            have hdvd : (2 : ℤ) ^ 1 ∣ ((2 * m : ℕ) : ℤ) := ⟨(m : ℤ), by push_cast; ring⟩
            simpa using v2Ge_intCast_of_dvd hdvd
          have h12_v : padicValRat 2 (1 / 2 : ℚ) = -1 := by
            rw [padicValRat.div one_ne_zero (by norm_num), padicValRat.one,
                show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by omega)]
            ring
          exact v2Ge_mono (by omega : -(2 * (m : ℤ)) + 1 ≤ 1 + -((2 * m - 1 : ℕ) : ℤ) + (-1))
            (v2Ge_mul (v2Ge_mul h2m_v (v2Ge_of_eq hhalf_v)) (v2Ge_of_eq h12_v))
        | succ j'' =>
          -- j ≥ 2: v_2(term) ≥ 0 - (2m - j) + (-1) = -2m + j - 1 ≥ -2m + 1
          have hmu_v : v2Ge (-1) (collatzMoment (a : ℚ) ha2 1 (j'' + 2)) :=
            v2Ge_collatzMoment_neg_one ha ha3 (by decide : Odd (1 : ℤ)) (j'' + 2)
          exact v2Ge_mono (by omega : -(2 * (m : ℤ)) + 1 ≤ 0 + -((2 * m - (j'' + 2) : ℕ) : ℤ) + (-1))
            (v2Ge_mul (v2Ge_mul (v2Ge_natCast_zero _) (v2Ge_of_eq hhalf_v)) hmu_v)
    exact v2_add_of_gt h0_ne h0_v htail
  refine ⟨mul_ne_zero hb_ne h1.1, ?_⟩
  rw [padicValRat.mul hb_ne h1.1, hb_v, h1.2, zero_add]

/-! ### Valuation Law 4: Exact `2`-Adic Cumulant Laws (`v_2(κ_{2m}) = -2 - v_2(m)` & `v_2(κ_{2m+1}) = v - 2`) -/

/-- Coefficients `w_k` of `W(t) = 1 / (1 + e^t) = ∑ w_k t^k / k!`:
`w_0 = 1/2`, `w_{2k-1} = (1 - 2^{2k}) B_{2k} / (2k)`, `w_{2k} = 0` (`k ≥ 1`). -/
def wCoeff (n : ℕ) : ℚ :=
  if n = 0 then 1 / 2
  else if n % 2 = 0 then 0
  else (1 - (2 : ℚ) ^ (n + 1)) * bernoulli (n + 1) / ((n + 1 : ℕ) : ℚ)

/-- Power series `W(t) = 1 / (1 + e^t)`. -/
noncomputable def wSeries : PowerSeries ℚ := egfOf wCoeff

theorem x_mul_wSeries :
    PowerSeries.X * wSeries = scalePS (-1) bernEGF - scalePS (-2) bernEGF := by
  ext n
  rw [map_sub, coeff_scalePS, coeff_scalePS, bernEGF, coeff_egfOf]
  cases n with
  | zero => simp [bernPrime_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, wSeries, coeff_egfOf]
    cases n with
    | zero =>
      simp [wCoeff, bernPrime_one]; ring
    | succ n =>
      rcases Nat.even_or_odd (n + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : n + 2 = 2 * k := by omega
        have hne0 : n + 1 ≠ 0 := by omega
        have hodd : ¬((n + 1) % 2 = 0) := by omega
        have hfact : ((n + 2).factorial : ℚ) = ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        unfold wCoeff
        simp only [hne0, hodd, ↓reduceIte]
        rw [show n + 1 + 1 = n + 2 by omega, h2k, bernPrime_even,
            show (-1 : ℚ) ^ (2 * k) = 1 by simp [pow_mul],
            show (-2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ (2 * k) by
              rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow]; simp [pow_mul],
            show (2 * k : ℕ) = n + 2 by omega, hfact]
        field_simp [h1, h2]
      · have hne0 : n + 1 ≠ 0 := by omega
        have hev : (n + 1) % 2 = 0 := by omega
        have hk1 : 1 ≤ k := by omega
        unfold wCoeff
        simp only [hne0, hev, ↓reduceIte, zero_div]
        rw [hk, bernPrime_odd hk1]; simp

theorem one_add_exp_mul_wSeries :
    (1 + expSeries 1) * wSeries = 1 := by
  have hnz1 : (1 : PowerSeries ℚ) - expSeries 1 ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp [coeff_expSeries, PowerSeries.coeff_one] at hc
  have h1 : (1 - expSeries 1) * scalePS (-1) bernEGF = -PowerSeries.X := by
    have hs : (1 - expSeries 1) = scalePS (-1) (1 - expSeries (-1)) := by
      rw [scalePS_sub, scalePS_one, scalePS_expSeries]; norm_num
    rw [hs, ← scalePS_mul, one_sub_exp_mul_bernEGF, scalePS_X]; simp
  have h2 : (1 - expSeries 2) * scalePS (-2) bernEGF = (-2 : ℚ) • PowerSeries.X := by
    have hs : (1 - expSeries 2) = scalePS (-2) (1 - expSeries (-1)) := by
      rw [scalePS_sub, scalePS_one, scalePS_expSeries]; norm_num
    rw [hs, ← scalePS_mul, one_sub_exp_mul_bernEGF, scalePS_X]
  have hfac : (1 : PowerSeries ℚ) - expSeries 2 = (1 - expSeries 1) * (1 + expSeries 1) := by
    have hsq : expSeries 1 * expSeries 1 = expSeries 2 := by rw [expSeries_mul]; norm_num
    calc (1 : PowerSeries ℚ) - expSeries 2 = 1 - expSeries 1 * expSeries 1 := by rw [hsq]
      _ = (1 - expSeries 1) * (1 + expSeries 1) := by ring
  have hmul : (1 - expSeries 1) * (PowerSeries.X * ((1 + expSeries 1) * wSeries)) =
      (1 - expSeries 1) * PowerSeries.X := by
    calc (1 - expSeries 1) * (PowerSeries.X * ((1 + expSeries 1) * wSeries))
        = (1 - expSeries 2) * (PowerSeries.X * wSeries) := by rw [hfac]; ring
      _ = (1 - expSeries 2) * (scalePS (-1) bernEGF - scalePS (-2) bernEGF) := by rw [x_mul_wSeries]
      _ = (1 + expSeries 1) * ((1 - expSeries 1) * scalePS (-1) bernEGF) -
            (1 - expSeries 2) * scalePS (-2) bernEGF := by rw [hfac]; ring
      _ = (1 + expSeries 1) * (-PowerSeries.X) - (-2 : ℚ) • PowerSeries.X := by rw [h1, h2]
      _ = (1 - expSeries 1) * PowerSeries.X := by
            have h2s : (-2 : ℚ) • (PowerSeries.X : PowerSeries ℚ) = -(2 * PowerSeries.X) := by
              rw [neg_smul, show (2 : ℚ) • (PowerSeries.X : PowerSeries ℚ) = 2 * PowerSeries.X by
                simp [two_smul, two_mul]]
            rw [h2s]; ring
  have hX := mul_left_cancel₀ hnz1 hmul
  exact mul_left_cancel₀ PowerSeries.X_ne_zero (by rw [hX, mul_one])

theorem wCoeff_odd_v2 {k : ℕ} (hk : 1 ≤ k) :
    wCoeff (2 * k - 1) ≠ 0 ∧ padicValRat 2 (wCoeff (2 * k - 1)) = -2 - (padicValNat 2 k : ℤ) := by
  have hne0 : 2 * k - 1 ≠ 0 := by omega
  have hodd : ¬((2 * k - 1) % 2 = 0) := by omega
  have hadd : 2 * k - 1 + 1 = 2 * k := by omega
  unfold wCoeff
  simp only [hne0, hodd, ↓reduceIte, hadd]
  have h1_ne : (1 - (2 : ℚ) ^ (2 * k)) ≠ 0 := by
    have : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * k) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    linarith
  have h1_v : padicValRat 2 (1 - (2 : ℚ) ^ (2 * k)) = 0 := by
    have hpow : v2Ge 1 ((2 : ℚ) ^ (2 * k)) :=
      v2Ge_mono (by omega : (1 : ℤ) ≤ ((2 * k : ℕ) : ℤ)) (v2Ge_two_pow (2 * k))
    exact (v2_sub_of_gt one_ne_zero (by simp) hpow).2
  have h2k_ne : ((2 * k : ℕ) : ℚ) ≠ 0 := by positivity
  have h2k_v : padicValRat 2 ((2 * k : ℕ) : ℚ) = 1 + (padicValNat 2 k : ℤ) := by
    rw [padicValRat_natCast_eq, padicValNat_two_mul hk]
    push_cast; rfl
  have hB := bernoulli_even_v2 hk
  refine ⟨div_ne_zero (mul_ne_zero h1_ne hB.1) h2k_ne, ?_⟩
  rw [padicValRat.div (mul_ne_zero h1_ne hB.1) h2k_ne, padicValRat.mul h1_ne hB.1, h1_v, hB.2, h2k_v]
  omega

/-- Auxiliary perturbation sequence `g_r = 2^r * (a^{-r} - 1) * κ_r(a, 1)` (`r ≥ 2`, `g_0 = g_1 = 0`). -/
noncomputable def cumG (a : ℚ) (ha : 2 ≤ a) (r : ℕ) : ℚ :=
  if r < 2 then 0 else (2 : ℚ) ^ r * (a⁻¹ ^ r - 1) * collatzCumulant a ha 1 r

/-- Exponential perturbation sequence `h_r` of `H_g(t) = exp(g(t)) - 1` (`h_0 = h_1 = 0`,
`h_r = g_r + ∑_{j=2}^{r-2} C(r-1, j-1) g_j h_{r-j}`). -/
noncomputable def cumH (a : ℚ) (ha : 2 ≤ a) : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    cumG a ha (n + 1) +
      ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * cumG a ha (j + 1) * cumH a ha (n - j)
termination_by n => n

theorem cumH_zero (a : ℚ) (ha : 2 ≤ a) : cumH a ha 0 = 0 := by rw [cumH]
theorem cumH_one (a : ℚ) (ha : 2 ≤ a) : cumH a ha 1 = 0 := by
  rw [cumH]; simp [cumG]
theorem cumH_succ (a : ℚ) (ha : 2 ≤ a) (n : ℕ) :
    cumH a ha (n + 1) =
      cumG a ha (n + 1) +
        ∑ j ∈ Finset.range n,
          (Nat.choose n j : ℚ) * cumG a ha (j + 1) * cumH a ha (n - j) := by
  rw [cumH]

/-- Product sequence `u_n` of `U(t) = W(t) * H_g(t)`:
`u_n = ∑_{r=0}^n C(n, r) w_{n - r} h_r`. -/
noncomputable def cumU (a : ℚ) (ha : 2 ≤ a) (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℚ) * wCoeff (n - r) * cumH a ha r

theorem cumU_zero (a : ℚ) (ha : 2 ≤ a) : cumU a ha 0 = 0 := by
  simp [cumU, cumH_zero]

theorem cumU_one (a : ℚ) (ha : 2 ≤ a) : cumU a ha 1 = 0 := by
  simp [cumU, Finset.sum_range_succ, cumH_zero, cumH_one]

/-- Cumulant discrepancy `ε_n(a) := κ_n(a, 1) - κ_n^B`. -/
noncomputable def cumEps (a : ℚ) (ha : 2 ≤ a) (n : ℕ) : ℚ :=
  collatzCumulant a ha 1 n - bernCumulant n

theorem cumEps_zero (a : ℚ) (ha : 2 ≤ a) : cumEps a ha 0 = 0 := by
  simp [cumEps, collatzCumulant, cumulantOfMoments_zero, bernCumulant]

theorem cumEps_one (a : ℚ) (ha : 2 ≤ a) : cumEps a ha 1 = 0 := by
  have hk1 := (collatzCumulant_small_values a ha 1).1
  simp [cumEps, hk1, bernCumulant]

/-- **Exact Cumulant-Discrepancy Finite Convolution Identity (`cumEps_identity`)**:
for ALL `a ≥ 2` and ALL `n ≥ 2`:
`(1 - 2^n) * ε_n = u_n - ∑_{j=2}^{n-1} C(n - 1, j - 1) * (1 - 2^j) * ε_j * u_{n - j}`. -/
theorem cumEps_identity (a : ℚ) (ha : 2 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    (1 - (2 : ℚ) ^ n) * cumEps a ha n =
      cumU a ha n -
        ∑ j ∈ Finset.Ico 2 n,
          (Nat.choose (n - 1) (j - 1) : ℚ) * (1 - (2 : ℚ) ^ j) * cumEps a ha j * cumU a ha (n - j) := by
  have ha_ne : a ≠ 0 := by linarith
  -- Unit inverses for G(t), G(2t), G_B(t)
  set G := rawEGF a ha 1
  set G2 := scalePS 2 G
  set G2a := scalePS (2 / a) G
  set GB := bernEGF
  set GB2 := scalePS 2 GB
  set K := cumulantEGF a ha 1
  set KB := egfOf bernCumulant
  have hG_unit : IsUnit G :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by dsimp only [G, rawEGF]; rw [constantCoeff_egfOf, collatzMoment_zero]; exact isUnit_one)
  have hG2_unit : IsUnit G2 :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by dsimp only [G2, G, rawEGF]; rw [constantCoeff_scalePS, constantCoeff_egfOf, collatzMoment_zero]; exact isUnit_one)
  have hGB_unit : IsUnit GB :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by dsimp only [GB, bernEGF]; rw [constantCoeff_egfOf, bernPrime_zero]; exact isUnit_one)
  obtain ⟨uG2, huG2⟩ := hG2_unit
  obtain ⟨uGB, huGB⟩ := hGB_unit
  set G2inv : PowerSeries ℚ := (uG2⁻¹ : (PowerSeries ℚ)ˣ).val
  set GBinv : PowerSeries ℚ := (uGB⁻¹ : (PowerSeries ℚ)ˣ).val
  have hG2_mul_inv : G2 * G2inv = 1 := by rw [← huG2]; exact Units.mul_inv uG2
  have hGB_mul_inv : GB * GBinv = 1 := by rw [← huGB]; exact Units.mul_inv uGB
  -- Derivatives of G, G2, G2a, GB, GB2, G2inv, GBinv
  have hDG : PowerSeries.derivative G = PowerSeries.derivative K * G :=
    derivative_egfOf_eq_cumulant (collatzMoment a ha 1) (collatzMoment_zero a ha 1)
  have hDGB : PowerSeries.derivative GB = PowerSeries.derivative KB * GB := by
    have h1 := derivative_egfOf_eq_cumulant bernPrime bernPrime_zero
    have heq : egfOf (cumulantOfMoments bernPrime) = KB := by
      rw [egfOf_eq_iff]; exact bernCumulant_eq_cumulantOfMoments
    rwa [heq] at h1
  have hDG2 : PowerSeries.derivative G2 = ((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * G2 := by
    rw [derivative_scalePS, hDG, scalePS_mul, smul_mul_assoc]
  have hDG2a : PowerSeries.derivative G2a =
      ((2 / a : ℚ) • scalePS (2 / a) (PowerSeries.derivative K)) * G2a := by
    rw [derivative_scalePS, hDG, scalePS_mul, smul_mul_assoc]
  have hDGB2 : PowerSeries.derivative GB2 = ((2 : ℚ) • scalePS 2 (PowerSeries.derivative KB)) * GB2 := by
    rw [derivative_scalePS, hDGB, scalePS_mul, smul_mul_assoc]
  have hDG2inv : PowerSeries.derivative G2inv =
      -(((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * G2inv) := by
    have h0 := congrArg PowerSeries.derivative hG2_mul_inv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    simp only [smul_eq_mul] at h0
    rw [hDG2] at h0
    have hm := congrArg (fun F => G2inv * F) h0
    rw [mul_zero, mul_add] at hm
    have hsimp : G2inv * (G2 * PowerSeries.derivative G2inv) +
        G2inv * (G2inv * (((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * G2)) =
        PowerSeries.derivative G2inv + ((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * G2inv := by
      calc G2inv * (G2 * PowerSeries.derivative G2inv) +
              G2inv * (G2inv * (((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * G2))
          = (G2 * G2inv) * PowerSeries.derivative G2inv +
              ((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * (G2 * G2inv) * G2inv := by ring
        _ = PowerSeries.derivative G2inv + ((2 : ℚ) • scalePS 2 (PowerSeries.derivative K)) * G2inv := by
              rw [hG2_mul_inv, one_mul, mul_one]
    rw [hsimp] at hm
    linear_combination hm
  have hDGBinv : PowerSeries.derivative GBinv = -(PowerSeries.derivative KB * GBinv) := by
    have h0 := congrArg PowerSeries.derivative hGB_mul_inv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    simp only [smul_eq_mul] at h0
    rw [hDGB] at h0
    have hm := congrArg (fun F => GBinv * F) h0
    rw [mul_zero, mul_add] at hm
    have hsimp : GBinv * (GB * PowerSeries.derivative GBinv) +
        GBinv * (GBinv * (PowerSeries.derivative KB * GB)) =
        PowerSeries.derivative GBinv + PowerSeries.derivative KB * GBinv := by
      calc GBinv * (GB * PowerSeries.derivative GBinv) +
              GBinv * (GBinv * (PowerSeries.derivative KB * GB))
          = (GB * GBinv) * PowerSeries.derivative GBinv +
              PowerSeries.derivative KB * (GB * GBinv) * GBinv := by ring
        _ = PowerSeries.derivative GBinv + PowerSeries.derivative KB * GBinv := by
              rw [hGB_mul_inv, one_mul, mul_one]
    rw [hsimp] at hm
    linear_combination hm
  -- Step 1: Identify 1 + egfOf (cumH a ha) = expSeries (1 - 1/a) * G2a * G2inv via ode_unique!
  set gS := egfOf (cumG a ha)
  set Hg := egfOf (cumH a ha)
  have hDgS : PowerSeries.derivative gS =
      (1 - 1 / a : ℚ) • (1 : PowerSeries ℚ) +
        (2 / a : ℚ) • scalePS (2 / a) (PowerSeries.derivative K) -
        (2 : ℚ) • scalePS 2 (PowerSeries.derivative K) := by
    ext k
    dsimp only [gS, K, cumulantEGF]
    rw [derivative_egfOf, coeff_egfOf, map_sub, map_add, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, coeff_scalePS, coeff_scalePS,
        PowerSeries.coeff_one, derivative_egfOf, coeff_egfOf]
    cases k with
    | zero =>
      have hk1 := (collatzCumulant_small_values a ha 1).1
      simp only [Nat.zero_add, cumG, show (1 : ℕ) < 2 by decide, ↓reduceIte, pow_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one, div_one, hk1]
      field_simp [ha_ne]; ring
    | succ k =>
      have hge2 : ¬(k + 1 + 1 < 2) := by omega
      have hne0 : k + 1 ≠ 0 := by omega
      unfold cumG
      simp only [hge2, hne0, ↓reduceIte, mul_zero, zero_add]
      have hfact_ne : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hak : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha_ne
      rw [div_pow, inv_pow, pow_succ', pow_succ']
      field_simp [hfact_ne, hak, ha_ne]
      ring
  have hDHg : PowerSeries.derivative (1 + Hg) = PowerSeries.derivative gS * (1 + Hg) := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, mul_add, mul_one, derivative_egfOf, derivative_egfOf,
        egfOf_mul_eq_egfOf]
    ext k
    rw [map_add, coeff_egfOf, coeff_egfOf, coeff_egfOf, cumH_succ,
        Finset.sum_range_succ, Nat.sub_self, cumH_zero, mul_zero, add_zero, add_div]
  set Q := expSeries (1 - 1 / a) * G2a * G2inv
  have hDQ : PowerSeries.derivative Q = PowerSeries.derivative gS * Q := by
    dsimp only [Q]
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [derivative_expSeries, hDG2a, hDG2inv, hDgS]
    simp only [Algebra.smul_def]
    ring
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by
    have hG2inv0 : PowerSeries.constantCoeff G2inv = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff hG2_mul_inv
      simp only [map_mul, map_one, G2, G, constantCoeff_scalePS, rawEGF, constantCoeff_egfOf,
        collatzMoment_zero, one_mul] at h1
      exact h1
    simp only [Q, map_mul, constantCoeff_expSeries, G2a, G, constantCoeff_scalePS, rawEGF,
      constantCoeff_egfOf, collatzMoment_zero, hG2inv0, mul_one]
  have hHg_eq : 1 + Hg = Q :=
    powerSeries_ode_unique hDHg hDQ (by simp [Hg, constantCoeff_egfOf, cumH_zero, hQ0])
  -- Step 2: Show 1 + U = G * G2inv * GB2 * GBinv where U = egfOf (cumU a ha) = wSeries * Hg!
  have hU_eq_mul : egfOf (cumU a ha) = wSeries * Hg := by
    rw [wSeries, egfOf_mul_eq_egfOf, egfOf_eq_iff]
    intro k
    unfold cumU
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : k + 1 - 1 - r = k - r := by omega
    have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
    rw [h1, h2, Nat.choose_symm hrle]
  set U := egfOf (cumU a ha)
  have h1U : 1 + U = G * G2inv * GB2 * GBinv := by
    have hraw := rawEGF_functional_eq a ha 1
    have hraw2 : (2 : ℚ) • (G * G2inv) = 1 + expSeries (-1) * (1 + Hg) := by
      have hm := congrArg (fun F => F * G2inv) hraw
      rw [smul_mul_assoc, add_mul, hG2_mul_inv] at hm
      rw [hm, hHg_eq]
      dsimp only [Q]
      have hexp : expSeries (-1) * expSeries (1 - 1 / a) = expSeries (-1 / a) := by
        rw [expSeries_mul]; congr 1; ring
      calc (1 : PowerSeries ℚ) + expSeries (-1 / a) * G2a * G2inv
          = 1 + (expSeries (-1) * expSeries (1 - 1 / a)) * G2a * G2inv := by rw [hexp]
        _ = 1 + expSeries (-1) * (expSeries (1 - 1 / a) * G2a * G2inv) := by ring
    have hB2 : (2 : ℚ) • (expSeries 1 * wSeries) = GB2 * GBinv := by
      have hm := congrArg (fun F => (expSeries 1 * wSeries) * (F * GBinv)) bernEGF_functional_eq
      rw [smul_mul_assoc, hGB_mul_inv] at hm
      have hcancel : (expSeries 1 * wSeries) * (1 + expSeries (-1)) = 1 := by
        calc (expSeries 1 * wSeries) * (1 + expSeries (-1))
            = (expSeries 1 + expSeries 1 * expSeries (-1)) * wSeries := by ring
          _ = (1 + expSeries 1) * wSeries := by rw [expSeries_mul]; simp [expSeries_zero, add_comm]
          _ = 1 := one_add_exp_mul_wSeries
      have hR : (expSeries 1 * wSeries) * ((1 + expSeries (-1)) * GB2 * GBinv) = GB2 * GBinv := by
        calc (expSeries 1 * wSeries) * ((1 + expSeries (-1)) * GB2 * GBinv)
            = ((expSeries 1 * wSeries) * (1 + expSeries (-1))) * (GB2 * GBinv) := by ring
          _ = GB2 * GBinv := by rw [hcancel, one_mul]
      rw [hR] at hm
      have hL : (expSeries 1 * wSeries) * (2 : ℚ) • (1 : PowerSeries ℚ) = (2 : ℚ) • (expSeries 1 * wSeries) := by
        rw [mul_smul_comm, mul_one]
      rw [← hL, hm]
    have hprod : (expSeries 1 * wSeries) * ((2 : ℚ) • (G * G2inv)) = 1 + U := by
      rw [hraw2, mul_add, mul_one, mul_add, mul_one, hU_eq_mul]
      have h1 : (expSeries 1 * wSeries) * expSeries (-1) = wSeries := by
        calc (expSeries 1 * wSeries) * expSeries (-1)
            = (expSeries 1 * expSeries (-1)) * wSeries := by ring
          _ = wSeries := by rw [expSeries_mul]; simp [expSeries_zero]
      calc expSeries 1 * wSeries + (expSeries 1 * wSeries) * (expSeries (-1) + expSeries (-1) * Hg)
          = (1 + expSeries 1) * wSeries + wSeries * Hg := by
              rw [mul_add, ← mul_assoc, h1]; ring
        _ = 1 + wSeries * Hg := by rw [one_add_exp_mul_wSeries]
    rw [← hprod, mul_smul_comm, ← smul_mul_assoc, hB2]
    ring
  -- Step 3: Differentiate 1 + U = G * G2inv * GB2 * GBinv!
  have hDU : PowerSeries.derivative U =
      (PowerSeries.derivative (egfOf (cumEps a ha)) -
        (2 : ℚ) • scalePS 2 (PowerSeries.derivative (egfOf (cumEps a ha)))) * (1 + U) := by
    have hE : egfOf (cumEps a ha) = K - KB := by
      ext k; dsimp only [K, KB, cumulantEGF]; rw [map_sub, coeff_egfOf, coeff_egfOf, coeff_egfOf, cumEps]; ring
    have hDE : PowerSeries.derivative (egfOf (cumEps a ha)) =
        PowerSeries.derivative K - PowerSeries.derivative KB := by
      rw [hE, map_sub]
    have h1 := congrArg PowerSeries.derivative h1U
    rw [map_add, Derivation.map_one_eq_zero, zero_add] at h1
    rw [h1]
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [hDG, hDG2inv, hDGB2, hDGBinv, h1U, hDE, scalePS_sub, smul_sub]
    simp only [Algebra.smul_def]
    ring
  -- Step 4: Read off coefficient n - 1 of hDU!
  have hc := congrArg (PowerSeries.coeff (n - 1)) hDU
  have hsub1 : n - 1 + 1 = n := by omega
  have hLHS : PowerSeries.coeff (n - 1) (PowerSeries.derivative U) =
      cumU a ha n / ((n - 1).factorial : ℚ) := by
    rw [derivative_egfOf, coeff_egfOf, hsub1]
  have hA : PowerSeries.derivative (egfOf (cumEps a ha)) -
      (2 : ℚ) • scalePS 2 (PowerSeries.derivative (egfOf (cumEps a ha))) =
      egfOf (fun k => (1 - (2 : ℚ) ^ (k + 1)) * cumEps a ha (k + 1)) := by
    ext k
    rw [map_sub, map_smul, smul_eq_mul, coeff_scalePS, derivative_egfOf, coeff_egfOf, coeff_egfOf,
        pow_succ']
    ring
  have hRHS_eq :
      PowerSeries.coeff (n - 1)
        ((PowerSeries.derivative (egfOf (cumEps a ha)) -
          (2 : ℚ) • scalePS 2 (PowerSeries.derivative (egfOf (cumEps a ha)))) * (1 + U)) =
      ((1 - (2 : ℚ) ^ n) * cumEps a ha n +
        ∑ j ∈ Finset.range (n - 1),
          (Nat.choose (n - 1) j : ℚ) * (1 - (2 : ℚ) ^ (j + 1)) * cumEps a ha (j + 1) *
            cumU a ha (n - 1 - j)) / ((n - 1).factorial : ℚ) := by
    rw [mul_add, mul_one, map_add, hA, coeff_egfOf, coeff_egfOf_mul,
        Finset.sum_range_succ, Nat.sub_self, cumU_zero, mul_zero, add_zero, hsub1, ← add_div]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS, hRHS_eq] at hc
  have hfact_ne : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq := (div_left_inj₀ hfact_ne).mp hc
  -- Reindex j ∈ range (n - 1) via j' = j + 1 ∈ Ico 1 n, dropping j' = 1 since cumEps 1 = 0!
  have hsum_re :
      ∑ j ∈ Finset.range (n - 1),
        (Nat.choose (n - 1) j : ℚ) * (1 - (2 : ℚ) ^ (j + 1)) * cumEps a ha (j + 1) *
          cumU a ha (n - 1 - j) =
      ∑ j ∈ Finset.Ico 2 n,
        (Nat.choose (n - 1) (j - 1) : ℚ) * (1 - (2 : ℚ) ^ j) * cumEps a ha j * cumU a ha (n - j) := by
    have hshift :
        ∑ j ∈ Finset.range (n - 1),
          (Nat.choose (n - 1) j : ℚ) * (1 - (2 : ℚ) ^ (j + 1)) * cumEps a ha (j + 1) *
            cumU a ha (n - 1 - j) =
        ∑ j ∈ Finset.Ico 1 n,
          (Nat.choose (n - 1) (j - 1) : ℚ) * (1 - (2 : ℚ) ^ j) * cumEps a ha j * cumU a ha (n - j) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have : n - 1 - j = n - (j + 1) := by omega
        simp [this]
    rw [hshift]
    have hIco : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), cumEps_one]
    simp
  rw [hsum_re] at heq
  linarith only [heq]

/-- **Master Cumulant Valuation Induction (`cumEps_v2_master`)**:
for ALL odd `a ≥ 3` (`v := padicValInt 2 (a^2 - 1) ≥ 3`) and ALL `n ≥ 2`:
- for even `n = 2m`: `v2Ge (v - 1) (cumEps a ha (2 * m))`, hence `v_2(κ_{2m}) = -2 - v_2(m)`,
- for odd `n = 2m + 1`: `cumEps a ha (2 * m + 1) ≠ 0` and `padicValRat 2 (cumEps a ha (2 * m + 1)) = v - 2`! -/
theorem cumEps_v2_master {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) :
    ∀ n ≥ 2,
      (if n % 2 = 0 then
          v2Ge ((padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 1)
            (cumEps (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n)
        else
          cumEps (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n ≠ 0 ∧
          padicValRat 2 (cumEps (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n) =
            (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 2) ∧
      (if n % 2 = 0 then
          v2Ge ((padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) + (n : ℤ) - 2)
            (cumH (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n)
        else
          v2Ge ((padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) + (n : ℤ) - 1)
            (cumH (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n)) ∧
      (if n % 2 = 0 then
          v2Ge ((padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 1)
            (cumU (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n)
        else
          cumU (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n ≠ 0 ∧
          padicValRat 2 (cumU (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) n) =
            (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 2) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  set v : ℤ := (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ)
  have hv3 : 3 ≤ v := Int.ofNat_le.mpr (padicValInt_two_ge_three_of_odd_sq_sub_one ha ha3)
  have ha_ne : (a : ℚ) ≠ 0 := by positivity
  -- Helper: v_2(g_r) from IH on κ_r (needed only for r < n in u_n, and at r = n for h_n!)
  -- First compute exact v_2(g_2) = v!
  have hg2_exact : cumG (a : ℚ) ha2 2 ≠ 0 ∧ padicValRat 2 (cumG (a : ℚ) ha2 2) = v := by
    have hk2 := (collatzCumulant_small_values (a : ℚ) ha2 1).2.1
    have hval : cumG (a : ℚ) ha2 2 = ((a : ℚ) ^ 2 - 1) / ((a : ℚ) ^ 2 + 2) := by
      unfold cumG
      simp only [show ¬(2 < 2) by decide, ↓reduceIte, hk2]
      have hd1 : (a : ℚ) ^ 2 + 2 ≠ 0 := by positivity
      field_simp [ha_ne, hd1]; ring
    rw [hval]
    have hnum_ne : ((a : ℚ) ^ 2 - 1) ≠ 0 := by
      have : (9 : ℚ) ≤ (a : ℚ) ^ 2 := by
        have : 3 ≤ a := ha3; exact_mod_cast (by nlinarith : 9 ≤ a ^ 2)
      linarith
    have hden_ne : ((a : ℚ) ^ 2 + 2) ≠ 0 := by positivity
    have hnum_v : padicValRat 2 ((a : ℚ) ^ 2 - 1) = v := by
      have hcast : ((a : ℚ) ^ 2 - 1) = (((a : ℤ) ^ 2 - 1 : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast, padicValRat.of_int]
    have hden_v : padicValRat 2 ((a : ℚ) ^ 2 + 2) = 0 := by
      have hcast : ((a : ℚ) ^ 2 + 2) = (((a : ℤ) ^ 2 + 2 : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast]
      exact padicValRat_intCast_odd (by rcases ha with ⟨s, rfl⟩; refine ⟨2 * s * s + 2 * s + 1, ?_⟩; push_cast; ring)
    refine ⟨div_ne_zero hnum_ne hden_ne, ?_⟩
    rw [padicValRat.div hnum_ne hden_ne, hnum_v, hden_v, sub_zero]
  have hh2_eq : cumH (a : ℚ) ha2 2 = cumG (a : ℚ) ha2 2 := by
    rw [cumH_succ, Finset.sum_range_one, cumH_one, mul_zero, add_zero]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Helper: bound on cumG r for 2 ≤ r < n from ih
    have hg_lt : ∀ r, 2 ≤ r → r < n →
        if r % 2 = 0 then v2Ge (v + (r : ℤ) - 2) (cumG (a : ℚ) ha2 r)
        else v2Ge (v + (r : ℤ) - 1) (cumG (a : ℚ) ha2 r) := by
      intro r hr2 hrn
      have hr_ih := (ih r hrn hr2).1
      unfold cumG
      simp only [show ¬(r < 2) by omega, ↓reduceIte]
      have hfac : (a : ℚ)⁻¹ ^ r - 1 = -(((a : ℚ) ^ r - 1) / (a : ℚ) ^ r) := by
        rw [inv_pow]; field_simp [pow_ne_zero r ha_ne]; ring
      rw [hfac]
      have hden_v : padicValRat 2 ((a : ℚ) ^ r) = 0 := by
        rw [show (a : ℚ) ^ r = ((a ^ r : ℕ) : ℚ) by push_cast; rfl]
        exact padicValRat_natCast_odd (Odd.pow ha)
      by_cases hre : r % 2 = 0
      · simp only [hre, ↓reduceIte] at hr_ih ⊢
        set l := r / 2
        have hl1 : 1 ≤ l := by omega
        have hr_eq : r = 2 * l := by omega
        -- v_2(κ_{2l}) = -2 - v_2(l)
        have hkapB_v : bernCumulant r ≠ 0 ∧ padicValRat 2 (bernCumulant r) = -2 - (padicValNat 2 l : ℤ) := by
          rw [hr_eq]; unfold bernCumulant
          simp only [show 2 * l ≠ 0 by omega, show 2 * l ≠ 1 by omega, ↓reduceIte, bernPrime_even]
          have hB := bernoulli_even_v2 hl1
          have h2l_ne : ((2 * l : ℕ) : ℚ) ≠ 0 := by positivity
          have h2l_v : padicValRat 2 ((2 * l : ℕ) : ℚ) = 1 + (padicValNat 2 l : ℤ) := by
            rw [padicValRat_natCast_eq, padicValNat_two_mul hl1]
            push_cast; rfl
          refine ⟨div_ne_zero (neg_ne_zero.mpr hB.1) h2l_ne, ?_⟩
          rw [padicValRat.div (neg_ne_zero.mpr hB.1) h2l_ne, padicValRat.neg, hB.2, h2l_v]
          omega
        have hkap_eq : collatzCumulant (a : ℚ) ha2 1 r = bernCumulant r + cumEps (a : ℚ) ha2 r := by
          unfold cumEps; ring
        have hkap_v := v2_add_of_gt hkapB_v.1 hkapB_v.2 (v2Ge_mono (by omega) hr_ih)
        rw [← hkap_eq] at hkap_v
        -- v_2(a^(2l) - 1) = v + v_2(l)
        have ha_v : padicValRat 2 (-(((a : ℚ) ^ r - 1) / (a : ℚ) ^ r)) = v + (padicValNat 2 l : ℤ) := by
          rw [padicValRat.neg, padicValRat.div
            (by
              have : (1 : ℚ) < (a : ℚ) ^ r := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
              linarith) (pow_ne_zero r ha_ne), hden_v, sub_zero]
          have hcast : ((a : ℚ) ^ r - 1) = (((a : ℤ) ^ (2 * l) - 1 : ℤ) : ℚ) := by rw [hr_eq]; push_cast; rfl
          rw [hcast, padicValRat.of_int, padicValInt_pow_even_sub_one ha ha3 hl1]
          push_cast; rfl
        exact v2Ge_mono (by omega : v + (r : ℤ) - 2 ≤ (r : ℤ) + (v + (padicValNat 2 l : ℤ)) + (-2 - (padicValNat 2 l : ℤ)))
          (v2Ge_mul (v2Ge_mul (v2Ge_two_pow r) (v2Ge_of_eq ha_v)) (v2Ge_of_eq hkap_v.2))
      · simp only [hre, ↓reduceIte] at hr_ih ⊢
        have hkap_eq : collatzCumulant (a : ℚ) ha2 1 r = cumEps (a : ℚ) ha2 r := by
          unfold cumEps bernCumulant
          have hodd_r : ∃ l, 1 ≤ l ∧ r = 2 * l + 1 := ⟨r / 2, by omega, by omega⟩
          rcases hodd_r with ⟨l, hl1, hr_eq⟩
          rw [hr_eq]
          have hl0 : l ≠ 0 := by omega
          simp [hl0, bernPrime_odd hl1]
        have ha_ge1 : v2Ge 1 (-(((a : ℚ) ^ r - 1) / (a : ℚ) ^ r)) := by
          apply v2Ge_neg
          have hcast : ((a : ℚ) ^ r - 1) = (((a : ℤ) ^ r - 1 : ℤ) : ℚ) := by push_cast; rfl
          have hdvd : (2 : ℤ) ^ 1 ∣ ((a : ℤ) ^ r - 1) := by
            have ha_odd : Odd (a ^ r) := Odd.pow ha
            rcases ha_odd with ⟨s, hs⟩
            refine ⟨(s : ℤ), ?_⟩
            have : (a : ℤ) ^ r = 2 * (s : ℤ) + 1 := by exact_mod_cast hs
            linarith
          have hnum_ge : v2Ge 1 ((a : ℚ) ^ r - 1) := by
            rw [hcast]; simpa using v2Ge_intCast_of_dvd hdvd
          rcases hnum_ge with h0 | h1
          · rw [h0, zero_div]; exact v2Ge_zero _
          · right
            have hne : ((a : ℚ) ^ r - 1) ≠ 0 := by
              have : (1 : ℚ) < (a : ℚ) ^ r := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
              linarith
            rw [padicValRat.div hne (pow_ne_zero r ha_ne), hden_v, sub_zero]; exact h1
        rw [hkap_eq]
        exact v2Ge_mono (by omega : v + (r : ℤ) - 1 ≤ (r : ℤ) + 1 + (v - 2))
          (v2Ge_mul (v2Ge_mul (v2Ge_two_pow r) ha_ge1) (v2Ge_of_eq hr_ih.2))
    -- Step A: Prove bound on cumU n FIRST (Wait: cumU n uses cumH r for r ≤ n;
    --   for r = n, wCoeff 0 * cumH n = (1/2) * cumH n!
    --   Wait: cumH n depends on cumG n which depends on κ_n = eps_n + κ_n^B!
    --   STOP AND CHECK! At even n = 2m: does cumU (2m) use cumG (2m)?
    --   YES: wCoeff 0 * cumH (2m) = (1/2) * (cumG (2m) + nonlinear) = (1/2) * 2^(2m) * (a^(-2m) - 1) * (eps_{2m} + κ_{2m}^B) + ...!
    --   SO MOVE the (1/2) * 2^(2m) * (a^(-2m) - 1) * eps_{2m} term to the LHS of cumEps_identity!!
    --   LHS coeff of eps_{2m} becomes: (1 - 2^(2m)) - (1/2) * 2^(2m) * (a^(-2m) - 1)
    --   = 1 - 2^(2m-1) * (1 + a^(-2m)), which STILL HAS EXACT v_2 = 0 (ODD!) since 2m - 1 >= 1!!
    --   AND at odd n = 2m + 1: wCoeff 0 = 1/2, so cumU (2m+1) ALSO has (1/2) * cumG (2m+1) = 2^(2m) * (a^(-(2m+1)) - 1) * eps_{2m+1}!
    --   Moving it to LHS gives: (1 - 2^(2m+1) - 2^(2m) * (a^(-(2m+1)) - 1)) * eps_{2m+1}
    --   = (1 - 2^(2m) * (1 + a^(-(2m+1)))) * eps_{2m+1}, which STILL HAS EXACT v_2 = 0 (ODD!) since 2m >= 2!!)
    -- Compute the nonlinear part of cumH n (using ONLY r < n!)
    have hH_nl : v2Ge (2 * v + (n : ℤ) - 4)
        (∑ j ∈ Finset.range (n - 1),
          (Nat.choose (n - 1) j : ℚ) * cumG (a : ℚ) ha2 (j + 1) * cumH (a : ℚ) ha2 (n - 1 - j)) := by
      apply v2Ge_sum
      intro j hj
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0; simp [cumG, v2Ge_zero]
      · by_cases hrem : n - 1 - j < 2
        · have hH0 : cumH (a : ℚ) ha2 (n - 1 - j) = 0 := by
            have : n - 1 - j = 0 ∨ n - 1 - j = 1 := by omega
            rcases this with h | h <;> rw [h]
            · exact cumH_zero _ _
            · exact cumH_one _ _
          rw [hH0, mul_zero]; exact v2Ge_zero _
        · have hgj : v2Ge (v + ((j + 1 : ℕ) : ℤ) - 2) (cumG (a : ℚ) ha2 (j + 1)) := by
            have h := hg_lt (j + 1) (by omega) (by omega)
            by_cases hje : (j + 1) % 2 = 0
            · simpa [hje] using h
            · simp only [hje, ↓reduceIte] at h; exact v2Ge_mono (by omega) h
          have hhr : v2Ge (v + ((n - 1 - j : ℕ) : ℤ) - 2) (cumH (a : ℚ) ha2 (n - 1 - j)) := by
            have h := (ih (n - 1 - j) (by omega) (by omega)).2.1
            by_cases hre : (n - 1 - j) % 2 = 0
            · simpa [hre] using h
            · simp only [hre, ↓reduceIte] at h; exact v2Ge_mono (by omega) h
          exact v2Ge_mono (by omega)
            (v2Ge_mul (v2Ge_mul (v2Ge_natCast_zero _) hgj) hhr)
    -- Split cumU n = (1/2) * cumG n + U_prev (where U_prev depends ONLY on r < n!)
    set H_nl := ∑ j ∈ Finset.range (n - 1),
      (Nat.choose (n - 1) j : ℚ) * cumG (a : ℚ) ha2 (j + 1) * cumH (a : ℚ) ha2 (n - 1 - j)
    have hHn_eq : cumH (a : ℚ) ha2 n = cumG (a : ℚ) ha2 n + H_nl := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, cumH_succ]
      simp [H_nl, ← hn1]
    set U_lt := ∑ r ∈ Finset.Ico 2 n, (Nat.choose n r : ℚ) * wCoeff (n - r) * cumH (a : ℚ) ha2 r
    have hUn_eq : cumU (a : ℚ) ha2 n = (1 / 2 : ℚ) * cumG (a : ℚ) ha2 n + (1 / 2 : ℚ) * H_nl + U_lt := by
      unfold cumU
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      have hw0 : wCoeff 0 = 1 / 2 := by simp [wCoeff]
      have hrange : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          cumH_zero, cumH_one, hw0, hHn_eq]
      simp only [mul_zero, zero_add, U_lt]
      ring
    -- Feedback sum in cumEps_identity has v_2 ≥ 2v - 4 ≥ v - 1!
    set FB := ∑ j ∈ Finset.Ico 2 n,
      (Nat.choose (n - 1) (j - 1) : ℚ) * (1 - (2 : ℚ) ^ j) * cumEps (a : ℚ) ha2 j * cumU (a : ℚ) ha2 (n - j)
    have hFB_ge : v2Ge (v - 1) FB := by
      apply v2Ge_sum
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      by_cases hrem : n - j < 2
      · have hU0 : cumU (a : ℚ) ha2 (n - j) = 0 := by
          have : n - j = 0 ∨ n - j = 1 := by omega
          rcases this with h | h <;> rw [h]
          · exact cumU_zero _ _
          · exact cumU_one _ _
        rw [hU0, mul_zero]; exact v2Ge_zero _
      · have heps_ge : v2Ge (v - 2) (cumEps (a : ℚ) ha2 j) := by
          have h := (ih j hjn hj2).1
          by_cases hje : j % 2 = 0
          · simp only [hje, ↓reduceIte] at h; exact v2Ge_mono (by omega) h
          · simp only [hje, ↓reduceIte] at h; exact v2Ge_of_eq h.2
        have hU_ge : v2Ge (v - 2) (cumU (a : ℚ) ha2 (n - j)) := by
          have h := (ih (n - j) (by omega) (by omega)).2.2
          by_cases hre : (n - j) % 2 = 0
          · simp only [hre, ↓reduceIte] at h; exact v2Ge_mono (by omega) h
          · simp only [hre, ↓reduceIte] at h; exact v2Ge_of_eq h.2
        have h12 : v2Ge 0 (1 - (2 : ℚ) ^ j) := v2Ge_sub (v2Ge_natCast_zero 1) (v2Ge_mono (by omega) (v2Ge_two_pow j))
        exact v2Ge_mono (by omega : v - 1 ≤ 0 + 0 + (v - 2) + (v - 2))
          (v2Ge_mul (v2Ge_mul (v2Ge_mul (v2Ge_natCast_zero _) h12) heps_ge) hU_ge)
    -- Rewrite cumEps_identity moving (1/2) * 2^n * (a^(-n) - 1) * eps_n to LHS!
    have hid := cumEps_identity (a : ℚ) ha2 hn
    rw [hUn_eq] at hid
    have hgn_split : cumG (a : ℚ) ha2 n =
        (2 : ℚ) ^ n * ((a : ℚ)⁻¹ ^ n - 1) * cumEps (a : ℚ) ha2 n +
        (2 : ℚ) ^ n * ((a : ℚ)⁻¹ ^ n - 1) * bernCumulant n := by
      unfold cumG cumEps
      simp only [show ¬(n < 2) by omega, ↓reduceIte]
      ring
    set cLHS := (1 - (2 : ℚ) ^ n) - (1 / 2 : ℚ) * (2 : ℚ) ^ n * ((a : ℚ)⁻¹ ^ n - 1)
    have hcLHS_v : cLHS ≠ 0 ∧ padicValRat 2 cLHS = 0 := by
      have hrew : cLHS = 1 - (2 : ℚ) ^ (n - 1) * (1 + (a : ℚ)⁻¹ ^ n) := by
        dsimp only [cLHS]
        have hp : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hp]; ring
      rw [hrew]
      have hinv_ge : v2Ge 0 (1 + (a : ℚ)⁻¹ ^ n) := by
        have h1 : (a : ℚ)⁻¹ ^ n = 1 / (a : ℚ) ^ n := by rw [inv_pow, one_div]
        rw [h1]
        have ha_v : padicValRat 2 ((a : ℚ) ^ n) = 0 := by
          rw [show (a : ℚ) ^ n = ((a ^ n : ℕ) : ℚ) by push_cast; rfl]
          exact padicValRat_natCast_odd (Odd.pow ha)
        have hinv0 : v2Ge 0 (1 / (a : ℚ) ^ n) := by
          right; rw [padicValRat.div one_ne_zero (pow_ne_zero n ha_ne), padicValRat.one, ha_v]; omega
        exact v2Ge_add (v2Ge_natCast_zero 1) hinv0
      exact v2_sub_of_gt one_ne_zero (by simp)
        (v2Ge_mono (by omega : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) + 0) (v2Ge_mul (v2Ge_two_pow (n - 1)) hinv_ge))
    have hmain_eq : cLHS * cumEps (a : ℚ) ha2 n =
        (1 / 2 : ℚ) * ((2 : ℚ) ^ n * ((a : ℚ)⁻¹ ^ n - 1) * bernCumulant n) +
        (1 / 2 : ℚ) * H_nl + U_lt - FB := by
      dsimp only [cLHS, FB]
      rw [hgn_split] at hid
      linarith only [hid]
    have h12_v : padicValRat 2 (1 / 2 : ℚ) = -1 := by
      rw [padicValRat.div one_ne_zero (by norm_num), padicValRat.one,
          show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by omega)]
      ring
    have hH_nl_half : v2Ge (v - 1) ((1 / 2 : ℚ) * H_nl) :=
      v2Ge_mono (by omega : v - 1 ≤ (-1) + (2 * v + (n : ℤ) - 4)) (v2Ge_mul (v2Ge_of_eq h12_v) hH_nl)
    -- Now split into EVEN n = 2m vs ODD n = 2m + 1!
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- EVEN CASE: n = 2 * m (m ≥ 1)
      have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m] at hmain_eq hHn_eq hUn_eq hH_nl hgn_split ⊢
      have hmod0 : (2 * m) % 2 = 0 := by omega
      simp only [hmod0, ↓reduceIte]
      -- 1) Bound U_lt ≥ v - 1 (only odd r ∈ [3, 2m) contribute since wCoeff (2m - r) = 0 for even r < 2m!)
      have hUlt_ge : v2Ge (v - 1) U_lt := by
        dsimp only [U_lt]; rw [h2m]
        apply v2Ge_sum
        intro r hr
        have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
        have hrm : r < 2 * m := (Finset.mem_Ico.mp hr).2
        by_cases hre : r % 2 = 0
        · have hw0 : wCoeff (2 * m - r) = 0 := by
            unfold wCoeff; simp [show 2 * m - r ≠ 0 by omega, show (2 * m - r) % 2 = 0 by omega]
          rw [hw0, mul_zero, zero_mul]; exact v2Ge_zero _
        · set k := (2 * m - r + 1) / 2
          have hk1 : 1 ≤ k := by omega
          have hsub_eq : 2 * m - r = 2 * k - 1 := by omega
          have hw_v := wCoeff_odd_v2 hk1
          rw [← hsub_eq] at hw_v
          have hhr : v2Ge (v + (r : ℤ) - 1) (cumH (a : ℚ) ha2 r) := by
            have h := (ih r (by omega) hr2).2.1
            simpa [hre] using h
          have habs := choose_v2_absorption (n := 2 * m) (r := r) (by omega) (by omega)
          have hr_v0 : padicValNat 2 r = 0 := padicValNat_two_odd hre
          have h2k_eq : 2 * m + 1 - r = 2 * k := by omega
          have hv2k : padicValNat 2 (2 * m + 1 - r) = 1 + padicValNat 2 k := by
            rw [h2k_eq]; exact padicValNat_two_mul hk1
          have hch_v : padicValRat 2 (Nat.choose (2 * m) r : ℚ) = (padicValNat 2 (Nat.choose (2 * m) r) : ℤ) :=
            padicValRat_natCast_eq _
          exact v2Ge_mono (by omega : v - 1 ≤ (padicValNat 2 (Nat.choose (2 * m) r) : ℤ) +
              (-2 - (padicValNat 2 k : ℤ)) + (v + (r : ℤ) - 1))
            (v2Ge_mul (v2Ge_mul (v2Ge_of_eq hch_v) (v2Ge_of_eq hw_v.2)) hhr)
      -- 2) Bound (1/2) * 2^(2m) * (a^(-2m) - 1) * bernCumulant (2m) ≥ v + 2m - 3 ≥ v - 1!
      have hgB_ge : v2Ge (v + (2 * m : ℕ) - 2) ((2 : ℚ) ^ (2 * m) * ((a : ℚ)⁻¹ ^ (2 * m) - 1) * bernCumulant (2 * m)) := by
        have hfac : (a : ℚ)⁻¹ ^ (2 * m) - 1 = -(((a : ℚ) ^ (2 * m) - 1) / (a : ℚ) ^ (2 * m)) := by
          rw [inv_pow]; field_simp [pow_ne_zero (2 * m) ha_ne]; ring
        rw [hfac]
        have hden_v : padicValRat 2 ((a : ℚ) ^ (2 * m)) = 0 := by
          rw [show (a : ℚ) ^ (2 * m) = ((a ^ (2 * m) : ℕ) : ℚ) by push_cast; rfl]
          exact padicValRat_natCast_odd (Odd.pow ha)
        have ha_v : padicValRat 2 (-(((a : ℚ) ^ (2 * m) - 1) / (a : ℚ) ^ (2 * m))) = v + (padicValNat 2 m : ℤ) := by
          rw [padicValRat.neg, padicValRat.div
            (by
              have : (1 : ℚ) < (a : ℚ) ^ (2 * m) := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
              linarith) (pow_ne_zero (2 * m) ha_ne), hden_v, sub_zero]
          have hcast : ((a : ℚ) ^ (2 * m) - 1) = (((a : ℤ) ^ (2 * m) - 1 : ℤ) : ℚ) := by push_cast; rfl
          rw [hcast, padicValRat.of_int, padicValInt_pow_even_sub_one ha ha3 hm]
          push_cast; rfl
        have hkB_v : padicValRat 2 (bernCumulant (2 * m)) = -2 - (padicValNat 2 m : ℤ) := by
          unfold bernCumulant
          simp only [show 2 * m ≠ 0 by omega, show 2 * m ≠ 1 by omega, ↓reduceIte, bernPrime_even]
          have hB := bernoulli_even_v2 hm
          have h2m_v : padicValRat 2 ((2 * m : ℕ) : ℚ) = 1 + (padicValNat 2 m : ℤ) := by
            rw [padicValRat_natCast_eq, padicValNat_two_mul hm]
            push_cast; rfl
          rw [padicValRat.div (neg_ne_zero.mpr hB.1) (by positivity), padicValRat.neg, hB.2, h2m_v]
          omega
        exact v2Ge_mono (by omega)
          (v2Ge_mul (v2Ge_mul (v2Ge_two_pow (2 * m)) (v2Ge_of_eq ha_v)) (v2Ge_of_eq hkB_v))
      have hgB_half : v2Ge (v - 1) ((1 / 2 : ℚ) * ((2 : ℚ) ^ (2 * m) * ((a : ℚ)⁻¹ ^ (2 * m) - 1) * bernCumulant (2 * m))) :=
        v2Ge_mono (by omega) (v2Ge_mul (v2Ge_of_eq h12_v) hgB_ge)
      have hLHS_ge : v2Ge (v - 1) (cLHS * cumEps (a : ℚ) ha2 (2 * m)) := by
        rw [hmain_eq]; exact v2Ge_sub (v2Ge_add (v2Ge_add hgB_half hH_nl_half) hUlt_ge) hFB_ge
      have heps_ge : v2Ge (v - 1) (cumEps (a : ℚ) ha2 (2 * m)) := by
        by_cases h0 : cumEps (a : ℚ) ha2 (2 * m) = 0
        · exact Or.inl h0
        · right
          have hle := hLHS_ge.resolve_left (mul_ne_zero hcLHS_v.1 h0)
          rw [padicValRat.mul hcLHS_v.1 h0, hcLHS_v.2, zero_add] at hle
          exact hle
      -- 3) Now deduce cumG (2m) ≥ v + 2m - 2, cumH (2m) ≥ v + 2m - 2, cumU (2m) ≥ v - 1!
      have hg2m_ge : v2Ge (v + (2 * m : ℕ) - 2) (cumG (a : ℚ) ha2 (2 * m)) := by
        rw [hgn_split]
        have hfac : (a : ℚ)⁻¹ ^ (2 * m) - 1 = -(((a : ℚ) ^ (2 * m) - 1) / (a : ℚ) ^ (2 * m)) := by
          rw [inv_pow]; field_simp [pow_ne_zero (2 * m) ha_ne]; ring
        have ha_ge : v2Ge v ((a : ℚ)⁻¹ ^ (2 * m) - 1) := by
          rw [hfac]
          have hden_v : padicValRat 2 ((a : ℚ) ^ (2 * m)) = 0 := by
            rw [show (a : ℚ) ^ (2 * m) = ((a ^ (2 * m) : ℕ) : ℚ) by push_cast; rfl]
            exact padicValRat_natCast_odd (Odd.pow ha)
          right
          rw [padicValRat.neg, padicValRat.div
            (by
              have : (1 : ℚ) < (a : ℚ) ^ (2 * m) := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
              linarith) (pow_ne_zero (2 * m) ha_ne), hden_v, sub_zero]
          have hcast : ((a : ℚ) ^ (2 * m) - 1) = (((a : ℤ) ^ (2 * m) - 1 : ℤ) : ℚ) := by push_cast; rfl
          rw [hcast, padicValRat.of_int, padicValInt_pow_even_sub_one ha ha3 hm]
          push_cast; omega
        exact v2Ge_add (v2Ge_mono (by omega) (v2Ge_mul (v2Ge_mul (v2Ge_two_pow (2 * m)) ha_ge) heps_ge)) hgB_ge
      have hH2m_ge : v2Ge (v + (2 * m : ℕ) - 2) (cumH (a : ℚ) ha2 (2 * m)) := by
        rw [hHn_eq]; exact v2Ge_add hg2m_ge (v2Ge_mono (by omega) hH_nl)
      have hU2m_ge : v2Ge (v - 1) (cumU (a : ℚ) ha2 (2 * m)) := by
        rw [hUn_eq]
        exact v2Ge_add (v2Ge_add (v2Ge_mono (by omega) (v2Ge_mul (v2Ge_of_eq h12_v) hg2m_ge)) hH_nl_half) hUlt_ge
      exact ⟨heps_ge, hH2m_ge, hU2m_ge⟩
    · -- ODD CASE: n = 2 * m + 1 (m ≥ 1)
      have hm : 1 ≤ m := by omega
      have hmod1 : ¬((2 * m + 1) % 2 = 0) := by omega
      simp only [hmod1, ↓reduceIte]
      have hkB0 : bernCumulant (2 * m + 1) = 0 := by
        unfold bernCumulant
        have hm0 : m ≠ 0 := by omega
        simp [hm0, bernPrime_odd hm]
      rw [hkB0, mul_zero, mul_zero, zero_add] at hmain_eq
      -- 1) In U_lt, the r = 2 term C(2m+1, 2) * w_{2m-1} * h_2 has EXACT v_2 = v - 2,
      --    and EVERY r ∈ [3, 2m+1) has v_2 ≥ v - 1!
      have hUlt_split : U_lt =
          (Nat.choose (2 * m + 1) 2 : ℚ) * wCoeff (2 * m - 1) * cumH (a : ℚ) ha2 2 +
          ∑ r ∈ Finset.Ico 3 (2 * m + 1),
            (Nat.choose (2 * m + 1) r : ℚ) * wCoeff (2 * m + 1 - r) * cumH (a : ℚ) ha2 r := by
        dsimp only [U_lt]
        have hIco : Finset.Ico 2 (2 * m + 1) = insert 2 (Finset.Ico 3 (2 * m + 1)) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have : 2 * m + 1 - 2 = 2 * m - 1 := by omega
        rw [this]
      set T2 := (Nat.choose (2 * m + 1) 2 : ℚ) * wCoeff (2 * m - 1) * cumH (a : ℚ) ha2 2
      have hch2_eq : Nat.choose (2 * m + 1) 2 = m * (2 * m + 1) := by
        have h := Nat.choose_two_right (2 * m + 1)
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub] at h
        have hmul : (2 * m + 1) * (2 * m) / 2 = m * (2 * m + 1) := by
          have : (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by decide)]
        omega
      have hw_m := wCoeff_odd_v2 hm
      have hT2_ne : T2 ≠ 0 := by
        dsimp only [T2]; rw [hh2_eq]
        have hch_ne : (Nat.choose (2 * m + 1) 2 : ℚ) ≠ 0 := by rw [hch2_eq]; positivity
        exact mul_ne_zero (mul_ne_zero hch_ne hw_m.1) hg2_exact.1
      have hT2_v : padicValRat 2 T2 = v - 2 := by
        dsimp only [T2]; rw [hh2_eq]
        have hch_ne : (Nat.choose (2 * m + 1) 2 : ℚ) ≠ 0 := by rw [hch2_eq]; positivity
        have hch_v : padicValRat 2 (Nat.choose (2 * m + 1) 2 : ℚ) = (padicValNat 2 m : ℤ) := by
          rw [hch2_eq, Nat.cast_mul, padicValRat.mul (by positivity) (by positivity),
              padicValRat_natCast_eq m, padicValRat_natCast_odd ⟨m, rfl⟩, add_zero]
        rw [padicValRat.mul (mul_ne_zero hch_ne hw_m.1) hg2_exact.1,
            padicValRat.mul hch_ne hw_m.1, hch_v, hw_m.2, hg2_exact.2]
        omega
      have hUlt_tail : v2Ge (v - 1)
          (∑ r ∈ Finset.Ico 3 (2 * m + 1),
            (Nat.choose (2 * m + 1) r : ℚ) * wCoeff (2 * m + 1 - r) * cumH (a : ℚ) ha2 r) := by
        apply v2Ge_sum
        intro r hr
        have hr3 : 3 ≤ r := (Finset.mem_Ico.mp hr).1
        have hrm : r < 2 * m + 1 := (Finset.mem_Ico.mp hr).2
        by_cases hre : r % 2 = 0
        · -- Even r = 2l (l ≥ 2): wCoeff (2m+1 - 2l) = wCoeff (2k - 1), k = m - l + 1
          set l := r / 2
          have hl2 : 2 ≤ l := by omega
          have hr_eq : r = 2 * l := by omega
          set k := m - l + 1
          have hk1 : 1 ≤ k := by omega
          have hsub_eq : 2 * m + 1 - r = 2 * k - 1 := by omega
          have hw_k := wCoeff_odd_v2 hk1
          rw [← hsub_eq] at hw_k
          have hhr : v2Ge (v + (r : ℤ) - 2) (cumH (a : ℚ) ha2 r) := by
            have h := (ih r (by omega) (by omega)).2.1
            simpa [hre] using h
          have habs := choose_v2_absorption (n := 2 * m + 1) (r := r) (by omega) (by omega)
          have h2k_eq : 2 * m + 1 + 1 - r = 2 * k := by omega
          have hv2k : padicValNat 2 (2 * m + 1 + 1 - r) = 1 + padicValNat 2 k := by
            rw [h2k_eq]; exact padicValNat_two_mul hk1
          have hvr : padicValNat 2 r = 1 + padicValNat 2 l := by
            rw [hr_eq]; exact padicValNat_two_mul (by omega)
          have hvl_le : padicValNat 2 l ≤ l - 1 := padicValNat_two_le_sub_one (by omega)
          have hch_v : padicValRat 2 (Nat.choose (2 * m + 1) r : ℚ) =
              (padicValNat 2 (Nat.choose (2 * m + 1) r) : ℤ) := padicValRat_natCast_eq _
          exact v2Ge_mono (by omega : v - 1 ≤ (padicValNat 2 (Nat.choose (2 * m + 1) r) : ℤ) +
              (-2 - (padicValNat 2 k : ℤ)) + (v + (r : ℤ) - 2))
            (v2Ge_mul (v2Ge_mul (v2Ge_of_eq hch_v) (v2Ge_of_eq hw_k.2)) hhr)
        · -- Odd r < 2m + 1: 2m + 1 - r is nonzero EVEN, so wCoeff = 0!
          have hw0 : wCoeff (2 * m + 1 - r) = 0 := by
            unfold wCoeff; simp [show 2 * m + 1 - r ≠ 0 by omega, show (2 * m + 1 - r) % 2 = 0 by omega]
          rw [hw0, mul_zero, zero_mul]; exact v2Ge_zero _
      have hUlt_v : U_lt ≠ 0 ∧ padicValRat 2 U_lt = v - 2 := by
        rw [hUlt_split]; exact v2_add_of_gt hT2_ne hT2_v (v2Ge_mono (by omega) hUlt_tail)
      -- 2) Combine with H_nl_half and FB_ge (both ≥ v - 1!) to get exact v_2(eps_{2m+1}) = v - 2!
      have hrest : v2Ge (v - 1) ((1 / 2 : ℚ) * H_nl - FB) := v2Ge_sub hH_nl_half hFB_ge
      have hRHS_eq : (1 / 2 : ℚ) * H_nl + U_lt - FB = U_lt + ((1 / 2 : ℚ) * H_nl - FB) := by ring
      have hLHS_v := v2_add_of_gt hUlt_v.1 hUlt_v.2 (v2Ge_mono (by omega) hrest)
      rw [← hRHS_eq, ← hmain_eq] at hLHS_v
      have heps_ne : cumEps (a : ℚ) ha2 (2 * m + 1) ≠ 0 := right_ne_zero_of_mul hLHS_v.1
      have heps_v : padicValRat 2 (cumEps (a : ℚ) ha2 (2 * m + 1)) = v - 2 := by
        have hv := hLHS_v.2
        rw [padicValRat.mul hcLHS_v.1 heps_ne, hcLHS_v.2, zero_add] at hv
        exact hv
      -- 3) Now deduce cumG (2m+1) ≥ v + 2m, cumH (2m+1) ≥ v + 2m, and exact cumU (2m+1) = v - 2!
      have hg_odd_ge : v2Ge (v + (2 * m + 1 : ℕ) - 1) (cumG (a : ℚ) ha2 (2 * m + 1)) := by
        rw [hgn_split, hkB0, mul_zero, add_zero]
        have hfac : (a : ℚ)⁻¹ ^ (2 * m + 1) - 1 = -(((a : ℚ) ^ (2 * m + 1) - 1) / (a : ℚ) ^ (2 * m + 1)) := by
          rw [inv_pow]; field_simp [pow_ne_zero (2 * m + 1) ha_ne]; ring
        have ha_ge1 : v2Ge 1 ((a : ℚ)⁻¹ ^ (2 * m + 1) - 1) := by
          rw [hfac]; apply v2Ge_neg
          have hden_v : padicValRat 2 ((a : ℚ) ^ (2 * m + 1)) = 0 := by
            rw [show (a : ℚ) ^ (2 * m + 1) = ((a ^ (2 * m + 1) : ℕ) : ℚ) by push_cast; rfl]
            exact padicValRat_natCast_odd (Odd.pow ha)
          have hdvd : (2 : ℤ) ^ 1 ∣ ((a : ℤ) ^ (2 * m + 1) - 1) := by
            have ha_odd : Odd (a ^ (2 * m + 1)) := Odd.pow ha
            rcases ha_odd with ⟨s, hs⟩
            refine ⟨(s : ℤ), ?_⟩
            have : (a : ℤ) ^ (2 * m + 1) = 2 * (s : ℤ) + 1 := by exact_mod_cast hs
            linarith
          have hnum_ge : v2Ge 1 ((a : ℚ) ^ (2 * m + 1) - 1) := by
            have hcast : ((a : ℚ) ^ (2 * m + 1) - 1) = (((a : ℤ) ^ (2 * m + 1) - 1 : ℤ) : ℚ) := by push_cast; rfl
            rw [hcast]; simpa using v2Ge_intCast_of_dvd hdvd
          rcases hnum_ge with h0 | h1
          · rw [h0, zero_div]; exact v2Ge_zero _
          · right
            have hne : ((a : ℚ) ^ (2 * m + 1) - 1) ≠ 0 := by
              have : (1 : ℚ) < (a : ℚ) ^ (2 * m + 1) := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
              linarith
            rw [padicValRat.div hne (pow_ne_zero (2 * m + 1) ha_ne), hden_v, sub_zero]; exact h1
        exact v2Ge_mono (by omega)
          (v2Ge_mul (v2Ge_mul (v2Ge_two_pow (2 * m + 1)) ha_ge1) (v2Ge_of_eq heps_v))
      have hH_odd_ge : v2Ge (v + (2 * m + 1 : ℕ) - 1) (cumH (a : ℚ) ha2 (2 * m + 1)) := by
        rw [hHn_eq]; exact v2Ge_add hg_odd_ge (v2Ge_mono (by omega) hH_nl)
      have hU_odd_v : cumU (a : ℚ) ha2 (2 * m + 1) ≠ 0 ∧ padicValRat 2 (cumU (a : ℚ) ha2 (2 * m + 1)) = v - 2 := by
        rw [hUn_eq]
        have h1 : (1 / 2 : ℚ) * cumG (a : ℚ) ha2 (2 * m + 1) + (1 / 2 : ℚ) * H_nl + U_lt =
            U_lt + ((1 / 2 : ℚ) * cumG (a : ℚ) ha2 (2 * m + 1) + (1 / 2 : ℚ) * H_nl) := by ring
        rw [h1]
        exact v2_add_of_gt hUlt_v.1 hUlt_v.2
          (v2Ge_add (v2Ge_mono (by omega) (v2Ge_mul (v2Ge_of_eq h12_v) hg_odd_ge))
            (v2Ge_mono (by omega) hH_nl_half))
      exact ⟨⟨heps_ne, heps_v⟩, hH_odd_ge, hU_odd_v⟩

/-- **Valuation Law 4A (Even Cumulants)**:
for ALL odd `a ≥ 3`, odd `b : ℤ`, and ALL `m ≥ 1`:
`κ_{2m}(a, b) ≠ 0`, `v2Ge (v - 1) (κ_{2m}(a, b) - b^{2m} * κ_{2m}^B)`, AND
`padicValRat 2 (κ_{2m}(a, b)) = -2 - padicValNat 2 m`! -/
theorem padicValRat_collatzCumulant_even {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {m : ℕ} (hm : 1 ≤ m) :
    collatzCumulant (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) ≠ 0 ∧
    padicValRat 2 (collatzCumulant (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) =
      -2 - (padicValNat 2 m : ℤ) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hv3 : 3 ≤ padicValInt 2 ((a : ℤ) ^ 2 - 1) := padicValInt_two_ge_three_of_odd_sq_sub_one ha ha3
  have heps := (cumEps_v2_master ha ha3 (2 * m) (by omega)).1
  simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte] at heps
  have hkB_v : bernCumulant (2 * m) ≠ 0 ∧ padicValRat 2 (bernCumulant (2 * m)) = -2 - (padicValNat 2 m : ℤ) := by
    unfold bernCumulant
    simp only [show 2 * m ≠ 0 by omega, show 2 * m ≠ 1 by omega, ↓reduceIte, bernPrime_even]
    have hB := bernoulli_even_v2 hm
    have h2m_v : padicValRat 2 ((2 * m : ℕ) : ℚ) = 1 + (padicValNat 2 m : ℤ) := by
      rw [padicValRat_natCast_eq, padicValNat_two_mul hm]
      push_cast; rfl
    refine ⟨div_ne_zero (neg_ne_zero.mpr hB.1) (by positivity), ?_⟩
    rw [padicValRat.div (neg_ne_zero.mpr hB.1) (by positivity), padicValRat.neg, hB.2, h2m_v]
    omega
  have h1_eq : collatzCumulant (a : ℚ) ha2 1 (2 * m) = bernCumulant (2 * m) + cumEps (a : ℚ) ha2 (2 * m) := by
    unfold cumEps; ring
  have hk1 := v2_add_of_gt hkB_v.1 hkB_v.2 (v2Ge_mono (by omega) heps)
  rw [← h1_eq] at hk1
  have hb_ne : (b : ℚ) ^ (2 * m) ≠ 0 := by
    have hb0 : b ≠ 0 := by rcases hb with ⟨s, rfl⟩; omega
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr hb0)
  have hb_v : padicValRat 2 ((b : ℚ) ^ (2 * m)) = 0 := by
    rw [padicValRat.pow, padicValRat_intCast_odd hb, mul_zero]
  rw [collatzCumulant_scale (a : ℚ) ha2 (b : ℚ) (2 * m)]
  refine ⟨mul_ne_zero hb_ne hk1.1, ?_⟩
  rw [padicValRat.mul hb_ne hk1.1, hb_v, hk1.2, zero_add]

/-- **Valuation Law 4B (Odd Cumulants — CONSTANT Independent of `m`!)**:
for ALL odd `a ≥ 3`, odd `b : ℤ`, and ALL `m ≥ 1`:
`κ_{2m+1}(a, b) ≠ 0` AND `padicValRat 2 (κ_{2m+1}(a, b)) = padicValInt 2 (a^2 - 1) - 2`! -/
theorem padicValRat_collatzCumulant_odd {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {m : ℕ} (hm : 1 ≤ m) :
    collatzCumulant (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 1) ≠ 0 ∧
    padicValRat 2 (collatzCumulant (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 1)) =
      (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 2 := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have heps := (cumEps_v2_master ha ha3 (2 * m + 1) (by omega)).1
  simp only [show ¬((2 * m + 1) % 2 = 0) by omega, ↓reduceIte] at heps
  have hk1_eq : collatzCumulant (a : ℚ) ha2 1 (2 * m + 1) = cumEps (a : ℚ) ha2 (2 * m + 1) := by
    unfold cumEps bernCumulant
    have hm0 : m ≠ 0 := by omega
    simp [hm0, bernPrime_odd hm]
  have hb_ne : (b : ℚ) ^ (2 * m + 1) ≠ 0 := by
    have hb0 : b ≠ 0 := by rcases hb with ⟨s, rfl⟩; omega
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr hb0)
  have hb_v : padicValRat 2 ((b : ℚ) ^ (2 * m + 1)) = 0 := by
    rw [padicValRat.pow, padicValRat_intCast_odd hb, mul_zero]
  rw [collatzCumulant_scale (a : ℚ) ha2 (b : ℚ) (2 * m + 1), hk1_eq]
  refine ⟨mul_ne_zero hb_ne heps.1, ?_⟩
  rw [padicValRat.mul hb_ne heps.1, hb_v, heps.2, zero_add]

/-! ============================================================================
# Part 3: Collatz Clausen–von Staudt Denominator Theorem
============================================================================ -/

/-- **Coprimality with the Base `a`**:
for every odd `a ≥ 3` and `n ≥ 1`, `Nat.Coprime a (collatzDenom a n).natAbs`. -/
theorem collatzDenom_coprime_base {a : ℕ} (ha : Odd a) {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime a (collatzDenom (a : ℤ) n).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd a (collatzDenom (a : ℤ) n).natAbs
  have hd_a : d ∣ a := Nat.gcd_dvd_left _ _
  have hd_D : d ∣ (collatzDenom (a : ℤ) n).natAbs := Nat.gcd_dvd_right _ _
  have hd_DZ : (d : ℤ) ∣ collatzDenom (a : ℤ) n := Int.natCast_dvd.mpr hd_D
  have hd_an : (d : ℤ) ∣ (a : ℤ) ^ n := by
    have h1 : (d : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr hd_a
    exact dvd_pow h1 (by omega)
  have hd_2nZ : (d : ℤ) ∣ (2 : ℤ) ^ n := by
    have hrew : (2 : ℤ) ^ n = (2 - (2 : ℤ) ^ n) * (a : ℤ) ^ n - collatzDenom (a : ℤ) n := by
      unfold collatzDenom; ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hd_an _) hd_DZ
  have hd_2n : d ∣ 2 ^ n := by
    have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
    rw [← hcast] at hd_2nZ
    exact Int.natCast_dvd_natCast.mp hd_2nZ
  have hcop2 : Nat.Coprime a (2 ^ n) :=
    Nat.Coprime.pow_right n (Nat.coprime_two_right.mpr ha)
  exact Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hd_a hd_2n)

/-- **No Base Prime `p ∣ a` Ever Divides Any Moment Denominator**:
for EVERY odd `a ≥ 3`, EVERY prime `p ∣ a`, EVERY `b : ℤ`, and EVERY `n : ℕ`,
`0 ≤ padicValRat p (collatzMoment a _ b n)`! -/
theorem padicValRat_collatzMoment_nonneg_of_dvd_base {a p : ℕ} [Fact (Nat.Prime p)]
    (ha : Odd a) (ha3 : 3 ≤ a) (hpa : p ∣ a) (b : ℤ) (n : ℕ) :
    0 ≤ padicValRat p (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) n) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [collatzMoment_zero]; simp
    | succ n =>
      by_cases h0 : collatzMoment (a : ℚ) ha2 (b : ℚ) (n + 1) = 0
      · rw [h0, padicValRat.zero]
      · have hrec := collatzMoment_rec (a : ℚ) ha2 (b : ℚ) (by omega : 1 ≤ n + 1)
        have hDn_eq : (2 * (a : ℚ) ^ (n + 1) - (2 : ℚ) ^ (n + 1) * ((a : ℚ) ^ (n + 1) + 1)) =
            ((collatzDenom (a : ℤ) (n + 1) : ℤ) : ℚ) := by unfold collatzDenom; push_cast; rfl
        have hDn_ne : ((collatzDenom (a : ℤ) (n + 1) : ℤ) : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr (collatzDenom_ne_zero (by omega) (by omega))
        -- p does not divide collatzDenom a (n+1) because Nat.Coprime a |D_{n+1}(a)| and p ∣ a!
        have hp_ndvd : ¬(p ∣ (collatzDenom (a : ℤ) (n + 1)).natAbs) := by
          intro hpd
          have hcop := collatzDenom_coprime_base ha (by omega : 1 ≤ n + 1)
          have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd
          exact (Fact.out : Nat.Prime p).not_dvd_one hp1
        have hDn_v0 : padicValRat p ((collatzDenom (a : ℤ) (n + 1) : ℤ) : ℚ) = 0 := by
          rw [padicValRat.of_int, padicValInt]
          exact Nat.cast_eq_zero.mpr (Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hp_ndvd)))
        -- Helper: p-adic integrality of sums
        have hv_sum : ∀ s : Finset ℕ, ∀ f : ℕ → ℚ, (∀ j ∈ s, 0 ≤ padicValRat p (f j)) →
            0 ≤ padicValRat p (∑ j ∈ s, f j) := by
          intro s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ihs =>
            rw [Finset.sum_insert hx]
            by_cases hsum0 : f x + ∑ j ∈ s, f j = 0
            · rw [hsum0, padicValRat.zero]
            · have h1 := hf x (Finset.mem_insert_self x s)
              have h2 := ihs (fun j hj => hf j (Finset.mem_insert_of_mem hj))
              exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add hsum0)
        have hrhs_nn : 0 ≤ padicValRat p
            (∑ j ∈ Finset.range (n + 1),
              (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-(b : ℚ)) ^ (n + 1 - j) *
                collatzMoment (a : ℚ) ha2 (b : ℚ) j) := by
          apply hv_sum
          intro j hj
          have hjlt : j < n + 1 := Finset.mem_range.mp hj
          by_cases hterm0 : (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-(b : ℚ)) ^ (n + 1 - j) *
              collatzMoment (a : ℚ) ha2 (b : ℚ) j = 0
          · rw [hterm0, padicValRat.zero]
          · have hmu_ne : collatzMoment (a : ℚ) ha2 (b : ℚ) j ≠ 0 := right_ne_zero_of_mul hterm0
            have hcoeff_ne : (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-(b : ℚ)) ^ (n + 1 - j) ≠ 0 :=
              left_ne_zero_of_mul hterm0
            have hcoeff_int : (Nat.choose (n + 1) j : ℚ) * (2 : ℚ) ^ j * (-(b : ℚ)) ^ (n + 1 - j) =
                (((Nat.choose (n + 1) j : ℤ) * (2 : ℤ) ^ j * (-b) ^ (n + 1 - j) : ℤ) : ℚ) := by
              push_cast; rfl
            rw [padicValRat.mul hcoeff_ne hmu_ne, hcoeff_int, padicValRat.of_int]
            exact add_nonneg (Nat.cast_nonneg _) (ih j hjlt)
        rw [hDn_eq] at hrec
        rw [← hrec, padicValRat.mul hDn_ne h0, hDn_v0, zero_add] at hrhs_nn
        exact hrhs_nn

/-- **Collatz Clausen–von Staudt Criterion (Fermat's Little Theorem)**:
for EVERY odd prime `p` with `¬ (p ∣ a)` and EVERY `n ≥ 1`,
if `(p - 1) ∣ n`, then `(p : ℤ) ∣ collatzDenom a n`! -/
theorem prime_dvd_collatzDenom_of_sub_one_dvd {a p n : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hndvd : ¬(p ∣ a)) (hdvd : (p - 1) ∣ n) :
    (p : ℤ) ∣ collatzDenom (a : ℤ) n := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold collatzDenom
  push_cast
  rcases hdvd with ⟨k, rfl⟩
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) h2dvd
    have := hp.two_le
    omega
  have ha_pow : (a : ZMod p) ^ ((p - 1) * k) = 1 := by
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one ha_ne, one_pow]
  have h2_pow : (2 : ZMod p) ^ ((p - 1) * k) = 1 := by
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one h2_ne, one_pow]
  rw [ha_pow, h2_pow]
  ring

/-- Certified Collatz Clausen–von Staudt witness at `n = 12, a = 3`:
`5 ∣ D_{12}(3) ∧ 7 ∣ D_{12}(3) ∧ 13 ∣ D_{12}(3)`! -/
theorem collatzDenom_twelve_three_primes :
    (5 : ℤ) ∣ collatzDenom 3 12 ∧
    (7 : ℤ) ∣ collatzDenom 3 12 ∧
    (13 : ℤ) ∣ collatzDenom 3 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ============================================================================
# Part 4: `2`-Adic Collatz Kubota–Leopoldt `C^ω` Analyticity (Mahler Slope `3`),
#         Mod-`32`, Mod-`256` Quadratic Law, & Full `2`-Adic Kummer Tower
============================================================================ -/

/-- **Euler-Factor-Removed Collatz Kubota–Leopoldt Function `f^*(m)`**:
`f^*(m) = (2 - 2^{2m}) * μ_{2m}(a, b)` for ALL `m ≥ 0`
(`f^*(0) = 1`, and `f^*(m) = (1 - 2^{2m-1}) * 2 * μ_{2m}(a, b)` for `m ≥ 1`). -/
noncomputable def collatzKL (a : ℚ) (ha : 2 ≤ a) (b : ℚ) (m : ℕ) : ℚ :=
  (2 - (2 : ℚ) ^ (2 * m)) * collatzMoment a ha b (2 * m)

theorem collatzKL_zero (a : ℚ) (ha : 2 ≤ a) (b : ℚ) : collatzKL a ha b 0 = 1 := by
  simp [collatzKL, collatzMoment_zero]; norm_num

theorem collatzKL_eq_euler (a : ℚ) (ha : 2 ≤ a) (b : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    collatzKL a ha b m = (1 - (2 : ℚ) ^ (2 * m - 1)) * (2 * collatzMoment a ha b (2 * m)) := by
  unfold collatzKL
  have hp : (2 : ℚ) ^ (2 * m) = 2 * (2 : ℚ) ^ (2 * m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hp]; ring

/-- Indicator function of `ℤ_2^×` inside `ℤ_[2]`. -/
noncomputable def unitInd (w : ℤ_[2]) : ℚ_[2] := by
  classical
  exact if (2 : ℤ_[2]) ∣ w then 0 else 1

/-- **Exact `2`-Adic Unit Volkenborn Integral Representation of `collatzKL`**:
for EVERY odd `a ≥ 3`, odd `b : ℤ`, and EVERY `m ≥ 0`:
`2 * ∫_{ℤ_2^×} (Φ_{a,b}^{-1}(w))^{2m} dμ_{Volk}(w) == collatzKL a _ b m` in `ℚ_[2]`! -/
theorem hasVolkenbornIntegral_collatzKL {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) (m : ℕ) :
    HasVolkenbornIntegral
      (fun w => (2 : ℚ_[2]) * unitInd w *
        (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ^ (2 * m))
      (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) m : ℚ_[2]) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  set f : ℤ_[2] → ℚ_[2] := fun w => (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ^ (2 * m)
  set g : ℤ_[2] → ℚ_[2] := fun w => (2 : ℚ_[2]) * unitInd w * f w
  have hf_int : HasVolkenbornIntegral f (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) : ℚ_[2]) :=
    hasVolkenbornIntegral_affPsi_pow ha ha3 hb (2 * m)
  -- Express volkSum g (k + 1) = 2 * volkSum f (k + 1) - 2^(2m) * volkSum f k!
  have hsplit : ∀ k : ℕ,
      volkSum g (k + 1) = (2 : ℚ_[2]) * volkSum f (k + 1) - (2 : ℚ_[2]) ^ (2 * m) * volkSum f k := by
    intro k
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
    have h1 := volkSum_even_odd_split g k
    have h2 := volkSum_even_odd_split f k
    have hgev : (fun x : ℤ_[2] => g (2 * x)) = fun _ => 0 := by
      funext x; dsimp only [g, unitInd]; simp
    have hgodd : (fun x : ℤ_[2] => g (2 * x + 1)) = fun x => (2 : ℚ_[2]) * f (2 * x + 1) := by
      funext x
      have hndvd : ¬((2 : ℤ_[2]) ∣ (2 * x + 1)) := by
        rintro ⟨u, hu⟩
        have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := ⟨u - x, by linear_combination hu⟩
        have hnorm : ‖(1 : ℚ_[2])‖ ≤ ‖(2 : ℚ_[2])‖ := by
          rcases h1 with ⟨c, hc⟩
          have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hc
          simp only [PadicInt.coe_one, PadicInt.coe_mul] at hQ
          have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
          rw [h2c] at hQ
          rw [hQ, norm_mul]
          have hc1 : ‖(c : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one c
          nlinarith [norm_nonneg (2 : ℚ_[2])]
        rw [norm_one, norm_two_Q2] at hnorm
        norm_num at hnorm
      dsimp only [g, unitInd]
      simp [hndvd]
    have hfev : (fun x : ℤ_[2] => f (2 * x)) = fun x => (2 : ℚ_[2]) ^ (2 * m) * f x := by
      funext x
      dsimp only [f]
      rw [affPsi_two_mul (volk_odd_int_of_nat ha) hb x, PadicInt.coe_mul, mul_pow]
      rfl
    rw [hgev, hgodd, volkSum_const, zero_add, volkSum_const_mul, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul] at h1
    rw [hfev, volkSum_const_mul] at h2
    have h2' := congrArg (fun z => (2 : ℚ_[2]) * z) h2
    rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at h2'
    rw [h1]
    linear_combination -h2'
  unfold HasVolkenbornIntegral
  rw [← tendsto_add_atTop_iff_nat 1]
  have hfun : (fun k => volkSum g (k + 1)) =
      fun k => (2 : ℚ_[2]) * volkSum f (k + 1) - (2 : ℚ_[2]) ^ (2 * m) * volkSum f k :=
    funext hsplit
  rw [hfun]
  have hlim1 : Tendsto (fun k => (2 : ℚ_[2]) * volkSum f (k + 1)) atTop
      (nhds ((2 : ℚ_[2]) * (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) : ℚ_[2]))) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hf_int).const_mul (2 : ℚ_[2])
  have hlim2 : Tendsto (fun k => (2 : ℚ_[2]) ^ (2 * m) * volkSum f k) atTop
      (nhds ((2 : ℚ_[2]) ^ (2 * m) * (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) : ℚ_[2]))) :=
    Filter.Tendsto.const_mul ((2 : ℚ_[2]) ^ (2 * m)) hf_int
  have hlim := hlim1.sub hlim2
  have htarget : (2 : ℚ_[2]) * (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) : ℚ_[2]) -
      (2 : ℚ_[2]) ^ (2 * m) * (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) : ℚ_[2]) =
      (collatzKL (a : ℚ) ha2 (b : ℚ) m : ℚ_[2]) := by
    unfold collatzKL; push_cast; ring
  rwa [htarget] at hlim

/-- `k`-th Mahler forward difference `Δ^k f(0) = ∑_{j=0}^k (-1)^{k-j} C(k, j) f(j)`. -/
def mahlerDiff (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j

/-- Exact finite binomial inversion: `f(m) = ∑_{k=0}^m C(m, k) * mahlerDiff f k`. -/
theorem mahlerDiff_inversion (f : ℕ → ℚ) (m : ℕ) :
    f m = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℚ) * mahlerDiff f k := by
  unfold mahlerDiff
  simp_rw [Finset.mul_sum]
  -- Swap sum over k ∈ [0, m] and j ∈ [0, k] using Finset.sum_sigma'
  have hswap :
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.choose m k : ℚ) * ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j) =
      ∑ j ∈ Finset.range (m + 1),
        f j * ((Nat.choose m j : ℚ) *
          ∑ t ∈ Finset.range (m - j + 1), (-1 : ℚ) ^ t * (Nat.choose (m - j) t : ℚ)) := by
    -- Prove by induction on m? Even simpler: direct sum_comm over Finset.range (m + 1)!
    have h1 : ∀ k ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose m k : ℚ) * ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j) =
        ∑ j ∈ Finset.range (m + 1),
          if j ≤ k then (Nat.choose m k : ℚ) * ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j) else 0 := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
    · intro t ht; refine ⟨j + t, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hch : Nat.choose m k * Nat.choose k j = Nat.choose m j * Nat.choose (m - j) (k - j) :=
        Nat.choose_mul hk.2
      have hchQ : (Nat.choose m k : ℚ) * (Nat.choose k j : ℚ) =
          (Nat.choose m j : ℚ) * (Nat.choose (m - j) (k - j) : ℚ) := by exact_mod_cast hch
      calc (Nat.choose m k : ℚ) * ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j)
          = f j * ((Nat.choose m k : ℚ) * (Nat.choose k j : ℚ) * (-1 : ℚ) ^ (k - j)) := by ring
        _ = f j * ((Nat.choose m j : ℚ) * (Nat.choose (m - j) (k - j) : ℚ) * (-1 : ℚ) ^ (k - j)) := by rw [hchQ]
        _ = _ := by ring
  rw [hswap]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j hj hne
    have hjm : j < m := by have := Finset.mem_range.mp hj; omega
    have hzero : ∑ t ∈ Finset.range (m - j + 1), (-1 : ℚ) ^ t * (Nat.choose (m - j) t : ℚ) = 0 := by
      have hbin := add_pow (-1 : ℚ) (1 : ℚ) (m - j)
      have h0 : (-1 + 1 : ℚ) ^ (m - j) = 0 := by rw [neg_add_cancel, zero_pow (by omega)]
      rw [h0] at hbin
      have hsum : ∑ t ∈ Finset.range (m - j + 1), (-1 : ℚ) ^ t * 1 ^ (m - j - t) * (Nat.choose (m - j) t : ℚ) =
          ∑ t ∈ Finset.range (m - j + 1), (-1 : ℚ) ^ t * (Nat.choose (m - j) t : ℚ) := by
        refine Finset.sum_congr rfl fun t _ => by simp
      linarith
    rw [hzero, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

/-- Classical Bernoulli linear functional `Λ_B(P) = ∑ P.coeff j * B'_j`. -/
noncomputable def bernFunctional (P : Polynomial ℚ) : ℚ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * bernPrime j

theorem bernFunctional_eq_sum_of_deg_le {P : Polynomial ℚ} {D : ℕ} (hD : P.natDegree ≤ D) :
    bernFunctional P = ∑ j ∈ Finset.range (D + 1), P.coeff j * bernPrime j := by
  unfold bernFunctional
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hjnot
  have hgt : P.natDegree < j := by simp only [Finset.mem_range] at hjnot; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

theorem bernFunctional_add (P Q : Polynomial ℚ) :
    bernFunctional (P + Q) = bernFunctional P + bernFunctional Q := by
  set D := max P.natDegree Q.natDegree
  rw [bernFunctional_eq_sum_of_deg_le (le_trans (Polynomial.natDegree_add_le P Q) le_rfl),
      bernFunctional_eq_sum_of_deg_le (le_max_left _ _),
      bernFunctional_eq_sum_of_deg_le (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_add, add_mul]

theorem bernFunctional_smul (c : ℚ) (P : Polynomial ℚ) :
    bernFunctional (c • P) = c * bernFunctional P := by
  rw [bernFunctional_eq_sum_of_deg_le (Polynomial.natDegree_smul_le c P), bernFunctional, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_assoc]

theorem bernFunctional_X_pow (n : ℕ) : bernFunctional (X ^ n) = bernPrime n := by
  rw [bernFunctional_eq_sum_of_deg_le (Polynomial.natDegree_X_pow_le n)]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hne; simp [Polynomial.coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- **Bernoulli Shift Identity**: `Λ_B((X + 1)^n) - Λ_B(X^n) = n` for ALL `n : ℕ`! -/
theorem bernFunctional_X_add_one_pow_sub (n : ℕ) :
    bernFunctional ((X + 1) ^ n) - bernFunctional (X ^ n) = (n : ℚ) := by
  have hexp : (X + 1 : Polynomial ℚ) ^ n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) • (X ^ j : Polynomial ℚ) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => by
      rw [one_pow, mul_one, Polynomial.smul_eq_C_mul, mul_comm, map_natCast]
  have hsum : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℚ,
      bernFunctional (∑ j ∈ s, f j) = ∑ j ∈ s, bernFunctional (f j) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [bernFunctional]
    | insert x s hx ih => rw [Finset.sum_insert hx, bernFunctional_add, ih, Finset.sum_insert hx]
  rw [hexp, hsum, bernFunctional_X_pow]
  have hsimp : ∑ j ∈ Finset.range (n + 1), bernFunctional ((Nat.choose n j : ℚ) • (X ^ j : Polynomial ℚ)) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * bernPrime j := by
    refine Finset.sum_congr rfl fun j _ => by rw [bernFunctional_smul, bernFunctional_X_pow]
  rw [hsimp, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, add_sub_cancel_right]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [bernPrime_zero]
    | succ n =>
      -- For m = n + 2 ≥ 2: sum_{j<m} C(m, j) * B'_j = (sum_{j<m} C(m, j) * B_j) + m * (B'_1 - B_1) = 0 + m!
      have hdiff :
          ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 2) j : ℚ) * bernPrime j -
          ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 2) j : ℚ) * bernoulli j = ((n + 2 : ℕ) : ℚ) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 1]
        · rw [Nat.choose_one_right, bernPrime_one, bernoulli_one]; ring
        · intro j hj hne1
          rcases Nat.even_or_odd j with ⟨l, rfl⟩ | ⟨l, rfl⟩
          · have h2l : l + l = 2 * l := by omega
            rw [h2l, bernPrime_even]; ring
          · have hl1 : 1 ≤ l := by omega
            rw [bernPrime_odd hl1, bernoulli_eq_zero_of_odd ⟨l, rfl⟩ (by omega)]; ring
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have hB0 : ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 2) j : ℚ) * bernoulli j = 0 := by
        rw [sum_bernoulli (n + 2)]; simp
      linarith

/-- For every `2`-adically integral polynomial `P ∈ ℤ_{(2)}[X]`,
`v_2(Λ_B(P(X + 1) + P(X))) ≥ 0`! -/
theorem v2Ge_zero_bernFunctional_add_shift (P : Polynomial ℚ)
    (hP : ∀ j, v2Ge 0 (P.coeff j)) :
    v2Ge 0 (bernFunctional (P.comp (X + 1) + P)) := by
  have hsum_fn : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℚ,
      bernFunctional (∑ j ∈ s, f j) = ∑ j ∈ s, bernFunctional (f j) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [bernFunctional]
    | insert x s hx ih => rw [Finset.sum_insert hx, bernFunctional_add, ih, Finset.sum_insert hx]
  have hP_eq : P = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j) • (X ^ j : Polynomial ℚ) := by
    have h := P.as_sum_range
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
  have hcomp : P.comp (X + 1) =
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j) • ((X + 1 : Polynomial ℚ) ^ j) := by
    conv_lhs => rw [hP_eq]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.smul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hP_fn : bernFunctional P =
      ∑ j ∈ Finset.range (P.natDegree + 1), bernFunctional ((P.coeff j) • (X ^ j : Polynomial ℚ)) := by
    conv_lhs => rw [hP_eq]
    exact hsum_fn _ _
  rw [bernFunctional_add, hcomp, hsum_fn, hP_fn, ← Finset.sum_add_distrib]
  apply v2Ge_sum
  intro j _
  rw [bernFunctional_smul, bernFunctional_smul, ← mul_add]
  have hshift := bernFunctional_X_add_one_pow_sub j
  have hsum_j : bernFunctional ((X + 1) ^ j) + bernFunctional (X ^ j) = 2 * bernPrime j + (j : ℚ) := by
    rw [bernFunctional_X_pow] at hshift ⊢; linarith
  rw [hsum_j]
  have h2B : v2Ge 0 (2 * bernPrime j) := by
    cases j with
    | zero => rw [bernPrime_zero]; simpa using v2Ge_natCast_zero 2
    | succ j =>
      cases j with
      | zero => rw [bernPrime_one]; norm_num; exact v2Ge_natCast_zero 1
      | succ j =>
        rcases Nat.even_or_odd (j + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have h2m : j + 2 = 2 * m := by omega
          rw [h2m, bernPrime_even]
          have h2v : padicValRat 2 (2 : ℚ) = 1 := by
            rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; exact padicValRat.self (by omega)
          exact v2Ge_mono (by omega : (0 : ℤ) ≤ 1 + (-1))
            (v2Ge_mul (v2Ge_of_eq h2v) (v2Ge_of_eq (bernoulli_even_v2 (by omega)).2))
        · rw [hm, bernPrime_odd (by omega), mul_zero]; exact v2Ge_zero 0
  simpa using v2Ge_mul (hP j) (v2Ge_add h2B (v2Ge_natCast_zero j))

/-- For any `2`-adically integral polynomial `P ∈ ℤ_{(2)}[X]`:
1. `v2Ge (-1) (invFunctional ha2 1 P)`, and
2. `v2Ge 2 (invFunctional ha2 1 P - bernFunctional P)`! -/
theorem invFunctional_sub_bernFunctional_v2Ge {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    (P : Polynomial ℚ) (hP : ∀ j, v2Ge 0 (P.coeff j)) :
    v2Ge (-1) (invFunctional (a := (a : ℚ)) (by exact_mod_cast (by omega : 2 ≤ a)) 1 P) ∧
    v2Ge 2 (invFunctional (a := (a : ℚ)) (by exact_mod_cast (by omega : 2 ≤ a)) 1 P - bernFunctional P) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hP_eq : P = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j) • (X ^ j : Polynomial ℚ) := by
    have h := P.as_sum_range
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
  have hinv_eq : invFunctional ha2 1 P =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * collatzMoment (a : ℚ) ha2 1 j := by
    conv_lhs => rw [hP_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; rfl
  constructor
  · rw [hinv_eq]
    apply v2Ge_sum; intro j _
    simpa using v2Ge_mul (hP j) (v2Ge_collatzMoment_neg_one ha ha3 (by decide : Odd (1 : ℤ)) j)
  · rw [hinv_eq, bernFunctional, ← Finset.sum_sub_distrib]
    apply v2Ge_sum; intro j _
    rw [← mul_sub]
    have hdj : v2Ge 2 (collatzMoment (a : ℚ) ha2 1 j - bernPrime j) := by
      change v2Ge 2 (collatzDelta (a : ℚ) ha2 j)
      cases j with
      | zero => rw [collatzDelta_zero]; exact v2Ge_zero 2
      | succ j =>
        cases j with
        | zero => rw [collatzDelta_one]; exact v2Ge_zero 2
        | succ j =>
          have hv3 : 3 ≤ padicValInt 2 ((a : ℤ) ^ 2 - 1) := padicValInt_two_ge_three_of_odd_sq_sub_one ha ha3
          have hd := (collatzDelta_v2 ha ha3 (j + 2) (by omega)).2
          right; rw [hd]
          by_cases hje : (j + 2) % 2 = 0
          · simp only [hje, ↓reduceIte]; omega
          · simp only [hje, ↓reduceIte]; omega
    simpa using v2Ge_mul (hP j) hdj

/-- Helper: `2`-adic integrality is preserved by polynomial addition, subtraction, multiplication,
powers, and integer casts. -/
private theorem v2Ge_poly_mul {P Q : Polynomial ℚ} (hP : ∀ j, v2Ge 0 (P.coeff j))
    (hQ : ∀ j, v2Ge 0 (Q.coeff j)) (k : ℕ) : v2Ge 0 ((P * Q).coeff k) := by
  rw [Polynomial.coeff_mul]
  apply v2Ge_sum
  intro p _
  simpa using v2Ge_mul (hP p.1) (hQ p.2)

private theorem v2Ge_poly_pow {P : Polynomial ℚ} (hP : ∀ j, v2Ge 0 (P.coeff j)) (n k : ℕ) :
    v2Ge 0 ((P ^ n).coeff k) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact v2Ge_natCast_zero 1
    · exact v2Ge_zero 0
  | succ n ih =>
    rw [pow_succ]
    exact v2Ge_poly_mul ih hP k

/-- **HEADLINE PILLAR 4 THEOREM — `2`-Adic Collatz Kubota–Leopoldt `C^ω` Analyticity (Mahler Slope `3`!)**:
for EVERY odd `a ≥ 3`, EVERY odd `b : ℤ`, and EVERY `k ≥ 1`:
- `v2Ge (3 * (k : ℤ) - 1) (mahlerDiff (collatzKL a _ b) k)`, AND
- `‖(mahlerDiff (collatzKL a _ b) k : ℚ_[2])‖ ≤ 2 * (1 / 8 : ℝ) ^ k` (analytic radius `|s|_2 < 8`!)! -/
theorem mahlerDiff_collatzKL_v2Ge {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {k : ℕ} (hk : 1 ≤ k) :
    v2Ge (3 * (k : ℤ) - 1) (mahlerDiff (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ)) k) ∧
    ‖(mahlerDiff (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ)) k : ℚ_[2])‖ ≤
      2 * (1 / 8 : ℝ) ^ k := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  -- First prove the b = 1 case for ALL k ≥ 1!
  have hb1_case : ∀ r : ℕ, 1 ≤ r → v2Ge (3 * (r : ℤ) - 1) (mahlerDiff (collatzKL (a : ℚ) ha2 1) r) := by
    intro r hr
    have ha_ne : (a : ℚ) ≠ 0 := by positivity
    -- Step 1: Express mahlerDiff (collatzKL a 1) r = invFunctional ha2 1 ((((2X - 1)/a)^2 - 1)^r)!
    have hkl_poly : mahlerDiff (collatzKL (a : ℚ) ha2 1) r =
        invFunctional ha2 1 (((C (2 / (a : ℚ)) * X - C (1 / (a : ℚ))) ^ 2 - 1) ^ r) := by
      have hP : ((X ^ 2 - 1 : Polynomial ℚ) ^ r) =
          ∑ j ∈ Finset.range (r + 1), ((-1 : ℚ) ^ (r - j) * (Nat.choose r j : ℚ)) • (X ^ (2 * j) : Polynomial ℚ) := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul, mul_comm 2 j, Polynomial.smul_eq_C_mul]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
      have hP2 : (((C 2 * X) ^ 2 - 1 : Polynomial ℚ) ^ r) =
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℚ) ^ (r - j) * (Nat.choose r j : ℚ) * (2 : ℚ) ^ (2 * j)) • (X ^ (2 * j) : Polynomial ℚ) := by
        have hcomp : ((C 2 * X) ^ 2 - 1 : Polynomial ℚ) ^ r = ((X ^ 2 - 1 : Polynomial ℚ) ^ r).comp (C 2 * X) := by
          simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
        rw [hcomp, hP, Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.smul_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow,
            Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
        ring
      have hinvL := invFunctional_polyTransfer ha2 1 ((X ^ 2 - 1 : Polynomial ℚ) ^ r)
      have hL_eq : polyTransfer (a : ℚ) 1 ((X ^ 2 - 1 : Polynomial ℚ) ^ r) =
          (1 / 2 : ℚ) • ((((C 2 * X) ^ 2 - 1 : Polynomial ℚ) ^ r) +
            (((C (2 / (a : ℚ)) * X - C (1 / (a : ℚ))) ^ 2 - 1 : Polynomial ℚ) ^ r)) := by
        unfold polyTransfer
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.one_comp]
      rw [hL_eq, map_smul, map_add, smul_eq_mul] at hinvL
      have hdiff : invFunctional ha2 1 (((C (2 / (a : ℚ)) * X - C (1 / (a : ℚ))) ^ 2 - 1) ^ r) =
          2 * invFunctional ha2 1 ((X ^ 2 - 1 : Polynomial ℚ) ^ r) -
            invFunctional ha2 1 (((C 2 * X) ^ 2 - 1 : Polynomial ℚ) ^ r) := by
        linarith only [hinvL]
      rw [hdiff, hP, hP2, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      unfold mahlerDiff collatzKL collatzMoment
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    -- Step 2: Apply polyTransfer ONE MORE TIME to (((2X - 1)/a)^2 - 1)^r!
    -- Both branches pull out EXACTLY 8 = 2^3!
    rw [hkl_poly, ← invFunctional_polyTransfer ha2 1]
    set Q0 : Polynomial ℚ := ((C (2 / (a : ℚ)) * X - C (1 / (a : ℚ))) ^ 2 - 1) ^ r
    -- Define integer polynomials E(X), O(X) with:
    --   ((4X - 1)/a)^2 - 1 = (8 / a^2) * E(X)
    --   ((2*(2X-1)/a - 1)/a)^2 - 1 = (8 / a^4) * O(X)
    have h8_a2 : (8 : ℤ) ∣ (1 - (a : ℤ) ^ 2) := by
      rcases ha with ⟨t, rfl⟩
      have hfac : 1 - ((2 * t + 1 : ℕ) : ℤ) ^ 2 = -4 * (t : ℤ) * ((t : ℤ) + 1) := by push_cast; ring
      rw [hfac]
      rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · refine ⟨-(s : ℤ) * (2 * (s : ℤ) + 1), ?_⟩; push_cast; ring
      · refine ⟨-(2 * (s : ℤ) + 1) * ((s : ℤ) + 1), ?_⟩; push_cast; ring
    have h8_o0 : (8 : ℤ) ∣ (((a : ℤ) + 2) ^ 2 - (a : ℤ) ^ 4) := by
      have h1 : (8 : ℤ) ∣ ((a : ℤ) + 2) ^ 2 - 1 := by
        rcases ha with ⟨t, rfl⟩
        have hfac : (((2 * t + 1 : ℕ) : ℤ) + 2) ^ 2 - 1 = 4 * ((t : ℤ) + 1) * ((t : ℤ) + 2) := by
          push_cast; ring
        rw [hfac]
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · refine ⟨(2 * (s : ℤ) + 1) * ((s : ℤ) + 1), ?_⟩; push_cast; ring
        · refine ⟨((s : ℤ) + 1) * (2 * (s : ℤ) + 3), ?_⟩; push_cast; ring
      have h2 : (8 : ℤ) ∣ ((a : ℤ) ^ 4 - 1) := by
        have : (a : ℤ) ^ 4 - 1 = -((1 - (a : ℤ) ^ 2) * ((a : ℤ) ^ 2 + 1)) := by ring
        rw [this]; exact dvd_neg.mpr (dvd_mul_of_dvd_left h8_a2 _)
      have hsub : ((a : ℤ) + 2) ^ 2 - (a : ℤ) ^ 4 = (((a : ℤ) + 2) ^ 2 - 1) - ((a : ℤ) ^ 4 - 1) := by ring
      rw [hsub]; exact dvd_sub h1 h2
    obtain ⟨cE, hcE⟩ := h8_a2
    obtain ⟨cO, hcO⟩ := h8_o0
    set Ep : Polynomial ℚ := C 2 * X ^ 2 - X + C (cE : ℚ)
    set Op : Polynomial ℚ := C 2 * X ^ 2 - C ((a : ℚ) + 2) * X + C (cO : ℚ)
    have hbr1 : ((C (2 / (a : ℚ)) * (C 2 * X) - C (1 / (a : ℚ))) ^ 2 - 1 : Polynomial ℚ) =
        C (8 / (a : ℚ) ^ 2) * Ep := by
      apply Polynomial.funext; intro x
      simp only [Ep, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      have hcEQ : (1 - (a : ℚ) ^ 2) = 8 * (cE : ℚ) := by exact_mod_cast hcE
      field_simp [ha_ne]
      linarith [hcEQ]
    have hbr2 : ((C (2 / (a : ℚ)) * (C (2 / (a : ℚ)) * X - C (1 / (a : ℚ))) - C (1 / (a : ℚ))) ^ 2 - 1 : Polynomial ℚ) =
        C (8 / (a : ℚ) ^ 4) * Op := by
      apply Polynomial.funext; intro x
      simp only [Op, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      have hcOQ : ((a : ℚ) + 2) ^ 2 - (a : ℚ) ^ 4 = 8 * (cO : ℚ) := by exact_mod_cast hcO
      field_simp [ha_ne]
      linear_combination hcOQ
    have hL_Q0 : polyTransfer (a : ℚ) 1 Q0 =
        ((2 : ℚ) ^ (3 * r - 1) / (a : ℚ) ^ (2 * r)) • (Ep ^ r + ((a : ℚ)⁻¹ ^ (2 * r)) • Op ^ r) := by
      unfold polyTransfer Q0
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp, hbr1, hbr2]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
      apply Polynomial.funext; intro x
      simp only [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        smul_eq_mul, inv_pow, div_pow]
      have h8r : (8 : ℚ) ^ r = 2 * (2 : ℚ) ^ (3 * r - 1) := by
        rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      have ha4r : ((a : ℚ) ^ 4) ^ r = (a : ℚ) ^ (2 * r) * (a : ℚ) ^ (2 * r) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have ha2r : ((a : ℚ) ^ 2) ^ r = (a : ℚ) ^ (2 * r) := by rw [← pow_mul]
      rw [h8r, ha4r, ha2r]
      field_simp [pow_ne_zero (2 * r) ha_ne]
    rw [hL_Q0, map_smul, smul_eq_mul]
    -- Show v_2(Λ_{a,1}(Ep^r + a^(-2r) Op^r)) ≥ 0!
    -- Notice Ep ≡ X + cE (mod 2) and Op ≡ X + cO (mod 2), and a^(-2r) ≡ 1 (mod 2)!
    set S_pol : Polynomial ℚ := Ep ^ r + ((a : ℚ)⁻¹ ^ (2 * r)) • Op ^ r
    have hEp_int : ∀ j, v2Ge 0 (Ep.coeff j) := by
      intro j
      dsimp only [Ep]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
      apply v2Ge_add (v2Ge_sub _ _) _
      · split_ifs; exact v2Ge_natCast_zero 2; exact v2Ge_zero 0
      · split_ifs; exact v2Ge_natCast_zero 1; exact v2Ge_zero 0
      · split_ifs; exact v2Ge_intCast_zero cE; exact v2Ge_zero 0
    have hOp_int : ∀ j, v2Ge 0 (Op.coeff j) := by
      intro j
      dsimp only [Op]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
      apply v2Ge_add (v2Ge_sub _ _) _
      · split_ifs; exact v2Ge_natCast_zero 2; exact v2Ge_zero 0
      · split_ifs
        · exact v2Ge_add (v2Ge_natCast_zero a) (v2Ge_natCast_zero 2)
        · exact v2Ge_zero 0
      · split_ifs; exact v2Ge_intCast_zero cO; exact v2Ge_zero 0
    -- Write Ep = (X + C (cE : ℚ)) + 2 • R_E, Op = (X + C (cO : ℚ)) + 2 • R_O, and a^(-2r) - 1 = 2 * u!
    have hEp_mod2 : ∃ RE : Polynomial ℚ, (∀ j, v2Ge 0 (RE.coeff j)) ∧ Ep = (X + C (cE : ℚ)) + (2 : ℚ) • RE := by
      refine ⟨X ^ 2 - X, ?_, ?_⟩
      · intro j; simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        apply v2Ge_sub <;> (split_ifs; exact v2Ge_natCast_zero 1; exact v2Ge_zero 0)
      · apply Polynomial.funext; intro x; simp [Ep]; ring
    have hOp_mod2 : ∃ RO : Polynomial ℚ, (∀ j, v2Ge 0 (RO.coeff j)) ∧ Op = (X + C (cO : ℚ)) + (2 : ℚ) • RO := by
      rcases ha with ⟨t, ht⟩
      refine ⟨X ^ 2 - C ((t : ℚ) + 2) * X, ?_, ?_⟩
      · intro j; simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          mul_ite, mul_one, mul_zero]
        apply v2Ge_sub
        · split_ifs; exact v2Ge_natCast_zero 1; exact v2Ge_zero 0
        · split_ifs
          · exact v2Ge_add (v2Ge_natCast_zero t) (v2Ge_natCast_zero 2)
          · exact v2Ge_zero 0
      · apply Polynomial.funext; intro x; simp [Op, ht]; ring
    -- Binomial helper: (A + 2 • R)^r = A^r + 2 • T with T 2-adically integral!
    have hpow_mod2 : ∀ A R : Polynomial ℚ, (∀ j, v2Ge 0 (A.coeff j)) → (∀ j, v2Ge 0 (R.coeff j)) →
        ∃ T : Polynomial ℚ, (∀ j, v2Ge 0 (T.coeff j)) ∧ (A + (2 : ℚ) • R) ^ r = A ^ r + (2 : ℚ) • T := by
      intro A R hA hR
      rw [add_pow, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      refine ⟨∑ j ∈ Finset.range r,
          ((Nat.choose r j : ℚ) * (2 : ℚ) ^ (r - 1 - j)) • (A ^ j * R ^ (r - j)), ?_, ?_⟩
      · intro k
        rw [← Polynomial.lcoeff_apply, map_sum]
        apply v2Ge_sum; intro j _
        rw [map_smul, smul_eq_mul, Polynomial.lcoeff_apply]
        have hc : v2Ge 0 ((Nat.choose r j : ℚ) * (2 : ℚ) ^ (r - 1 - j)) :=
          v2Ge_mono (by omega : (0 : ℤ) ≤ 0 + ((r - 1 - j : ℕ) : ℤ))
            (v2Ge_mul (v2Ge_natCast_zero _) (v2Ge_two_pow (r - 1 - j)))
        simpa using v2Ge_mul hc (v2Ge_poly_mul (v2Ge_poly_pow hA _) (v2Ge_poly_pow hR _) k)
      · rw [add_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < r := Finset.mem_range.mp hj
        have hsub_eq : r - 1 - j + 1 = r - j := by omega
        rw [smul_smul, smul_pow, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
            show (2 : ℚ) * ((Nat.choose r j : ℚ) * (2 : ℚ) ^ (r - 1 - j)) =
              (Nat.choose r j : ℚ) * (2 : ℚ) ^ (r - j) by
              rw [← hsub_eq, pow_succ']; ring]
        simp only [map_mul, map_pow, map_natCast, map_ofNat]
        ring
    obtain ⟨RE, hRE_int, hEp_eq⟩ := hEp_mod2
    obtain ⟨RO, hRO_int, hOp_eq⟩ := hOp_mod2
    have hlin_int : ∀ c : ℤ, ∀ j, v2Ge 0 ((X + C (c : ℚ)).coeff j) := by
      intro c j; simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      apply v2Ge_add
      · split_ifs; exact v2Ge_natCast_zero 1; exact v2Ge_zero 0
      · split_ifs; exact v2Ge_intCast_zero c; exact v2Ge_zero 0
    obtain ⟨TE, hTE_int, hEpr⟩ := hpow_mod2 (X + C (cE : ℚ)) RE (hlin_int cE) hRE_int
    obtain ⟨TO, hTO_int, hOpr⟩ := hpow_mod2 (X + C (cO : ℚ)) RO (hlin_int cO) hRO_int
    -- Also (a^(-2r) - 1) has v_2 ≥ 1, so (a^(-2r) - 1) • Op^r = 2 • U with U 2-adically integral!
    have hainv_sub : v2Ge 1 ((a : ℚ)⁻¹ ^ (2 * r) - 1) := by
      have hfac : (a : ℚ)⁻¹ ^ (2 * r) - 1 = -(((a : ℚ) ^ (2 * r) - 1) / (a : ℚ) ^ (2 * r)) := by
        rw [inv_pow]; field_simp [pow_ne_zero (2 * r) ha_ne]; ring
      rw [hfac]; apply v2Ge_neg
      have hden_v : padicValRat 2 ((a : ℚ) ^ (2 * r)) = 0 := by
        rw [show (a : ℚ) ^ (2 * r) = ((a ^ (2 * r) : ℕ) : ℚ) by push_cast; rfl]
        exact padicValRat_natCast_odd (Odd.pow ha)
      have hv3 : 3 ≤ padicValInt 2 ((a : ℤ) ^ 2 - 1) := padicValInt_two_ge_three_of_odd_sq_sub_one ha ha3
      right
      rw [padicValRat.div
        (by
          have : (1 : ℚ) < (a : ℚ) ^ (2 * r) := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < a)) (by omega)
          linarith) (pow_ne_zero (2 * r) ha_ne), hden_v, sub_zero]
      have hcast : ((a : ℚ) ^ (2 * r) - 1) = (((a : ℤ) ^ (2 * r) - 1 : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast, padicValRat.of_int, padicValInt_pow_even_sub_one ha ha3 hr]
      omega
    have hhalf_c : v2Ge 0 (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) := by
      rcases hainv_sub with h0 | h1
      · rw [h0, zero_div]; exact v2Ge_zero 0
      · right
        by_cases hne : ((a : ℚ)⁻¹ ^ (2 * r) - 1) = 0
        · rw [hne, zero_div, padicValRat.zero]
        · rw [padicValRat.div hne (by norm_num), show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
              padicValRat.self (by omega)]
          omega
    -- Compare cE and cO mod 2: either cE - cO = 2*q (even) or cE - cO = 2*q + 1 (odd)!
    have hS_v0 : v2Ge 0 (invFunctional ha2 1 S_pol) := by
      have hS_decomp : S_pol = ((X + C (cE : ℚ)) ^ r + (X + C (cO : ℚ)) ^ r) +
          (2 : ℚ) • (TE + TO + (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) • Op ^ r) := by
        dsimp only [S_pol]
        have h1 : ((a : ℚ)⁻¹ ^ (2 * r)) • Op ^ r =
            Op ^ r + (2 : ℚ) • ((((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) • Op ^ r) := by
          rw [smul_smul]
          calc ((a : ℚ)⁻¹ ^ (2 * r)) • Op ^ r
              = ((1 : ℚ) + 2 * (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2)) • Op ^ r := by congr 1; ring
            _ = (1 : ℚ) • Op ^ r + (2 * (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2)) • Op ^ r := add_smul _ _ _
            _ = Op ^ r + (2 * (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2)) • Op ^ r := by rw [one_smul]
        have hEO : Ep ^ r + Op ^ r =
            ((X + C (cE : ℚ)) ^ r + (X + C (cO : ℚ)) ^ r) + (2 : ℚ) • (TE + TO) := by
          rw [hEp_eq, hEpr, hOp_eq, hOpr, smul_add]; abel
        calc Ep ^ r + ((a : ℚ)⁻¹ ^ (2 * r)) • Op ^ r
            = (Ep ^ r + Op ^ r) + (2 : ℚ) • ((((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) • Op ^ r) := by
                rw [h1]; abel
          _ = ((X + C (cE : ℚ)) ^ r + (X + C (cO : ℚ)) ^ r) +
                (2 : ℚ) • (TE + TO + (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) • Op ^ r) := by
                rw [hEO]; simp only [smul_add]; abel
      have h2part_int : ∀ j, v2Ge 0 ((TE + TO + (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) • Op ^ r).coeff j) := by
        intro j
        rw [← Polynomial.lcoeff_apply, map_add, map_add, map_smul, smul_eq_mul,
            Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, Polynomial.lcoeff_apply]
        exact v2Ge_add (v2Ge_add (hTE_int j) (hTO_int j))
          (by simpa using v2Ge_mul hhalf_c (v2Ge_poly_pow hOp_int r j))
      have h2part_v0 : v2Ge 0 (invFunctional ha2 1 ((2 : ℚ) • (TE + TO + (((a : ℚ)⁻¹ ^ (2 * r) - 1) / 2) • Op ^ r))) := by
        rw [map_smul, smul_eq_mul]
        have h2v : padicValRat 2 (2 : ℚ) = 1 := by
          rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; exact padicValRat.self (by omega)
        exact v2Ge_mono (by omega : (0 : ℤ) ≤ 1 + (-1))
          (v2Ge_mul (v2Ge_of_eq h2v) (invFunctional_sub_bernFunctional_v2Ge ha ha3 _ h2part_int).1)
      rw [hS_decomp, map_add]
      apply v2Ge_add _ h2part_v0
      -- Now prove v2Ge 0 (invFunctional ha2 1 ((X + C cE)^r + (X + C cO)^r))!
      rcases Int.even_or_odd (cE - cO) with ⟨q, hq⟩ | ⟨q, hq⟩
      · -- Case 1: cE = cO + 2 * q => (X + cE)^r = (X + cO)^r + 2 • T2 => sum = 2 • ((X + cO)^r + T2)!
        have hcE_eq : (X + C (cE : ℚ)) = (X + C (cO : ℚ)) + (2 : ℚ) • C (q : ℚ) := by
          have : (cE : ℚ) = (cO : ℚ) + 2 * (q : ℚ) := by
            have : cE = cO + 2 * q := by omega
            exact_mod_cast this
          rw [this, map_add, map_mul, Polynomial.smul_eq_C_mul]; simp; ring
        have hCq_int : ∀ j, v2Ge 0 ((C (q : ℚ)).coeff j) := by
          intro j; rw [Polynomial.coeff_C]; split_ifs; exact v2Ge_intCast_zero q; exact v2Ge_zero 0
        obtain ⟨T2, hT2_int, hEq2⟩ := hpow_mod2 (X + C (cO : ℚ)) (C (q : ℚ)) (hlin_int cO) hCq_int
        have hsum_eq : (X + C (cE : ℚ)) ^ r + (X + C (cO : ℚ)) ^ r =
            (2 : ℚ) • ((X + C (cO : ℚ)) ^ r + T2) := by
          have h2s : (2 : ℚ) • ((X + C (cO : ℚ)) ^ r) = (X + C (cO : ℚ)) ^ r + (X + C (cO : ℚ)) ^ r := by
            rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
          rw [hcE_eq, hEq2, smul_add, h2s]; abel
        rw [hsum_eq, map_smul, smul_eq_mul]
        have h2v : padicValRat 2 (2 : ℚ) = 1 := by
          rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; exact padicValRat.self (by omega)
        have hint : ∀ j, v2Ge 0 (((X + C (cO : ℚ)) ^ r + T2).coeff j) := fun j => by
          rw [Polynomial.coeff_add]; exact v2Ge_add (v2Ge_poly_pow (hlin_int cO) r j) (hT2_int j)
        exact v2Ge_mono (by omega : (0 : ℤ) ≤ 1 + (-1))
          (v2Ge_mul (v2Ge_of_eq h2v) (invFunctional_sub_bernFunctional_v2Ge ha ha3 _ hint).1)
      · -- Case 2: cE = (cO + 1) + 2 * q => (X + cE)^r + (X + cO)^r = (P(X + 1) + P(X)) + 2 • T2!
        have hcE_eq : (X + C (cE : ℚ)) = (X + C (cO : ℚ) + 1) + (2 : ℚ) • C (q : ℚ) := by
          have : (cE : ℚ) = (cO : ℚ) + 1 + 2 * (q : ℚ) := by
            have : cE = cO + 1 + 2 * q := by omega
            exact_mod_cast this
          rw [this, map_add, map_add, map_mul, Polynomial.smul_eq_C_mul]; simp; ring
        have hCq_int : ∀ j, v2Ge 0 ((C (q : ℚ)).coeff j) := by
          intro j; rw [Polynomial.coeff_C]; split_ifs; exact v2Ge_intCast_zero q; exact v2Ge_zero 0
        have hlin1_int : ∀ j, v2Ge 0 ((X + C (cO : ℚ) + 1).coeff j) := by
          intro j
          rw [Polynomial.coeff_add]
          exact v2Ge_add (hlin_int cO j) (by rw [Polynomial.coeff_one]; split_ifs; exact v2Ge_natCast_zero 1; exact v2Ge_zero 0)
        obtain ⟨T2, hT2_int, hEq2⟩ := hpow_mod2 (X + C (cO : ℚ) + 1) (C (q : ℚ)) hlin1_int hCq_int
        set P0 : Polynomial ℚ := (X + C (cO : ℚ)) ^ r
        have hcomp_P0 : P0.comp (X + 1) = (X + C (cO : ℚ) + 1) ^ r := by
          dsimp only [P0]
          simp only [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
          congr 1; ring
        have hsum_eq : (X + C (cE : ℚ)) ^ r + (X + C (cO : ℚ)) ^ r =
            (P0.comp (X + 1) + P0) + (2 : ℚ) • T2 := by
          rw [hcE_eq, hEq2, hcomp_P0]; dsimp only [P0]; abel
        rw [hsum_eq, map_add, map_smul, smul_eq_mul]
        have hP0_int : ∀ j, v2Ge 0 (P0.coeff j) := v2Ge_poly_pow (hlin_int cO) r
        have hP0_shift_int : ∀ j, v2Ge 0 ((P0.comp (X + 1) + P0).coeff j) := by
          intro j; rw [Polynomial.coeff_add, hcomp_P0]
          exact v2Ge_add (v2Ge_poly_pow hlin1_int r j) (hP0_int j)
        have hmain_v0 : v2Ge 0 (invFunctional ha2 1 (P0.comp (X + 1) + P0)) := by
          have hsub := (invFunctional_sub_bernFunctional_v2Ge ha ha3 _ hP0_shift_int).2
          have hB := v2Ge_zero_bernFunctional_add_shift P0 hP0_int
          have heq : invFunctional ha2 1 (P0.comp (X + 1) + P0) =
              (invFunctional ha2 1 (P0.comp (X + 1) + P0) - bernFunctional (P0.comp (X + 1) + P0)) +
              bernFunctional (P0.comp (X + 1) + P0) := by ring
          rw [heq]; exact v2Ge_add (v2Ge_mono (by omega) hsub) hB
        have h2v : padicValRat 2 (2 : ℚ) = 1 := by
          rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; exact padicValRat.self (by omega)
        have hT2_v0 : v2Ge 0 (2 * invFunctional ha2 1 T2) :=
          v2Ge_mono (by omega : (0 : ℤ) ≤ 1 + (-1))
            (v2Ge_mul (v2Ge_of_eq h2v) (invFunctional_sub_bernFunctional_v2Ge ha ha3 T2 hT2_int).1)
        exact v2Ge_add hmain_v0 hT2_v0
    -- Multiply by 2^(3r - 1) / a^(2r) (which has exact v_2 = 3r - 1)!
    have hcoeff_v : padicValRat 2 ((2 : ℚ) ^ (3 * r - 1) / (a : ℚ) ^ (2 * r)) = 3 * (r : ℤ) - 1 := by
      have ha_v : padicValRat 2 ((a : ℚ) ^ (2 * r)) = 0 := by
        rw [show (a : ℚ) ^ (2 * r) = ((a ^ (2 * r) : ℕ) : ℚ) by push_cast; rfl]
        exact padicValRat_natCast_odd (Odd.pow ha)
      rw [padicValRat.div (by positivity) (pow_ne_zero (2 * r) ha_ne), padicValRat_two_pow, ha_v, sub_zero]
      omega
    have hres := v2Ge_mul (v2Ge_of_eq hcoeff_v) hS_v0
    simpa only [add_zero] using hres
  -- Now extend from b = 1 to arbitrary odd b via b^2 = 1 + 8*c!
  have hb_main : v2Ge (3 * (k : ℤ) - 1) (mahlerDiff (collatzKL (a : ℚ) ha2 (b : ℚ)) k) := by
    have h8b : (8 : ℤ) ∣ (b ^ 2 - 1) := by
      rcases hb with ⟨t, rfl⟩
      have hfac : (2 * t + 1) ^ 2 - 1 = 4 * t * (t + 1) := by ring
      rw [hfac]
      rcases Int.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨s * (2 * s + 1), by ring⟩
      · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
    obtain ⟨cb, hcb⟩ := h8b
    -- By scaling: f^*(a, b)(m) = (b^2)^m * f^*(a, 1)(m), so:
    -- mahlerDiff (f^*(a,b)) k = ∑_{j=0}^k C(k, j) * (b^2 - 1)^(k - j) * (b^2)^j * mahlerDiff (f^*(a,1)) j!
    have hscale_kl : ∀ m : ℕ, collatzKL (a : ℚ) ha2 (b : ℚ) m =
        ((b : ℚ) ^ 2) ^ m * collatzKL (a : ℚ) ha2 1 m := by
      intro m; unfold collatzKL
      rw [collatzMoment_scale (a : ℚ) ha2 (b : ℚ) (2 * m), pow_mul]; ring
    have hprod_diff : mahlerDiff (collatzKL (a : ℚ) ha2 (b : ℚ)) k =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℚ) * ((b : ℚ) ^ 2 - 1) ^ (k - j) * ((b : ℚ) ^ 2) ^ j *
            mahlerDiff (collatzKL (a : ℚ) ha2 1) j := by
      -- Substitute mahlerDiff_inversion of collatzKL a 1 into mahlerDiff (collatzKL a b) k!
      conv_lhs => unfold mahlerDiff
      have hrew : ∀ m ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * collatzKL (a : ℚ) ha2 (b : ℚ) m =
          ∑ j ∈ Finset.range (k + 1),
            if j ≤ m then (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * ((b : ℚ) ^ 2) ^ m *
              ((Nat.choose m j : ℚ) * mahlerDiff (collatzKL (a : ℚ) ha2 1) j) else 0 := by
        intro m hm
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [hscale_kl m, mahlerDiff_inversion (collatzKL (a : ℚ) ha2 1) m,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun j _ => by ring)
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Finset.sum_filter]
      have hbin : ((b : ℚ) ^ 2 - 1) ^ (k - j) =
          ∑ t ∈ Finset.range (k - j + 1), (-1 : ℚ) ^ (k - j - t) * (Nat.choose (k - j) t : ℚ) * ((b : ℚ) ^ 2) ^ t := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hbin, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂; omega
      · intro t ht; refine ⟨j + t, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        have hch : Nat.choose k m * Nat.choose m j = Nat.choose k j * Nat.choose (k - j) (m - j) :=
          Nat.choose_mul hm.2
        have hchQ : (Nat.choose k m : ℚ) * (Nat.choose m j : ℚ) =
            (Nat.choose k j : ℚ) * (Nat.choose (k - j) (m - j) : ℚ) := by exact_mod_cast hch
        have hsub : k - j - (m - j) = k - m := by omega
        have hpow : ((b : ℚ) ^ 2) ^ m = ((b : ℚ) ^ 2) ^ (m - j) * ((b : ℚ) ^ 2) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hm.2]
        rw [hsub, hpow]
        calc (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (((b : ℚ) ^ 2) ^ (m - j) * ((b : ℚ) ^ 2) ^ j) *
              ((Nat.choose m j : ℚ) * mahlerDiff (collatzKL (a : ℚ) ha2 1) j)
            = (-1 : ℚ) ^ (k - m) * ((Nat.choose k m : ℚ) * (Nat.choose m j : ℚ)) *
                ((b : ℚ) ^ 2) ^ (m - j) * ((b : ℚ) ^ 2) ^ j * mahlerDiff (collatzKL (a : ℚ) ha2 1) j := by ring
          _ = (-1 : ℚ) ^ (k - m) * ((Nat.choose k j : ℚ) * (Nat.choose (k - j) (m - j) : ℚ)) *
                ((b : ℚ) ^ 2) ^ (m - j) * ((b : ℚ) ^ 2) ^ j * mahlerDiff (collatzKL (a : ℚ) ha2 1) j := by rw [hchQ]
          _ = _ := by ring
    rw [hprod_diff]
    apply v2Ge_sum
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hb2_sub : v2Ge (3 * ((k - j : ℕ) : ℤ)) (((b : ℚ) ^ 2 - 1) ^ (k - j)) := by
      have h1 : ((b : ℚ) ^ 2 - 1) ^ (k - j) = (((2 : ℤ) ^ 3 * cb : ℤ) : ℚ) ^ (k - j) := by
        have hQ : (b : ℚ) ^ 2 - 1 = 8 * (cb : ℚ) := by exact_mod_cast hcb
        push_cast; rw [hQ]
      rw [h1, ← Int.cast_pow]
      have hdvd : (2 : ℤ) ^ (3 * (k - j)) ∣ ((2 : ℤ) ^ 3 * cb) ^ (k - j) := by
        rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
      simpa using v2Ge_intCast_of_dvd hdvd
    have hb2_int : v2Ge 0 (((b : ℚ) ^ 2) ^ j) := by
      have : ((b : ℚ) ^ 2) ^ j = (((b ^ 2) ^ j : ℤ) : ℚ) := by push_cast; rfl
      rw [this]; exact v2Ge_intCast_zero _
    cases j with
    | zero =>
      have h0 : mahlerDiff (collatzKL (a : ℚ) ha2 1) 0 = 1 := by simp [mahlerDiff, collatzKL_zero]
      rw [h0, mul_one]
      exact v2Ge_mono (by omega : 3 * (k : ℤ) - 1 ≤ 0 + 3 * ((k - 0 : ℕ) : ℤ) + 0)
        (v2Ge_mul (v2Ge_mul (v2Ge_natCast_zero _) hb2_sub) hb2_int)
    | succ j =>
      have hmj := hb1_case (j + 1) (by omega)
      exact v2Ge_mono (by omega : 3 * (k : ℤ) - 1 ≤ 0 + 3 * ((k - (j + 1) : ℕ) : ℤ) + 0 + (3 * ((j + 1 : ℕ) : ℤ) - 1))
        (v2Ge_mul (v2Ge_mul (v2Ge_mul (v2Ge_natCast_zero _) hb2_sub) hb2_int) hmj)
  refine ⟨hb_main, ?_⟩
  have hnorm := v2Ge_iff_norm_Q2.mp hb_main
  have hpow_eq : (2 : ℝ) ^ (-(3 * (k : ℤ) - 1)) = 2 * (1 / 8 : ℝ) ^ k := by
    have h1 : -(3 * (k : ℤ) - 1) = (1 : ℤ) + (-(3 * (k : ℤ))) := by ring
    rw [h1, zpow_add₀ (by norm_num), zpow_one, zpow_neg, show (3 * (k : ℤ)) = ((3 * k : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num, ← inv_pow, one_div]
  rwa [hpow_eq] at hnorm

/-- Exact valuation of the first Mahler coefficient `a_1(f^*)`:
for EVERY odd `a ≥ 3` and odd `b : ℤ`, `a_1(f^*) ≠ 0` AND `padicValRat 2 (a_1(f^*)) = 2`! -/
theorem mahlerDiff_collatzKL_one_v2 {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) :
    mahlerDiff (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ)) 1 ≠ 0 ∧
    padicValRat 2 (mahlerDiff (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ)) 1) = 2 := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hval : mahlerDiff (collatzKL (a : ℚ) ha2 (b : ℚ)) 1 =
      -((b : ℚ) ^ 2 + (a : ℚ) ^ 2 + 2) / ((a : ℚ) ^ 2 + 2) := by
    unfold mahlerDiff collatzKL
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_zero, mul_one,
      Nat.cast_one, one_mul, collatzMoment_zero, collatzMoment_two]
    have hd : (a : ℚ) ^ 2 + 2 ≠ 0 := by positivity
    field_simp [hd]; ring
  rw [hval]
  have hden_ne : (a : ℚ) ^ 2 + 2 ≠ 0 := by positivity
  have hnum_ne : -((b : ℚ) ^ 2 + (a : ℚ) ^ 2 + 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hden_v : padicValRat 2 ((a : ℚ) ^ 2 + 2) = 0 := by
    have hcast : (a : ℚ) ^ 2 + 2 = (((a : ℤ) ^ 2 + 2 : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact padicValRat_intCast_odd (by rcases ha with ⟨s, rfl⟩; refine ⟨2 * s * s + 2 * s + 1, ?_⟩; push_cast; ring)
  have hnum_v : padicValRat 2 (-((b : ℚ) ^ 2 + (a : ℚ) ^ 2 + 2)) = 2 := by
    rw [padicValRat.neg]
    rcases ha with ⟨s, rfl⟩
    rcases hb with ⟨t, rfl⟩
    have hfac : ((2 * t + 1 : ℤ) : ℚ) ^ 2 + (((2 * s + 1 : ℕ) : ℤ) : ℚ) ^ 2 + 2 =
        4 * (((t * (t + 1) + (s : ℤ) * ((s : ℤ) + 1) + 1 : ℤ) : ℚ)) := by
      push_cast; ring
    have hodd_q : Odd (t * (t + 1) + (s : ℤ) * ((s : ℤ) + 1) + 1) := by
      have h1 : Even (t * (t + 1)) := by
        rcases Int.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (2 * u + 1), by ring⟩
        · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
      have h2 : Even ((s : ℤ) * ((s : ℤ) + 1)) := by
        rcases Nat.even_or_odd s with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨(u : ℤ) * (2 * (u : ℤ) + 1), by push_cast; ring⟩
        · exact ⟨(2 * (u : ℤ) + 1) * ((u : ℤ) + 1), by push_cast; ring⟩
      rcases h1 with ⟨u1, hu1⟩; rcases h2 with ⟨u2, hu2⟩
      exact ⟨u1 + u2, by linarith⟩
    have hq_ne : (((t * (t + 1) + (s : ℤ) * ((s : ℤ) + 1) + 1 : ℤ) : ℚ)) ≠ 0 :=
      Int.cast_ne_zero.mpr (by rcases hodd_q with ⟨u, hu⟩; omega)
    have hcast_eq : ((2 * t + 1 : ℤ) : ℚ) ^ 2 + ((2 * s + 1 : ℕ) : ℚ) ^ 2 + 2 =
        4 * (((t * (t + 1) + (s : ℤ) * ((s : ℤ) + 1) + 1 : ℤ) : ℚ)) := by
      simpa using hfac
    rw [hcast_eq, padicValRat.mul (by norm_num) hq_ne, padicValRat_intCast_odd hodd_q, add_zero,
        show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, padicValRat_two_pow 2]
    rfl
  refine ⟨div_ne_zero hnum_ne hden_ne, ?_⟩
  rw [padicValRat.div hnum_ne hden_ne, hnum_v, hden_v, sub_zero]

/-- **Universal Mod-`32` Kummer Congruence** (ALL odd `a ≥ 3`):
- Euler-removed: `v2Ge 5 (f^*(m) - (1 + (a^2 - 13) * m))` for ALL `m ≥ 0`,
- Raw moments: `v2Ge 5 (2 * μ_{2m}(a, 1) - (1 + (a^2 - 13) * m))` for ALL `m ≥ 3`! -/
theorem collatz_mod32_universal {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) :
    (∀ m : ℕ,
      v2Ge 5 (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) 1 m -
        (1 + ((a : ℚ) ^ 2 - 13) * (m : ℚ)))) ∧
    (∀ m ≥ 3,
      v2Ge 5 (2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) 1 (2 * m) -
        (1 + ((a : ℚ) ^ 2 - 13) * (m : ℚ)))) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have ha1_mod32 : v2Ge 5 (mahlerDiff (collatzKL (a : ℚ) ha2 1) 1 - ((a : ℚ) ^ 2 - 13)) := by
    have h1 : mahlerDiff (collatzKL (a : ℚ) ha2 1) 1 = -((a : ℚ) ^ 2 + 3) / ((a : ℚ) ^ 2 + 2) := by
      unfold mahlerDiff collatzKL
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_zero, mul_one,
        Nat.cast_one, one_mul, collatzMoment_zero, collatzMoment_two]
      have hd : (a : ℚ) ^ 2 + 2 ≠ 0 := by positivity
      field_simp [hd]; ring
    rw [h1]
    have hd : (a : ℚ) ^ 2 + 2 ≠ 0 := by positivity
    have hdiff : -((a : ℚ) ^ 2 + 3) / ((a : ℚ) ^ 2 + 2) - ((a : ℚ) ^ 2 - 13) =
        -(((a : ℚ) ^ 4 - 10 * (a : ℚ) ^ 2 - 23) / ((a : ℚ) ^ 2 + 2)) := by
      field_simp [hd]; ring
    rw [hdiff]; apply v2Ge_neg
    have h32 : (2 : ℤ) ^ 5 ∣ ((a : ℤ) ^ 4 - 10 * (a : ℤ) ^ 2 - 23) := by
      have h8 : (8 : ℤ) ∣ ((a : ℤ) ^ 2 - 1) := by
        rcases ha with ⟨s, rfl⟩
        have hfac : ((2 * s + 1 : ℕ) : ℤ) ^ 2 - 1 = 4 * (s : ℤ) * ((s : ℤ) + 1) := by push_cast; ring
        rw [hfac]
        rcases Nat.even_or_odd s with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨(u : ℤ) * (2 * (u : ℤ) + 1), by push_cast; ring⟩
        · exact ⟨(2 * (u : ℤ) + 1) * ((u : ℤ) + 1), by push_cast; ring⟩
      obtain ⟨t, ht⟩ := h8
      have ha2_eq : (a : ℤ) ^ 2 = 1 + 8 * t := by linarith
      refine ⟨2 * t ^ 2 - 2 * t - 1, ?_⟩
      calc (a : ℤ) ^ 4 - 10 * (a : ℤ) ^ 2 - 23
          = ((a : ℤ) ^ 2) ^ 2 - 10 * (a : ℤ) ^ 2 - 23 := by ring
        _ = (1 + 8 * t) ^ 2 - 10 * (1 + 8 * t) - 23 := by rw [ha2_eq]
        _ = (2 : ℤ) ^ 5 * (2 * t ^ 2 - 2 * t - 1) := by ring
    have hnum_ge : v2Ge 5 ((a : ℚ) ^ 4 - 10 * (a : ℚ) ^ 2 - 23) := by
      have hcast : ((a : ℚ) ^ 4 - 10 * (a : ℚ) ^ 2 - 23) =
          (((a : ℤ) ^ 4 - 10 * (a : ℤ) ^ 2 - 23 : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast]; simpa using v2Ge_intCast_of_dvd h32
    have hden_v : padicValRat 2 ((a : ℚ) ^ 2 + 2) = 0 := by
      have hcast : (a : ℚ) ^ 2 + 2 = (((a : ℤ) ^ 2 + 2 : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast]
      exact padicValRat_intCast_odd (by rcases ha with ⟨s, rfl⟩; refine ⟨2 * s * s + 2 * s + 1, ?_⟩; push_cast; ring)
    by_cases hne : ((a : ℚ) ^ 4 - 10 * (a : ℚ) ^ 2 - 23) = 0
    · rw [hne, zero_div]; exact v2Ge_zero 5
    · right
      rw [padicValRat.div hne hd, hden_v, sub_zero]
      exact hnum_ge.resolve_left hne
  have hkl32 : ∀ m : ℕ,
      v2Ge 5 (collatzKL (a : ℚ) ha2 1 m - (1 + ((a : ℚ) ^ 2 - 13) * (m : ℚ))) := by
    intro m
    rw [mahlerDiff_inversion (collatzKL (a : ℚ) ha2 1) m]
    cases m with
    | zero => simp [mahlerDiff, collatzKL_zero, v2Ge_zero]
    | succ m =>
      have hrange : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Ico 2 (m + 2))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : (Nat.choose (m + 1) 0 : ℚ) * mahlerDiff (collatzKL (a : ℚ) ha2 1) 0 = 1 := by
        simp [mahlerDiff, collatzKL_zero]
      have h1 : (Nat.choose (m + 1) 1 : ℚ) = ((m + 1 : ℕ) : ℚ) := by rw [Nat.choose_one_right]
      rw [h0, h1]
      have hrew : 1 + (((m + 1 : ℕ) : ℚ) * mahlerDiff (collatzKL (a : ℚ) ha2 1) 1 +
          ∑ k ∈ Finset.Ico 2 (m + 2),
            (Nat.choose (m + 1) k : ℚ) * mahlerDiff (collatzKL (a : ℚ) ha2 1) k) -
          (1 + ((a : ℚ) ^ 2 - 13) * ((m + 1 : ℕ) : ℚ)) =
          ((m + 1 : ℕ) : ℚ) * (mahlerDiff (collatzKL (a : ℚ) ha2 1) 1 - ((a : ℚ) ^ 2 - 13)) +
          ∑ k ∈ Finset.Ico 2 (m + 2),
            (Nat.choose (m + 1) k : ℚ) * mahlerDiff (collatzKL (a : ℚ) ha2 1) k := by ring
      rw [hrew]
      apply v2Ge_add
      · simpa using v2Ge_mul (v2Ge_natCast_zero (m + 1)) ha1_mod32
      · apply v2Ge_sum; intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hmk := (mahlerDiff_collatzKL_v2Ge ha ha3 (by decide : Odd (1 : ℤ)) (by omega : 1 ≤ k)).1
        exact v2Ge_mono (by omega : (5 : ℤ) ≤ 0 + (3 * (k : ℤ) - 1))
          (v2Ge_mul (v2Ge_natCast_zero _) hmk)
  refine ⟨hkl32, ?_⟩
  intro m hm
  have hdiff : 2 * collatzMoment (a : ℚ) ha2 1 (2 * m) - (1 + ((a : ℚ) ^ 2 - 13) * (m : ℚ)) =
      (collatzKL (a : ℚ) ha2 1 m - (1 + ((a : ℚ) ^ 2 - 13) * (m : ℚ))) +
        (2 : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 1 (2 * m) := by
    unfold collatzKL; ring
  rw [hdiff]
  apply v2Ge_add (hkl32 m)
  have hmu := (padicValRat_collatzMoment_even ha ha3 (by decide : Odd (1 : ℤ)) (by omega : 1 ≤ m)).2.1
  exact v2Ge_mono (by omega : (5 : ℤ) ≤ ((2 * m : ℕ) : ℤ) + (-1))
    (v2Ge_mul (v2Ge_two_pow (2 * m)) (v2Ge_of_eq hmu))

/-- Exact value of `μ_4(3, 1) = 139 / 97750` (needed for Collatz mod-`256` quadratic law). -/
theorem collatzMoment_four_three :
    collatzMoment 3 (by norm_num) 1 4 = 139 / 97750 := by
  have hrec := collatzMoment_rec 3 (by norm_num) 1 (by omega : 1 ≤ 4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrec
  rw [collatzMoment_zero, collatzMoment_one, collatzMoment_two, collatzMoment_three] at hrec
  have h0 : (Nat.choose 4 0 : ℚ) = 1 := by decide
  have h1 : (Nat.choose 4 1 : ℚ) = 4 := by decide
  have h2 : (Nat.choose 4 2 : ℚ) = 6 := by decide
  have h3 : (Nat.choose 4 3 : ℚ) = 4 := by decide
  rw [h0, h1, h2, h3] at hrec
  norm_num at hrec
  linarith only [hrec]

/-- **Exact Collatz (`a = 3, b = 1`) Mod-`256` Quadratic Law & Mod-`128` Raw Law**:
- For ALL `m ≥ 0`: `v2Ge 8 (f^*(m) - (1 + 76 * m + 16 * m^2))` (`≡ mod 256`!),
- For ALL `m ≥ 4`: `v2Ge 7 (2 * μ_{2m}(3, 1) - (1 + 76 * m + 16 * m^2))` (`≡ mod 128`!)! -/
theorem collatz_three_mod256_quadratic :
    (∀ m : ℕ,
      v2Ge 8 (collatzKL 3 (by norm_num) 1 m - (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2))) ∧
    (∀ m ≥ 4,
      v2Ge 7 (2 * collatzMoment 3 (by norm_num) 1 (2 * m) -
        (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2))) := by
  have ha1 : mahlerDiff (collatzKL 3 (by norm_num) 1) 1 = -12 / 11 := by
    unfold mahlerDiff collatzKL
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_zero, mul_one,
      Nat.cast_one, one_mul, collatzMoment_zero, collatzMoment_two]
    norm_num
  have ha2 : mahlerDiff (collatzKL 3 (by norm_num) 1) 2 = 624672 / 537625 := by
    unfold mahlerDiff collatzKL
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one]
    rw [show (2 * 2 : ℕ) = 4 by decide, collatzMoment_zero, collatzMoment_two, collatzMoment_four_three]
    have h0 : (Nat.choose 2 0 : ℚ) = 1 := by decide
    have h1 : (Nat.choose 2 1 : ℚ) = 2 := by decide
    have h2 : (Nat.choose 2 2 : ℚ) = 1 := by decide
    rw [h0, h1, h2]
    norm_num
  have ha1_mod : v2Ge 8 (mahlerDiff (collatzKL 3 (by norm_num) 1) 1 - 92) := by
    rw [ha1]
    have heq : (-12 / 11 : ℚ) - 92 = -((2 : ℚ) ^ 8 * (4 : ℚ) / 11) := by norm_num
    rw [heq]; apply v2Ge_neg
    right
    rw [padicValRat.div (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
        padicValRat_two_pow 8, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, padicValRat_two_pow 2,
        show (11 : ℚ) = ((11 : ℕ) : ℚ) by norm_num, padicValRat_natCast_odd (⟨5, by norm_num⟩ : Odd 11)]
    omega
  have ha2_mod : v2Ge 8 (mahlerDiff (collatzKL 3 (by norm_num) 1) 2 - 32) := by
    rw [ha2]
    have heq : (624672 / 537625 : ℚ) - 32 = -((2 : ℚ) ^ 8 * (64763 : ℚ) / 537625) := by norm_num
    rw [heq]; apply v2Ge_neg
    right
    rw [padicValRat.div (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
        padicValRat_two_pow 8,
        show (64763 : ℚ) = ((64763 : ℕ) : ℚ) by norm_num, padicValRat_natCast_odd (⟨32381, by norm_num⟩ : Odd 64763),
        show (537625 : ℚ) = ((537625 : ℕ) : ℚ) by norm_num, padicValRat_natCast_odd (⟨268812, by norm_num⟩ : Odd 537625)]
    omega
  have hkl256 : ∀ m : ℕ,
      v2Ge 8 (collatzKL 3 (by norm_num) 1 m - (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2)) := by
    intro m
    rw [mahlerDiff_inversion (collatzKL 3 (by norm_num) 1) m]
    cases m with
    | zero => simp [mahlerDiff, collatzKL_zero, v2Ge_zero]
    | succ m =>
      cases m with
      | zero =>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_self, Nat.cast_one, one_mul, show mahlerDiff (collatzKL 3 (by norm_num) 1) 0 = 1 by
            simp [mahlerDiff, collatzKL_zero]]
        have heq : 1 + mahlerDiff (collatzKL 3 (by norm_num) 1) 1 - (1 + 76 * 1 + 16 * 1 ^ 2) =
            mahlerDiff (collatzKL 3 (by norm_num) 1) 1 - 92 := by ring
        rw [heq]; exact ha1_mod
      | succ m =>
        set n := m + 2
        have hrange : Finset.range (n + 1) = insert 0 (insert 1 (insert 2 (Finset.Ico 3 (n + 1)))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h0 : (Nat.choose n 0 : ℚ) * mahlerDiff (collatzKL 3 (by norm_num) 1) 0 = 1 := by
          simp [mahlerDiff, collatzKL_zero]
        have h1 : (Nat.choose n 1 : ℚ) = (n : ℚ) := by rw [Nat.choose_one_right]
        have h2 : (Nat.choose n 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
          have hc := Nat.choose_two_right n
          have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          have hmul : 2 * Nat.choose n 2 = n * (n - 1) := by rw [hc]; exact Nat.mul_div_cancel' heven
          have hmulQ : 2 * (Nat.choose n 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
            have h1 : 1 ≤ n := by omega
            have hZ : ((2 * Nat.choose n 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hmul
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1] at hZ
            simpa using hZ
          linarith
        rw [h0, h1]
        have hquad : 1 + (n : ℚ) * 92 + (Nat.choose n 2 : ℚ) * 32 = 1 + 76 * (n : ℚ) + 16 * (n : ℚ) ^ 2 := by
          rw [h2]; ring
        have hrew : 1 + ((n : ℚ) * mahlerDiff (collatzKL 3 (by norm_num) 1) 1 +
            ((Nat.choose n 2 : ℚ) * mahlerDiff (collatzKL 3 (by norm_num) 1) 2 +
              ∑ k ∈ Finset.Ico 3 (n + 1),
                (Nat.choose n k : ℚ) * mahlerDiff (collatzKL 3 (by norm_num) 1) k)) -
            (1 + 76 * (n : ℚ) + 16 * (n : ℚ) ^ 2) =
            (n : ℚ) * (mahlerDiff (collatzKL 3 (by norm_num) 1) 1 - 92) +
            (Nat.choose n 2 : ℚ) * (mahlerDiff (collatzKL 3 (by norm_num) 1) 2 - 32) +
            ∑ k ∈ Finset.Ico 3 (n + 1),
              (Nat.choose n k : ℚ) * mahlerDiff (collatzKL 3 (by norm_num) 1) k := by
          linarith only [hquad]
        rw [hrew]
        apply v2Ge_add (v2Ge_add _ _) _
        · simpa using v2Ge_mul (v2Ge_natCast_zero n) ha1_mod
        · simpa using v2Ge_mul (v2Ge_natCast_zero (Nat.choose n 2)) ha2_mod
        · apply v2Ge_sum; intro k hk
          have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hmk := (mahlerDiff_collatzKL_v2Ge (a := 3) (by decide) (by omega)
            (b := 1) (by decide) (by omega : 1 ≤ k)).1
          exact v2Ge_mono (by omega : (8 : ℤ) ≤ 0 + (3 * (k : ℤ) - 1))
            (v2Ge_mul (v2Ge_natCast_zero _) hmk)
  refine ⟨hkl256, ?_⟩
  intro m hm
  have hdiff : 2 * collatzMoment 3 (by norm_num) 1 (2 * m) - (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2) =
      (collatzKL 3 (by norm_num) 1 m - (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2)) +
        (2 : ℚ) ^ (2 * m) * collatzMoment 3 (by norm_num) 1 (2 * m) := by
    unfold collatzKL; ring
  rw [hdiff]
  apply v2Ge_add (v2Ge_mono (by omega) (hkl256 m))
  have hmu := (padicValRat_collatzMoment_even (a := 3) (by decide) (by omega)
    (b := 1) (by decide) (by omega : 1 ≤ m)).2.1
  exact v2Ge_mono (by omega : (7 : ℤ) ≤ ((2 * m : ℕ) : ℤ) + (-1))
    (v2Ge_mul (v2Ge_two_pow (2 * m)) (v2Ge_of_eq hmu))

/-- **Full Exact `2`-Adic Kummer Step Tower (BOTH Euler-Removed AND Raw Moments!)**:
for EVERY odd `a ≥ 3`, EVERY odd `b : ℤ`, and EVERY `r ≥ 1`:
1. **ZERO-threshold Euler-removed exact Kummer law**: for ALL `m ≥ 0`,
   `f^*(m + 2^{r-1}) - f^*(m) ≠ 0` AND `padicValRat 2 (f^*(m + 2^{r-1}) - f^*(m)) = r + 1`!
2. **Exact-threshold raw Kummer law**: for ALL `m` with `2 * m ≥ r + 3`,
   `μ_{2m + 2^r}(a, b) - μ_{2m}(a, b) ≠ 0` AND `padicValRat 2 (μ_{2m + 2^r}(a, b) - μ_{2m}(a, b)) = r`! -/
theorem collatz_kummer_tower {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) {r : ℕ} (hr : 1 ≤ r) :
    (∀ m : ℕ,
      collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (m + 2 ^ (r - 1)) -
        collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) m ≠ 0 ∧
      padicValRat 2
        (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (m + 2 ^ (r - 1)) -
          collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) m) = (r : ℤ) + 1) ∧
    (∀ m : ℕ, r + 3 ≤ 2 * m →
      collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 2 ^ r) -
        collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) ≠ 0 ∧
      padicValRat 2
        (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 2 ^ r) -
          collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) = (r : ℤ)) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  set h := 2 ^ (r - 1)
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  -- Step 1: Vandermonde difference formula for f^*(m + h) - f^*(m)
  have hkl_kummer : ∀ m : ℕ,
      collatzKL (a : ℚ) ha2 (b : ℚ) (m + h) - collatzKL (a : ℚ) ha2 (b : ℚ) m ≠ 0 ∧
      padicValRat 2 (collatzKL (a : ℚ) ha2 (b : ℚ) (m + h) - collatzKL (a : ℚ) ha2 (b : ℚ) m) = (r : ℤ) + 1 := by
    intro m
    set f := collatzKL (a : ℚ) ha2 (b : ℚ)
    have hdiff_sum : f (m + h) - f m =
        (h : ℚ) * mahlerDiff f 1 +
        ∑ k ∈ Finset.Ico 2 (m + h + 1),
          ((Nat.choose (m + h) k : ℚ) - (Nat.choose m k : ℚ)) * mahlerDiff f k := by
      rw [mahlerDiff_inversion f (m + h), mahlerDiff_inversion f m]
      have hpad : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℚ) * mahlerDiff f k =
          ∑ k ∈ Finset.range (m + h + 1), (Nat.choose m k : ℚ) * mahlerDiff f k := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k _ hk_not
        have hgt : m < k := by simp only [Finset.mem_range] at hk_not; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      rw [hpad, ← Finset.sum_sub_distrib]
      have hrange : Finset.range (m + h + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + h + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, sub_self, zero_add, Nat.choose_one_right]
      have h1 : ((m + h : ℕ) : ℚ) * mahlerDiff f 1 - (m : ℚ) * mahlerDiff f 1 = (h : ℚ) * mahlerDiff f 1 := by
        push_cast; ring
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff_sum]
    -- Leading term h * a_1(f) has exact v_2 = (r - 1) + 2 = r + 1!
    have ha1 := mahlerDiff_collatzKL_one_v2 ha ha3 hb
    have hlead_ne : (h : ℚ) * mahlerDiff f 1 ≠ 0 := mul_ne_zero (by positivity) ha1.1
    have hlead_v : padicValRat 2 ((h : ℚ) * mahlerDiff f 1) = (r : ℤ) + 1 := by
      have hh_eq : (h : ℚ) = (2 : ℚ) ^ (r - 1) := by dsimp only [h]; push_cast; rfl
      rw [padicValRat.mul (by positivity) ha1.1, hh_eq, padicValRat_two_pow, ha1.2]
      omega
    -- Every k ≥ 2 term has v_2 ≥ r + 2 via Vandermonde C(m+h, k) - C(m, k) = ∑_{j=1}^k C(m, k-j) C(h, j)!
    have htail : v2Ge ((r : ℤ) + 1 + 1)
        (∑ k ∈ Finset.Ico 2 (m + h + 1),
          ((Nat.choose (m + h) k : ℚ) - (Nat.choose m k : ℚ)) * mahlerDiff f k) := by
      apply v2Ge_sum; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hvand : (Nat.choose (m + h) k : ℚ) - (Nat.choose m k : ℚ) =
          ∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose m (k - j) : ℚ) * (Nat.choose h j : ℚ) := by
        have hN := Nat.add_choose_eq m h k
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => Nat.choose m x * Nat.choose h y) k,
            Finset.sum_range_succ] at hN
        have h0 : Nat.choose m k * Nat.choose h 0 = Nat.choose m k := by simp
        have hflip : ∑ i ∈ Finset.range k, Nat.choose m i * Nat.choose h (k - i) =
            ∑ j ∈ Finset.Ico 1 (k + 1), Nat.choose m (k - j) * Nat.choose h j := by
          refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ he; simp only [Finset.mem_range] at hi₁ hi₂; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; have hlt : i < k := Finset.mem_range.mp hi
            rw [Nat.sub_sub_self (le_of_lt hlt)]
        rw [Nat.sub_self, h0, hflip] at hN
        have hQ : (Nat.choose (m + h) k : ℚ) =
            (∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose m (k - j) : ℚ) * (Nat.choose h j : ℚ)) +
              (Nat.choose m k : ℚ) := by
          exact_mod_cast hN
        linarith
      rw [hvand, Finset.sum_mul]
      apply v2Ge_sum; intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hmk := (mahlerDiff_collatzKL_v2Ge ha ha3 hb (by omega : 1 ≤ k)).1
      by_cases hjh : j ≤ h
      · have habs := choose_v2_top_absorption (n := h) (r := j) hj1 hjh
        have hvh : padicValNat 2 h = r - 1 := padicValNat_two_pow (r - 1)
        have hch_v : padicValRat 2 (Nat.choose h j : ℚ) = (padicValNat 2 (Nat.choose h j) : ℤ) :=
          padicValRat_natCast_eq _
        have hvj_le : padicValNat 2 j ≤ j - 1 := padicValNat_two_le_sub_one hj1
        -- Check (r - 1 - v_2(j)) + (3*k - 1) ≥ r + 2 (true for k ≥ 2, 1 ≤ j ≤ k since v_2(j) ≤ j-1 ≤ k-1!)
        exact v2Ge_mono (by omega : (r : ℤ) + 1 + 1 ≤ 0 + (padicValNat 2 (Nat.choose h j) : ℤ) + (3 * (k : ℤ) - 1))
          (v2Ge_mul (v2Ge_mul (v2Ge_natCast_zero _) (v2Ge_of_eq hch_v)) hmk)
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hjh)]; simp [v2Ge_zero]
    exact v2_add_of_gt hlead_ne hlead_v htail
  refine ⟨hkl_kummer, ?_⟩
  intro m hm
  have h2m_add : 2 * (m + h) = 2 * m + 2 ^ r := by
    dsimp only [h]; rw [mul_add, ← pow_succ', Nat.sub_add_cancel hr]
  have hrel : 2 * (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r) - collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m)) =
      (collatzKL (a : ℚ) ha2 (b : ℚ) (m + h) - collatzKL (a : ℚ) ha2 (b : ℚ) m) +
      ((2 : ℚ) ^ (2 * m + 2 ^ r) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r) -
       (2 : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m)) := by
    unfold collatzKL; rw [h2m_add]; ring
  have hm1 : 1 ≤ m := by omega
  have hmu1 := (padicValRat_collatzMoment_even ha ha3 hb hm1).2.1
  have hmu2 := (padicValRat_collatzMoment_even ha ha3 hb (by omega : 1 ≤ m + h)).2.1
  rw [h2m_add] at hmu2
  have herr : v2Ge ((r : ℤ) + 1 + 1)
      ((2 : ℚ) ^ (2 * m + 2 ^ r) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r) -
       (2 : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m)) := by
    apply v2Ge_sub
    · exact v2Ge_mono (by omega : (r : ℤ) + 1 + 1 ≤ ((2 * m + 2 ^ r : ℕ) : ℤ) + (-1))
        (v2Ge_mul (v2Ge_two_pow (2 * m + 2 ^ r)) (v2Ge_of_eq hmu2))
    · exact v2Ge_mono (by omega : (r : ℤ) + 1 + 1 ≤ ((2 * m : ℕ) : ℤ) + (-1))
        (v2Ge_mul (v2Ge_two_pow (2 * m)) (v2Ge_of_eq hmu1))
  have h2diff := v2_add_of_gt (hkl_kummer m).1 (hkl_kummer m).2 herr
  rw [← hrel] at h2diff
  have hne : collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r) -
      collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) ≠ 0 := right_ne_zero_of_mul h2diff.1
  refine ⟨hne, ?_⟩
  have hv := h2diff.2
  rw [padicValRat.mul (by norm_num) hne, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.self (by omega)] at hv
  omega

/-- **Exact Failure of `2`-Adic Continuity for Raw `2 * μ_{2m}` (Euler Factor Necessity!)**:
for EVERY odd `a ≥ 3`, odd `b : ℤ`, EVERY `m ≥ 1`, and EVERY `r ≥ 2 * m - 1`,
`padicValRat 2 (2 * μ_{2m + 2^r}(a, b) - 2 * μ_{2m}(a, b)) = 2 * m - 1` (CONSTANT — does NOT tend
to `∞` as `2^r → 0` in `ℤ_2`!), and at `m = 0`: `‖(2 * μ_{2^r} - 2 * μ_0 : ℚ_[2])‖ = 1`! -/
theorem raw_even_moment_not_twoAdic_continuous {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) :
    (∀ r ≥ 1,
      ‖(2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * r) -
        2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) 0 : ℚ_[2])‖ = 1) ∧
    (∀ m ≥ 1, ∀ r ≥ 2 * m - 1,
      2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 2 ^ r) -
        2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) ≠ 0 ∧
      padicValRat 2
        (2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 2 ^ r) -
          2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) =
        2 * (m : ℤ) - 1) := by
  set ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  constructor
  · intro r hr
    have hmu := padicValRat_collatzMoment_even ha ha3 hb hr
    have h2mu_ne : 2 * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * r) ≠ 0 := mul_ne_zero (by norm_num) hmu.1
    have h2mu_v : padicValRat 2 (2 * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * r)) = 0 := by
      rw [padicValRat.mul (by norm_num) hmu.1, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
          padicValRat.self (by omega), hmu.2.1]; omega
    simp only [collatzMoment_zero, Rat.cast_one, mul_one]
    have hsub := v2_sub_of_gt h2mu_ne h2mu_v (v2Ge_two_pow 1 |> fun h => by simpa using h)
    have hcast : (2 : ℚ_[2]) * (collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * r) : ℚ_[2]) - 2 =
        ((2 * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * r) - 2 : ℚ) : ℚ_[2]) := by push_cast; rfl
    rw [hcast, Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hsub.1),
        Padic.valuation_ratCast, hsub.2]
    norm_num
  · intro m hm r hr
    have hr1 : 1 ≤ r := by omega
    set h := 2 ^ (r - 1)
    have h2m_add : 2 * (m + h) = 2 * m + 2 ^ r := by
      dsimp only [h]; rw [mul_add, ← pow_succ', Nat.sub_add_cancel hr1]
    have hrel : 2 * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r) -
        2 * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m) =
        -((2 : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m)) +
        ((collatzKL (a : ℚ) ha2 (b : ℚ) (m + h) - collatzKL (a : ℚ) ha2 (b : ℚ) m) +
         (2 : ℚ) ^ (2 * m + 2 ^ r) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r)) := by
      unfold collatzKL; rw [h2m_add]; ring
    rw [hrel]
    have hmu1 := padicValRat_collatzMoment_even ha ha3 hb hm
    have hmh : 1 ≤ m + h := Nat.le_add_right_of_le hm
    have hmu2 := padicValRat_collatzMoment_even ha ha3 hb hmh
    rw [h2m_add] at hmu2
    have hdom_ne : -((2 : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (by positivity) hmu1.1)
    have hdom_v : padicValRat 2 (-((2 : ℚ) ^ (2 * m) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m))) =
        2 * (m : ℤ) - 1 := by
      rw [padicValRat.neg, padicValRat.mul (by positivity) hmu1.1, padicValRat_two_pow, hmu1.2.1]
      omega
    have hkl := (collatz_kummer_tower ha ha3 hb hr1).1 m
    have hpow_ge : 2 * (m : ℤ) ≤ ((2 * m + 2 ^ r : ℕ) : ℤ) - 1 := by
      have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr1
      omega
    have hrest : v2Ge (2 * (m : ℤ) - 1 + 1)
        ((collatzKL (a : ℚ) ha2 (b : ℚ) (m + h) - collatzKL (a : ℚ) ha2 (b : ℚ) m) +
         (2 : ℚ) ^ (2 * m + 2 ^ r) * collatzMoment (a : ℚ) ha2 (b : ℚ) (2 * m + 2 ^ r)) := by
      apply v2Ge_add
      · exact v2Ge_mono (by omega : 2 * (m : ℤ) - 1 + 1 ≤ (r : ℤ) + 1) (v2Ge_of_eq hkl.2)
      · exact v2Ge_mono (by omega : 2 * (m : ℤ) - 1 + 1 ≤ ((2 * m + 2 ^ r : ℕ) : ℤ) + (-1))
          (v2Ge_mul (v2Ge_two_pow (2 * m + 2 ^ r)) (v2Ge_of_eq hmu2.2.1))
    exact v2_add_of_gt hdom_ne hdom_v hrest

/-! ============================================================================
# Part 5: Master Capstone — `collatz_bernoulli_volkenborn_moments_master`
============================================================================ -/

/-- **Master Capstone (`collatz_bernoulli_volkenborn_moments_master`)**:
Complete unconditional synthesis of ALL FOUR pillars of the `2`-adic Collatz–Bernoulli
Volkenborn moment, cumulant, denominator, and Kubota–Leopoldt analyticity theory:

1. **Direct Volkenborn Integral Representation & EGF Functional Equations**:
   `∫_{ℤ_2} (Φ_{a,b}^{-1}(w))^n dμ_{Volk} = μ_n(a, b)`, exact linear recurrence,
   `2 G(t) = G(2t) + e^{-bt/a} G(2t/a)`, `2 H(t) = e^{bt/2} H(2t) + e^{-bt/2} H(2t/a)`,
   and universal `(a^2 - 1)` divisibility of odd cleared-denominator moments.
2. **All 4 Universal `2`-Adic Valuation Laws (`odd a ≥ 3, odd b, m ≥ 1`, `v = v_2(a^2 - 1)`)**:
   - Even raw moments: `v_2(μ_{2m}) = -1`, `‖μ_{2m}‖_2 = 2`.
   - Odd raw moments: `v_2(μ_{2m+1}) = v + v_2(m)`.
   - Centered even moments: `v_2(μ_{2m}^c) = -2m`.
   - Cumulants: `v_2(κ_{2m}) = -2 - v_2(m)` AND `v_2(κ_{2m+1}) = v - 2` (constant!).
3. **Collatz Clausen–von Staudt Denominator Theorem**:
   `Nat.Coprime a |D_n(a)|` ⇒ `0 ≤ v_p(μ_n)` for all `p ∣ a`, and `(p - 1) ∣ n → p ∣ D_n(a)`
   for all odd primes `p ∤ a` (certified `5, 7, 13 ∣ D_{12}(3)`).
4. **`2`-Adic Kubota–Leopoldt `C^ω` Analyticity (Mahler Slope `3`) & Exact Kummer Laws**:
   Unit integral `f^*(m) = 2 ∫_{ℤ_2^×} (Φ_{a,b}^{-1})^{2m} dμ_{Volk}`,
   `v_2(Δ^k f^*(0)) ≥ 3k - 1` (`‖a_k(f^*)‖_2 ≤ 2 · 8^{-k}`), universal mod-`32` law,
   exact Collatz mod-`256` / mod-`128` quadratic law, full exact `2`-adic Kummer tower,
   and exact discontinuity of raw `2 μ_{2m}` proving the Euler factor is essential. -/
theorem collatz_bernoulli_volkenborn_moments_master :
    -- 1. Volkenborn integral bridge & odd (a^2 - 1) divisibility
    (∀ (a : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (b : ℤ) (hb : Odd b) (n : ℕ),
      HasVolkenbornIntegral
        (fun w => (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ^ n)
        (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) n : ℚ_[2])) ∧
    (∀ (a : ℤ) (m : ℕ), 1 ≤ m →
      (a ^ 2 - 1) ∣ (collatzMomentPoly (2 * m + 1)).eval a ∧
      (a ^ 2 - 1) ∣ (collatzCenteredPoly (2 * m + 1)).eval a ∧
      (a ^ 2 - 1) ∣ (collatzCumulantPoly (2 * m + 1)).eval a) ∧
    -- 2. All 4 Universal 2-Adic Valuation Laws (ALL odd a ≥ 3, odd b, m ≥ 1)
    (∀ (a : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 1 ≤ m),
      padicValRat 2 (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) = -1 ∧
      ‖(collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m) : ℚ_[2])‖ = 2 ∧
      padicValRat 2 (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 1)) =
        (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) + (padicValNat 2 m : ℤ) ∧
      padicValRat 2 (collatzCenteredMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) =
        -(2 * (m : ℤ)) ∧
      padicValRat 2 (collatzCumulant (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) =
        -2 - (padicValNat 2 m : ℤ) ∧
      padicValRat 2 (collatzCumulant (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 1)) =
        (padicValInt 2 ((a : ℤ) ^ 2 - 1) : ℤ) - 2) ∧
    -- 3. Collatz Clausen–von Staudt Denominator Theorem
    (∀ (a : ℕ), Odd a → ∀ n ≥ 1, Nat.Coprime a (collatzDenom (a : ℤ) n).natAbs) ∧
    (∀ (a p n : ℕ), Nat.Prime p → p ≠ 2 → ¬(p ∣ a) → (p - 1) ∣ n → (p : ℤ) ∣ collatzDenom (a : ℤ) n) ∧
    ((5 : ℤ) ∣ collatzDenom 3 12 ∧ (7 : ℤ) ∣ collatzDenom 3 12 ∧ (13 : ℤ) ∣ collatzDenom 3 12) ∧
    -- 4. 2-Adic Kubota–Leopoldt C^ω Analyticity (Mahler slope 3), Mod-32, Mod-256, & Kummer Tower
    (∀ (a : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (b : ℤ) (hb : Odd b) (m : ℕ),
      HasVolkenbornIntegral
        (fun w => (2 : ℚ_[2]) * unitInd w *
          (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ^ (2 * m))
        (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) m : ℚ_[2])) ∧
    (∀ (a : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (b : ℤ) (hb : Odd b) (k : ℕ) (hk : 1 ≤ k),
      v2Ge (3 * (k : ℤ) - 1)
        (mahlerDiff (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ)) k) ∧
      ‖(mahlerDiff (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ)) k : ℚ_[2])‖ ≤
        2 * (1 / 8 : ℝ) ^ k) ∧
    (∀ (a : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (m : ℕ), 3 ≤ m →
      v2Ge 5 (2 * collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) 1 (2 * m) -
        (1 + ((a : ℚ) ^ 2 - 13) * (m : ℚ)))) ∧
    (∀ m : ℕ, v2Ge 8 (collatzKL 3 (by norm_num) 1 m - (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2))) ∧
    (∀ m ≥ 4, v2Ge 7 (2 * collatzMoment 3 (by norm_num) 1 (2 * m) -
      (1 + 76 * (m : ℚ) + 16 * (m : ℚ) ^ 2))) ∧
    (∀ (a : ℕ), Odd a → ∀ (ha3 : 3 ≤ a) (b : ℤ), Odd b → ∀ (r : ℕ), 1 ≤ r →
      (∀ m : ℕ,
        padicValRat 2
          (collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (m + 2 ^ (r - 1)) -
            collatzKL (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) m) = (r : ℤ) + 1) ∧
      (∀ m : ℕ, r + 3 ≤ 2 * m →
        padicValRat 2
          (collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m + 2 ^ r) -
            collatzMoment (a : ℚ) (by exact_mod_cast (by omega : 2 ≤ a)) (b : ℚ) (2 * m)) = (r : ℤ))) :=
  ⟨fun _ ha ha3 _ hb n => hasVolkenbornIntegral_affPsi_pow ha ha3 hb n,
   fun a m hm =>
     ⟨sq_sub_one_dvd_cleared_odd_moment a hm,
      sq_sub_one_dvd_cleared_odd_centered a m,
      sq_sub_one_dvd_cleared_odd_cumulant a hm⟩,
   fun _ ha ha3 _ hb _ hm =>
     ⟨(padicValRat_collatzMoment_even ha ha3 hb hm).2.1,
      (padicValRat_collatzMoment_even ha ha3 hb hm).2.2,
      (padicValRat_collatzMoment_odd ha ha3 hb hm).2,
      (padicValRat_collatzCenteredMoment_even ha ha3 hb hm).2,
      (padicValRat_collatzCumulant_even ha ha3 hb hm).2,
      (padicValRat_collatzCumulant_odd ha ha3 hb hm).2⟩,
   fun _ ha _ hn => collatzDenom_coprime_base ha hn,
   fun _ _ _ hp h2 hnd hd => prime_dvd_collatzDenom_of_sub_one_dvd hp h2 hnd hd,
   collatzDenom_twelve_three_primes,
   fun _ ha ha3 _ hb m => hasVolkenbornIntegral_collatzKL ha ha3 hb m,
   fun _ ha ha3 _ hb _ hk => mahlerDiff_collatzKL_v2Ge ha ha3 hb hk,
   fun _ ha ha3 m hm => (collatz_mod32_universal ha ha3).2 m hm,
   collatz_three_mod256_quadratic.1,
   collatz_three_mod256_quadratic.2,
   fun _ ha ha3 _ hb _ hr =>
     ⟨fun m => ((collatz_kummer_tower ha ha3 hb hr).1 m).2,
      fun m hm => ((collatz_kummer_tower ha ha3 hb hr).2 m hm).2⟩⟩

end CollatzBernoulliVolkenbornMoments

end
