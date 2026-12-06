module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Collatz.ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
public import Collatz.UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity
public import Collatz.UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity

/-!
# Phase 25 Pillar 3 Batch 12: Grand Full Adelic Graph Density Theorem (`3x + 1`, All Mersenne Primes, & `5x + 1`) + Exact Prime-by-Prime Adelic Obstructions (`[JH3]` + `[JI3]`++)

## Main Results
1. **§1. Universal `2D` Pure-Translation Commutators & Complete `(ZMod M)^2` / `(ZMod M)^2 × ZMod 5` Transitivity**:
   - `all_odd_prime_2d_commutator_and_transitivity`: For EVERY odd `p`, EVERY `c : ℤ`, and EVERY `M ≥ 1`
     coprime to `2 p`: `τ_1 = T D T⁻¹ D⁻¹` acts as `(u + (2 p)⁻¹, z - 2⁻¹ c)` and `τ_2 = T τ_1 T⁻¹` acts as
     `(u + (2 p²)⁻¹, z - 2⁻¹ c)`, giving the pure HORIZONTAL translation `H = τ_1 τ_2⁻¹ : (u, z) ↦ (u + (p - 1)/(2 p²), z)`
     and pure VERTICAL translation `V = τ_2^p τ_1⁻¹ : (u, z) ↦ (u, z - ((p - 1)/2) c)`. Whenever `Nat.Coprime M (p - 1)`
     and `IsUnit (c : ZMod M)`, `⟨D, R⟩` acts `100%` transitively on `(ZMod M)^2` by head-last reverse words.
   - `five_x_plus_one_3d_commutator_and_transitivity`: For EVERY `M ≥ 1` coprime to `310 = 2 · 5 · 31`,
     `H`, `V^5`, and `V^M` give three independent axis-aligned pure translations on `ZMod M × ZMod M × ZMod 5`,
     yielding `100%` joint reverse-word transitivity with ZERO zero-fiber branch split.
2. **§2. Exact Prime-by-Prime Adelic Obstructions & Unique-`3x + 1` Adelic Completeness**:
   - `mersenne_prime_q_div_p_minus_one_diagonal_lock`: For EVERY `r ≥ 2` (`p := 2^r - 1`), EVERY divisor
     `q ∣ (p - 1)` (`q ≥ 1`), and EVERY `n ∈ B_p(1)`, **`-p · Φ_p(n) ≡ n (mod q)`** permanently on `100%` of `B_p(1)`.
   - `five_x_plus_one_mod31_coset_lock`: For EVERY `n ∈ B_5(1)`, **`31 · Φ_5(n) ∈ -3 · ⟨2⟩_{31}`** modulo `31`
     (permanently trapped in a `5`-element coset out of `31`, missing `26/31` of `ZMod 31`!).
   - `unique_collatz_mersenne_odd_lock_free`: Among ALL Mersenne primes `p = 2^r - 1` (`r ≥ 2`), `p = 3` (`r = 2`)
     is UNIQUE in having zero odd prime divisors of `p - 1`.
3. **§3. Grand Full Adelic Graph Density for ALL Mersenne Primes & Collatz `3x + 1`**:
   - `mersenne_prime_grand_full_adelic_graph_density` (`∀ gcd(M, 2 p (p - 1)) = 1`),
   - `collatz_grand_full_adelic_graph_density` (`∀ gcd(M, 6) = 1`, `100%` of ALL primes `ℓ ≥ 5`!),
   - `collatz_grand_full_adelic_finite_prime_product_density`: for ANY finite list of distinct primes `ℓ ≥ 5`,
     `{(n, Φ_3(n)) : n ∈ B_3(1)}` is dense in **`100%` of the maximal adelic target space
     `Γ_2(Φ_3) × (ℤ_[3] × ℤ_[3]^×) × ∏_{ℓ ≥ 5} (ℤ_[ℓ] × ℤ_[ℓ])`** in actual `ℚ_[ℓ]` / `ℤ_[ℓ]` norms!
4. **§4. `5x + 1` Grand Full Adelic Graph Density**:
   - `five_x_plus_one_grand_full_adelic_graph_density` (`∀ gcd(M, 310) = 1`, ALL zero-fibers `5 ∣ w_5`!),
   - `five_x_plus_one_grand_full_adelic_finite_prime_product_density`: dense in `100%` of
     `Γ_2(Φ_5) × (ℤ_[5] × ℤ_[5]) × ∏_{ℓ ∉ {2, 5, 31}} (ℤ_[ℓ] × ℤ_[ℓ])` in actual `ℚ_[ℓ]` / `ℤ_[ℓ]` norms!
5. **§5. Master Capstone**: `grand_full_adelic_collatz_mersenne_and_five_x_plus_one_master`.
-/

@[expose] public section

namespace GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity

open scoped BigOperators Classical
open TwoAdicBitFlipInvolutionAndLocalization
open ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
open UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity
open UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity

/-!
## §0. Shared Private Arithmetic, `p`-Adic, LTE, Reverse-Word, & CRT Helpers
-/

section SharedHelpers

private theorem affCompStepNat_two_pow_mul_b12 (a k y : ℕ) :
    (affCompStepNat a)^[k] (2 ^ k * y) = y ∧
    affPhiPrefixNat a k (2 ^ k * y) = 0 := by
  induction k with
  | zero => simp [affPhiPrefixNat]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by rw [pow_succ']; ring
    have hev : (2 ^ (k + 1) * y) % 2 = 0 := by rw [hpow]; omega
    have hstep : affCompStepNat a (2 ^ (k + 1) * y) = 2 ^ k * y := by
      unfold affCompStepNat; simp only [hev, ↓reduceIte]; rw [hpow]; omega
    constructor
    · rw [Function.iterate_succ_apply, hstep]; exact ih.1
    · rw [affPhiPrefixNat, hstep]; simp only [hev, ↓reduceIte, zero_add, ih.2, mul_zero]

private theorem two_dvd_natCast_b12 (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h1 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ ‖((n : ℤ) : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).symm
  rw [h1, PadicInt.norm_int_lt_one_iff_dvd]
  omega

private theorem affStep2_nat_eq_b12 {a : ℕ} (ha : Odd (a : ℤ)) (n : ℕ) :
    affStep2 (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  by_cases hev : n % 2 = 0
  · have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b12 n).mpr hev
    have h2eq := affStep2_even ha (by decide : Odd (1 : ℤ)) hdvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : n = 2 * (n / 2) := by omega
    exact_mod_cast hnat
  · have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b12 n).mp hd)
    have h2eq := affStep2_odd ha (by decide : Odd (1 : ℤ)) hndvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : a * n + 1 = 2 * ((a * n + 1) / 2) := by
      have hn1 : n % 2 = 1 := by omega
      have hmul : (a * n) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hn1]
      omega
    have hcast : (((a * n + 1 : ℕ) : ℤ_[2])) = 2 * ((((a * n + 1) / 2 : ℕ) : ℤ_[2])) := by
      exact_mod_cast hnat
    push_cast at hcast; exact hcast

private theorem affPhi_step_nat_b12 (a : ℕ) (ha : Odd (a : ℤ)) (hb : Odd (1 : ℤ)) (n : ℕ) :
    affPhi (a : ℤ) 1 ha hb (n : ℤ_[2]) =
      (if n % 2 = 0 then 0 else 1) + 2 * affPhi (a : ℤ) 1 ha hb ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have hstep_eq := affStep2_nat_eq_b12 ha n
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte, zero_add]
    have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b12 n).mpr hev
    rw [affPhi_step_even ha hb hdvd, hstep_eq]
  · simp only [hev, ↓reduceIte]
    have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b12 n).mp hd)
    rw [affPhi_step_odd ha hb hndvd, hstep_eq]

private theorem affPhi_nat_unroll_b12 {a : ℕ} (ha : Odd (a : ℤ)) (k n : ℕ) :
    affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) =
      (affPhiPrefixNat a k n : ℤ_[2]) +
        (2 : ℤ_[2]) ^ k *
          affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (((affCompStepNat a)^[k] n : ℕ) : ℤ_[2]) := by
  have hb1 : Odd (1 : ℤ) := by decide
  induction k generalizing n with
  | zero => simp [affPhiPrefixNat]
  | succ k ih =>
    have h1 := affPhi_step_nat_b12 a ha hb1 n
    have h2 := ih (affCompStepNat a n)
    rw [Function.iterate_succ_apply, affPhiPrefixNat]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add] at h1 ⊢
      rw [h1, h2]; push_cast; rw [pow_succ']; ring
    · simp only [hev, ↓reduceIte] at h1 ⊢
      rw [h1, h2]; push_cast; rw [pow_succ']; ring

private theorem nat_modEq_cancel_mul_left_b12 {c x y m : ℕ} (hc : 0 < c)
    (h : c * x ≡ c * y [MOD c * m]) : x ≡ y [MOD m] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left hc h

private theorem mersenne_ge_three_b12 {r : ℕ} (hr : 2 ≤ r) : 3 ≤ 2 ^ r - 1 := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  omega

private theorem mersenne_odd_b12 {r : ℕ} (hr : 2 ≤ r) : Odd ((2 ^ r - 1 : ℕ) : ℤ) := by
  have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
  refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
  omega

private theorem two_pow_lt_mersenne_b12 {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    2 ^ j < 2 ^ r - 1 := by
  have h1 : 2 ^ j ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h3 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private def mersenneSubgroupPred12 (r L : ℕ) (z : ZMod ((2 ^ r - 1) ^ L)) : Prop :=
  ∃ j < r, z.val % (2 ^ r - 1) = 2 ^ j

private theorem not_dvd_factorial_lt_b12 {p m : ℕ} (hp : Nat.Prime p) (hm : m < p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero =>
    intro hd0; rw [Nat.factorial_zero] at hd0
    exact absurd (Nat.le_of_dvd (by decide) hd0) (by have := hp.two_le; omega)
  | succ m ih =>
    intro hd
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hd1 | hd2
    · exact absurd (Nat.le_of_dvd (by omega) hd1) (by omega)
    · exact ih (by omega) hd2

private theorem prime_dvd_choose_b12 {p j : ℕ} (hp : Nat.Prime p) (hj1 : 1 ≤ j) (hjp : j < p) :
    p ∣ p.choose j := by
  have hmul : p.choose j * j.factorial * (p - j).factorial = p.factorial :=
    Nat.choose_mul_factorial_mul_factorial (le_of_lt hjp)
  have hp_fac : p ∣ p.factorial := Nat.dvd_factorial hp.pos (le_refl p)
  rw [← hmul] at hp_fac
  rcases hp.dvd_mul.mp hp_fac with hd1 | hd2
  · rcases hp.dvd_mul.mp hd1 with hch | hfj
    · exact hch
    · exact absurd hfj (not_dvd_factorial_lt_b12 hp hjp)
  · exact absurd hd2 (not_dvd_factorial_lt_b12 hp (by omega))

private theorem odd_prime_lte_step_b12 {p m u : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) (hnd : ¬ p ∣ u) :
    ∃ v : ℕ, ¬ p ∣ v ∧ (1 + p ^ m * u) ^ p = 1 + p ^ (m + 1) * v := by
  have hbin : (1 + p ^ m * u) ^ p = ∑ j ∈ Finset.range (p + 1), (p ^ m * u) ^ j * (p.choose j) := by
    have h := add_pow (p ^ m * u) 1 p
    rw [add_comm] at h; simpa using h
  have hsplit1 : ∑ j ∈ Finset.range (p + 1), (p ^ m * u) ^ j * p.choose j =
      (p ^ m * u) ^ 0 * p.choose 0 +
        ∑ j ∈ Finset.range p, (p ^ m * u) ^ (j + 1) * p.choose (j + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have hsplit2 : ∑ j ∈ Finset.range p, (p ^ m * u) ^ (j + 1) * p.choose (j + 1) =
      (p ^ m * u) ^ 1 * p.choose 1 +
        ∑ j ∈ Finset.range (p - 1), (p ^ m * u) ^ (j + 2) * p.choose (j + 2) := by
    have h := Finset.sum_range_succ' (fun j => (p ^ m * u) ^ (j + 1) * p.choose (j + 1)) (p - 1)
    rw [show p - 1 + 1 = p by omega] at h
    rw [h, add_comm]
  have htail_dvd : p ^ (m + 2) ∣ ∑ j ∈ Finset.range (p - 1), (p ^ m * u) ^ (j + 2) * p.choose (j + 2) := by
    apply Finset.dvd_sum
    intro j hj
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    rw [mul_pow, ← pow_mul]
    by_cases hlast : j + 2 = p
    · have hexp : m + 2 ≤ m * (j + 2) := by rw [hlast]; nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _) _
    · have hch : p ∣ p.choose (j + 2) := prime_dvd_choose_b12 hp (by omega) (by omega)
      have hexp : m + 1 ≤ m * (j + 2) := by nlinarith
      have h1 : p ^ (m + 1) ∣ p ^ (m * (j + 2)) := pow_dvd_pow p hexp
      have h2 : p ^ (m + 1) * p ∣ (p ^ (m * (j + 2)) * u ^ (j + 2)) * p.choose (j + 2) :=
        mul_dvd_mul (dvd_mul_of_dvd_left h1 _) hch
      rwa [← pow_succ] at h2
  rcases htail_dvd with ⟨w, hw⟩
  refine ⟨u + p * w, ?_, ?_⟩
  · intro hdiv
    have hsub : p ∣ u := by
      rcases hdiv with ⟨q, hq⟩
      exact ⟨q - w, by
        have h1 : p * w ≤ p * q := by omega
        have h2 : w ≤ q := Nat.le_of_mul_le_mul_left h1 hp.pos
        rw [Nat.mul_sub_left_distrib]; omega⟩
    exact hnd hsub
  · rw [hbin, hsplit1, hsplit2, hw]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
    rw [show p ^ (m + 2) = p ^ (m + 1) * p by rw [pow_succ],
        show p ^ (m + 1) = p ^ m * p by rw [pow_succ]]
    ring

private theorem odd_prime_lte_b12 {p m u : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) (hnd : ¬ p ∣ u) (k : ℕ) :
    ∃ v : ℕ, ¬ p ∣ v ∧ (1 + p ^ m * u) ^ (p ^ k) = 1 + p ^ (m + k) * v := by
  induction k with
  | zero => exact ⟨u, hnd, by simp⟩
  | succ k ih =>
    rcases ih with ⟨vk, hnd_vk, hvk⟩
    obtain ⟨v', hnd_v', hv'⟩ := odd_prime_lte_step_b12 hp hp3 (by omega : 1 ≤ m + k) hnd_vk
    refine ⟨v', hnd_v', ?_⟩
    rw [pow_succ, pow_mul, hvk, hv', show m + (k + 1) = m + k + 1 by omega]

private theorem odd_prime_pow_E_lte_b12 {p u E : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hnd : ¬ p ∣ u) (hE : 1 ≤ E) :
    ∃ v : ℕ, ¬ p ∣ v ∧ (1 + p * u) ^ E = 1 + p ^ (E.factorization p + 1) * v := by
  set e : ℕ := E.factorization p
  have hpe_dvd : p ^ e ∣ E := Nat.ordProj_dvd E p
  set E' : ℕ := E / p ^ e
  have hE_eq : p ^ e * E' = E := Nat.mul_div_cancel' hpe_dvd
  have hnd_E' : ¬ p ∣ E' := by
    intro hpE'
    rcases hpE' with ⟨w, hw⟩
    have hsucc : p ^ (e + 1) ∣ E := ⟨w, by rw [← hE_eq, hw, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hsucc
    omega
  have hE'1 : 1 ≤ E' := by
    by_contra h0
    have hE'0 : E' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hE'0, mul_zero] at hE_eq; omega
  obtain ⟨v1, hnd_v1, hv1⟩ := odd_prime_lte_b12 hp hp3 (by decide : 1 ≤ 1) hnd e
  rw [pow_one, show 1 + e = e + 1 by omega] at hv1
  have hbin : (1 + p ^ (e + 1) * v1) ^ E' =
      ∑ j ∈ Finset.range (E' + 1), (p ^ (e + 1) * v1) ^ j * E'.choose j := by
    have h := add_pow (p ^ (e + 1) * v1) 1 E'
    rw [add_comm] at h; simpa using h
  have hsplit1 : ∑ j ∈ Finset.range (E' + 1), (p ^ (e + 1) * v1) ^ j * E'.choose j =
      (p ^ (e + 1) * v1) ^ 0 * E'.choose 0 +
        ∑ j ∈ Finset.range E', (p ^ (e + 1) * v1) ^ (j + 1) * E'.choose (j + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have hsplit2 : ∑ j ∈ Finset.range E', (p ^ (e + 1) * v1) ^ (j + 1) * E'.choose (j + 1) =
      (p ^ (e + 1) * v1) ^ 1 * E'.choose 1 +
        ∑ j ∈ Finset.range (E' - 1), (p ^ (e + 1) * v1) ^ (j + 2) * E'.choose (j + 2) := by
    have h := Finset.sum_range_succ' (fun j => (p ^ (e + 1) * v1) ^ (j + 1) * E'.choose (j + 1)) (E' - 1)
    rw [show E' - 1 + 1 = E' by omega] at h
    rw [h, add_comm]
  have htail_dvd : p ^ (e + 2) ∣
      ∑ j ∈ Finset.range (E' - 1), (p ^ (e + 1) * v1) ^ (j + 2) * E'.choose (j + 2) := by
    apply Finset.dvd_sum
    intro j _
    rw [mul_pow, ← pow_mul]
    have hexp : e + 2 ≤ (e + 1) * (j + 2) := by nlinarith
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _) _
  rcases htail_dvd with ⟨w, hw⟩
  refine ⟨v1 * E' + p * w, ?_, ?_⟩
  · intro hdiv
    have hsub : p ∣ v1 * E' := by
      rcases hdiv with ⟨q, hq⟩
      exact ⟨q - w, by
        have h1 : p * w ≤ p * q := by omega
        have h2 : w ≤ q := Nat.le_of_mul_le_mul_left h1 hp.pos
        rw [Nat.mul_sub_left_distrib]; omega⟩
    rcases hp.dvd_mul.mp hsub with h1 | h2
    · exact hnd_v1 h1
    · exact hnd_E' h2
  · rw [← hE_eq, pow_mul, hv1, hbin, hsplit1, hsplit2, hw]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
    rw [show p ^ (e + 2) = p ^ (e + 1) * p by rw [pow_succ]]
    ring

private theorem odd_prime_pow_E_sylow_surj_b12 {p u E : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hnd : ¬ p ∣ u) (hE : 1 ≤ E) (N : ℕ) :
    let e : ℕ := E.factorization p
    let B : ℕ := (1 + p * u) ^ E
    orderOf (B : ZMod (p ^ (e + 1 + N))) = p ^ N ∧
    ∀ y : ℕ, y % p ^ (e + 1) = 1 →
      ∃ q < p ^ N, B ^ q ≡ y [MOD p ^ (e + 1 + N)] := by
  dsimp only
  set e : ℕ := E.factorization p
  set B : ℕ := (1 + p * u) ^ E
  set M : ℕ := p ^ (e + 1 + N)
  have hM_pos : 0 < M := Nat.pow_pos hp.pos
  have : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
  obtain ⟨v0, hnd_v0, hB_eq⟩ := odd_prime_pow_E_lte_b12 hp hp3 hnd hE
  change B = 1 + p ^ (e + 1) * v0 at hB_eq
  have hord : orderOf (B : ZMod M) = p ^ N := by
    obtain ⟨vN, _, hvN⟩ := odd_prime_lte_b12 hp hp3 (by omega : 1 ≤ e + 1) hnd_v0 N
    have hpow1 : (B : ZMod M) ^ (p ^ N) = 1 := by
      have hmod : B ^ (p ^ N) ≡ 1 [MOD M] := by
        rw [hB_eq, hvN, Nat.ModEq, Nat.add_mul_mod_self_left]
      have hcast := (ZMod.natCast_eq_natCast_iff (B ^ (p ^ N)) 1 M).mpr hmod
      simpa only [Nat.cast_pow, Nat.cast_one] using hcast
    have hdvd : orderOf (B : ZMod M) ∣ p ^ N := orderOf_dvd_of_pow_eq_one hpow1
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, hj_le, hord_j⟩
    by_cases hlt : j < N
    · exfalso
      obtain ⟨vj, hnd_vj, hvj⟩ := odd_prime_lte_b12 hp hp3 (by omega : 1 ≤ e + 1) hnd_v0 j
      have hpow_j : (B : ZMod M) ^ (p ^ j) = 1 := by rw [← hord_j]; exact pow_orderOf_eq_one _
      have hmod_j : B ^ (p ^ j) ≡ 1 [MOD M] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa only [Nat.cast_pow, Nat.cast_one] using hpow_j
      rw [hB_eq, hvj] at hmod_j
      have hM_dvd : M ∣ p ^ (e + 1 + j) * vj := by
        have hsub := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp hmod_j.symm
        simpa using hsub
      have hsplit : M = p ^ (e + 1 + j) * p ^ (N - j) := by
        dsimp only [M]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hM_dvd
      have hp_dvd_vj : p ^ (N - j) ∣ vj := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hM_dvd
      exact hnd_vj (dvd_trans (dvd_pow_self p (by omega)) hp_dvd_vj)
    · have hj_eq : j = N := by omega
      rw [hord_j, hj_eq]
  refine ⟨hord, ?_⟩
  intro y hy
  have hB_mod : ∀ q : ℕ, B ^ q % p ^ (e + 1) = 1 := by
    intro q
    have h1 : B % p ^ (e + 1) = 1 := by
      rw [hB_eq, Nat.add_mul_mod_self_left]
      have hgt1 : 1 < p ^ (e + 1) := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      exact Nat.mod_eq_of_lt hgt1
    induction q with
    | zero =>
      have hgt1 : 1 < p ^ (e + 1) := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      simp [Nat.mod_eq_of_lt hgt1]
    | succ q ih =>
      rw [pow_succ, Nat.mul_mod, ih, h1, one_mul]
      have hgt1 : 1 < p ^ (e + 1) := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      exact Nat.mod_eq_of_lt hgt1
  set S : Finset ℕ := (Finset.range M).filter (fun z => z % p ^ (e + 1) = 1)
  have hS_card : S.card = p ^ N := by
    have hM_split : M = p ^ N * p ^ (e + 1) := by dsimp only [M]; rw [← pow_add]; congr 1; omega
    set g : ℕ → ℕ := fun k => 1 + p ^ (e + 1) * k
    have hS_eq : S = (Finset.range (p ^ N)).image g := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hz_lt, hz_mod⟩
        have hz_div : z = p ^ (e + 1) * (z / p ^ (e + 1)) + 1 := by
          have := Nat.div_add_mod z (p ^ (e + 1)); omega
        refine ⟨z / p ^ (e + 1), ?_, ?_⟩
        · have hlt' : z < p ^ (e + 1) * p ^ N := by rw [mul_comm, ← hM_split]; exact hz_lt
          exact Nat.div_lt_of_lt_mul hlt'
        · dsimp only [g]; omega
      · rintro ⟨k, hk_lt, rfl⟩
        dsimp only [g]
        have hgt1 : 1 < p ^ (e + 1) := by
          calc 1 < p := hp.one_lt
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        refine ⟨?_, ?_⟩
        · rw [hM_split]
          have h1 : k + 1 ≤ p ^ N := hk_lt
          have h2 : (k + 1) * p ^ (e + 1) ≤ p ^ N * p ^ (e + 1) := Nat.mul_le_mul_right _ h1
          have h3 : 1 + p ^ (e + 1) * k < (k + 1) * p ^ (e + 1) := by
            rw [add_mul, one_mul, mul_comm k]; omega
          omega
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgt1]
    have hg_inj : Set.InjOn g (Finset.range (p ^ N) : Set ℕ) := by
      intro k1 _ k2 _ hgk
      dsimp only [g] at hgk
      have hpe_pos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
      have hmul : p ^ (e + 1) * k1 = p ^ (e + 1) * k2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hpe_pos hmul
    rw [hS_eq, Finset.card_image_of_injOn hg_inj, Finset.card_range]
  have hcopB : Nat.Coprime B M := by
    have hndB : ¬ p ∣ B := by
      intro hpB
      have h1 : B % p = 0 := Nat.mod_eq_zero_of_dvd hpB
      rw [hB_eq, show p ^ (e + 1) = p * p ^ e by rw [pow_succ'], mul_assoc,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt] at h1
      omega
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndB).symm.pow_right (e + 1 + N)
  have huB : IsUnit (B : ZMod M) := (ZMod.isUnit_iff_coprime B M).mpr hcopB
  have hf_inj : Set.InjOn (fun q => B ^ q % M) (Finset.range (p ^ N) : Set ℕ) := by
    intro q1 hq1 q2 hq2 hmod
    simp only [Finset.mem_coe, Finset.mem_range] at hq1 hq2
    have heqZ : (B : ZMod M) ^ q1 = (B : ZMod M) ^ q2 := by
      have hc := (ZMod.natCast_eq_natCast_iff (B ^ q1) (B ^ q2) M).mpr hmod
      simpa only [Nat.cast_pow] using hc
    rcases lt_trichotomy q1 q2 with hlt | heq | hgt
    · exfalso
      have hpow : (B : ZMod M) ^ (q2 - q1) = 1 := by
        apply (huB.pow q1).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heqZ]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · exact heq
    · exfalso
      have hpow : (B : ZMod M) ^ (q1 - q2) = 1 := by
        apply (huB.pow q2).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), heqZ]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have himg_eq : (Finset.range (p ^ N)).image (fun q => B ^ q % M) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos hp.pos), ?_⟩
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : e + 1 ≤ e + 1 + N))]
      exact hB_mod q
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_range, hS_card]
  have hy_mem : y % M ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos hp.pos), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : e + 1 ≤ e + 1 + N))]
    exact hy
  rw [← himg_eq] at hy_mem
  rcases Finset.mem_image.mp hy_mem with ⟨q, hq, hq_eq⟩
  exact ⟨q, Finset.mem_range.mp hq, hq_eq⟩

private theorem orderOf_unit_zmod_pos_b12 {a M : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime a M) :
    1 ≤ orderOf (a : ZMod M) := by
  have : NeZero M := ⟨by omega⟩
  rcases (ZMod.isUnit_iff_coprime a M).mpr hcop with ⟨u, hu⟩
  have hpos : 0 < orderOf u := orderOf_pos u
  have hpow1 : (a : ZMod M) ^ orderOf u = 1 := by
    rw [← hu]
    have h1 : u ^ orderOf u = 1 := pow_orderOf_eq_one u
    have h2 := congrArg (Units.val : (ZMod M)ˣ → ZMod M) h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    exact h2
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u, hpos, hpow1⟩)

private theorem padicInt_norm_sub_le_of_mod_b12 {p : ℕ} [Fact (Nat.Prime p)]
    {k : ℕ} {A : ℤ} {z : ℤ_[p]} (hdvd : (p : ℤ) ^ k ∣ (A - (z.appr k : ℤ))) :
    ‖(A : ℤ_[p]) - z‖ ≤ (1 / (p : ℝ)) ^ k := by
  have hp_appr : ((p : ℤ_[p]) ^ k) ∣ (z - (z.appr k : ℤ_[p])) := by
    have hmem := PadicInt.appr_spec k z
    rw [Ideal.mem_span_singleton] at hmem
    simpa using hmem
  have hp_A : ((p : ℤ_[p]) ^ k) ∣ ((A : ℤ_[p]) - (z.appr k : ℤ_[p])) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(q : ℤ_[p]), ?_⟩
    have hc := congrArg (Int.cast : ℤ → ℤ_[p]) hq
    push_cast at hc; exact hc
  have hp_tot : ((p : ℤ_[p]) ^ k) ∣ ((A : ℤ_[p]) - z) := by
    have hrew : (A : ℤ_[p]) - z =
        ((A : ℤ_[p]) - (z.appr k : ℤ_[p])) - (z - (z.appr k : ℤ_[p])) := by ring
    rw [hrew]; exact dvd_sub hp_A hp_appr
  rcases hp_tot with ⟨q, hq⟩
  rw [hq, norm_mul, norm_pow]
  have hpn : ‖(p : ℤ_[p])‖ = 1 / (p : ℝ) := by rw [PadicInt.norm_p, one_div]
  rw [hpn]
  calc (1 / (p : ℝ)) ^ k * ‖q‖ ≤ (1 / (p : ℝ)) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
    _ = (1 / (p : ℝ)) ^ k := mul_one _

private theorem padicInt_norm_natCast_sub_le_of_mod_b12 {p : ℕ} [Fact (Nat.Prime p)]
    {k n : ℕ} {z : ℤ_[p]} (hmod : n % p ^ k = z.appr k % p ^ k) :
    ‖(n : ℤ_[p]) - z‖ ≤ (1 / (p : ℝ)) ^ k := by
  have hdvd : (p : ℤ) ^ k ∣ ((n : ℤ) - (z.appr k : ℤ)) := by
    have h1 : ((n : ℤ) - (z.appr k : ℤ)) % ((p ^ k : ℕ) : ℤ) = 0 := by
      have hn : ((n : ℤ) % ((p ^ k : ℕ) : ℤ)) = ((z.appr k : ℤ) % ((p ^ k : ℕ) : ℤ)) := by
        exact_mod_cast hmod
      rw [Int.sub_emod, hn, sub_self, Int.zero_emod]
    have hd := Int.dvd_of_emod_eq_zero h1
    simpa using hd
  simpa using padicInt_norm_sub_le_of_mod_b12 (p := p) hdvd

private theorem revWord_append_b12 (p : ℕ) (w1 w2 : List Bool) :
    revWordRCount (w1 ++ w2) = revWordRCount w1 + revWordRCount w2 ∧
    revWordConst p (w1 ++ w2) =
      2 ^ w1.length * revWordConst p w2 + p ^ revWordRCount w2 * revWordConst p w1 ∧
    revWordPhi (w1 ++ w2) = revWordPhi w1 + 2 ^ w1.length * revWordPhi w2 := by
  induction w1 with
  | nil => simp [revWordRCount, revWordConst, revWordPhi]
  | cons b w1 ih =>
    obtain ⟨hR, hC, hP⟩ := ih
    cases b
    · simp only [List.cons_append, List.length_cons, revWordRCount, revWordConst, revWordPhi, hR, hC, hP,
        pow_succ']
      refine ⟨trivial, by ring, by ring⟩
    · simp only [List.cons_append, List.length_cons, revWordRCount, revWordConst, revWordPhi, hR, hC, hP,
        pow_succ', pow_add]
      refine ⟨by omega, by ring, by ring⟩

private theorem revWord_replicate_false_b12 (p k : ℕ) :
    revWordRCount (List.replicate k false) = 0 ∧
    revWordConst p (List.replicate k false) = 0 ∧
    revWordPhi (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [revWordRCount, revWordConst, revWordPhi]
  | succ k ih =>
    simp [List.replicate_succ, revWordRCount, revWordConst, revWordPhi, ih.1, ih.2.1, ih.2.2]

private theorem revWord_fixed_compose_b12 {p y0 y1 y2 : ℕ} {w1 w2 : List Bool}
    (h2 : p ^ revWordRCount w2 * y1 = 2 ^ w2.length * y0 - revWordConst p w2)
    (h2_le : revWordConst p w2 ≤ 2 ^ w2.length * y0)
    (h1 : p ^ revWordRCount w1 * y2 = 2 ^ w1.length * y1 - revWordConst p w1)
    (h1_le : revWordConst p w1 ≤ 2 ^ w1.length * y1) :
    revWordConst p (w1 ++ w2) ≤ 2 ^ (w1 ++ w2).length * y0 ∧
    p ^ revWordRCount (w1 ++ w2) * y2 = 2 ^ (w1 ++ w2).length * y0 - revWordConst p (w1 ++ w2) := by
  obtain ⟨hR, hC, _⟩ := revWord_append_b12 p w1 w2
  rw [List.length_append, hR, hC]
  have h2' : p ^ revWordRCount w2 * y1 + revWordConst p w2 = 2 ^ w2.length * y0 := by omega
  have h1' : p ^ revWordRCount w1 * y2 + revWordConst p w1 = 2 ^ w1.length * y1 := by omega
  have htot : p ^ (revWordRCount w1 + revWordRCount w2) * y2 +
      (2 ^ w1.length * revWordConst p w2 + p ^ revWordRCount w2 * revWordConst p w1) =
      2 ^ (w1.length + w2.length) * y0 := by
    rw [pow_add, pow_add]
    calc p ^ revWordRCount w1 * p ^ revWordRCount w2 * y2 +
          (2 ^ w1.length * revWordConst p w2 + p ^ revWordRCount w2 * revWordConst p w1)
        = p ^ revWordRCount w2 * (p ^ revWordRCount w1 * y2 + revWordConst p w1) +
            2 ^ w1.length * revWordConst p w2 := by ring
      _ = p ^ revWordRCount w2 * (2 ^ w1.length * y1) + 2 ^ w1.length * revWordConst p w2 := by rw [h1']
      _ = 2 ^ w1.length * (p ^ revWordRCount w2 * y1 + revWordConst p w2) := by ring
      _ = 2 ^ w1.length * (2 ^ w2.length * y0) := by rw [h2']
      _ = 2 ^ w1.length * 2 ^ w2.length * y0 := by ring
  omega

/-- Every `n ∈ B_p(1)` (`0 < n`, `affReachesOne p n`) has an exact head-last reverse word `U0 : List Bool`
from `1` to `n`! -/
private theorem revWord_of_affReachesOne_b12 {p n : ℕ} (hp_odd : p % 2 = 1) (hn : 0 < n)
    (hreach : affReachesOne p n) :
    ∃ U0 : List Bool,
      revWordConst p U0 < 2 ^ U0.length ∧
      p ^ revWordRCount U0 * n = 2 ^ U0.length - revWordConst p U0 ∧
      (affCompStepNat p)^[U0.length] n = 1 ∧
      affPhiPrefixNat p U0.length n = revWordPhi U0 := by
  rcases hreach with ⟨s, hs⟩
  induction s generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply] at hs
    refine ⟨[], by simp [revWordConst], by simp [revWordRCount, revWordConst, hs],
      by simp [hs], by simp [affPhiPrefixNat, revWordPhi]⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply] at hs
    set n' : ℕ := affCompStepNat p n
    have hn'_pos : 0 < n' := by
      dsimp only [n', affCompStepNat]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]; omega
      · simp only [hev, ↓reduceIte]
        have hp1 : 1 ≤ p := by omega
        have hpn : 1 ≤ p * n := Nat.mul_pos (by omega) hn
        omega
    obtain ⟨U', hlt', heq', hiter', hphi'⟩ := ih hn'_pos hs
    by_cases hev : n % 2 = 0
    · refine ⟨false :: U', ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, revWordConst, pow_succ']; omega
      · have hn2 : 2 * n' = n := by
          dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]; omega
        simp only [List.length_cons, revWordRCount, revWordConst, pow_succ']
        have hmul : p ^ revWordRCount U' * n = 2 * (p ^ revWordRCount U' * n') := by
          rw [← hn2]; ring
        rw [hmul, heq']; omega
      · rw [List.length_cons, Function.iterate_succ_apply]; exact hiter'
      · rw [List.length_cons, affPhiPrefixNat, revWordPhi]
        simp only [hev, ↓reduceIte, zero_add]
        change 2 * affPhiPrefixNat p U'.length n' = 2 * revWordPhi U'
        rw [hphi']
    · refine ⟨true :: U', ?_, ?_, ?_, ?_⟩
      · have hpn_odd : (p * n) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]; omega
        have hn2 : 2 * n' = p * n + 1 := by
          dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]; omega
        have hpr_pos : 0 < p ^ revWordRCount U' := Nat.pow_pos (by omega)
        have hmul : p ^ (revWordRCount U' + 1) * n + p ^ revWordRCount U' =
            2 * (2 ^ U'.length - revWordConst p U') := by
          rw [← heq', pow_succ]
          calc p ^ revWordRCount U' * p * n + p ^ revWordRCount U'
              = p ^ revWordRCount U' * (p * n + 1) := by ring
            _ = p ^ revWordRCount U' * (2 * n') := by rw [← hn2]
            _ = 2 * (p ^ revWordRCount U' * n') := by ring
        simp only [List.length_cons, revWordConst, pow_succ']
        have hpos : 0 < p ^ (revWordRCount U' + 1) * n := Nat.mul_pos (Nat.pow_pos (by omega)) hn
        omega
      · have hpn_odd : (p * n) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]; omega
        have hn2 : 2 * n' = p * n + 1 := by
          dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]; omega
        have hmul : p ^ (revWordRCount U' + 1) * n + p ^ revWordRCount U' =
            2 * (2 ^ U'.length - revWordConst p U') := by
          rw [← heq', pow_succ]
          calc p ^ revWordRCount U' * p * n + p ^ revWordRCount U'
              = p ^ revWordRCount U' * (p * n + 1) := by ring
            _ = p ^ revWordRCount U' * (2 * n') := by rw [← hn2]
            _ = 2 * (p ^ revWordRCount U' * n') := by ring
        simp only [List.length_cons, revWordRCount, revWordConst]
        rw [show 2 ^ (U'.length + 1) = 2 * 2 ^ U'.length by rw [pow_succ']]
        omega
      · rw [List.length_cons, Function.iterate_succ_apply]; exact hiter'
      · rw [List.length_cons, affPhiPrefixNat, revWordPhi]
        simp only [hev, ↓reduceIte]
        change 1 + 2 * affPhiPrefixNat p U'.length n' = 1 + 2 * revWordPhi U'
        rw [hphi']

private theorem mersenne_two_pow_surj_subgroup_b12 {r L : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hL : 1 ≤ L) :
    ∀ z : ZMod ((2 ^ r - 1) ^ L), mersenneSubgroupPred12 r L z →
      ∃ t < r * (2 ^ r - 1) ^ (L - 1), (2 : ZMod ((2 ^ r - 1) ^ L)) ^ t = z := by
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b12 hr
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  have hcop2p : Nat.Coprime 2 p := by
    have hodd : p % 2 = 1 := by rcases mersenne_odd_b12 hr with ⟨q, hq⟩; omega
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hu2 : IsUnit (2 : ZMod (p ^ L)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ L)).mpr (hcop2p.pow_right L)
  have hord2_p : orderOf (2 : ZMod p) = r := by
    have hpow : (2 : ZMod p) ^ r = 1 := by
      have hmod : 2 ^ r ≡ 1 [MOD p] := by
        have h1 : 2 ^ r = 1 + p := by dsimp only [p]; omega
        rw [h1, Nat.ModEq, Nat.add_mod_right]
      simpa using (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
    have hdvd : orderOf (2 : ZMod p) ∣ r := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf (2 : ZMod p) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, by omega, hpow⟩)
    have hle : orderOf (2 : ZMod p) ≤ r := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : orderOf (2 : ZMod p) < r := by omega
    have h1 : (2 : ZMod p) ^ orderOf (2 : ZMod p) = 1 := pow_orderOf_eq_one _
    have hmod : 2 ^ orderOf (2 : ZMod p) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simp [h1])
    rw [Nat.ModEq, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b12 hr hlt),
        Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    have hge2 : 2 ≤ 2 ^ orderOf (2 : ZMod p) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ orderOf (2 : ZMod p) := Nat.pow_le_pow_right (by decide) hpos
    omega
  have hord2r : orderOf ((2 : ZMod (p ^ L)) ^ r) = p ^ (L - 1) := by
    have h2r_1p : 2 ^ r = 1 + p * 1 := by dsimp only [p]; omega
    have hnd1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd (by decide) h) (by omega)
    have h := (odd_prime_pow_E_sylow_surj_b12 hp hp3 hnd1 (by decide : 1 ≤ 1) (L - 1)).1
    have hf0 : (1 : ℕ).factorization p = 0 := by simp
    rw [hf0, zero_add, show 1 + (L - 1) = L by omega, pow_one, ← h2r_1p] at h
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hord : orderOf (2 : ZMod (p ^ L)) = r * p ^ (L - 1) := by
    have hpow : (2 : ZMod (p ^ L)) ^ (r * p ^ (L - 1)) = 1 := by
      rw [pow_mul, ← hord2r]; exact pow_orderOf_eq_one _
    have hdvd1 : orderOf (2 : ZMod (p ^ L)) ∣ r * p ^ (L - 1) := orderOf_dvd_of_pow_eq_one hpow
    set d : ℕ := orderOf (2 : ZMod (p ^ L))
    have hcast_d : (2 : ZMod p) ^ d = 1 := by
      have hpow_d : (2 : ZMod (p ^ L)) ^ d = 1 := pow_orderOf_eq_one _
      have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) hpow_d
      rw [map_pow, map_ofNat, map_one] at hmap; exact hmap
    have hr_dvd : r ∣ d := by rw [← hord2_p]; exact orderOf_dvd_of_pow_eq_one hcast_d
    rcases hr_dvd with ⟨q, hq⟩
    have h2r_q : ((2 : ZMod (p ^ L)) ^ r) ^ q = 1 := by
      rw [← pow_mul, ← hq]; exact pow_orderOf_eq_one _
    have hpk_dvd : p ^ (L - 1) ∣ q := by rw [← hord2r]; exact orderOf_dvd_of_pow_eq_one h2r_q
    exact Nat.dvd_antisymm hdvd1 (by rw [hq]; exact mul_dvd_mul_left r hpk_dvd)
  have hH_card : ((Finset.univ : Finset (ZMod (p ^ L))).filter (mersenneSubgroupPred12 r L)).card =
      r * p ^ (L - 1) := by
    have hpL_split : p ^ L = p ^ (L - 1) * p := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
    set f : ℕ × ℕ → ZMod (p ^ L) := fun qj => ((qj.1 * p + 2 ^ qj.2 : ℕ) : ZMod (p ^ L))
    have hH_eq : (Finset.univ : Finset (ZMod (p ^ L))).filter (mersenneSubgroupPred12 r L) =
        ((Finset.range (p ^ (L - 1))) ×ˢ (Finset.range r)).image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, mersenneSubgroupPred12]
      constructor
      · rintro ⟨j, hj_lt, hj_mod⟩
        refine ⟨(x.val / p, j), ⟨?_, hj_lt⟩, ?_⟩
        · have hx_lt : x.val < p ^ (L - 1) * p := by rw [← hpL_split]; exact x.val_lt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · dsimp only [f]
          have hrecon : x.val / p * p + 2 ^ j = x.val := by
            have hj_mod' : x.val % p = 2 ^ j := hj_mod
            have h1 := Nat.div_add_mod x.val p; rw [mul_comm p] at h1; omega
          rw [hrecon, ZMod.natCast_zmod_val]
      · rintro ⟨⟨q, j⟩, ⟨hq_lt, hj_lt⟩, rfl⟩
        refine ⟨j, hj_lt, ?_⟩
        dsimp only [f]
        have h2j_lt : 2 ^ j < p := two_pow_lt_mersenne_b12 hr hj_lt
        have hlt : q * p + 2 ^ j < p ^ L := by
          rw [hpL_split]
          have h1 : (q + 1) * p ≤ p ^ (L - 1) * p := Nat.mul_le_mul_right p hq_lt
          rw [add_mul, one_mul] at h1; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2j_lt]
    have hf_inj : Set.InjOn f (((Finset.range (p ^ (L - 1))) ×ˢ (Finset.range r) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨q1, j1⟩ h1 ⟨q2, j2⟩ h2 hfeq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have h2j1 : 2 ^ j1 < p := two_pow_lt_mersenne_b12 hr h1.2
      have h2j2 : 2 ^ j2 < p := two_pow_lt_mersenne_b12 hr h2.2
      have hlt1 : q1 * p + 2 ^ j1 < p ^ L := by
        rw [hpL_split]
        have hq1 : q1 + 1 ≤ p ^ (L - 1) := h1.1
        have := Nat.mul_le_mul_right p hq1; rw [add_mul, one_mul] at this; omega
      have hlt2 : q2 * p + 2 ^ j2 < p ^ L := by
        rw [hpL_split]
        have hq2 : q2 + 1 ≤ p ^ (L - 1) := h2.1
        have := Nat.mul_le_mul_right p hq2; rw [add_mul, one_mul] at this; omega
      have hval := congrArg ZMod.val hfeq
      dsimp only [f] at hval
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      have hmod : 2 ^ j1 = 2 ^ j2 := by
        have h1m := congrArg (· % p) hval
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt h2j1, Nat.mod_eq_of_lt h2j2] at h1m
        exact h1m
      have hj : j1 = j2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hmod
      have hq : q1 = q2 := by
        have hm : q1 * p = q2 * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp.pos hm
      subst hj; subst hq; rfl
    rw [hH_eq, Finset.card_image_of_injOn hf_inj, Finset.card_product,
        Finset.card_range, Finset.card_range, mul_comm]
  set H : Finset (ZMod (p ^ L)) := (Finset.univ : Finset (ZMod (p ^ L))).filter (mersenneSubgroupPred12 r L)
  have hmaps : ∀ t ∈ Finset.range (r * p ^ (L - 1)), ((2 : ZMod (p ^ L)) ^ t) ∈ H := by
    intro t _
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, mersenneSubgroupPred12]
    set j : ℕ := t % r
    refine ⟨j, Nat.mod_lt t (by omega), ?_⟩
    have hcast : ((2 : ZMod (p ^ L)) ^ t) = ((2 ^ t : ℕ) : ZMod (p ^ L)) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    have ht_split : t = j + r * (t / r) := by dsimp only [j]; linarith [Nat.mod_add_div t r]
    have hd : p ∣ (2 ^ (r * (t / r)) - 1) := by rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ r) (t / r)
    rcases hd with ⟨q, hq⟩
    have hge := Nat.one_le_pow (r * (t / r)) 2 (by decide)
    have h2eq : 2 ^ (r * (t / r)) = p * q + 1 := by dsimp only [p] at hq ⊢; omega
    rw [ht_split, pow_add, h2eq, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ j) p, mul_assoc,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b12 hr (Nat.mod_lt t (by omega)))]
  have hinj : Set.InjOn (fun t => (2 : ZMod (p ^ L)) ^ t) (Finset.range (r * p ^ (L - 1)) : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht1 ht2
    dsimp only at heq
    rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
    · exfalso
      have hpow : (2 : ZMod (p ^ L)) ^ (t2 - t1) = 1 := by
        apply (hu2.pow t1).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      change r * p ^ (L - 1) ≤ t2 - t1 at hle; omega
    · exact heqt
    · exfalso
      have hpow : (2 : ZMod (p ^ L)) ^ (t1 - t2) = 1 := by
        apply (hu2.pow t2).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), heq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      change r * p ^ (L - 1) ≤ t1 - t2 at hle; omega
  have himg_eq : (Finset.range (r * p ^ (L - 1))).image (fun t => (2 : ZMod (p ^ L)) ^ t) = H := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact hmaps t ht
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hH_card]
  intro z hz
  have hz_mem : z ∈ H := by simp [H, hz]
  rw [← himg_eq] at hz_mem
  rcases Finset.mem_image.mp hz_mem with ⟨t, ht, ht_eq⟩
  exact ⟨t, Finset.mem_range.mp ht, ht_eq⟩

private theorem five_two_pow_surj_units_b12 {L : ℕ} (hL : 1 ≤ L)
    (z : ZMod (5 ^ L)) (hz : z.val % 5 ≠ 0) :
    ∃ t < 4 * 5 ^ (L - 1), (2 : ZMod (5 ^ L)) ^ t = z := by
  have : NeZero (5 ^ L) := ⟨pow_ne_zero L (by decide)⟩
  have hu2 : IsUnit (2 : ZMod (5 ^ L)) :=
    (ZMod.isUnit_iff_coprime 2 (5 ^ L)).mpr ((by decide : Nat.Coprime 2 5).pow_right L)
  have hord16 : orderOf (16 : ZMod (5 ^ L)) = 5 ^ (L - 1) := by
    have h := (odd_prime_pow_E_sylow_surj_b12 (p := 5) (u := 3) (E := 1)
      Nat.prime_five (by decide) (by decide) (by decide) (L - 1)).1
    have hf0 : (1 : ℕ).factorization 5 = 0 := by simp
    rw [hf0, zero_add, show 1 + (L - 1) = L by omega, pow_one, show (1 + 5 * 3 : ℕ) = 16 by decide] at h
    simpa using h
  have hord2_5 : orderOf (2 : ZMod 5) = 4 := by
    have hpow : (2 : ZMod 5) ^ 4 = 1 := by decide
    have hdvd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf (2 : ZMod 5) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hpow⟩)
    have hle : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf (2 : ZMod 5) ≠ 1 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
    have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
    have hne3 : orderOf (2 : ZMod 5) ≠ 3 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
    omega
  have hord2 : orderOf (2 : ZMod (5 ^ L)) = 4 * 5 ^ (L - 1) := by
    have hpow : (2 : ZMod (5 ^ L)) ^ (4 * 5 ^ (L - 1)) = 1 := by
      rw [pow_mul, show (2 : ZMod (5 ^ L)) ^ 4 = 16 by norm_num, ← hord16]
      exact pow_orderOf_eq_one _
    have hdvd1 : orderOf (2 : ZMod (5 ^ L)) ∣ 4 * 5 ^ (L - 1) := orderOf_dvd_of_pow_eq_one hpow
    set d : ℕ := orderOf (2 : ZMod (5 ^ L))
    have hcast_d : (2 : ZMod 5) ^ d = 1 := by
      have hpow_d : (2 : ZMod (5 ^ L)) ^ d = 1 := pow_orderOf_eq_one _
      have hmap := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5)) hpow_d
      rw [map_pow, map_ofNat, map_one] at hmap; exact hmap
    have h4_dvd : 4 ∣ d := by rw [← hord2_5]; exact orderOf_dvd_of_pow_eq_one hcast_d
    rcases h4_dvd with ⟨q, hq⟩
    have h16_q : (16 : ZMod (5 ^ L)) ^ q = 1 := by
      have hrew : (16 : ZMod (5 ^ L)) ^ q = (2 : ZMod (5 ^ L)) ^ d := by
        rw [hq, pow_mul, show (2 : ZMod (5 ^ L)) ^ 4 = 16 by norm_num]
      rw [hrew]; exact pow_orderOf_eq_one _
    have h5k1_dvd : 5 ^ (L - 1) ∣ q := by rw [← hord16]; exact orderOf_dvd_of_pow_eq_one h16_q
    exact Nat.dvd_antisymm hdvd1 (by rw [hq]; exact mul_dvd_mul_left 4 h5k1_dvd)
  set U : Finset (ZMod (5 ^ L)) := (Finset.univ : Finset (ZMod (5 ^ L))).filter (fun x => x.val % 5 ≠ 0)
  have hU_card : U.card = 4 * 5 ^ (L - 1) := by
    have h5L_split : 5 ^ L = 5 ^ (L - 1) * 5 := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
    set f : ℕ × ℕ → ZMod (5 ^ L) := fun qr => ((qr.1 * 5 + (qr.2 + 1) : ℕ) : ZMod (5 ^ L))
    have hU_eq : U = ((Finset.range (5 ^ (L - 1))) ×ˢ (Finset.range 4)).image f := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_range]
      constructor
      · intro hne0
        refine ⟨(x.val / 5, x.val % 5 - 1), ⟨?_, by omega⟩, ?_⟩
        · have hx_lt : x.val < 5 ^ (L - 1) * 5 := by rw [← h5L_split]; exact x.val_lt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · dsimp only [f]
          have hrecon : x.val / 5 * 5 + (x.val % 5 - 1 + 1) = x.val := by
            have := Nat.div_add_mod x.val 5; omega
          rw [hrecon, ZMod.natCast_zmod_val]
      · rintro ⟨⟨q, r0⟩, ⟨hq_lt, hr_lt⟩, rfl⟩
        dsimp only [f]
        have hlt : q * 5 + (r0 + 1) < 5 ^ L := by
          rw [h5L_split]; have := Nat.mul_le_mul_right 5 hq_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_right]; omega
    have hf_inj : Set.InjOn f (((Finset.range (5 ^ (L - 1))) ×ˢ (Finset.range 4) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨q1, r1⟩ h1 ⟨q2, r2⟩ h2 hfeq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have hlt1 : q1 * 5 + (r1 + 1) < 5 ^ L := by rw [h5L_split]; have := Nat.mul_le_mul_right 5 h1.1; omega
      have hlt2 : q2 * 5 + (r2 + 1) < 5 ^ L := by rw [h5L_split]; have := Nat.mul_le_mul_right 5 h2.1; omega
      have hval := congrArg ZMod.val hfeq
      dsimp only [f] at hval
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      have hq : q1 = q2 := by omega
      have hr : r1 = r2 := by omega
      subst hq; subst hr; rfl
    rw [hU_eq, Finset.card_image_of_injOn hf_inj, Finset.card_product,
        Finset.card_range, Finset.card_range, mul_comm]
  have hmaps : ∀ t ∈ Finset.range (4 * 5 ^ (L - 1)), ((2 : ZMod (5 ^ L)) ^ t) ∈ U := by
    intro t _
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((2 : ZMod (5 ^ L)) ^ t) = ((2 ^ t : ℕ) : ZMod (5 ^ L)) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]
    intro h0
    have h5dvd : 5 ∣ 2 ^ t := Nat.dvd_of_mod_eq_zero h0
    have h52 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5dvd
    exact absurd (Nat.le_of_dvd (by decide) h52) (by decide)
  have hinj : Set.InjOn (fun t => (2 : ZMod (5 ^ L)) ^ t) (Finset.range (4 * 5 ^ (L - 1)) : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht1 ht2
    dsimp only at heq
    rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
    · exfalso
      have hpow : (2 : ZMod (5 ^ L)) ^ (t2 - t1) = 1 := by
        apply (hu2.pow t1).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord2] at hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · exact heqt
    · exfalso
      have hpow : (2 : ZMod (5 ^ L)) ^ (t1 - t2) = 1 := by
        apply (hu2.pow t2).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), heq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord2] at hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have himg_eq : (Finset.range (4 * 5 ^ (L - 1))).image (fun t => (2 : ZMod (5 ^ L)) ^ t) = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact hmaps t ht
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hU_card]
  have hz_mem : z ∈ U := by simp [U, hz]
  rw [← himg_eq] at hz_mem
  rcases Finset.mem_image.mp hz_mem with ⟨t, ht, ht_eq⟩
  exact ⟨t, Finset.mem_range.mp ht, ht_eq⟩

private theorem fiveUnitSeedNat_formula_b12 (m : ℕ) :
    let ha5 : Odd (5 : ℤ) := by decide
    5 * fiveUnitSeedNat m 0 = 6 * 16 ^ m - 1 ∧
    affReachesOne 5 (fiveUnitSeedNat m 0) ∧
    (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (fiveUnitSeedNat m 0 : ℤ_[2]) =
      31 - 34 * (16 : ℤ_[2]) ^ m := by
  dsimp only
  have ha5 : Odd (5 : ℤ) := by decide
  have h3_Phi : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 3 = -17 :=
    five_x_plus_one_unit_bijection_and_joint_two_five_adic_density.1.2
  have h3_iter : (affCompStepNat 5)^[4] 3 = 1 := by decide
  have h5_dvd : 5 ∣ (6 * 16 ^ m - 1) := by
    have h16 : 16 ^ m % 5 = 1 := by
      induction m with
      | zero => decide
      | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
    have hge : 1 ≤ 6 * 16 ^ m := by have := Nat.one_le_pow m 16 (by decide); omega
    have hmod : (6 * 16 ^ m) % 5 = 1 := by rw [Nat.mul_mod, h16]
    omega
  set u : ℕ := fiveUnitSeedNat m 0
  have h5u : 5 * u = 6 * 16 ^ m - 1 := by
    dsimp only [u, fiveUnitSeedNat]; rw [pow_zero, one_mul]; exact Nat.mul_div_cancel' h5_dvd
  have hge6 : 6 ≤ 6 * 16 ^ m := by have := Nat.one_le_pow m 16 (by decide); omega
  have hu_odd : u % 2 = 1 := by
    have h5u_odd : (5 * u) % 2 = 1 := by rw [h5u]; omega
    omega
  have hstep_u : affCompStepNat 5 u = 2 ^ (4 * m) * 3 := by
    unfold affCompStepNat; simp only [hu_odd, one_ne_zero, ↓reduceIte]
    have h1 : 5 * u + 1 = 6 * 16 ^ m := by omega
    have h16_eq : 16 ^ m = 2 ^ (4 * m) := by rw [pow_mul]; norm_num
    rw [h1, h16_eq]; omega
  have hhalve := affCompStepNat_two_pow_mul_b12 5 (4 * m) 3
  have hiter_u : (affCompStepNat 5)^[4 * m + 1] u = 3 := by
    rw [Function.iterate_succ_apply, hstep_u, hhalve.1]
  have hpre_u : affPhiPrefixNat 5 (4 * m + 1) u = 1 := by
    rw [affPhiPrefixNat, hstep_u, hhalve.2]; simp [hu_odd]
  have hreach : affReachesOne 5 u :=
    ⟨4 + (4 * m + 1), by rw [Function.iterate_add_apply, hiter_u, h3_iter]⟩
  have hPhi_u : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (u : ℤ_[2]) =
      31 - 34 * (16 : ℤ_[2]) ^ m := by
    have hu_un := affPhi_nat_unroll_b12 ha5 (4 * m + 1) u
    rw [hiter_u, hpre_u] at hu_un
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    have hpow : (2 : ℤ_[2]) ^ (4 * m + 1) = 2 * (16 : ℤ_[2]) ^ m := by
      rw [pow_succ, pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num]; ring
    rw [hpow] at hmul
    linear_combination hmul + 2 * (16 : ℤ_[2]) ^ m * h3_Phi
  exact ⟨h5u, hreach, hPhi_u⟩

end SharedHelpers

/-!
## §1. Universal `2D` Pure-Translation Commutators & Complete `(ZMod M)^2` / `(ZMod M)^2 × ZMod 5` Transitivity (`[JH3A]` + `[JI3A]`)
-/

section TwoDCommutators

/-- **Universal All-Odd-Prime `2D` Pure-Translation Commutators & Complete `(ZMod M)^2` Transitivity (`[JH3A]` + `[JI3A]`)**:
For EVERY odd `p` (`p % 2 = 1`), EVERY integer scaling `c : ℤ`, and EVERY `M ≥ 1` with `Nat.Coprime M (2 * p)`:
1. On `ZMod M × ZMod M`, `τ_1 := T_p ∘ D ∘ T_p⁻¹ ∘ D⁻¹` is `(u + (2 p)⁻¹, z - 2⁻¹ c)` and
   `τ_2 := T_p ∘ τ_1 ∘ T_p⁻¹` is `(u + (2 p²)⁻¹, z - 2⁻¹ c)`, so
   - **HORIZONTAL**: `H := τ_1 ∘ τ_2⁻¹` translates `(u, z) ↦ (u + (p - 1)/(2 p²), z)` (freezing `z`!),
   - **VERTICAL**: `V := τ_2^p ∘ τ_1⁻¹` translates `(u, z) ↦ (u, z - ((p - 1)/2) c)` (freezing `u`!).
2. Whenever `Nat.Coprime M (p - 1)` AND `IsUnit (c : ZMod M)`, for EVERY `(u0, z0)` and `(u1, z1)` in
   `ZMod M × ZMod M`, there exists a head-last reverse word `w : List Bool` sending `(u0, z0) ↦ (u1, z1)`:
   `((p ^ revWordRCount w : ℕ) : ZMod M) * u1 = ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst p w : ZMod M)`
   AND `((2 ^ w.length : ℕ) : ZMod M) * z0 + (c : ZMod M) * (revWordPhi w : ZMod M) = z1`! -/
theorem all_odd_prime_2d_commutator_and_transitivity {p M : ℕ} {c : ℤ}
    (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hcop : Nat.Coprime M (2 * p)) :
    let _ : NeZero M := ⟨by omega⟩
    let u2 : (ZMod M)ˣ := (ZMod.isUnit_iff_coprime 2 M).mpr (hcop.coprime_dvd_right (dvd_mul_right 2 p)).symm |>.unit
    let up : (ZMod M)ˣ := (ZMod.isUnit_iff_coprime p M).mpr (hcop.coprime_dvd_right (dvd_mul_left p 2)).symm |>.unit
    (∀ (u z : ZMod M),
      let D : ZMod M × ZMod M → ZMod M × ZMod M := fun x => (2 * x.1, 2 * x.2)
      let Dinv : ZMod M × ZMod M → ZMod M × ZMod M := fun x => ((u2⁻¹ : (ZMod M)ˣ) * x.1, (u2⁻¹ : (ZMod M)ˣ) * x.2)
      let R : ZMod M × ZMod M → ZMod M × ZMod M := fun x => ((up⁻¹ : (ZMod M)ˣ) * (2 * x.1 - 1), 2 * x.2 + (c : ZMod M))
      let T : ZMod M × ZMod M → ZMod M × ZMod M := fun x => Dinv (R x)
      let Tinv : ZMod M × ZMod M → ZMod M × ZMod M :=
        fun x => ((p : ZMod M) * x.1 + (u2⁻¹ : (ZMod M)ˣ), x.2 - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))
      let tau1 : ZMod M × ZMod M → ZMod M × ZMod M := fun x => T (D (Tinv (Dinv x)))
      let tau2 : ZMod M × ZMod M → ZMod M × ZMod M := fun x => T (tau1 (Tinv x))
      tau1 (u, z) = (u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ), z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) ∧
      tau2 (u, z) = (u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2, z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))) ∧
    (Nat.Coprime M (p - 1) → IsUnit (c : ZMod M) →
      ∀ (u0 z0 u1 z1 : ZMod M), ∃ w : List Bool,
        ((p ^ revWordRCount w : ℕ) : ZMod M) * u1 =
          ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst p w : ZMod M) ∧
        ((2 ^ w.length : ℕ) : ZMod M) * z0 + (c : ZMod M) * (revWordPhi w : ZMod M) = z1) := by
  dsimp only
  have : NeZero M := ⟨by omega⟩
  have hcop2 : Nat.Coprime 2 M := (hcop.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcopp : Nat.Coprime p M := (hcop.coprime_dvd_right (dvd_mul_left p 2)).symm
  set u2 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime 2 M).mpr hcop2).unit
  set up : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime p M).mpr hcopp).unit
  have hu2 : ((u2 : (ZMod M)ˣ) : ZMod M) = 2 := IsUnit.unit_spec _
  have hup : ((up : (ZMod M)ˣ) : ZMod M) = p := IsUnit.unit_spec _
  have hu2_inv : (2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u2
  have hup_inv : (p : ZMod M) * (up⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hup]; exact Units.mul_inv up
  let permD : Equiv.Perm (ZMod M × ZMod M) :=
    { toFun := fun x => (2 * x.1, 2 * x.2)
      invFun := fun x => ((u2⁻¹ : (ZMod M)ˣ) * x.1, (u2⁻¹ : (ZMod M)ˣ) * x.2)
      left_inv := fun ⟨u, z⟩ => Prod.ext
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
              _ = u := by rw [hu2_inv, one_mul])
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
              _ = z := by rw [hu2_inv, one_mul])
      right_inv := fun ⟨u, z⟩ => Prod.ext
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
              _ = u := by rw [hu2_inv, one_mul])
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * z) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
              _ = z := by rw [hu2_inv, one_mul]) }
  let permR : Equiv.Perm (ZMod M × ZMod M) :=
    { toFun := fun x => ((up⁻¹ : (ZMod M)ˣ) * (2 * x.1 - 1), 2 * x.2 + (c : ZMod M))
      invFun := fun x => ((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * x.1 + 1), (u2⁻¹ : (ZMod M)ˣ) * (x.2 - (c : ZMod M)))
      left_inv := fun ⟨u, z⟩ => Prod.ext
        (by calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * u - 1)) + 1)
              = (u2⁻¹ : (ZMod M)ˣ) * (((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) + 1) := by ring
            _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by rw [hup_inv, one_mul]; ring
            _ = u := by rw [hu2_inv, one_mul])
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z + (c : ZMod M) - (c : ZMod M))
              = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
            _ = z := by rw [hu2_inv, one_mul])
      right_inv := fun ⟨u, z⟩ => Prod.ext
        (by calc (up⁻¹ : (ZMod M)ˣ) * (2 * ((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * u + 1)) - 1)
              = (up⁻¹ : (ZMod M)ˣ) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * u + 1) - 1) := by ring
            _ = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * u := by rw [hu2_inv, one_mul]; ring
            _ = u := by rw [hup_inv, one_mul])
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (z - (c : ZMod M))) + (c : ZMod M)
              = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (z - (c : ZMod M)) + (c : ZMod M) := by ring
            _ = z := by rw [hu2_inv, one_mul]; ring) }
  set permT : Equiv.Perm (ZMod M × ZMod M) := permD⁻¹ * permR
  have hT_eq : ∀ x : ZMod M × ZMod M,
      permT x = ((u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * x.1 - 1)),
        (u2⁻¹ : (ZMod M)ˣ) * (2 * x.2 + (c : ZMod M))) := fun _ => rfl
  have hTinv_eq : ∀ x : ZMod M × ZMod M,
      permT⁻¹ x = ((p : ZMod M) * x.1 + (u2⁻¹ : (ZMod M)ˣ), x.2 - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) := by
    intro ⟨u, z⟩
    change (permR⁻¹ * permD) (u, z) = _
    simp only [Equiv.Perm.mul_apply, permR, permD, Equiv.coe_fn_mk]
    apply Prod.ext
    · calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * (2 * u) + 1)
          = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * u) + (u2⁻¹ : (ZMod M)ˣ) := by ring
        _ = (p : ZMod M) * u + (u2⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, one_mul]
    · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z - (c : ZMod M))
          = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by ring
        _ = z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by rw [hu2_inv, one_mul]
  set permTau1 : Equiv.Perm (ZMod M × ZMod M) := permT * permD * permT⁻¹ * permD⁻¹
  set permTau2 : Equiv.Perm (ZMod M × ZMod M) := permT * permTau1 * permT⁻¹
  have hTau1_eq : ∀ u z : ZMod M,
      permTau1 (u, z) = (u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ), z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) := by
    intro u z
    simp only [permTau1, Equiv.Perm.mul_apply, hT_eq, hTinv_eq, permD, Equiv.coe_fn_mk]
    apply Prod.ext
    · calc (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) *
            (2 * (2 * ((p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1))
          = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) *
              (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * u + 1)) - 1)) := by ring
        _ = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * ((p : ZMod M) * u + 1) - 1)) := by
              rw [hu2_inv, one_mul]
        _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * u +
              (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by ring
        _ = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, hup_inv, mul_one, one_mul]
    · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * (2 * ((u2⁻¹ : (ZMod M)ˣ) * z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))) + (c : ZMod M))
          = (u2⁻¹ : (ZMod M)ˣ) * (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (z - (c : ZMod M))) + (c : ZMod M)) := by ring
        _ = (u2⁻¹ : (ZMod M)ˣ) * (2 * (z - (c : ZMod M)) + (c : ZMod M)) := by rw [hu2_inv, one_mul]
        _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by ring
        _ = z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by rw [hu2_inv, one_mul]
  have hTau2_eq : ∀ u z : ZMod M,
      permTau2 (u, z) = (u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2, z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) := by
    intro u z
    simp only [permTau2, Equiv.Perm.mul_apply, hTinv_eq, hTau1_eq, hT_eq]
    apply Prod.ext
    · calc (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) *
            (2 * ((p : ZMod M) * u + (u2⁻¹ : (ZMod M)ˣ) + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)) - 1))
          = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) *
              (2 * (p : ZMod M) * u + ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (1 + (up⁻¹ : (ZMod M)ˣ)) - 1)) := by ring
        _ = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * (p : ZMod M) * u + (up⁻¹ : (ZMod M)ˣ))) := by
              rw [hu2_inv, one_mul]; ring
        _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * u +
              (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2 := by ring
        _ = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2 := by rw [hu2_inv, hup_inv, mul_one, one_mul]
    · calc (u2⁻¹ : (ZMod M)ˣ) *
            (2 * (z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) + (c : ZMod M))
          = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z -
              ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) *
                ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) + (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) +
              (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by ring
        _ = z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by rw [hu2_inv]; ring
  refine ⟨fun u z => ?_, ?_⟩
  · have h1 := hTau1_eq u z
    simp only [permTau1, Equiv.Perm.mul_apply, hT_eq, hTinv_eq, permD, Equiv.coe_fn_mk] at h1
    have h2 := hTau2_eq u z
    simp only [permTau2, Equiv.Perm.mul_apply, hT_eq, hTinv_eq, permTau1, permD, Equiv.coe_fn_mk] at h2
    exact ⟨h1, h2⟩
  -- Part 2: Complete `2D` reverse-word transitivity when `Nat.Coprime M (p - 1)` and `IsUnit (c : ZMod M)`!
  intro hcop_pm1 huc
  let Realizes (w : List Bool) (g : Equiv.Perm (ZMod M × ZMod M)) : Prop :=
    ∀ u z : ZMod M,
      ((p ^ revWordRCount w : ℕ) : ZMod M) * (g (u, z)).1 =
        ((2 ^ w.length : ℕ) : ZMod M) * u - (revWordConst p w : ZMod M) ∧
      ((2 ^ w.length : ℕ) : ZMod M) * z + (c : ZMod M) * (revWordPhi w : ZMod M) = (g (u, z)).2
  have hReal_nil : Realizes [] 1 := fun u z => by simp [revWordRCount, revWordConst, revWordPhi]
  have hReal_D : Realizes [false] permD := fun u z => by simp [permD, revWordRCount, revWordConst, revWordPhi]
  have hReal_R : Realizes [true] permR := by
    intro u z
    simp only [List.length_singleton, revWordRCount, revWordConst, revWordPhi, pow_one, pow_zero,
      mul_zero, zero_add, add_zero, Nat.cast_one, mul_one, permR, Equiv.coe_fn_mk]
    refine ⟨?_, rfl⟩
    calc (p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * u - 1))
        = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) := by ring
      _ = 2 * u - 1 := by rw [hup_inv, one_mul]
  have hReal_mul : ∀ {w1 w2 g1 g2}, Realizes w1 g1 → Realizes w2 g2 → Realizes (w1 ++ w2) (g1 * g2) := by
    intro w1 w2 g1 g2 h1 h2 u z
    obtain ⟨hR, hC, hP⟩ := revWord_append_b12 p w1 w2
    rw [List.length_append, hR, hC, hP, Equiv.Perm.mul_apply]
    push_cast
    rw [pow_add, pow_add]
    have h1' := h1 (g2 (u, z)).1 (g2 (u, z)).2
    have h2' := h2 u z
    push_cast at h1' h2'
    constructor
    · calc (p : ZMod M) ^ revWordRCount w1 * (p : ZMod M) ^ revWordRCount w2 * (g1 (g2 (u, z))).1
          = (p : ZMod M) ^ revWordRCount w2 * ((p : ZMod M) ^ revWordRCount w1 * (g1 (g2 (u, z))).1) := by ring
        _ = (p : ZMod M) ^ revWordRCount w2 * ((2 : ZMod M) ^ w1.length * (g2 (u, z)).1 - (revWordConst p w1 : ZMod M)) := by
              rw [h1'.1]
        _ = (2 : ZMod M) ^ w1.length * ((p : ZMod M) ^ revWordRCount w2 * (g2 (u, z)).1) -
              (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M) := by ring
        _ = (2 : ZMod M) ^ w1.length * ((2 : ZMod M) ^ w2.length * u - (revWordConst p w2 : ZMod M)) -
              (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M) := by rw [h2'.1]
        _ = (2 : ZMod M) ^ w1.length * (2 : ZMod M) ^ w2.length * u -
              ((2 : ZMod M) ^ w1.length * (revWordConst p w2 : ZMod M) +
                (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M)) := by ring
    · rw [← h1'.2, ← h2'.2]; ring
  have hReal_pow : ∀ {w g}, Realizes w g → ∀ k : ℕ, ∃ wk : List Bool, Realizes wk (g ^ k) := by
    intro w g hw k
    induction k with
    | zero => exact ⟨[], hReal_nil⟩
    | succ k ih =>
      rcases ih with ⟨wk, hwk⟩
      exact ⟨w ++ wk, by rw [pow_succ']; exact hReal_mul hw hwk⟩
  have hReal_inv : ∀ {w g}, Realizes w g → ∃ winv : List Bool, Realizes winv g⁻¹ := by
    intro w g hw
    have hpos : 0 < orderOf g := orderOf_pos g
    have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hinv]; exact hReal_pow hw (orderOf g - 1)
  obtain ⟨wDinv, hDinv⟩ := hReal_inv hReal_D
  have hReal_T : Realizes (wDinv ++ [true]) permT := hReal_mul hDinv hReal_R
  obtain ⟨wTinv, hTinv⟩ := hReal_inv hReal_T
  have hReal_Tau1 : Realizes (((wDinv ++ [true]) ++ [false]) ++ wTinv ++ wDinv) permTau1 :=
    hReal_mul (hReal_mul (hReal_mul hReal_T hReal_D) hTinv) hDinv
  obtain ⟨wTau1inv, hTau1inv⟩ := hReal_inv hReal_Tau1
  have hReal_Tau2 : Realizes (((wDinv ++ [true]) ++ (((wDinv ++ [true]) ++ [false]) ++ wTinv ++ wDinv)) ++ wTinv) permTau2 :=
    hReal_mul (hReal_mul hReal_T hReal_Tau1) hTinv
  obtain ⟨wTau2inv, hTau2inv⟩ := hReal_inv hReal_Tau2
  obtain ⟨wTau2p, hTau2p⟩ := hReal_pow hReal_Tau2 p
  set permH : Equiv.Perm (ZMod M × ZMod M) := permTau1 * permTau2⁻¹
  set permV : Equiv.Perm (ZMod M × ZMod M) := permTau2 ^ p * permTau1⁻¹
  have hReal_H : ∃ wH, Realizes wH permH := ⟨_, hReal_mul hReal_Tau1 hTau2inv⟩
  have hReal_V : ∃ wV, Realizes wV permV := ⟨_, hReal_mul hTau2p hTau1inv⟩
  have hTau1inv_eq : ∀ u z : ZMod M,
      permTau1⁻¹ (u, z) = (u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ), z + (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) := by
    intro u z
    apply permTau1.injective
    have hinv : permTau1 (permTau1⁻¹ (u, z)) = (u, z) := permTau1.apply_symm_apply (u, z)
    rw [hinv, hTau1_eq]
    apply Prod.ext <;> ring
  have hTau2inv_eq : ∀ u z : ZMod M,
      permTau2⁻¹ (u, z) = (u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2, z + (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) := by
    intro u z
    apply permTau2.injective
    have hinv : permTau2 (permTau2⁻¹ (u, z)) = (u, z) := permTau2.apply_symm_apply (u, z)
    rw [hinv, hTau2_eq]
    apply Prod.ext <;> ring
  have hTau2_pow : ∀ (k : ℕ) (u z : ZMod M),
      (permTau2 ^ k) (u, z) =
        (u + (k : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2),
          z - (k : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))) := by
    intro k
    induction k with
    | zero => intro u z; simp
    | succ k ih =>
      intro u z
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hTau2_eq]
      apply Prod.ext <;> (push_cast; ring)
  set du : ZMod M := ((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2)
  set dz : ZMod M := -(((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)))
  have hp1 : 1 ≤ p := by omega
  have hpm1_cast : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hH_eq : ∀ u z : ZMod M, permH (u, z) = (u + du, z) := by
    intro u z
    simp only [permH, Equiv.Perm.mul_apply, hTau2inv_eq, hTau1_eq]
    apply Prod.ext
    · dsimp only [du]; rw [hpm1_cast]
      calc u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2 + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)
          = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) * (1 - (up⁻¹ : (ZMod M)ˣ)) := by ring
        _ = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) * (((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) - (up⁻¹ : (ZMod M)ˣ)) := by
              rw [hup_inv]
        _ = u + ((p : ZMod M) - 1) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2) := by ring
    · ring
  have hV_eq : ∀ u z : ZMod M, permV (u, z) = (u, z + dz) := by
    intro u z
    simp only [permV, Equiv.Perm.mul_apply, hTau1inv_eq, hTau2_pow]
    apply Prod.ext
    · calc u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) +
            (p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2)
          = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) * (((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) - 1) := by ring
        _ = u := by rw [hup_inv, sub_self, mul_zero, add_zero]
    · dsimp only [dz]; rw [hpm1_cast]; ring
  have hH_pow : ∀ (k : ℕ) (u z : ZMod M), (permH ^ k) (u, z) = (u + (k : ZMod M) * du, z) := by
    intro k
    induction k with
    | zero => intro u z; simp
    | succ k ih =>
      intro u z
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hH_eq]
      apply Prod.ext
      · push_cast; ring
      · rfl
  have hV_pow : ∀ (k : ℕ) (u z : ZMod M), (permV ^ k) (u, z) = (u, z + (k : ZMod M) * dz) := by
    intro k
    induction k with
    | zero => intro u z; simp
    | succ k ih =>
      intro u z
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hV_eq]
      apply Prod.ext
      · rfl
      · push_cast; ring
  have hu_pm1 : IsUnit ((p - 1 : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime (p - 1) M).mpr hcop_pm1.symm
  have hudu : IsUnit du := by
    dsimp only [du]
    exact hu_pm1.mul (u2⁻¹.isUnit.mul (up⁻¹.isUnit.pow 2))
  have hudz : IsUnit dz := by
    dsimp only [dz]
    exact (hu_pm1.mul (u2⁻¹.isUnit.mul huc)).neg
  rcases hudu with ⟨udu, hudu_eq⟩
  rcases hudz with ⟨udz, hudz_eq⟩
  obtain ⟨wH, hwH⟩ := hReal_H
  obtain ⟨wV, hwV⟩ := hReal_V
  intro u0 z0 u1 z1
  set jH : ℕ := ((u1 - u0) * ((udu⁻¹ : (ZMod M)ˣ) : ZMod M)).val
  set jV : ℕ := ((z1 - z0) * ((udz⁻¹ : (ZMod M)ˣ) : ZMod M)).val
  obtain ⟨wHj, hwHj⟩ := hReal_pow hwH jH
  obtain ⟨wVj, hwVj⟩ := hReal_pow hwV jV
  refine ⟨wHj ++ wVj, ?_⟩
  have hhit : (permH ^ jH * permV ^ jV) (u0, z0) = (u1, z1) := by
    rw [Equiv.Perm.mul_apply, hV_pow, hH_pow]
    apply Prod.ext
    · dsimp only [jH]; rw [ZMod.natCast_zmod_val, mul_assoc, ← hudu_eq, Units.inv_mul, mul_one]; ring
    · dsimp only [jV]; rw [ZMod.natCast_zmod_val, mul_assoc, ← hudz_eq, Units.inv_mul, mul_one]; ring
  have hspec := hReal_mul hwHj hwVj u0 z0
  rwa [hhit] at hspec

/-- **`5x + 1` Complete `3D` `(ZMod M × ZMod M × ZMod 5)` Pure-Translation Commutator & Transitivity (`[JI3A]`++)**:
For EVERY `M ≥ 1` with `Nat.Coprime M 310` (`2 · 5 · 31`), on `ZMod M × ZMod M × ZMod 5` (tracking `(u mod M, 31 Φ_5 mod M, 31 Φ_5 mod 5)`):
- `H := τ_1 ∘ τ_2⁻¹` translates `(u + 2/25, z, k)`,
- `V := τ_2^5 ∘ τ_1⁻¹` translates `(u, z - 62, k + 3)`,
- `V^5` translates `(u, z - 310, k)` AND `V^M` translates `(u, z, k + 3 M)`,
giving `100%` joint reverse-word transitivity `(u0, z0, k0) ↦ (u1, z1, k1)`! -/
theorem five_x_plus_one_3d_commutator_and_transitivity {M : ℕ}
    (hM : 1 ≤ M) (hcop : Nat.Coprime M 310) :
    ∀ (u0 z0 u1 z1 : ZMod M) (k0 k1 : ZMod 5), ∃ w : List Bool,
      ((5 ^ revWordRCount w : ℕ) : ZMod M) * u1 =
        ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst 5 w : ZMod M) ∧
      ((2 ^ w.length : ℕ) : ZMod M) * z0 + (31 : ZMod M) * (revWordPhi w : ZMod M) = z1 ∧
      ((2 ^ w.length : ℕ) : ZMod 5) * k0 + (revWordPhi w : ZMod 5) = k1 := by
  have : NeZero M := ⟨by omega⟩
  have hcop2 : Nat.Coprime 2 M := (hcop.coprime_dvd_right (by decide : 2 ∣ 310)).symm
  have hcop5 : Nat.Coprime 5 M := (hcop.coprime_dvd_right (by decide : 5 ∣ 310)).symm
  have hcop31 : Nat.Coprime 31 M := (hcop.coprime_dvd_right (by decide : 31 ∣ 310)).symm
  set u2 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime 2 M).mpr hcop2).unit
  set u5 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime 5 M).mpr hcop5).unit
  have hu2 : ((u2 : (ZMod M)ˣ) : ZMod M) = 2 := IsUnit.unit_spec _
  have hu5 : ((u5 : (ZMod M)ˣ) : ZMod M) = 5 := IsUnit.unit_spec _
  have hu2_inv : (2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u2
  have hu5_inv : (5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu5]; exact Units.mul_inv u5
  have h23_5 : (2 : ZMod 5) * 3 = 1 := rfl
  let permD : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) :=
    { toFun := fun x => ((2 * x.1.1, 2 * x.1.2), 2 * x.2)
      invFun := fun x => (((u2⁻¹ : (ZMod M)ˣ) * x.1.1, (u2⁻¹ : (ZMod M)ˣ) * x.1.2), 3 * x.2)
      left_inv := fun ⟨⟨u, z⟩, k⟩ => Prod.ext (Prod.ext
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
              _ = u := by rw [hu2_inv, one_mul])
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
              _ = z := by rw [hu2_inv, one_mul]))
        (by calc (3 : ZMod 5) * (2 * k) = ((2 : ZMod 5) * 3) * k := by ring
              _ = k := by rw [h23_5, one_mul])
      right_inv := fun ⟨⟨u, z⟩, k⟩ => Prod.ext (Prod.ext
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
              _ = u := by rw [hu2_inv, one_mul])
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * z) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
              _ = z := by rw [hu2_inv, one_mul]))
        (by calc (2 : ZMod 5) * (3 * k) = ((2 : ZMod 5) * 3) * k := by ring
              _ = k := by rw [h23_5, one_mul]) }
  let permR : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) :=
    { toFun := fun x => (((u5⁻¹ : (ZMod M)ˣ) * (2 * x.1.1 - 1), 2 * x.1.2 + 31), 2 * x.2 + 1)
      invFun := fun x => (((u2⁻¹ : (ZMod M)ˣ) * (5 * x.1.1 + 1), (u2⁻¹ : (ZMod M)ˣ) * (x.1.2 - 31)), 3 * (x.2 - 1))
      left_inv := fun ⟨⟨u, z⟩, k⟩ => Prod.ext (Prod.ext
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (5 * ((u5⁻¹ : (ZMod M)ˣ) * (2 * u - 1)) + 1)
              = (u2⁻¹ : (ZMod M)ˣ) * (((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) + 1) := by ring
            _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by rw [hu5_inv, one_mul]; ring
            _ = u := by rw [hu2_inv, one_mul])
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z + 31 - 31) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
            _ = z := by rw [hu2_inv, one_mul]))
        (by calc (3 : ZMod 5) * (2 * k + 1 - 1) = ((2 : ZMod 5) * 3) * k := by ring
            _ = k := by rw [h23_5, one_mul])
      right_inv := fun ⟨⟨u, z⟩, k⟩ => Prod.ext (Prod.ext
        (by calc (u5⁻¹ : (ZMod M)ˣ) * (2 * ((u2⁻¹ : (ZMod M)ˣ) * (5 * u + 1)) - 1)
              = (u5⁻¹ : (ZMod M)ˣ) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (5 * u + 1) - 1) := by ring
            _ = ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * u := by rw [hu2_inv, one_mul]; ring
            _ = u := by rw [hu5_inv, one_mul])
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (z - 31)) + 31
              = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (z - 31) + 31 := by ring
            _ = z := by rw [hu2_inv, one_mul]; ring))
        (by calc (2 : ZMod 5) * (3 * (k - 1)) + 1 = ((2 : ZMod 5) * 3) * (k - 1) + 1 := by ring
            _ = k := by rw [h23_5, one_mul]; ring) }
  set permT : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) := permD⁻¹ * permR
  have hT_eq : ∀ x : (ZMod M × ZMod M) × ZMod 5,
      permT x = (((u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * x.1.1 - 1)),
        (u2⁻¹ : (ZMod M)ˣ) * (2 * x.1.2 + 31)), 3 * (2 * x.2 + 1)) := fun _ => rfl
  have hTinv_eq : ∀ x : (ZMod M × ZMod M) × ZMod 5,
      permT⁻¹ x = ((5 * x.1.1 + (u2⁻¹ : (ZMod M)ˣ), x.1.2 - (u2⁻¹ : (ZMod M)ˣ) * 31), x.2 - 3) := by
    intro ⟨⟨u, z⟩, k⟩
    change (permR⁻¹ * permD) ((u, z), k) = _
    simp only [Equiv.Perm.mul_apply, permR, permD, Equiv.coe_fn_mk]
    apply Prod.ext
    · apply Prod.ext
      · calc (u2⁻¹ : (ZMod M)ˣ) * (5 * (2 * u) + 1)
            = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (5 * u) + (u2⁻¹ : (ZMod M)ˣ) := by ring
          _ = 5 * u + (u2⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, one_mul]
      · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z - 31)
            = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z - (u2⁻¹ : (ZMod M)ˣ) * 31 := by ring
          _ = z - (u2⁻¹ : (ZMod M)ˣ) * 31 := by rw [hu2_inv, one_mul]
    · calc (3 : ZMod 5) * (2 * k - 1) = ((2 : ZMod 5) * 3) * k - 3 := by ring
        _ = k - 3 := by rw [h23_5, one_mul]
  set permTau1 : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) := permT * permD * permT⁻¹ * permD⁻¹
  set permTau2 : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) := permT * permTau1 * permT⁻¹
  have hTau1_eq : ∀ (u z : ZMod M) (k : ZMod 5),
      permTau1 ((u, z), k) =
        ((u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ), z - (u2⁻¹ : (ZMod M)ˣ) * 31), k + 2) := by
    intro u z k
    simp only [permTau1, Equiv.Perm.mul_apply, hT_eq, hTinv_eq, permD, Equiv.coe_fn_mk]
    apply Prod.ext
    · apply Prod.ext
      · calc (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) *
              (2 * (2 * (5 * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1))
            = (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) *
                (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (5 * u + 1)) - 1)) := by ring
          _ = (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * (5 * u + 1) - 1)) := by rw [hu2_inv, one_mul]
          _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * u +
                (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) := by ring
          _ = u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, hu5_inv, mul_one, one_mul]
      · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * (2 * ((u2⁻¹ : (ZMod M)ˣ) * z - (u2⁻¹ : (ZMod M)ˣ) * 31)) + 31)
            = (u2⁻¹ : (ZMod M)ˣ) * (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (z - 31)) + 31) := by ring
          _ = (u2⁻¹ : (ZMod M)ˣ) * (2 * (z - 31) + 31) := by rw [hu2_inv, one_mul]
          _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z - (u2⁻¹ : (ZMod M)ˣ) * 31 := by ring
          _ = z - (u2⁻¹ : (ZMod M)ˣ) * 31 := by rw [hu2_inv, one_mul]
    · have h36 : (36 : ZMod 5) = 1 := rfl
      have h33 : (-33 : ZMod 5) = 2 := rfl
      calc (3 : ZMod 5) * (2 * (2 * (3 * k - 3)) + 1) = (36 : ZMod 5) * k + (-33 : ZMod 5) := by ring
        _ = k + 2 := by rw [h36, h33, one_mul]
  have hTau2_eq : ∀ (u z : ZMod M) (k : ZMod 5),
      permTau2 ((u, z), k) =
        ((u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2, z - (u2⁻¹ : (ZMod M)ˣ) * 31), k + 2) := by
    intro u z k
    simp only [permTau2, Equiv.Perm.mul_apply, hTinv_eq, hTau1_eq, hT_eq]
    apply Prod.ext
    · apply Prod.ext
      · calc (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) *
              (2 * (5 * u + (u2⁻¹ : (ZMod M)ˣ) + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ)) - 1))
            = (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) *
                (2 * 5 * u + ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (1 + (u5⁻¹ : (ZMod M)ˣ)) - 1)) := by ring
          _ = (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * 5 * u + (u5⁻¹ : (ZMod M)ˣ))) := by
                rw [hu2_inv, one_mul]; ring
          _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * u +
                (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2 := by ring
          _ = u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2 := by rw [hu2_inv, hu5_inv, mul_one, one_mul]
      · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * (z - (u2⁻¹ : (ZMod M)ˣ) * 31 - (u2⁻¹ : (ZMod M)ˣ) * 31) + 31)
            = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z -
                ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) *
                  ((u2⁻¹ : (ZMod M)ˣ) * 31 + (u2⁻¹ : (ZMod M)ˣ) * 31) +
                (u2⁻¹ : (ZMod M)ˣ) * 31 := by ring
          _ = z - (u2⁻¹ : (ZMod M)ˣ) * 31 := by rw [hu2_inv]; ring
    · have h6 : (6 : ZMod 5) = 1 := rfl
      have hneg3 : (-3 : ZMod 5) = 2 := rfl
      calc (3 : ZMod 5) * (2 * (k - 3 + 2) + 1) = (6 : ZMod 5) * k + (-3 : ZMod 5) := by ring
        _ = k + 2 := by rw [h6, hneg3, one_mul]
  let Realizes (w : List Bool) (g : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5)) : Prop :=
    ∀ (u z : ZMod M) (k : ZMod 5),
      ((5 ^ revWordRCount w : ℕ) : ZMod M) * (g ((u, z), k)).1.1 =
        ((2 ^ w.length : ℕ) : ZMod M) * u - (revWordConst 5 w : ZMod M) ∧
      ((2 ^ w.length : ℕ) : ZMod M) * z + (31 : ZMod M) * (revWordPhi w : ZMod M) = (g ((u, z), k)).1.2 ∧
      ((2 ^ w.length : ℕ) : ZMod 5) * k + (revWordPhi w : ZMod 5) = (g ((u, z), k)).2
  have hReal_nil : Realizes [] 1 := fun u z k => by simp [revWordRCount, revWordConst, revWordPhi]
  have hReal_D : Realizes [false] permD := fun u z k => by simp [permD, revWordRCount, revWordConst, revWordPhi]
  have hReal_R : Realizes [true] permR := by
    intro u z k
    simp only [List.length_singleton, revWordRCount, revWordConst, revWordPhi, pow_one, pow_zero,
      mul_zero, zero_add, add_zero, Nat.cast_one, mul_one, permR, Equiv.coe_fn_mk]
    refine ⟨?_, rfl, rfl⟩
    calc (5 : ZMod M) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * u - 1))
        = ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) := by ring
      _ = 2 * u - 1 := by rw [hu5_inv, one_mul]
  have hReal_mul : ∀ {w1 w2 g1 g2}, Realizes w1 g1 → Realizes w2 g2 → Realizes (w1 ++ w2) (g1 * g2) := by
    intro w1 w2 g1 g2 h1 h2 u z k
    obtain ⟨hR, hC, hP⟩ := revWord_append_b12 5 w1 w2
    rw [List.length_append, hR, hC, hP, Equiv.Perm.mul_apply]
    push_cast
    rw [pow_add, pow_add, pow_add]
    have h1' := h1 (g2 ((u, z), k)).1.1 (g2 ((u, z), k)).1.2 (g2 ((u, z), k)).2
    have h2' := h2 u z k
    push_cast at h1' h2'
    refine ⟨?_, ?_, ?_⟩
    · calc (5 : ZMod M) ^ revWordRCount w1 * (5 : ZMod M) ^ revWordRCount w2 * (g1 (g2 ((u, z), k))).1.1
          = (5 : ZMod M) ^ revWordRCount w2 * ((5 : ZMod M) ^ revWordRCount w1 * (g1 (g2 ((u, z), k))).1.1) := by ring
        _ = (5 : ZMod M) ^ revWordRCount w2 * ((2 : ZMod M) ^ w1.length * (g2 ((u, z), k)).1.1 - (revWordConst 5 w1 : ZMod M)) := by
              rw [h1'.1]
        _ = (2 : ZMod M) ^ w1.length * ((5 : ZMod M) ^ revWordRCount w2 * (g2 ((u, z), k)).1.1) -
              (5 : ZMod M) ^ revWordRCount w2 * (revWordConst 5 w1 : ZMod M) := by ring
        _ = (2 : ZMod M) ^ w1.length * ((2 : ZMod M) ^ w2.length * u - (revWordConst 5 w2 : ZMod M)) -
              (5 : ZMod M) ^ revWordRCount w2 * (revWordConst 5 w1 : ZMod M) := by rw [h2'.1]
        _ = (2 : ZMod M) ^ w1.length * (2 : ZMod M) ^ w2.length * u -
              ((2 : ZMod M) ^ w1.length * (revWordConst 5 w2 : ZMod M) +
                (5 : ZMod M) ^ revWordRCount w2 * (revWordConst 5 w1 : ZMod M)) := by ring
    · rw [← h1'.2.1, ← h2'.2.1]; ring
    · rw [← h1'.2.2, ← h2'.2.2]; ring
  have hReal_pow : ∀ {w g}, Realizes w g → ∀ n : ℕ, ∃ wn : List Bool, Realizes wn (g ^ n) := by
    intro w g hw n
    induction n with
    | zero => exact ⟨[], hReal_nil⟩
    | succ n ih =>
      rcases ih with ⟨wn, hwn⟩
      exact ⟨w ++ wn, by rw [pow_succ']; exact hReal_mul hw hwn⟩
  have hReal_inv : ∀ {w g}, Realizes w g → ∃ winv : List Bool, Realizes winv g⁻¹ := by
    intro w g hw
    have hpos : 0 < orderOf g := orderOf_pos g
    have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hinv]; exact hReal_pow hw (orderOf g - 1)
  obtain ⟨wDinv, hDinv⟩ := hReal_inv hReal_D
  have hReal_T : Realizes (wDinv ++ [true]) permT := hReal_mul hDinv hReal_R
  obtain ⟨wTinv, hTinv⟩ := hReal_inv hReal_T
  have hReal_Tau1 : Realizes (((wDinv ++ [true]) ++ [false]) ++ wTinv ++ wDinv) permTau1 :=
    hReal_mul (hReal_mul (hReal_mul hReal_T hReal_D) hTinv) hDinv
  obtain ⟨wTau1inv, hTau1inv⟩ := hReal_inv hReal_Tau1
  have hReal_Tau2 : Realizes (((wDinv ++ [true]) ++ (((wDinv ++ [true]) ++ [false]) ++ wTinv ++ wDinv)) ++ wTinv) permTau2 :=
    hReal_mul (hReal_mul hReal_T hReal_Tau1) hTinv
  obtain ⟨wTau2inv, hTau2inv⟩ := hReal_inv hReal_Tau2
  obtain ⟨wTau2_5, hTau2_5⟩ := hReal_pow hReal_Tau2 5
  set permH : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) := permTau1 * permTau2⁻¹
  set permV : Equiv.Perm ((ZMod M × ZMod M) × ZMod 5) := permTau2 ^ 5 * permTau1⁻¹
  have hReal_H : ∃ wH, Realizes wH permH := ⟨_, hReal_mul hReal_Tau1 hTau2inv⟩
  have hReal_V : ∃ wV, Realizes wV permV := ⟨_, hReal_mul hTau2_5 hTau1inv⟩
  have hTau1inv_eq : ∀ (u z : ZMod M) (k : ZMod 5),
      permTau1⁻¹ ((u, z), k) =
        ((u - (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ), z + (u2⁻¹ : (ZMod M)ˣ) * 31), k - 2) := by
    intro u z k
    apply permTau1.injective
    have hinv : permTau1 (permTau1⁻¹ ((u, z), k)) = ((u, z), k) := permTau1.apply_symm_apply ((u, z), k)
    rw [hinv, hTau1_eq]
    apply Prod.ext
    · apply Prod.ext <;> ring
    · ring
  have hTau2inv_eq : ∀ (u z : ZMod M) (k : ZMod 5),
      permTau2⁻¹ ((u, z), k) =
        ((u - (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2, z + (u2⁻¹ : (ZMod M)ˣ) * 31), k - 2) := by
    intro u z k
    apply permTau2.injective
    have hinv : permTau2 (permTau2⁻¹ ((u, z), k)) = ((u, z), k) := permTau2.apply_symm_apply ((u, z), k)
    rw [hinv, hTau2_eq]
    apply Prod.ext
    · apply Prod.ext <;> ring
    · ring
  have hTau2_pow : ∀ (n : ℕ) (u z : ZMod M) (k : ZMod 5),
      (permTau2 ^ n) ((u, z), k) =
        ((u + (n : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2),
          z - (n : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * 31)), k + (n : ZMod 5) * 2) := by
    intro n
    induction n with
    | zero => intro u z k; simp
    | succ n ih =>
      intro u z k
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hTau2_eq]
      apply Prod.ext
      · apply Prod.ext <;> (push_cast; ring)
      · push_cast; ring
  set du : ZMod M := 2 * (u5⁻¹ : (ZMod M)ˣ) ^ 2
  have hH_eq : ∀ (u z : ZMod M) (k : ZMod 5), permH ((u, z), k) = ((u + du, z), k) := by
    intro u z k
    simp only [permH, Equiv.Perm.mul_apply, hTau2inv_eq, hTau1_eq]
    apply Prod.ext
    · apply Prod.ext
      · dsimp only [du]
        calc u - (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2 + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ)
            = u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) * (((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) - (u5⁻¹ : (ZMod M)ˣ)) := by
                rw [hu5_inv]; ring
          _ = u + 2 * ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (u5⁻¹ : (ZMod M)ˣ) ^ 2 := by ring
          _ = u + 2 * (u5⁻¹ : (ZMod M)ˣ) ^ 2 := by rw [hu2_inv, mul_one]
      · ring
    · ring
  have hV_eq : ∀ (u z : ZMod M) (k : ZMod 5), permV ((u, z), k) = ((u, z - 62), k + 3) := by
    intro u z k
    simp only [permV, Equiv.Perm.mul_apply, hTau1inv_eq, hTau2_pow]
    apply Prod.ext
    · apply Prod.ext
      · calc u - (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) +
              (5 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) ^ 2)
            = u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) * (((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) - 1) := by ring
          _ = u := by rw [hu5_inv, sub_self, mul_zero, add_zero]
      · calc z + (u2⁻¹ : (ZMod M)ˣ) * 31 - (5 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * 31)
            = z - 62 * ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) := by ring
          _ = z - 62 := by rw [hu2_inv, mul_one]
    · have h8 : (-2 + (5 : ZMod 5) * 2 : ZMod 5) = 3 := rfl
      calc k - 2 + (5 : ZMod 5) * 2 = k + (-2 + (5 : ZMod 5) * 2) := by ring
        _ = k + 3 := by rw [h8]
  have hH_pow : ∀ (n : ℕ) (u z : ZMod M) (k : ZMod 5), (permH ^ n) ((u, z), k) = ((u + (n : ZMod M) * du, z), k) := by
    intro n
    induction n with
    | zero => intro u z k; simp
    | succ n ih =>
      intro u z k
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hH_eq]
      apply Prod.ext
      · apply Prod.ext
        · push_cast; ring
        · rfl
      · rfl
  have hV_pow : ∀ (n : ℕ) (u z : ZMod M) (k : ZMod 5),
      (permV ^ n) ((u, z), k) = ((u, z - (n : ZMod M) * 62), k + (n : ZMod 5) * 3) := by
    intro n
    induction n with
    | zero => intro u z k; simp
    | succ n ih =>
      intro u z k
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hV_eq]
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · push_cast; ring
      · push_cast; ring
  have hudu : IsUnit du := by dsimp only [du]; exact u2.isUnit.mul (u5⁻¹.isUnit.pow 2)
  have hu310 : IsUnit (310 : ZMod M) := (ZMod.isUnit_iff_coprime 310 M).mpr hcop.symm
  have hu3M : IsUnit ((3 * M : ℕ) : ZMod 5) :=
    (ZMod.isUnit_iff_coprime (3 * M) 5).mpr ((by decide : Nat.Coprime 3 5).mul_left hcop5.symm)
  rcases hudu with ⟨udu, hudu_eq⟩
  rcases hu310 with ⟨u310, hu310_eq⟩
  rcases hu3M with ⟨u3M, hu3M_eq⟩
  obtain ⟨wH, hwH⟩ := hReal_H
  obtain ⟨wV, hwV⟩ := hReal_V
  intro u0 z0 u1 z1 k0 k1
  set jH : ℕ := ((u1 - u0) * ((udu⁻¹ : (ZMod M)ˣ) : ZMod M)).val
  set jZ : ℕ := ((z0 - z1) * ((u310⁻¹ : (ZMod M)ˣ) : ZMod M)).val
  set jK : ℕ := ((k1 - k0) * ((u3M⁻¹ : (ZMod 5)ˣ) : ZMod 5)).val
  obtain ⟨wHj, hwHj⟩ := hReal_pow hwH jH
  obtain ⟨wV5, hwV5⟩ := hReal_pow hwV (5 * jZ)
  obtain ⟨wVM, hwVM⟩ := hReal_pow hwV (M * jK)
  refine ⟨wHj ++ (wV5 ++ wVM), ?_⟩
  have hhit : (permH ^ jH * (permV ^ (5 * jZ) * permV ^ (M * jK))) ((u0, z0), k0) = ((u1, z1), k1) := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hV_pow, hV_pow, hH_pow]
    apply Prod.ext
    · apply Prod.ext
      · dsimp only [jH]; rw [ZMod.natCast_zmod_val, mul_assoc, ← hudu_eq, Units.inv_mul, mul_one]; ring
      · have hM0 : (M : ZMod M) = 0 := ZMod.natCast_self M
        push_cast
        rw [hM0, zero_mul, zero_mul, sub_zero]
        have h310_eq : (5 : ZMod M) * (jZ : ZMod M) * 62 = (jZ : ZMod M) * (310 : ZMod M) := by ring
        rw [h310_eq]
        dsimp only [jZ]; rw [ZMod.natCast_zmod_val, mul_assoc, ← hu310_eq, Units.inv_mul, mul_one]; ring
    · have h50 : (5 : ZMod 5) = 0 := rfl
      push_cast
      rw [h50, zero_mul, zero_mul, add_zero]
      have h3M_eq : (M : ZMod 5) * (jK : ZMod 5) * 3 = (jK : ZMod 5) * ((3 * M : ℕ) : ZMod 5) := by
        push_cast; ring
      rw [h3M_eq]
      dsimp only [jK]; rw [ZMod.natCast_zmod_val, mul_assoc, ← hu3M_eq, Units.inv_mul, mul_one]; ring
  have hspec := hReal_mul hwHj (hReal_mul hwV5 hwVM) u0 z0 k0
  rwa [hhit] at hspec

end TwoDCommutators

/-!
## §2. Exact Prime-by-Prime Adelic Obstructions & Unique-`3x + 1` Adelic Completeness (`[JI3B]`)
-/

section PrimeByPrimeLocks

/-- **Exact `q ∣ (p - 1)` Diagonal-Lock Theorem (`[JI3B]`, 4-Line Proof!)**:
For EVERY `r ≥ 2` (`p := 2^r - 1`), EVERY divisor `q ∣ (p - 1)` (`q ≥ 1`, odd OR even!), and EVERY
`n : ℕ` with `affReachesOne p n`:
1. There exists an integer `zn : ℤ` with `(p : ℤ_[2]) * Φ_p(n) = -(zn : ℤ_[2])`, AND
2. For EVERY such `zn : ℤ`, **`(zn : ZMod q) = (n : ZMod q)`** permanently on `100%` of `B_p(1)`! -/
theorem mersenne_prime_q_div_p_minus_one_diagonal_lock {r q : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hq : q ∣ (2 ^ r - 1 - 1)) :
    let p : ℕ := 2 ^ r - 1
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ n : ℕ, affReachesOne p n →
      (∃ zn : ℤ, (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(zn : ℤ_[2])) ∧
      (∀ zn : ℤ, (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(zn : ℤ_[2]) →
        (zn : ZMod q) = (n : ZMod q)) := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b12 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b12 hr
  have hp_odd : p % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  have hPhi1 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 :=
    (mersenne_prime_affPhi_exact_a_adic_sphere hr hp).1
  have hp_modq : (p : ZMod q) = 1 := by
    rcases hq with ⟨w, hw⟩
    have hp_eq : p = 1 + q * w := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod q) hp_eq
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using hc
  intro n hreach
  rcases hreach with ⟨s, hs⟩
  have hmain : ∃ zn : ℤ,
      (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(zn : ℤ_[2]) ∧
      (zn : ZMod q) = (n : ZMod q) := by
    induction s generalizing n with
    | zero =>
      simp only [Function.iterate_zero_apply] at hs
      refine ⟨1, ?_, by simp [hs]⟩
      rw [hs, Nat.cast_one]; exact hPhi1
    | succ s ih =>
      rw [Function.iterate_succ_apply] at hs
      obtain ⟨zn', hPhi', hmod'⟩ := ih (affCompStepNat p n) hs
      have hstep := affPhi_step_nat_b12 p ha (by decide : Odd (1 : ℤ)) n
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, zero_add] at hstep
        refine ⟨2 * zn', ?_, ?_⟩
        · have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hstep
          push_cast
          linear_combination hmul + 2 * hPhi'
        · have hn2 : 2 * affCompStepNat p n = n := by
            unfold affCompStepNat; simp only [hev, ↓reduceIte]; omega
          have hc := congrArg (Nat.cast : ℕ → ZMod q) hn2
          push_cast at hc ⊢
          rw [hmod', hc]
      · simp only [hev, ↓reduceIte] at hstep
        refine ⟨2 * zn' - (p : ℤ), ?_, ?_⟩
        · have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hstep
          push_cast
          linear_combination hmul + 2 * hPhi'
        · have hpn_odd : (p * n) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]; omega
          have hn2 : 2 * affCompStepNat p n = p * n + 1 := by
            unfold affCompStepNat; simp only [hev, ↓reduceIte]; omega
          have hc := congrArg (Nat.cast : ℕ → ZMod q) hn2
          push_cast at hc ⊢
          rw [hmod', hc, hp_modq]; ring
  rcases hmain with ⟨zn0, hPhi0, hmod0⟩
  refine ⟨⟨zn0, hPhi0⟩, ?_⟩
  intro zn hPhi
  have hneg : (zn : ℤ_[2]) = (zn0 : ℤ_[2]) := by linear_combination hPhi - hPhi0
  have heq : zn = zn0 := Int.cast_injective hneg
  rw [heq]; exact hmod0

/-- **`5x + 1` Exact `q = 31` Coset-Lock Theorem (`[JI3B]`, 5-Line Proof!)**:
For EVERY `n ∈ B_5(1)`:
1. There exists `Kn : ℤ` with `(31 : ℤ_[2]) * Φ_5(n) = (Kn : ℤ_[2])`,
2. For EVERY such `Kn : ℤ`, **`∃ j < 5, (Kn : ZMod 31) = (-3 : ZMod 31) * (2 : ZMod 31) ^ j`**
   (permanently trapped inside the `5`-element coset `-3 · ⟨2⟩_{31} = {7, 14, 19, 25, 28} ⊂ ZMod 31`),
3. Explicitly misses `26/31` of `ZMod 31` (e.g., `(0 : ZMod 31)` and `(1 : ZMod 31)` are NEVER attained)! -/
theorem five_x_plus_one_mod31_coset_lock :
    let ha5 : Odd (5 : ℤ) := by decide
    (∀ n : ℕ, affReachesOne 5 n →
      (∃ Kn : ℤ, (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (Kn : ℤ_[2])) ∧
      (∀ Kn : ℤ, (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (Kn : ℤ_[2]) →
        ∃ j < 5, (Kn : ZMod 31) = (-3 : ZMod 31) * (2 : ZMod 31) ^ j)) ∧
    (∀ j < 5, (0 : ZMod 31) ≠ (-3 : ZMod 31) * (2 : ZMod 31) ^ j ∧
      (1 : ZMod 31) ≠ (-3 : ZMod 31) * (2 : ZMod 31) ^ j) := by
  dsimp only
  have ha5 : Odd (5 : ℤ) := by decide
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
  have h25_31 : (2 : ZMod 31) ^ 5 = 1 := rfl
  have h31_0 : (31 : ZMod 31) = 0 := rfl
  refine ⟨?_, ?_⟩
  · intro n hreach
    rcases hreach with ⟨s, hs⟩
    have hmain : ∃ Kn : ℤ,
        (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (Kn : ℤ_[2]) ∧
        ∃ j < 5, (Kn : ZMod 31) = (-3 : ZMod 31) * (2 : ZMod 31) ^ j := by
      induction s generalizing n with
      | zero =>
        simp only [Function.iterate_zero_apply] at hs
        refine ⟨-3, ?_, ⟨0, by decide, by simp⟩⟩
        rw [hs, Nat.cast_one]; exact hPhi1
      | succ s ih =>
        rw [Function.iterate_succ_apply] at hs
        obtain ⟨Kn', hPhi', j', hj'_lt, hj'_eq⟩ := ih (affCompStepNat 5 n) hs
        have hstep := affPhi_step_nat_b12 5 ha5 (by decide : Odd (1 : ℤ)) n
        have hpow_shift : (2 : ZMod 31) * (2 : ZMod 31) ^ j' = (2 : ZMod 31) ^ ((j' + 1) % 5) := by
          rw [← pow_succ']
          by_cases h4 : j' = 4
          · subst h4; simpa using h25_31
          · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte, zero_add] at hstep
          refine ⟨2 * Kn', ?_, ⟨(j' + 1) % 5, Nat.mod_lt _ (by decide), ?_⟩⟩
          · have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hstep
            push_cast; linear_combination hmul + 2 * hPhi'
          · push_cast; rw [hj'_eq, ← hpow_shift]; ring
        · simp only [hev, ↓reduceIte] at hstep
          refine ⟨31 + 2 * Kn', ?_, ⟨(j' + 1) % 5, Nat.mod_lt _ (by decide), ?_⟩⟩
          · have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hstep
            push_cast; linear_combination hmul + 2 * hPhi'
          · push_cast; rw [h31_0, zero_add, hj'_eq, ← hpow_shift]; ring
    rcases hmain with ⟨Kn0, hPhi0, hcos0⟩
    refine ⟨⟨Kn0, hPhi0⟩, ?_⟩
    intro Kn hPhi
    have hEq : (Kn : ℤ_[2]) = (Kn0 : ℤ_[2]) := hPhi.symm.trans hPhi0
    have heq : Kn = Kn0 := Int.cast_injective hEq
    rwa [heq]
  · intro j hj
    interval_cases j <;> decide

/-- **Unique-`3x + 1` Adelic Completeness Criterion (`[JI3B]`)**:
Among ALL Mersenne numbers `p := 2^r - 1` (`r ≥ 2`), `p - 1 = 2^r - 2 = 2 (2^{r - 1} - 1)` is free of odd prime
divisors **IF AND ONLY IF `r = 2` (`p = 3`)**! Thus `3x + 1` is UNIQUE among all Mersenne maps in having ZERO
extra prime diagonal locks anywhere across `q ≥ 5`! -/
theorem unique_collatz_mersenne_odd_lock_free {r : ℕ} (hr : 2 ≤ r) :
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → ¬ q ∣ (2 ^ r - 1 - 1)) ↔ r = 2 := by
  constructor
  · intro hno
    by_contra hne
    have hr3 : 3 ≤ r := by omega
    set m : ℕ := 2 ^ (r - 1) - 1
    have hm3 : 3 ≤ m := by
      have h4 : 4 ≤ 2 ^ (r - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [m]; omega
    have hm_odd : m % 2 = 1 := by
      have h2 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
        conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
      have h1 : 1 ≤ 2 ^ (r - 2) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [m]; omega
    set q : ℕ := m.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_ne2 : q ≠ 2 := by
      intro hq2; rw [hq2] at hq_dvd_m; omega
    have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hm_dvd : m ∣ (2 ^ r - 1 - 1) := by
      refine ⟨2, ?_⟩
      have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [m]; omega
    exact hno q hq_prime hq3 (dvd_trans hq_dvd_m hm_dvd)
  · rintro rfl q hq hq3 hdvd
    change q ∣ 2 at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega

end PrimeByPrimeLocks

/-!
## §3. Grand Full Adelic Graph Density for ALL Mersenne Primes & Collatz `3x + 1` (`[JH3B]` + `[JI3]`)
-/

section GrandFullAdelicMersenne

/-- Closed-form `(0, 0) mod M` anchor `n00 ∈ B_p(1)` for EVERY Mersenne prime `p = 2^r - 1`
and EVERY `M ≥ 1` coprime to `2 p (p - 1)` (ZERO search!). -/
private theorem mersenne_anchor_00_mod_M_b12 {r M : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hM : 1 ≤ M)
    (hcopM : Nat.Coprime M (2 * (2 ^ r - 1) * (2 ^ r - 1 - 1))) :
    let p : ℕ := 2 ^ r - 1
    ∃ (n00 : ℕ) (zn00 : ℤ),
      0 < n00 ∧
      affReachesOne p n00 ∧
      (p : ℤ_[2]) * affPhi (p : ℤ) 1 (mersenne_odd_b12 hr) (by decide : Odd (1 : ℤ)) (n00 : ℤ_[2]) = -(zn00 : ℤ_[2]) ∧
      (n00 : ZMod M) = 0 ∧
      (zn00 : ZMod M) = 0 := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b12 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b12 hr
  have ha_odd : p % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  have hcop2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2pM : Nat.Coprime M (2 * p) := hcopM.coprime_dvd_right (dvd_mul_right (2 * p) (p - 1))
  have hcop_pm1 : Nat.Coprime M (p - 1) := hcopM.coprime_dvd_right (dvd_mul_left (p - 1) (2 * p))
  have hcop2M : Nat.Coprime 2 M := (hcop2pM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcop2pM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hPhi1 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 :=
    (mersenne_prime_affPhi_exact_a_adic_sphere hr hp).1
  -- Step 1: Obtain `2D` commutator word `WA` sending `(0, 1 - p) ↦ (0, 0)` in `(ZMod M)^2`!
  have huc_negp : IsUnit ((-(p : ℤ) : ℤ) : ZMod M) := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime p M).mpr hcoppM).neg
  obtain ⟨WA, hWA_u, hWA_z⟩ :=
    (all_odd_prime_2d_commutator_and_transitivity (p := p) (c := -(p : ℤ)) ha_odd hM hcop2pM).2
      hcop_pm1 huc_negp 0 (1 - (p : ZMod M)) 0 0
  simp only [mul_zero, zero_sub] at hWA_u
  set NA : ℕ := WA.length
  set rA : ℕ := revWordRCount WA
  set CA : ℕ := revWordConst p WA
  set PhiA : ℕ := revWordPhi WA
  have hCA_modM : (CA : ZMod M) = 0 := by linear_combination hWA_u
  -- Step 2: Build `v` (`t = 0`) with `v ≡ 0 (mod M)`, `zv ≡ 1 - p (mod M)`, `v ≡ CA / 2^NA (mod p^LA)`, `CA + 1 ≤ v`!
  set LA : ℕ := max rA 1
  have hLA1 : 1 ≤ LA := le_max_right rA 1
  have : NeZero (p ^ LA) := ⟨pow_ne_zero LA hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ NA) (p ^ LA)).mpr ((hcop2p.pow_left NA).pow_right LA) with ⟨u2NAL, hu2NAL⟩
  set Xv : ℕ := ((CA : ZMod (p ^ LA)) * ((u2NAL⁻¹ : (ZMod (p ^ LA))ˣ) : ZMod (p ^ LA))).val
  have h2NA_Xv : ((2 ^ NA : ℕ) : ZMod (p ^ LA)) * (Xv : ZMod (p ^ LA)) = (CA : ZMod (p ^ LA)) := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val, ← hu2NAL, mul_left_comm, Units.mul_inv, mul_one]
  set EM : ℕ := orderOf (((2 ^ r : ℕ) : ZMod M))
  have hEM1 : 1 ≤ EM := orderOf_unit_zmod_pos_b12 hM (hcop2M.pow_left r)
  set e : ℕ := EM.factorization p
  set u0Word : List Bool := true :: List.replicate (r * EM - 1) false
  set fWord : List Bool := true :: List.replicate (r - 1) false
  set feWord : List Bool := (List.replicate e fWord).flatten
  set w11 : List Bool := u0Word ++ feWord
  have hEM_r_ge2 : 2 ≤ r * EM := by
    calc 2 ≤ r := hr
      _ = r * 1 := (mul_one r).symm
      _ ≤ r * EM := Nat.mul_le_mul_left r hEM1
  have hu0_len : u0Word.length = r * EM := by simp [u0Word]; omega
  have hu0_R : revWordRCount u0Word = 1 := by
    simp [u0Word, revWordRCount, (revWord_replicate_false_b12 p (r * EM - 1)).1]
  have hu0_C : revWordConst p u0Word = 1 := by
    simp [u0Word, revWordConst, (revWord_replicate_false_b12 p (r * EM - 1)).1,
      (revWord_replicate_false_b12 p (r * EM - 1)).2.1]
  have hu0_Phi : revWordPhi u0Word = 1 := by
    simp [u0Word, revWordPhi, (revWord_replicate_false_b12 p (r * EM - 1)).2.2]
  have hf_len : fWord.length = r := by simp [fWord]; omega
  have hf_R : revWordRCount fWord = 1 := by
    simp [fWord, revWordRCount, (revWord_replicate_false_b12 p (r - 1)).1]
  have hf_C : revWordConst p fWord = 1 := by
    simp [fWord, revWordConst, (revWord_replicate_false_b12 p (r - 1)).1,
      (revWord_replicate_false_b12 p (r - 1)).2.1]
  have hfe_fix : revWordRCount feWord = e ∧
      revWordConst p feWord ≤ 2 ^ feWord.length * 1 ∧
      p ^ revWordRCount feWord * 1 = 2 ^ feWord.length * 1 - revWordConst p feWord := by
    dsimp only [feWord]
    induction e with
    | zero => simp [revWordRCount, revWordConst]
    | succ e' ihe =>
      rw [List.replicate_succ, List.flatten_cons]
      have h1_le : revWordConst p fWord ≤ 2 ^ fWord.length * 1 := by
        rw [hf_C, hf_len, mul_one]
        have : 4 ≤ 2 ^ r := by calc 4 = 2 ^ 2 := by decide
                                    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        omega
      have h1_eq : p ^ revWordRCount fWord * 1 = 2 ^ fWord.length * 1 - revWordConst p fWord := by
        rw [hf_R, hf_C, hf_len]; simp [p]
      obtain ⟨hcomp_le, hcomp_eq⟩ := revWord_fixed_compose_b12 ihe.2.2 ihe.2.1 h1_eq h1_le
      have hR := (revWord_append_b12 p fWord (List.replicate e' fWord).flatten).1
      rw [hR, hf_R, ihe.1, add_comm]
      exact ⟨rfl, hcomp_le, by rw [hR, hf_R, ihe.1, add_comm] at hcomp_eq; exact hcomp_eq⟩
  set z0 : ℕ := (2 ^ (r * EM) - 1) / p
  have hp_dvd_z0 : p ∣ (2 ^ (r * EM) - 1) := by rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ r) EM
  have hpz0 : p * z0 = 2 ^ (r * EM) - 1 := Nat.mul_div_cancel' hp_dvd_z0
  have hz0_modM : (z0 : ZMod M) = 0 := by
    have h2rEM_M : (((2 ^ r : ℕ) : ZMod M) ^ EM) = 1 := pow_orderOf_eq_one _
    have h2rEM_M' : ((2 ^ (r * EM) : ℕ) : ZMod M) = 1 := by
      simpa only [pow_mul, Nat.cast_pow] using h2rEM_M
    have hge1 := Nat.one_le_pow (r * EM) 2 (by decide)
    have hpz0_M : (p : ZMod M) * (z0 : ZMod M) = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod M) hpz0
      rw [Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_one, h2rEM_M', sub_self] at hc
      exact hc
    exact ((ZMod.isUnit_iff_coprime p M).mpr hcoppM).mul_left_cancel (by rw [mul_zero]; exact hpz0_M)
  have hu0_to_z0 : revWordConst p u0Word ≤ 2 ^ u0Word.length * 1 ∧
      p ^ revWordRCount u0Word * z0 = 2 ^ u0Word.length * 1 - revWordConst p u0Word := by
    rw [hu0_C, hu0_len, hu0_R, pow_one, mul_one]
    exact ⟨Nat.one_le_pow (r * EM) 2 (by decide), hpz0⟩
  obtain ⟨hw11_le, hw11_z0⟩ := revWord_fixed_compose_b12 hfe_fix.2.2 hfe_fix.2.1 hu0_to_z0.2 hu0_to_z0.1
  set N11 : ℕ := w11.length
  set C11 : ℕ := revWordConst p w11
  set Phi11 : ℕ := revWordPhi w11
  have hw11_R : revWordRCount w11 = e + 1 := by
    dsimp only [w11]; rw [(revWord_append_b12 p u0Word feWord).1, hu0_R, hfe_fix.1, add_comm]
  have hw11_z0' : p ^ (e + 1) * z0 = 2 ^ N11 - C11 := by
    change p ^ revWordRCount w11 * z0 = 2 ^ N11 * 1 - C11 at hw11_z0
    rwa [hw11_R, mul_one] at hw11_z0
  have hzv0_eq : (2 : ℤ) ^ N11 - (p : ℤ) * (Phi11 : ℤ) = (2 : ℤ) ^ (r * EM) - (p : ℤ) := by
    have hz0_pos : 0 < z0 := by
      have hge4 : 4 ≤ 2 ^ (r * EM) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (r * EM) := Nat.pow_le_pow_right (by decide) hEM_r_ge2
      by_contra h0; have hz00 : z0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz00, mul_zero] at hpz0; omega
    have hlt_11 : C11 < 2 ^ N11 * 1 := by
      have h1 : 0 < p ^ (e + 1) * z0 := Nat.mul_pos (Nat.pow_pos hp.pos) hz0_pos
      rw [mul_one]; omega
    have hdvd_11 : p ^ revWordRCount w11 ∣ (2 ^ N11 * 1 - C11) := by
      rw [hw11_R, mul_one]; exact ⟨z0, hw11_z0'.symm⟩
    have hpb_11 := revWord_pullback_law ha_odd w11 1 hlt_11 hdvd_11
    have hz0_eq_11 : (2 ^ N11 * 1 - C11) / p ^ revWordRCount w11 = z0 := by
      rw [hw11_R, mul_one, ← hw11_z0', Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
    rw [hz0_eq_11] at hpb_11
    have hlt_u0 : revWordConst p u0Word < 2 ^ u0Word.length * 1 := by
      rw [hu0_C, hu0_len, mul_one]
      calc 1 < 4 := by decide
        _ = 2 ^ 2 := by decide
        _ ≤ 2 ^ (r * EM) := Nat.pow_le_pow_right (by decide) hEM_r_ge2
    have hdvd_u0 : p ^ revWordRCount u0Word ∣ (2 ^ u0Word.length * 1 - revWordConst p u0Word) :=
      ⟨z0, hu0_to_z0.2.symm⟩
    have hpb_u0 := revWord_pullback_law ha_odd u0Word 1 hlt_u0 hdvd_u0
    have hz0_eq_u0 : (2 ^ u0Word.length * 1 - revWordConst p u0Word) / p ^ revWordRCount u0Word = z0 := by
      rw [← hu0_to_z0.2, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
    rw [hz0_eq_u0, hu0_len, hu0_Phi] at hpb_u0
    have hu1 := affPhi_nat_unroll_b12 ha N11 z0
    rw [hpb_11.2.1, hpb_11.2.2, Nat.cast_one] at hu1
    have hu2 := affPhi_nat_unroll_b12 ha (r * EM) z0
    rw [hpb_u0.2.1, hpb_u0.2.2, Nat.cast_one] at hu2
    have hm1 := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu1
    have hm2 := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu2
    have hEq2 : (((2 : ℤ) ^ N11 - (p : ℤ) * (Phi11 : ℤ) : ℤ) : ℤ_[2]) =
        (((2 : ℤ) ^ (r * EM) - (p : ℤ) : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination (hm1 - hm2) + ((2 : ℤ_[2]) ^ N11 - (2 : ℤ_[2]) ^ (r * EM)) * hPhi1
    exact Int.cast_injective hEq2
  set Nbig : ℕ := LA + e + 2
  have hNbig_eq : e + 1 + (LA + 1) = Nbig := by dsimp only [Nbig]; omega
  have : NeZero (p ^ Nbig) := ⟨pow_ne_zero Nbig hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ (N11 + r)) (p ^ Nbig)).mpr
    ((hcop2p.pow_left (N11 + r)).pow_right Nbig) with ⟨u2N11r, hu2N11r⟩
  set rhs_q_Z : ZMod (p ^ Nbig) :=
    1 + (((p ^ (e + 2) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
      ((u2N11r⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))
  have h2N11r_rhsq : ((2 ^ (N11 + r) : ℕ) : ZMod (p ^ Nbig)) * (rhs_q_Z - 1) =
      ((p ^ (e + 2) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (p ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu2N11r, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod : rhs_q_Z.val % p ^ (e + 1) = 1 := by
    have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero (e + 1) hp.ne_zero⟩
    have hproj : ZMod.castHom (pow_dvd_pow p (by omega : e + 1 ≤ Nbig)) (ZMod (p ^ (e + 1))) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow p (by omega : e + 1 ≤ Nbig)) (ZMod (p ^ (e + 1)))
          (1 + (((p ^ (e + 2) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
            ((u2N11r⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))) := rfl
    conv at hproj => lhs; rw [← ZMod.natCast_zmod_val rhs_q_Z, map_natCast]
    conv at hproj => rhs; rw [map_add, map_one, map_mul, map_mul, map_natCast]
    have hpe2_0 : ((p ^ (e + 2) : ℕ) : ZMod (p ^ (e + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
    rw [hpe2_0, zero_mul, zero_mul, add_zero] at hproj
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_q_Z.val 1 (p ^ (e + 1))).mp (by simpa using hproj)
    have hpe1_gt1 : 1 < p ^ (e + 1) := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hpe1_gt1] at hmod
  have h2r_1p : 2 ^ r = 1 + p * 1 := by omega
  have hnd1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd (by decide) h) (by omega)
  have hsylow := odd_prime_pow_E_sylow_surj_b12 hp hp3 hnd1 hEM1 (LA + 1)
  dsimp only at hsylow
  rw [← h2r_1p, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod
  set S : ℕ := (CA + 2) * p ^ (e + 2)
  set q : ℕ := q0 + S * p ^ (LA + 1)
  have hB_q_mod : ((2 ^ r) ^ EM) ^ q ≡ rhs_q_Z.val [MOD p ^ Nbig] := by
    have hpow1 : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ (p ^ (LA + 1))) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q) =
        ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * p ^ (LA + 1)), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    have hmod_shift : ((2 ^ r) ^ EM) ^ q ≡ ((2 ^ r) ^ EM) ^ q0 [MOD p ^ Nbig] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using hZ
    exact hmod_shift.trans hq0_mod
  set u0 : ℕ := mersenneOneOddNat r (q * EM) 0
  have hp_dvd_u0 : p ∣ (2 ^ (r * (q * EM + 1)) - 1) := by
    rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ r) (q * EM + 1)
  have hpu0 : p * u0 = 2 ^ (r * (q * EM + 1)) - 1 := by
    dsimp only [u0, mersenneOneOddNat]; rw [pow_zero, one_mul]; exact Nat.mul_div_cancel' hp_dvd_u0
  have h2_qEM_eq : ((2 ^ r) ^ EM) ^ q = 2 ^ (r * (q * EM)) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hqEM_ge1 : 1 ≤ 2 ^ (r * (q * EM)) := Nat.one_le_pow _ 2 (by decide)
  have h2splitZ : (2 : ℤ) ^ (r * (q * EM + 1)) = (2 : ℤ) ^ r * (2 : ℤ) ^ (r * (q * EM)) := by
    rw [← pow_add]; congr 1; ring
  have hpZ : (p : ℤ) = (2 : ℤ) ^ r - 1 := by
    dsimp only [p]; rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; push_cast; rfl
  have hrel_u0 : p * (2 ^ N11 * u0 - C11) =
      2 ^ (N11 + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 := by
    have h1Z : (2 : ℤ) ^ N11 * ((2 : ℤ) ^ (r * (q * EM + 1)) - 1) =
        (2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) * (2 : ℤ) ^ N11 := by
      rw [h2splitZ, pow_add, hpZ]; ring
    have hle_u0 : C11 ≤ 2 ^ N11 * u0 := by
      have hu0_ge1 : 1 ≤ u0 := by
        by_contra h0; have hu00 : u0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hu00, mul_zero] at hpu0
        have hr_ge2 : 2 ≤ r * (q * EM + 1) := by
          calc 2 ≤ r := hr
            _ = r * 1 := (mul_one r).symm
            _ ≤ r * (q * EM + 1) := Nat.mul_le_mul_left r (Nat.succ_pos _)
        have : 4 ≤ 2 ^ (r * (q * EM + 1)) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (r * (q * EM + 1)) := Nat.pow_le_pow_right (by decide) hr_ge2
        omega
      calc C11 ≤ 2 ^ N11 * 1 := hw11_le
        _ ≤ 2 ^ N11 * u0 := Nat.mul_le_mul_left _ hu0_ge1
    have hpe2Z : (p : ℤ) ^ (e + 2) = (p : ℤ) * (p : ℤ) ^ (e + 1) := by
      rw [show e + 2 = (e + 1) + 1 by omega, pow_succ']
    zify [hle_u0, hqEM_ge1]
    have hpu0Z : (p : ℤ) * (u0 : ℤ) = (2 : ℤ) ^ (r * (q * EM + 1)) - 1 := by
      have hge := Nat.one_le_pow (r * (q * EM + 1)) 2 (by decide)
      zify [hge] at hpu0; exact hpu0
    have hz0Z : (p : ℤ) ^ (e + 1) * (z0 : ℤ) = (2 : ℤ) ^ N11 - (C11 : ℤ) := by
      have hle' : C11 ≤ 2 ^ N11 := by simpa using hw11_le
      zify [hle'] at hw11_z0'; exact hw11_z0'
    rw [hpe2Z]
    linear_combination (2 : ℤ) ^ N11 * hpu0Z + h1Z - (p : ℤ) * hz0Z
  have hcong_Nbig : (p : ℤ) ^ Nbig ∣
      ((2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) := by
    have hz0 : ((((2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) -
        (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) : ℤ) : ZMod (p ^ Nbig)) = 0 := by
      have hB_Z : ((2 ^ (r * (q * EM)) : ℕ) : ZMod (p ^ Nbig)) = rhs_q_Z := by
        rw [← h2_qEM_eq]
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB_q_mod
        rwa [ZMod.natCast_zmod_val] at hc
      have h2' := h2N11r_rhsq
      push_cast at h2' ⊢
      rw [← hB_Z] at h2'
      push_cast at h2'
      linear_combination h2'
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ Nbig)).mp hz0
  have hpe2_dvd_num : p ^ (e + 2) ∣ (2 ^ (N11 + r) * (2 ^ (r * (q * EM)) - 1)) := by
    have hd_Z : (p : ℤ) ^ (e + 2) ∣
        ((2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : e + 2 ≤ Nbig)) hcong_Nbig
    have hd_Z' : (p : ℤ) ^ (e + 2) ∣ ((2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1)) := by
      have hrew : (2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) =
          ((2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) +
            (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by ring
      rw [hrew]; exact dvd_add hd_Z (dvd_mul_right _ _)
    have hcast : ((2 ^ (N11 + r) * (2 ^ (r * (q * EM)) - 1) : ℕ) : ℤ) =
        (2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hqEM_ge1]; push_cast; rfl
    rw [← hcast] at hd_Z'; exact_mod_cast hd_Z'
  have hpe1_dvd_u0 : p ^ revWordRCount w11 ∣ (2 ^ N11 * u0 - C11) := by
    rw [hw11_R]
    have hdiv_p : p * p ^ (e + 1) ∣ p * (2 ^ N11 * u0 - C11) := by
      rw [hrel_u0, ← pow_succ']
      exact dvd_add hpe2_dvd_num (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdiv_p
  have hq_ge_S : S ≤ q := by
    dsimp only [q]
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * p ^ (LA + 1) := Nat.mul_le_mul_left S (Nat.one_le_pow (LA + 1) p hp.pos)
      _ ≤ q0 + S * p ^ (LA + 1) := Nat.le_add_left _ _
  have h2_qEM_gt_S : S < 2 ^ (r * (q * EM)) := by
    have hq_le : q ≤ r * (q * EM) := by
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * EM := Nat.mul_le_mul_left q hEM1
        _ ≤ r * (q * EM) := Nat.le_mul_of_pos_left _ (by omega)
    calc S ≤ q := hq_ge_S
      _ < 2 ^ q := Nat.lt_two_pow_self
      _ ≤ 2 ^ (r * (q * EM)) := Nat.pow_le_pow_right (by decide) hq_le
  have hlt_u0_C11 : C11 < 2 ^ N11 * u0 := by
    have h1 : 1 ≤ 2 ^ (N11 + r) := Nat.one_le_pow _ 2 (by decide)
    have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hp.pos)
    have hsub1 : 1 ≤ 2 ^ (r * (q * EM)) - 1 := by omega
    have hpos : 0 < 2 ^ (N11 + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 :=
      Nat.add_pos_left (Nat.mul_pos h1 hsub1) _
    have hp_mul : 0 < p * (2 ^ N11 * u0 - C11) := by rw [hrel_u0]; exact hpos
    by_contra hle; push Not at hle
    have hsub0 : 2 ^ N11 * u0 - C11 = 0 := by omega
    rw [hsub0, mul_zero] at hp_mul; omega
  obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law ha_odd w11 u0 hlt_u0_C11 hpe1_dvd_u0
  set v : ℕ := (2 ^ N11 * u0 - C11) / p ^ revWordRCount w11
  have hpe2_v : p ^ (e + 2) * v = 2 ^ (N11 + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 := by
    have h1 : p ^ (e + 1) * v = 2 ^ N11 * u0 - C11 := by
      have h := Nat.mul_div_cancel' hpe1_dvd_u0
      change p ^ revWordRCount w11 * v = 2 ^ N11 * u0 - C11 at h
      rwa [hw11_R] at h
    calc p ^ (e + 2) * v = p * (p ^ (e + 1) * v) := by rw [show e + 2 = (e + 1) + 1 by omega, pow_succ']; ring
      _ = p * (2 ^ N11 * u0 - C11) := by rw [h1]
      _ = 2 ^ (N11 + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 := hrel_u0
  have hv_gt_CA : CA < v := by
    have h1 : 1 ≤ 2 ^ (N11 + r) := Nat.one_le_pow _ 2 (by decide)
    have h2 : S ≤ 2 ^ (r * (q * EM)) - 1 := by omega
    have h3 : S ≤ p ^ (e + 2) * v := by
      rw [hpe2_v]
      exact le_trans (le_trans h2 (Nat.le_mul_of_pos_left _ h1)) (Nat.le_add_right _ _)
    dsimp only [S] at h3; rw [mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hp.pos)
    omega
  have h2rEM_M : (((2 ^ r : ℕ) : ZMod M) ^ EM) = 1 := pow_orderOf_eq_one _
  have h2rqEM_M : ((2 ^ (r * (q * EM)) : ℕ) : ZMod M) = 1 := by
    rw [← h2_qEM_eq, Nat.cast_pow, Nat.cast_pow, h2rEM_M, one_pow]
  have hv_modM : (v : ZMod M) = 0 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) hpe2_v
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqEM_ge1, Nat.cast_one,
        h2rqEM_M, sub_self, mul_zero, zero_add, Nat.cast_mul, hz0_modM, mul_zero] at hcast
    exact ((ZMod.isUnit_iff_coprime (p ^ (e + 2)) M).mpr (hcoppM.pow_left (e + 2))).mul_left_cancel
      (by rw [mul_zero]; exact hcast)
  have hv_modLA : (v : ZMod (p ^ LA)) = (Xv : ZMod (p ^ LA)) := by
    have hdiff_Z : (p : ℤ) ^ Nbig ∣ ((p : ℤ) ^ (e + 2) * ((v : ℤ) - (Xv : ℤ))) := by
      have hrew : (p : ℤ) ^ (e + 2) * ((v : ℤ) - (Xv : ℤ)) =
          (2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by
        have hpe2Z : (p : ℤ) ^ (e + 2) * (v : ℤ) =
            (2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) ^ (e + 2) * (z0 : ℤ) := by
          zify [hqEM_ge1] at hpe2_v; exact hpe2_v
        linarith
      rw [hrew]; exact hcong_Nbig
    have hLA_dvd : (p : ℤ) ^ LA ∣ ((v : ℤ) - (Xv : ℤ)) := by
      have hsplit : (p : ℤ) ^ Nbig = (p : ℤ) ^ (e + 2) * (p : ℤ) ^ LA := by
        dsimp only [Nbig]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (e + 2) (by exact_mod_cast hp.ne_zero))).mp hdiff_Z
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - (Xv : ℤ)) (p ^ LA)).mpr (by simpa using hLA_dvd)
    push_cast at hz0; linear_combination hz0
  have hu0_spec := (mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction hr hp hLA1).1 (q * EM) 0
  have hv_reach : affReachesOne p v := by
    rcases hu0_spec.1 with ⟨su, hsu⟩
    exact ⟨su + N11, by rw [Function.iterate_add_apply, hv_iter, hsu]⟩
  set zv : ℤ := (2 : ℤ) ^ N11 * ((2 : ℤ) ^ (r * (q * EM + 1)) - (p : ℤ)) - (p : ℤ) * (Phi11 : ℤ)
  have hp_Phi_v : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = -(zv : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha N11 v
    rw [hv_iter, hv_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    have hle_p : p ≤ 2 ^ (r * (q * EM + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (q * EM + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right r (Nat.succ_pos _))
      omega
    have hPhi_u0' : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (u0 : ℤ_[2]) =
        -((2 : ℤ_[2]) ^ (r * (q * EM + 1)) - (p : ℤ_[2])) := by
      dsimp only [u0]
      rw [hu0_spec.2, pow_zero, one_mul, Nat.cast_sub hle_p]; push_cast; rfl
    dsimp only [zv]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ N11 * hPhi_u0'
  have hzv_modM : (zv : ZMod M) = 1 - (p : ZMod M) := by
    have hzv_rew : zv = (2 : ℤ) ^ (N11 + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + ((2 : ℤ) ^ (r * EM) - (p : ℤ)) := by
      dsimp only [zv]; rw [← hzv0_eq, h2splitZ, pow_add, hpZ]; ring
    rw [hzv_rew]
    have h2rEM_Z : (2 : ZMod M) ^ (r * EM) = 1 := by
      have h1 : ((2 ^ (r * EM) : ℕ) : ZMod M) = 1 := by simpa only [pow_mul, Nat.cast_pow] using h2rEM_M
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
    have h2rqEM_Z : (2 : ZMod M) ^ (r * (q * EM)) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2rqEM_M
    push_cast
    rw [h2rqEM_Z, h2rEM_Z]; ring
  -- Step 3: Pull back `v` through `WA` to get `(n00, zn00) ≡ (0, 0) (mod M)`!
  have hCA_lt : CA < 2 ^ NA * v :=
    lt_of_lt_of_le hv_gt_CA (Nat.le_mul_of_pos_left v (Nat.one_le_pow NA 2 (by decide)))
  have hprA_dvd : p ^ rA ∣ (2 ^ NA * v - CA) := by
    have hdiff0 : ((2 ^ NA * v - CA : ℕ) : ZMod (p ^ LA)) = 0 := by
      rw [Nat.cast_sub (le_of_lt hCA_lt), Nat.cast_mul, hv_modLA, h2NA_Xv, sub_self]
    have hd_LA : p ^ LA ∣ (2 ^ NA * v - CA) := (ZMod.natCast_eq_zero_iff _ _).mp hdiff0
    exact dvd_trans (pow_dvd_pow p (le_max_left rA 1)) hd_LA
  obtain ⟨hn00_pos, hn00_iter, hn00_phi⟩ := revWord_pullback_law ha_odd WA v hCA_lt hprA_dvd
  set n00 : ℕ := (2 ^ NA * v - CA) / p ^ rA
  have hprA_n00 : p ^ rA * n00 + CA = 2 ^ NA * v := by
    have h := Nat.mul_div_cancel' hprA_dvd
    change p ^ rA * n00 = 2 ^ NA * v - CA at h; omega
  have hn00_reach : affReachesOne p n00 := by
    rcases hv_reach with ⟨sv, hsv⟩
    exact ⟨sv + NA, by rw [Function.iterate_add_apply, hn00_iter, hsv]⟩
  set zn00 : ℤ := (2 : ℤ) ^ NA * zv - (p : ℤ) * (PhiA : ℤ)
  have hp_Phi_n00 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n00 : ℤ_[2]) = -(zn00 : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha NA n00
    rw [hn00_iter, hn00_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    dsimp only [zn00]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ NA * hp_Phi_v
  have hn00_modM : (n00 : ZMod M) = 0 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) hprA_n00
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hv_modM, hCA_modM, add_zero, mul_zero] at hc
    exact ((ZMod.isUnit_iff_coprime (p ^ rA) M).mpr (hcoppM.pow_left rA)).mul_left_cancel
      (by rw [mul_zero]; exact hc)
  have hzn00_modM : (zn00 : ZMod M) = 0 := by
    dsimp only [zn00]
    push_cast
    rw [hzv_modM]
    have h1 := hWA_z
    push_cast at h1
    linear_combination h1
  exact ⟨n00, zn00, hn00_pos, hn00_reach, hp_Phi_n00, hn00_modM, hzn00_modM⟩

/-- Closed-form `(0, 0) mod M` joint `p`-adic family (`y ≡ 0 mod M`, `zy ≡ 0 mod M`, `y ≡ Yt mod p^L`, `zy ≡ Zt mod p^L`)! -/
private theorem mersenne_zero_zero_mod_M_family_b12 {r M L : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hM : 1 ≤ M)
    (hcopM : Nat.Coprime M (2 * (2 ^ r - 1) * (2 ^ r - 1 - 1))) (hL1 : 1 ≤ L) :
    let p : ℕ := 2 ^ r - 1
    ∀ (B : ℕ) (Yt Zt : ZMod (p ^ L)) (j' : ℕ), j' < r →
      (Zt.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) →
      ∃ (y : ℕ) (zy : ℤ),
        B ≤ y ∧
        affReachesOne p y ∧
        (p : ℤ_[2]) * affPhi (p : ℤ) 1 (mersenne_odd_b12 hr) (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = -(zy : ℤ_[2]) ∧
        (y : ZMod M) = 0 ∧
        (zy : ZMod M) = 0 ∧
        (y : ZMod (p ^ L)) = Yt ∧
        (zy : ZMod (p ^ L)) = Zt := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  intro B Yt Zt j' hj'_lt hZt_modp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b12 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b12 hr
  have ha_odd : p % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  have hcop2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2pM : Nat.Coprime M (2 * p) := hcopM.coprime_dvd_right (dvd_mul_right (2 * p) (p - 1))
  have hcop2M : Nat.Coprime 2 M := (hcop2pM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcop2pM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hPhi1 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 :=
    (mersenne_prime_affPhi_exact_a_adic_sphere hr hp).1
  have h2r_one_p : (2 : ZMod p) ^ r = 1 := by
    have hmod : 2 ^ r ≡ 1 [MOD p] := by
      have h1 : 2 ^ r = 1 + p := by omega
      rw [h1, Nat.ModEq, Nat.add_mod_right]
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
  -- Step 1: Obtain `(n00, zn00) ≡ (0, 0) (mod M)` and its forward-trajectory reverse word `U0`!
  obtain ⟨n00, zn00, hn00_pos, hn00_reach, hp_Phi_n00, hn00_modM, hzn00_modM⟩ :=
    mersenne_anchor_00_mod_M_b12 hr hp hM hcopM
  obtain ⟨U0, hU0_lt, hU0_eq, hU0_iter, hU0_phi⟩ := revWord_of_affReachesOne_b12 ha_odd hn00_pos hn00_reach
  have hzn00_U0 : zn00 = (2 : ℤ) ^ U0.length - (p : ℤ) * (revWordPhi U0 : ℤ) := by
    have hu := affPhi_nat_unroll_b12 ha U0.length n00
    rw [hU0_iter, hU0_phi, Nat.cast_one] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu
    have hEq2 : (zn00 : ℤ_[2]) = (((2 : ℤ) ^ U0.length - (p : ℤ) * (revWordPhi U0 : ℤ) : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination hp_Phi_n00 - hmul - (2 : ℤ_[2]) ^ U0.length * hPhi1
    exact Int.cast_injective hEq2
  -- Step 2: Build `wTot := U0 ++ f_p^e` (`r_t := revWordRCount U0 + e ≥ e`)!
  set EM : ℕ := orderOf (((2 ^ r : ℕ) : ZMod M))
  have hEM1 : 1 ≤ EM := orderOf_unit_zmod_pos_b12 hM (hcop2M.pow_left r)
  set e : ℕ := EM.factorization p
  set fWord : List Bool := true :: List.replicate (r - 1) false
  set feWord : List Bool := (List.replicate e fWord).flatten
  set wTot : List Bool := U0 ++ feWord
  have hf_len : fWord.length = r := by simp [fWord]; omega
  have hf_R : revWordRCount fWord = 1 := by
    simp [fWord, revWordRCount, (revWord_replicate_false_b12 p (r - 1)).1]
  have hf_C : revWordConst p fWord = 1 := by
    simp [fWord, revWordConst, (revWord_replicate_false_b12 p (r - 1)).1,
      (revWord_replicate_false_b12 p (r - 1)).2.1]
  have hfe_fix : revWordRCount feWord = e ∧
      revWordConst p feWord ≤ 2 ^ feWord.length * 1 ∧
      p ^ revWordRCount feWord * 1 = 2 ^ feWord.length * 1 - revWordConst p feWord := by
    dsimp only [feWord]
    induction e with
    | zero => simp [revWordRCount, revWordConst]
    | succ e' ihe =>
      rw [List.replicate_succ, List.flatten_cons]
      have h1_le : revWordConst p fWord ≤ 2 ^ fWord.length * 1 := by
        rw [hf_C, hf_len, mul_one]
        have : 4 ≤ 2 ^ r := by calc 4 = 2 ^ 2 := by decide
                                    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        omega
      have h1_eq : p ^ revWordRCount fWord * 1 = 2 ^ fWord.length * 1 - revWordConst p fWord := by
        rw [hf_R, hf_C, hf_len]; simp [p]
      obtain ⟨hcomp_le, hcomp_eq⟩ := revWord_fixed_compose_b12 ihe.2.2 ihe.2.1 h1_eq h1_le
      have hR := (revWord_append_b12 p fWord (List.replicate e' fWord).flatten).1
      rw [hR, hf_R, ihe.1, add_comm]
      exact ⟨rfl, hcomp_le, by rw [hR, hf_R, ihe.1, add_comm] at hcomp_eq; exact hcomp_eq⟩
  have hU0_to_n00 : revWordConst p U0 ≤ 2 ^ U0.length * 1 ∧
      p ^ revWordRCount U0 * n00 = 2 ^ U0.length * 1 - revWordConst p U0 := by
    rw [mul_one]; exact ⟨le_of_lt hU0_lt, hU0_eq⟩
  obtain ⟨hwtot_le, hwtot_n00⟩ := revWord_fixed_compose_b12 hfe_fix.2.2 hfe_fix.2.1 hU0_to_n00.2 hU0_to_n00.1
  set Nt : ℕ := wTot.length
  set rt : ℕ := revWordRCount U0 + e
  set Ct : ℕ := revWordConst p wTot
  set Phit : ℕ := revWordPhi wTot
  have hwtot_R : revWordRCount wTot = rt := by
    dsimp only [wTot, rt]; rw [(revWord_append_b12 p U0 feWord).1, hfe_fix.1]
  have hwtot_n00' : p ^ rt * n00 = 2 ^ Nt - Ct := by
    change p ^ revWordRCount wTot * n00 = 2 ^ Nt * 1 - Ct at hwtot_n00
    rwa [hwtot_R, mul_one] at hwtot_n00
  have hzn00_tot : (2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) = zn00 := by
    have hlt_tot : Ct < 2 ^ Nt * 1 := by
      have h1 : 0 < p ^ rt * n00 := Nat.mul_pos (Nat.pow_pos hp.pos) hn00_pos
      rw [mul_one]; omega
    have hdvd_tot : p ^ revWordRCount wTot ∣ (2 ^ Nt * 1 - Ct) := by
      rw [hwtot_R, mul_one]; exact ⟨n00, hwtot_n00'.symm⟩
    have hpb_tot := revWord_pullback_law ha_odd wTot 1 hlt_tot hdvd_tot
    have hn00_eq_tot : (2 ^ Nt * 1 - Ct) / p ^ revWordRCount wTot = n00 := by
      rw [hwtot_R, mul_one, ← hwtot_n00', Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
    rw [hn00_eq_tot] at hpb_tot
    have hu1 := affPhi_nat_unroll_b12 ha Nt n00
    rw [hpb_tot.2.1, hpb_tot.2.2, Nat.cast_one] at hu1
    have hm1 := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu1
    have hEq2 : (((2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) : ℤ) : ℤ_[2]) = (zn00 : ℤ_[2]) := by
      push_cast
      linear_combination -hp_Phi_n00 + hm1 + (2 : ℤ_[2]) ^ Nt * hPhi1
    exact Int.cast_injective hEq2
  -- Step 3: `K0 := p^(rt+1) * n00 - zn00 ≡ -2^{j0} (mod p)` is a `p`-adic unit in `-H_p`!
  set j0 : ℕ := U0.length % r
  have hj0_lt : j0 < r := Nat.mod_lt _ (by omega)
  set K0 : ℤ := (p : ℤ) ^ (rt + 1) * (n00 : ℤ) - zn00
  have hK0_modp : (K0 : ZMod p) = -((2 ^ j0 : ℕ) : ZMod p) := by
    dsimp only [K0]
    rw [hzn00_U0]
    push_cast
    rw [ZMod.natCast_self, zero_pow (by omega : rt + 1 ≠ 0), zero_mul, zero_sub, zero_mul, sub_zero]
    congr 1
    have hsplit : U0.length = j0 + r * (U0.length / r) := by dsimp only [j0]; linarith [Nat.mod_add_div U0.length r]
    conv_lhs => rw [hsplit, pow_add, pow_mul, h2r_one_p, one_pow, mul_one]
  have huK0_is : IsUnit (K0 : ZMod (p ^ L)) := by
    have hK0_mod : ((K0 % (p ^ L : ℕ)).toNat : ZMod (p ^ L)) = (K0 : ZMod (p ^ L)) := by
      have hnn : 0 ≤ K0 % (p ^ L : ℕ) := Int.emod_nonneg K0 (by positivity)
      have hZ : ((K0 % (p ^ L : ℕ)).toNat : ℤ) = K0 % (p ^ L : ℕ) := Int.toNat_of_nonneg hnn
      have hdiv := (Int.emod_add_mul_ediv K0 (p ^ L : ℕ)).symm
      have hc := congrArg (Int.cast : ℤ → ZMod (p ^ L)) hdiv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
      rw [← hZ] at hc; simpa only [Int.cast_natCast] using hc.symm
    rw [← hK0_mod, ZMod.isUnit_iff_coprime]
    have hndp : ¬ p ∣ (K0 % (p ^ L : ℕ)).toNat := by
      intro hp_rem
      have hproj := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) hK0_mod
      rw [map_natCast, map_intCast, hK0_modp] at hproj
      have h0 : (((K0 % (p ^ L : ℕ)).toNat : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hp_rem
      rw [h0] at hproj
      have h2j0_0 : ((2 ^ j0 : ℕ) : ZMod p) = 0 := by linear_combination hproj
      have hdvd : p ∣ 2 ^ j0 := (ZMod.natCast_eq_zero_iff _ p).mp h2j0_0
      have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
      have hlt := two_pow_lt_mersenne_b12 hr hj0_lt
      omega
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndp).symm.pow_right L
  rcases huK0_is with ⟨uK0, huK0⟩
  -- Step 4: Solve for `t < r * p^(L - 1)` in `H_{p, L}`!
  set rhs_t : ZMod (p ^ L) :=
    (((p ^ (rt + 1) : ℕ) : ZMod (p ^ L)) * Yt - Zt) * ((uK0⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  have hK0_rhst : (K0 : ZMod (p ^ L)) * rhs_t = ((p ^ (rt + 1) : ℕ) : ZMod (p ^ L)) * Yt - Zt := by
    dsimp only [rhs_t]; rw [← huK0, mul_left_comm, Units.mul_inv, mul_one]
  set j'' : ℕ := (j' + (r - j0)) % r
  have hj''_lt : j'' < r := Nat.mod_lt _ (by omega)
  have hrhst_sub : mersenneSubgroupPred12 r L rhs_t := by
    refine ⟨j'', hj''_lt, ?_⟩
    have hrcast : ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p) rhs_t = (rhs_t.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val rhs_t]; rw [map_natCast]
    have hZcast : ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p) Zt = (Zt.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Zt]; rw [map_natCast]
    have hproj := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) hK0_rhst
    simp only [map_mul, map_sub, map_intCast, map_natCast] at hproj
    have hprt1_0 : ((p ^ (rt + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_pow_self p (by omega))
    rw [hrcast, hZcast, hK0_modp, hprt1_0, zero_mul, zero_sub, hZt_modp] at hproj
    have h2mul : ((2 ^ j0 : ℕ) : ZMod p) * (rhs_t.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) := by
      linear_combination -hproj
    have h2_shift : ((2 ^ j0 : ℕ) : ZMod p) * ((2 ^ j'' : ℕ) : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) := by
      push_cast; rw [← pow_add]
      have hsum : j0 + (j' + (r - j0)) = j' + r * 1 := by omega
      have hmod_r : (j0 + j'') % r = j' % r := by
        calc (j0 + j'') % r
            = (j0 % r + ((j' + (r - j0)) % r) % r) % r := Nat.add_mod j0 ((j' + (r - j0)) % r) r
          _ = (j0 % r + (j' + (r - j0)) % r) % r := by rw [Nat.mod_mod (j' + (r - j0)) r]
          _ = (j0 + (j' + (r - j0))) % r := (Nat.add_mod j0 (j' + (r - j0)) r).symm
          _ = (j' + r * 1) % r := by rw [hsum]
          _ = j' % r := Nat.add_mul_mod_self_left j' r 1
      have hsplit1 : j0 + j'' = (j0 + j'') % r + r * ((j0 + j'') / r) := by linarith [Nat.mod_add_div (j0 + j'') r]
      have hsplit2 : j' = j' % r + r * (j' / r) := by linarith [Nat.mod_add_div j' r]
      conv_lhs => rw [hsplit1, pow_add, pow_mul, h2r_one_p, one_pow, mul_one]
      conv_rhs => rw [hsplit2, pow_add, pow_mul, h2r_one_p, one_pow, mul_one]
      rw [hmod_r]
    have hu2j0 : IsUnit ((2 ^ j0 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime (2 ^ j0) p).mpr (hcop2p.pow_left j0)
    have hEq : (rhs_t.val : ZMod p) = ((2 ^ j'' : ℕ) : ZMod p) := hu2j0.mul_left_cancel (h2mul.trans h2_shift.symm)
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_t.val (2 ^ j'') p).mp hEq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b12 hr hj''_lt)] at hmod
  obtain ⟨t, _, ht_eq⟩ := mersenne_two_pow_surj_subgroup_b12 hr hp hL1 rhs_t hrhst_sub
  have h2t_K0 : (2 : ZMod (p ^ L)) ^ t * (K0 : ZMod (p ^ L)) =
      ((p ^ (rt + 1) : ℕ) : ZMod (p ^ L)) * Yt - Zt := by
    rw [ht_eq, mul_comm]; exact hK0_rhst
  -- Step 5: Solve for `q` at level `Nbig := L + rt + 1 = (e + 1) + (L + rt - e)`!
  set Nbig : ℕ := L + rt + 1
  set Nstep : ℕ := L + rt - e
  have hrt_ge_e : e ≤ rt := by dsimp only [rt]; omega
  have hNbig_eq : e + 1 + Nstep = Nbig := by dsimp only [Nbig, Nstep]; omega
  have : NeZero (p ^ Nbig) := ⟨pow_ne_zero Nbig hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ t) (p ^ L)).mpr ((hcop2p.pow_left t).pow_right L) with ⟨u2tL, hu2tL⟩
  set Xv : ℕ := (Yt * ((u2tL⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))).val
  have h2t_Xv : ((2 ^ t : ℕ) : ZMod (p ^ L)) * (Xv : ZMod (p ^ L)) = Yt := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val, ← hu2tL, mul_left_comm, Units.mul_inv, mul_one]
  rcases (ZMod.isUnit_iff_coprime (2 ^ (Nt + r)) (p ^ Nbig)).mpr
    ((hcop2p.pow_left (Nt + r)).pow_right Nbig) with ⟨u2Ntr, hu2Ntr⟩
  set rhs_q_Z : ZMod (p ^ Nbig) :=
    1 + (((p ^ (rt + 1) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
      ((u2Ntr⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))
  have h2Ntr_rhsq : ((2 ^ (Nt + r) : ℕ) : ZMod (p ^ Nbig)) * (rhs_q_Z - 1) =
      ((p ^ (rt + 1) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (p ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu2Ntr, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod : rhs_q_Z.val % p ^ (e + 1) = 1 := by
    have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero (e + 1) hp.ne_zero⟩
    have hproj : ZMod.castHom (pow_dvd_pow p (by omega : e + 1 ≤ Nbig)) (ZMod (p ^ (e + 1))) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow p (by omega : e + 1 ≤ Nbig)) (ZMod (p ^ (e + 1)))
          (1 + (((p ^ (rt + 1) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
            ((u2Ntr⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))) := rfl
    conv at hproj => lhs; rw [← ZMod.natCast_zmod_val rhs_q_Z, map_natCast]
    conv at hproj => rhs; rw [map_add, map_one, map_mul, map_mul, map_natCast]
    have hprt1_0 : ((p ^ (rt + 1) : ℕ) : ZMod (p ^ (e + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
    rw [hprt1_0, zero_mul, zero_mul, add_zero] at hproj
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_q_Z.val 1 (p ^ (e + 1))).mp (by simpa using hproj)
    have hpe1_gt1 : 1 < p ^ (e + 1) := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hpe1_gt1] at hmod
  have h2r_1p : 2 ^ r = 1 + p * 1 := by omega
  have hnd1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd (by decide) h) (by omega)
  have hsylow := odd_prime_pow_E_sylow_surj_b12 hp hp3 hnd1 hEM1 Nstep
  dsimp only at hsylow
  rw [← h2r_1p, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod
  set S : ℕ := (B + 1) * p ^ (rt + 1)
  set q : ℕ := q0 + S * p ^ Nstep
  have hB_q_mod : ((2 ^ r) ^ EM) ^ q ≡ rhs_q_Z.val [MOD p ^ Nbig] := by
    have hpow1 : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ (p ^ Nstep)) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q) =
        ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * p ^ Nstep), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    have hmod_shift : ((2 ^ r) ^ EM) ^ q ≡ ((2 ^ r) ^ EM) ^ q0 [MOD p ^ Nbig] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using hZ
    exact hmod_shift.trans hq0_mod
  -- Step 6: Construct `u0 → v → y` with BOTH `(y : ZMod M) = 0` AND `(zy : ZMod M) = 0`!
  set u0 : ℕ := mersenneOneOddNat r (q * EM) 0
  have hp_dvd_u0 : p ∣ (2 ^ (r * (q * EM + 1)) - 1) := by
    rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ r) (q * EM + 1)
  have hpu0 : p * u0 = 2 ^ (r * (q * EM + 1)) - 1 := by
    dsimp only [u0, mersenneOneOddNat]; rw [pow_zero, one_mul]; exact Nat.mul_div_cancel' hp_dvd_u0
  have h2_qEM_eq : ((2 ^ r) ^ EM) ^ q = 2 ^ (r * (q * EM)) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hqEM_ge1 : 1 ≤ 2 ^ (r * (q * EM)) := Nat.one_le_pow _ 2 (by decide)
  have h2splitZ : (2 : ℤ) ^ (r * (q * EM + 1)) = (2 : ℤ) ^ r * (2 : ℤ) ^ (r * (q * EM)) := by
    rw [← pow_add]; congr 1; ring
  have hpZ : (p : ℤ) = (2 : ℤ) ^ r - 1 := by
    dsimp only [p]; rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; push_cast; rfl
  have hrel_u0 : p * (2 ^ Nt * u0 - Ct) =
      2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (rt + 1) * n00 := by
    have h1Z : (2 : ℤ) ^ Nt * ((2 : ℤ) ^ (r * (q * EM + 1)) - 1) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) * (2 : ℤ) ^ Nt := by
      rw [h2splitZ, pow_add, hpZ]; ring
    have hle_u0 : Ct ≤ 2 ^ Nt * u0 := by
      have hu0_ge1 : 1 ≤ u0 := by
        by_contra h0; have hu00 : u0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hu00, mul_zero] at hpu0
        have hr_ge2 : 2 ≤ r * (q * EM + 1) := by
          calc 2 ≤ r := hr
            _ = r * 1 := (mul_one r).symm
            _ ≤ r * (q * EM + 1) := Nat.mul_le_mul_left r (Nat.succ_pos _)
        have : 4 ≤ 2 ^ (r * (q * EM + 1)) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (r * (q * EM + 1)) := Nat.pow_le_pow_right (by decide) hr_ge2
        omega
      calc Ct ≤ 2 ^ Nt * 1 := hwtot_le
        _ ≤ 2 ^ Nt * u0 := Nat.mul_le_mul_left _ hu0_ge1
    have hprt1Z : (p : ℤ) ^ (rt + 1) = (p : ℤ) * (p : ℤ) ^ rt := by rw [pow_succ']
    zify [hle_u0, hqEM_ge1]
    have hpu0Z : (p : ℤ) * (u0 : ℤ) = (2 : ℤ) ^ (r * (q * EM + 1)) - 1 := by
      have hge := Nat.one_le_pow (r * (q * EM + 1)) 2 (by decide)
      zify [hge] at hpu0; exact hpu0
    have hn00Z : (p : ℤ) ^ rt * (n00 : ℤ) = (2 : ℤ) ^ Nt - (Ct : ℤ) := by
      have hle' : Ct ≤ 2 ^ Nt := by simpa using hwtot_le
      zify [hle'] at hwtot_n00'; exact hwtot_n00'
    rw [hprt1Z]
    linear_combination (2 : ℤ) ^ Nt * hpu0Z + h1Z - (p : ℤ) * hn00Z
  have hcong_Nbig : (p : ℤ) ^ Nbig ∣
      ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) := by
    have hz0 : ((((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) -
        (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) : ℤ) : ZMod (p ^ Nbig)) = 0 := by
      have hB_Z : ((2 ^ (r * (q * EM)) : ℕ) : ZMod (p ^ Nbig)) = rhs_q_Z := by
        rw [← h2_qEM_eq]
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB_q_mod
        rwa [ZMod.natCast_zmod_val] at hc
      have h2' := h2Ntr_rhsq
      push_cast at h2' ⊢
      rw [← hB_Z] at h2'
      push_cast at h2'
      linear_combination h2'
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ Nbig)).mp hz0
  have hprt1_dvd_num : p ^ (rt + 1) ∣ (2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1)) := by
    have hd_Z : (p : ℤ) ^ (rt + 1) ∣
        ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : rt + 1 ≤ Nbig)) hcong_Nbig
    have hd_Z' : (p : ℤ) ^ (rt + 1) ∣ ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1)) := by
      have hrew : (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) =
          ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) +
            (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ)) := by ring
      rw [hrew]; exact dvd_add hd_Z (dvd_mul_right _ _)
    have hcast : ((2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) : ℕ) : ℤ) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hqEM_ge1]; push_cast; rfl
    rw [← hcast] at hd_Z'; exact_mod_cast hd_Z'
  have hprt_dvd_u0 : p ^ revWordRCount wTot ∣ (2 ^ Nt * u0 - Ct) := by
    rw [hwtot_R]
    have hdiv_p : p * p ^ rt ∣ p * (2 ^ Nt * u0 - Ct) := by
      rw [hrel_u0, ← pow_succ']
      exact dvd_add hprt1_dvd_num (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdiv_p
  have hq_ge_S : S ≤ q := by
    dsimp only [q]
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * p ^ Nstep := Nat.mul_le_mul_left S (Nat.one_le_pow Nstep p hp.pos)
      _ ≤ q0 + S * p ^ Nstep := Nat.le_add_left _ _
  have h2_qEM_gt_S : S < 2 ^ (r * (q * EM)) := by
    have hq_le : q ≤ r * (q * EM) := by
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * EM := Nat.mul_le_mul_left q hEM1
        _ ≤ r * (q * EM) := Nat.le_mul_of_pos_left _ (by omega)
    calc S ≤ q := hq_ge_S
      _ < 2 ^ q := Nat.lt_two_pow_self
      _ ≤ 2 ^ (r * (q * EM)) := Nat.pow_le_pow_right (by decide) hq_le
  have hlt_u0_Ct : Ct < 2 ^ Nt * u0 := by
    have h1 : 1 ≤ 2 ^ (Nt + r) := Nat.one_le_pow _ 2 (by decide)
    have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos B) (Nat.pow_pos hp.pos)
    have hsub1 : 1 ≤ 2 ^ (r * (q * EM)) - 1 := by omega
    have hpos : 0 < 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (rt + 1) * n00 :=
      Nat.add_pos_left (Nat.mul_pos h1 hsub1) _
    have hp_mul : 0 < p * (2 ^ Nt * u0 - Ct) := by rw [hrel_u0]; exact hpos
    by_contra hle; push Not at hle
    have hsub0 : 2 ^ Nt * u0 - Ct = 0 := by omega
    rw [hsub0, mul_zero] at hp_mul; omega
  obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law ha_odd wTot u0 hlt_u0_Ct hprt_dvd_u0
  set v : ℕ := (2 ^ Nt * u0 - Ct) / p ^ revWordRCount wTot
  have hprt1_v : p ^ (rt + 1) * v = 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (rt + 1) * n00 := by
    have h1 : p ^ rt * v = 2 ^ Nt * u0 - Ct := by
      have h := Nat.mul_div_cancel' hprt_dvd_u0
      change p ^ revWordRCount wTot * v = 2 ^ Nt * u0 - Ct at h
      rwa [hwtot_R] at h
    calc p ^ (rt + 1) * v = p * (p ^ rt * v) := by rw [pow_succ']; ring
      _ = p * (2 ^ Nt * u0 - Ct) := by rw [h1]
      _ = 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (rt + 1) * n00 := hrel_u0
  have hv_ge : B ≤ v := by
    have h1 : 1 ≤ 2 ^ (Nt + r) := Nat.one_le_pow _ 2 (by decide)
    have h2 : S ≤ 2 ^ (r * (q * EM)) - 1 := by omega
    have h3 : S ≤ p ^ (rt + 1) * v := by
      rw [hprt1_v]
      exact le_trans (le_trans h2 (Nat.le_mul_of_pos_left _ h1)) (Nat.le_add_right _ _)
    dsimp only [S] at h3; rw [mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hp.pos)
    omega
  have h2rEM_M : (((2 ^ r : ℕ) : ZMod M) ^ EM) = 1 := pow_orderOf_eq_one _
  have h2rqEM_M : ((2 ^ (r * (q * EM)) : ℕ) : ZMod M) = 1 := by
    rw [← h2_qEM_eq, Nat.cast_pow, Nat.cast_pow, h2rEM_M, one_pow]
  have hv_modM : (v : ZMod M) = 0 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) hprt1_v
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqEM_ge1, Nat.cast_one,
        h2rqEM_M, sub_self, mul_zero, zero_add, Nat.cast_mul, hn00_modM, mul_zero] at hcast
    exact ((ZMod.isUnit_iff_coprime (p ^ (rt + 1)) M).mpr (hcoppM.pow_left (rt + 1))).mul_left_cancel
      (by rw [mul_zero]; exact hcast)
  have hv_modL : (v : ZMod (p ^ L)) = (Xv : ZMod (p ^ L)) := by
    have hdiff_Z : (p : ℤ) ^ Nbig ∣ ((p : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ))) := by
      have hrew : (p : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ)) =
          (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ)) := by
        have hprt1Z : (p : ℤ) ^ (rt + 1) * (v : ℤ) =
            (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) ^ (rt + 1) * (n00 : ℤ) := by
          zify [hqEM_ge1] at hprt1_v; exact hprt1_v
        linarith
      rw [hrew]; exact hcong_Nbig
    have hL_dvd : (p : ℤ) ^ L ∣ ((v : ℤ) - (Xv : ℤ)) := by
      have hsplit : (p : ℤ) ^ Nbig = (p : ℤ) ^ (rt + 1) * (p : ℤ) ^ L := by
        dsimp only [Nbig]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (rt + 1) (by exact_mod_cast hp.ne_zero))).mp hdiff_Z
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - (Xv : ℤ)) (p ^ L)).mpr (by simpa using hL_dvd)
    push_cast at hz0; linear_combination hz0
  have hu0_spec := (mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction hr hp hL1).1 (q * EM) 0
  have hv_reach : affReachesOne p v := by
    rcases hu0_spec.1 with ⟨su, hsu⟩
    exact ⟨su + Nt, by rw [Function.iterate_add_apply, hv_iter, hsu]⟩
  set zv : ℤ := (2 : ℤ) ^ Nt * ((2 : ℤ) ^ (r * (q * EM + 1)) - (p : ℤ)) - (p : ℤ) * (Phit : ℤ)
  have hp_Phi_v : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = -(zv : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha Nt v
    rw [hv_iter, hv_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    have hle_p : p ≤ 2 ^ (r * (q * EM + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (q * EM + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right r (Nat.succ_pos _))
      omega
    have hPhi_u0' : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (u0 : ℤ_[2]) =
        -((2 : ℤ_[2]) ^ (r * (q * EM + 1)) - (p : ℤ_[2])) := by
      dsimp only [u0]
      rw [hu0_spec.2, pow_zero, one_mul, Nat.cast_sub hle_p]; push_cast; rfl
    dsimp only [zv]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ Nt * hPhi_u0'
  have hzv_rew : zv = (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + zn00 := by
    dsimp only [zv]; rw [← hzn00_tot, h2splitZ, pow_add, hpZ]; ring
  have hzv_modM : (zv : ZMod M) = 0 := by
    rw [hzv_rew]
    have h2rqEM_Z : (2 : ZMod M) ^ (r * (q * EM)) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2rqEM_M
    push_cast
    rw [h2rqEM_Z, hzn00_modM]; ring
  have hzv_inv : (p : ℤ) ^ (rt + 1) * (v : ℤ) - zv = K0 := by
    have hprt1Z : (p : ℤ) ^ (rt + 1) * (v : ℤ) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) ^ (rt + 1) * (n00 : ℤ) := by
      zify [hqEM_ge1] at hprt1_v; exact hprt1_v
    dsimp only [K0]
    rw [hprt1Z, hzv_rew]; ring
  set y : ℕ := 2 ^ t * v
  set zy : ℤ := (2 : ℤ) ^ t * zv
  have hy_ge : B ≤ y := le_trans hv_ge (Nat.le_mul_of_pos_left v (Nat.one_le_pow t 2 (by decide)))
  have hy_reach : affReachesOne p y := by
    rcases hv_reach with ⟨sv, hsv⟩
    exact ⟨sv + t, by rw [Function.iterate_add_apply, (affCompStepNat_two_pow_mul_b12 p t v).1, hsv]⟩
  have hp_Phi_y : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = -(zy : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha t y
    rw [(affCompStepNat_two_pow_mul_b12 p t v).1, (affCompStepNat_two_pow_mul_b12 p t v).2,
        Nat.cast_zero, zero_add] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    dsimp only [zy]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ t * hp_Phi_v
  have hy_modM : (y : ZMod M) = 0 := by dsimp only [y]; rw [Nat.cast_mul, hv_modM, mul_zero]
  have hzy_modM : (zy : ZMod M) = 0 := by dsimp only [zy]; push_cast; rw [hzv_modM, mul_zero]
  have hy_modL : (y : ZMod (p ^ L)) = Yt := by dsimp only [y]; rw [Nat.cast_mul, hv_modL, h2t_Xv]
  have hzy_modL : (zy : ZMod (p ^ L)) = Zt := by
    have hinv_L := congrArg (Int.cast : ℤ → ZMod (p ^ L)) hzv_inv
    push_cast at hinv_L
    have hmul_L := congrArg (fun x : ZMod (p ^ L) => (2 : ZMod (p ^ L)) ^ t * x) hinv_L
    dsimp only [zy]; push_cast
    have hy' : (2 : ZMod (p ^ L)) ^ t * (v : ZMod (p ^ L)) = Yt := by
      rw [hv_modL]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2t_Xv
    have h2t_K0' : (2 : ZMod (p ^ L)) ^ t * (K0 : ZMod (p ^ L)) = (p : ZMod (p ^ L)) ^ (rt + 1) * Yt - Zt := by
      simpa only [Nat.cast_pow] using h2t_K0
    linear_combination -hmul_L - h2t_K0' + (p : ZMod (p ^ L)) ^ (rt + 1) * hy'
  exact ⟨y, zy, hy_ge, hy_reach, hp_Phi_y, hy_modM, hzy_modM, hy_modL, hzy_modL⟩

/-- **Universal All-Mersenne-Prime Grand Full Adelic Graph Density Theorem (`[JH3B]` + `[JI3]`)**:
For EVERY `r ≥ 2` with `p := 2^r - 1` prime, EVERY `M ≥ 1` with `Nat.Coprime M (2 * p * (p - 1))`,
EVERY `(z_2, x_M, y_M, z_p, w_p) ∈ ℤ_[2] × ZMod M × ZMod M × ℤ_[p] × H_p`, and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne p n`), `Z : ℤ`, and `q : ℚ` with `q = -(Z : ℚ) / (p : ℚ)` and
`(q : ℚ_[2]) = Φ_p(n)` such that SIMULTANEOUSLY:
1. **`‖(n : ℤ_[2]) - z_2‖ < ε`**,
2. **`(n : ZMod M) = x_M`** AND **`(Z : ZMod M) = y_M`** (`100%` uncoupled on `(ZMod M)^2`!),
3. **`‖(n : ℤ_[p]) - z_p‖ < ε`**, AND
4. **`‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (w_p : ℚ_[p])‖ < ε`**! -/
theorem mersenne_prime_grand_full_adelic_graph_density {r M : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hM : 1 ≤ M)
    (hcopM : Nat.Coprime M (2 * (2 ^ r - 1) * (2 ^ r - 1 - 1))) :
    let p : ℕ := 2 ^ r - 1
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ (z2 : ℤ_[2]) (xM yM : ZMod M) (zp wp : ℤ_[p]),
      (∃ j < r, ‖wp - ((2 ^ j : ℕ) : ℤ_[p])‖ < 1) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (Z : ℤ) (q : ℚ),
          0 < n ∧
          affReachesOne p n ∧
          q = -(Z : ℚ) / (p : ℚ) ∧
          (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          (n : ZMod M) = xM ∧
          (Z : ZMod M) = yM ∧
          ‖(n : ℤ_[p]) - zp‖ < ε ∧
          ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b12 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b12 hr
  have ha_odd : p % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  have hcop2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2pM : Nat.Coprime M (2 * p) := hcopM.coprime_dvd_right (dvd_mul_right (2 * p) (p - 1))
  have hcop_pm1 : Nat.Coprime M (p - 1) := hcopM.coprime_dvd_right (dvd_mul_left (p - 1) (2 * p))
  have hcop2M : Nat.Coprime 2 M := (hcop2pM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcop2pM.coprime_dvd_right (dvd_mul_left p 2)).symm
  intro z2 xM yM zp wp ⟨jw, hjw_lt, hwp_ball⟩ ε hε
  obtain ⟨a0, ha0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set a : ℕ := max a0 1
  have h2a_lt : (1 / 2 : ℝ) ^ a < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left a0 1)) ha0
  have hp_inv_lt1 : (1 / (p : ℝ)) < 1 := by
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact (div_lt_one (by linarith)).mpr h1
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hε hp_inv_lt1
  set k : ℕ := max k0 1
  have hk1 : 1 ≤ k := le_max_right k0 1
  have hpk_lt : (1 / (p : ℝ)) ^ k < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (le_of_lt hp_inv_lt1) (le_max_left k0 1)) hk0
  set X2 : ℕ := z2.appr a
  set Xp : ℕ := zp.appr k
  set Wp : ℕ := wp.appr k
  set d : ℕ := affOddCountPrefixNat p a X2
  set C2 : ℕ := affConstPrefixNat p a X2
  set M2 : ℕ := affPhiPrefixNat p a X2
  -- Step 2: Target `(YM, ZM) ∈ (ZMod M)^2` and `2D` reverse word `WM` sending `(0, 0) ↦ (YM, ZM)`!
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) M).mpr (hcop2M.pow_left a) with ⟨u2aM, hu2aM⟩
  set YM : ZMod M := (((p ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M)) * ((u2aM⁻¹ : (ZMod M)ˣ) : ZMod M)
  set ZM : ZMod M := (yM + (p : ZMod M) * (M2 : ZMod M)) * ((u2aM⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2a_YM : ((2 ^ a : ℕ) : ZMod M) * YM = ((p ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M) := by
    dsimp only [YM]; rw [← hu2aM, mul_left_comm, Units.mul_inv, mul_one]
  have h2a_ZM : ((2 ^ a : ℕ) : ZMod M) * ZM = yM + (p : ZMod M) * (M2 : ZMod M) := by
    dsimp only [ZM]; rw [← hu2aM, mul_left_comm, Units.mul_inv, mul_one]
  have huc_negp : IsUnit ((-(p : ℤ) : ℤ) : ZMod M) := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime p M).mpr hcoppM).neg
  obtain ⟨WM, hWM_u, hWM_z⟩ :=
    (all_odd_prime_2d_commutator_and_transitivity (p := p) (c := -(p : ℤ)) ha_odd hM hcop2pM).2
      hcop_pm1 huc_negp 0 0 YM ZM
  simp only [mul_zero, zero_sub, zero_add] at hWM_u hWM_z
  set NM : ℕ := WM.length
  set rM : ℕ := revWordRCount WM
  set CM : ℕ := revWordConst p WM
  set PhiM : ℕ := revWordPhi WM
  -- Step 3: Pull back `(Xp, Wp)` to `(Yt, Zt) ∈ ZMod (p^L) × H_{p, L}` at `L := k + d + rM`!
  set L : ℕ := k + d + rM
  have hL1 : 1 ≤ L := by omega
  have : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) (p ^ L)).mpr ((hcop2p.pow_left a).pow_right L) with ⟨u2aL, hu2aL⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ NM) (p ^ L)).mpr ((hcop2p.pow_left NM).pow_right L) with ⟨u2NML, hu2NML⟩
  set WM_t : ZMod (p ^ L) := ((C2 + p ^ d * Xp : ℕ) : ZMod (p ^ L)) * ((u2aL⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  set Yt : ZMod (p ^ L) := ((CM : ZMod (p ^ L)) + ((p ^ rM : ℕ) : ZMod (p ^ L)) * WM_t) * ((u2NML⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  set zWM_t : ZMod (p ^ L) := ((Wp + p * M2 : ℕ) : ZMod (p ^ L)) * ((u2aL⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  set Zt : ZMod (p ^ L) := (zWM_t + ((p * PhiM : ℕ) : ZMod (p ^ L))) * ((u2NML⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  have h2a_WMt : ((2 ^ a : ℕ) : ZMod (p ^ L)) * WM_t = ((C2 + p ^ d * Xp : ℕ) : ZMod (p ^ L)) := by
    dsimp only [WM_t]; rw [← hu2aL, mul_left_comm, Units.mul_inv, mul_one]
  have h2NM_Yt : ((2 ^ NM : ℕ) : ZMod (p ^ L)) * Yt = (CM : ZMod (p ^ L)) + ((p ^ rM : ℕ) : ZMod (p ^ L)) * WM_t := by
    dsimp only [Yt]; rw [← hu2NML, mul_left_comm, Units.mul_inv, mul_one]
  have h2a_zWMt : ((2 ^ a : ℕ) : ZMod (p ^ L)) * zWM_t = ((Wp + p * M2 : ℕ) : ZMod (p ^ L)) := by
    dsimp only [zWM_t]; rw [← hu2aL, mul_left_comm, Units.mul_inv, mul_one]
  have h2NM_Zt : ((2 ^ NM : ℕ) : ZMod (p ^ L)) * Zt = zWM_t + ((p * PhiM : ℕ) : ZMod (p ^ L)) := by
    dsimp only [Zt]; rw [← hu2NML, mul_left_comm, Units.mul_inv, mul_one]
  have hWp_mod : Wp % p = 2 ^ jw := by
    have h1 : (p : ℤ_[p]) ∣ (wp - ((2 ^ jw : ℕ) : ℤ_[p])) := (PadicInt.norm_lt_one_iff_dvd _).mp hwp_ball
    have h2 : (p : ℤ_[p]) ∣ (wp - (Wp : ℤ_[p])) := by
      have hmem := PadicInt.appr_spec k wp
      rw [Ideal.mem_span_singleton] at hmem
      exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega)) hmem
    have h3 : (p : ℤ_[p]) ∣ (((Wp : ℤ) - (2 ^ jw : ℤ) : ℤ) : ℤ_[p]) := by
      have hrew : (((Wp : ℤ) - (2 ^ jw : ℤ) : ℤ) : ℤ_[p]) =
          (wp - ((2 ^ jw : ℕ) : ℤ_[p])) - (wp - (Wp : ℤ_[p])) := by push_cast; ring
      rw [hrew]; exact dvd_sub h1 h2
    have h4 : (p : ℤ) ∣ ((Wp : ℤ) - (2 ^ jw : ℤ)) :=
      (PadicInt.norm_int_lt_one_iff_dvd _).mp ((PadicInt.norm_lt_one_iff_dvd _).mpr h3)
    rcases h4 with ⟨q0, hq0⟩
    have hmodZ : (Wp : ℤ) % (p : ℤ) = (2 ^ jw : ℤ) % (p : ℤ) := by
      have hrew : (Wp : ℤ) = (2 ^ jw : ℤ) + (p : ℤ) * q0 := by linarith
      rw [hrew, Int.add_mul_emod_self_left]
    have hmodN : Wp % p = (2 ^ jw) % p := by exact_mod_cast hmodZ
    rwa [Nat.mod_eq_of_lt (two_pow_lt_mersenne_b12 hr hjw_lt)] at hmodN
  have h2r_one_p : (2 : ZMod p) ^ r = 1 := by
    have hmod : 2 ^ r ≡ 1 [MOD p] := by
      have h1 : 2 ^ r = 1 + p := by omega
      rw [h1, Nat.ModEq, Nat.add_mod_right]
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
  set j' : ℕ := (jw + (r - (a + NM) % r)) % r
  have hj'_lt : j' < r := Nat.mod_lt _ (by omega)
  have hZt_modp : (Zt.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) := by
    have hcomb : ((2 ^ (a + NM) : ℕ) : ZMod (p ^ L)) * Zt =
        ((Wp + p * M2 : ℕ) : ZMod (p ^ L)) + ((2 ^ a : ℕ) : ZMod (p ^ L)) * ((p * PhiM : ℕ) : ZMod (p ^ L)) := by
      have hsplit : ((2 ^ (a + NM) : ℕ) : ZMod (p ^ L)) =
          ((2 ^ a : ℕ) : ZMod (p ^ L)) * ((2 ^ NM : ℕ) : ZMod (p ^ L)) := by
        push_cast [pow_add]; rfl
      rw [hsplit, mul_assoc, h2NM_Zt, mul_add, h2a_zWMt]
    have hZcast : ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p) Zt = (Zt.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Zt]; rw [map_natCast]
    have hproj := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) hcomb
    simp only [map_add, map_mul, map_natCast] at hproj
    rw [hZcast] at hproj
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, mul_zero] at hproj
    have hWp_Z : (Wp : ZMod p) = ((2 ^ jw : ℕ) : ZMod p) := by
      apply (ZMod.natCast_eq_natCast_iff Wp (2 ^ jw) p).mpr
      rw [Nat.ModEq, hWp_mod, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b12 hr hjw_lt)]
    rw [hWp_Z] at hproj
    have h2_shift : ((2 ^ (a + NM) : ℕ) : ZMod p) * ((2 ^ j' : ℕ) : ZMod p) = ((2 ^ jw : ℕ) : ZMod p) := by
      push_cast; rw [← pow_add]
      have hrem_lt : (a + NM) % r < r := Nat.mod_lt (a + NM) (by omega)
      have hdiv : a + NM = r * ((a + NM) / r) + (a + NM) % r := (Nat.div_add_mod (a + NM) r).symm
      have hsum : (a + NM) + (jw + (r - (a + NM) % r)) = jw + r * ((a + NM) / r + 1) := by
        rw [mul_add, mul_one]; omega
      have hmod_r : (a + NM + j') % r = jw % r := by
        dsimp only [j']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left]
      have hsplit1 : a + NM + j' = (a + NM + j') % r + r * ((a + NM + j') / r) := by
        linarith [Nat.mod_add_div (a + NM + j') r]
      have hsplit2 : jw = jw % r + r * (jw / r) := by linarith [Nat.mod_add_div jw r]
      conv_lhs => rw [hsplit1, pow_add, pow_mul, h2r_one_p, one_pow, mul_one]
      conv_rhs => rw [hsplit2, pow_add, pow_mul, h2r_one_p, one_pow, mul_one]
      rw [hmod_r]
    have hu2p : IsUnit ((2 ^ (a + NM) : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime (2 ^ (a + NM)) p).mpr (hcop2p.pow_left (a + NM))
    exact hu2p.mul_left_cancel (hproj.trans h2_shift.symm)
  -- Step 4: Obtain `(y, zy)` from the closed-form `(0, 0) mod M` family and pull back `y → w → n`!
  obtain ⟨y, zy, hy_ge, hy_reach, hp_Phi_y, hy_modM, hzy_modM, hy_modL, hzy_modL⟩ :=
    mersenne_zero_zero_mod_M_family_b12 hr hp hM hcopM hL1 ((C2 + 1) * p ^ rM + CM + 1) Yt Zt j' hj'_lt hZt_modp
  have h2NMy_modL : ((2 ^ NM * y : ℕ) : ZMod (p ^ L)) =
      (CM : ZMod (p ^ L)) + ((p ^ rM : ℕ) : ZMod (p ^ L)) * WM_t := by
    rw [Nat.cast_mul, hy_modL, h2NM_Yt]
  have hCM_lt : CM < 2 ^ NM * y := by
    have hy_gt : CM < y := by omega
    exact lt_of_lt_of_le hy_gt (Nat.le_mul_of_pos_left y (Nat.one_le_pow NM 2 (by decide)))
  have hprM_dvd : p ^ rM ∣ (2 ^ NM * y - CM) := by
    have hdiff0 : (((2 ^ NM * y - CM : ℕ) : ZMod (p ^ L))) = ((p ^ rM : ℕ) : ZMod (p ^ L)) * WM_t := by
      rw [Nat.cast_sub (le_of_lt hCM_lt), h2NMy_modL]; ring
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow p (by omega : rM ≤ L)) (ZMod (p ^ rM))) hdiff0
    rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hproj
    exact (ZMod.natCast_eq_zero_iff _ _).mp hproj
  obtain ⟨hw_pos, hw_iter, hw_phi⟩ := revWord_pullback_law ha_odd WM y hCM_lt hprM_dvd
  set w : ℕ := (2 ^ NM * y - CM) / p ^ rM
  have hprM_w : p ^ rM * w + CM = 2 ^ NM * y := by
    have h := Nat.mul_div_cancel' hprM_dvd; change p ^ rM * w = 2 ^ NM * y - CM at h; omega
  have hw_ge_C2 : C2 < w := by
    have h1 : (C2 + 1) * p ^ rM + CM ≤ 2 ^ NM * y :=
      le_trans (by omega : (C2 + 1) * p ^ rM + CM ≤ y) (Nat.le_mul_of_pos_left y (Nat.one_le_pow NM 2 (by decide)))
    have h2 : (C2 + 1) * p ^ rM ≤ p ^ rM * w := by omega
    rw [mul_comm] at h2
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos hp.pos)
    omega
  have hw_reach : affReachesOne p w := by
    rcases hy_reach with ⟨sy, hsy⟩
    exact ⟨sy + NM, by rw [Function.iterate_add_apply, hw_iter, hsy]⟩
  have hw_modM : (w : ZMod M) = YM := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) hprM_w
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hy_modM, mul_zero] at hc
    have hEq : ((p ^ rM : ℕ) : ZMod M) * (w : ZMod M) = ((p ^ rM : ℕ) : ZMod M) * YM := by
      rw [hWM_u]; linear_combination hc
    exact ((ZMod.isUnit_iff_coprime (p ^ rM) M).mpr (hcoppM.pow_left rM)).mul_left_cancel hEq
  have hw_mod_kd : (w : ZMod (p ^ (k + d))) =
      ZMod.castHom (pow_dvd_pow p (by omega : k + d ≤ L)) (ZMod (p ^ (k + d))) WM_t := by
    set wmtVal : ℕ := WM_t.val
    have hmod_L : p ^ rM * w ≡ p ^ rM * wmtVal [MOD p ^ L] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ L)) hprM_w
      rw [Nat.cast_add, Nat.cast_mul, h2NMy_modL] at hc
      rw [Nat.cast_mul, Nat.cast_mul]; dsimp only [wmtVal]; rw [ZMod.natCast_zmod_val]
      linear_combination hc
    have hL_split : p ^ L = p ^ rM * p ^ (k + d) := by dsimp only [L]; rw [add_comm, pow_add]
    rw [hL_split] at hmod_L
    have hmod_kd := nat_modEq_cancel_mul_left_b12 (Nat.pow_pos hp.pos) hmod_L
    have hc := (ZMod.natCast_eq_natCast_iff w wmtVal (p ^ (k + d))).mpr hmod_kd
    have hWcast : ZMod.castHom (pow_dvd_pow p (by omega : k + d ≤ L)) (ZMod (p ^ (k + d))) WM_t =
        (wmtVal : ZMod (p ^ (k + d))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val WM_t]; rw [map_natCast]
    rw [hWcast]; exact hc
  set zw : ℤ := (2 : ℤ) ^ NM * zy - (p : ℤ) * (PhiM : ℤ)
  have hp_Phi_w : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (w : ℤ_[2]) = -(zw : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha NM w
    rw [hw_iter, hw_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    dsimp only [zw]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ NM * hp_Phi_y
  have hzw_modM : (zw : ZMod M) = ZM := by
    dsimp only [zw]; push_cast; rw [hzy_modM, mul_zero, zero_sub]
    have h1 := hWM_z; push_cast at h1; linear_combination h1
  -- Pull back `w` through the `a`-step prefix to `n`!
  have h2aw_mod_kd : ((2 ^ a * w : ℕ) : ZMod (p ^ (k + d))) = ((C2 + p ^ d * Xp : ℕ) : ZMod (p ^ (k + d))) := by
    rw [Nat.cast_mul, hw_mod_kd]
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow p (by omega : k + d ≤ L)) (ZMod (p ^ (k + d)))) h2a_WMt
    simpa only [map_mul, map_natCast] using hproj
  have hC2_lt : C2 < 2 ^ a * w :=
    lt_of_lt_of_le hw_ge_C2 (Nat.le_mul_of_pos_left w (Nat.one_le_pow a 2 (by decide)))
  have hpd_dvd : p ^ d ∣ (2 ^ a * w - C2) := by
    have hmod_kd : 2 ^ a * w ≡ C2 + p ^ d * Xp [MOD p ^ (k + d)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h2aw_mod_kd
    have hmod_d : 2 ^ a * w ≡ C2 + p ^ d * Xp [MOD p ^ d] :=
      hmod_kd.of_dvd (pow_dvd_pow p (by omega : d ≤ k + d))
    have hmod_C : 2 ^ a * w ≡ C2 [MOD p ^ d] :=
      hmod_d.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
    exact (Nat.modEq_iff_dvd' (le_of_lt hC2_lt)).mp hmod_C.symm
  obtain ⟨hn_pos, hn_mod2, hn_iter, hn_phi_pre⟩ := affPrefix_pullback_law ha_odd a X2 w hC2_lt hpd_dvd
  set n : ℕ := (2 ^ a * w - C2) / p ^ d
  have hpd_n : p ^ d * n + C2 = 2 ^ a * w := by
    have h := Nat.mul_div_cancel' hpd_dvd; change p ^ d * n = 2 ^ a * w - C2 at h; omega
  have hn_reach : affReachesOne p n := by
    rcases hw_reach with ⟨sw, hsw⟩
    exact ⟨sw + a, by rw [Function.iterate_add_apply, hn_iter, hsw]⟩
  set Wn : ℤ := (2 : ℤ) ^ a * zw - (p : ℤ) * (M2 : ℤ)
  set qrat : ℚ := -(Wn : ℚ) / (p : ℚ)
  have hp_ne_Q : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne_Q2 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq_Q2 : (qrat : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hu := affPhi_nat_unroll_b12 ha a n
    rw [hn_iter, hn_phi_pre] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu
    have hp_Phi_n : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(Wn : ℤ_[2]) := by
      dsimp only [Wn]; push_cast
      linear_combination hmul + (2 : ℤ_[2]) ^ a * hp_Phi_w
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hp_Phi_n
    simp only [PadicInt.coe_mul, PadicInt.coe_neg] at hZ
    dsimp only [qrat]; push_cast at hZ ⊢
    rw [div_eq_iff hp_ne_Q2]
    linear_combination -hZ
  have hnorm2 : ‖(n : ℤ_[2]) - z2‖ < ε :=
    lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b12 (p := 2) hn_mod2) h2a_lt
  have hn_modM : (n : ZMod M) = xM := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) hpd_n
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hw_modM, h2a_YM] at hc
    have hEq : ((p ^ d : ℕ) : ZMod M) * (n : ZMod M) = ((p ^ d : ℕ) : ZMod M) * xM := by linear_combination hc
    exact ((ZMod.isUnit_iff_coprime (p ^ d) M).mpr (hcoppM.pow_left d)).mul_left_cancel hEq
  have hWn_modM : (Wn : ZMod M) = yM := by
    dsimp only [Wn]; push_cast; rw [hzw_modM]
    have h1 : (2 : ZMod M) ^ a * ZM = yM + (p : ZMod M) * (M2 : ZMod M) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2a_ZM
    linear_combination h1
  have hnorm_zp : ‖(n : ℤ_[p]) - zp‖ < ε := by
    have hmod_kd : p ^ d * n + C2 ≡ p ^ d * Xp + C2 [MOD p ^ (k + d)] := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2aw_mod_kd
      rw [← hpd_n, add_comm C2] at h1; exact h1
    have hmod_pd : p ^ d * n ≡ p ^ d * Xp [MOD p ^ (k + d)] := Nat.ModEq.add_right_cancel' C2 hmod_kd
    have hmod_pk : n ≡ Xp [MOD p ^ k] := by
      rw [add_comm k d, pow_add] at hmod_pd
      exact nat_modEq_cancel_mul_left_b12 (Nat.pow_pos hp.pos) hmod_pd
    exact lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b12 (p := p) hmod_pk) hpk_lt
  have hnorm_wp : ‖(-(p : ℚ_[p]) * (qrat : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
    have hneg_pq : -(p : ℚ) * qrat = (Wn : ℚ) := by dsimp only [qrat]; field_simp [hp_ne_Q]
    have hcast_eq : -(p : ℚ_[p]) * (qrat : ℚ_[p]) = (Wn : ℚ_[p]) := by
      simpa using congrArg (Rat.cast : ℚ → ℚ_[p]) hneg_pq
    rw [hcast_eq]
    have hdvd_L : (p : ℤ) ^ L ∣ (Wn - (Wp : ℤ)) := by
      have hz0 : ((Wn - (Wp : ℤ) : ℤ) : ZMod (p ^ L)) = 0 := by
        dsimp only [Wn, zw]; push_cast; rw [hzy_modL]
        have h1 : (2 : ZMod (p ^ L)) ^ NM * Zt = zWM_t + (p : ZMod (p ^ L)) * (PhiM : ZMod (p ^ L)) := by
          simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h2NM_Zt
        have h2 : (2 : ZMod (p ^ L)) ^ a * zWM_t = (Wp : ZMod (p ^ L)) + (p : ZMod (p ^ L)) * (M2 : ZMod (p ^ L)) := by
          simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h2a_zWMt
        linear_combination (2 : ZMod (p ^ L)) ^ a * h1 + h2
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Wn - (Wp : ℤ)) (p ^ L)).mp hz0
    have hdvd_k : (p : ℤ) ^ k ∣ (Wn - (Wp : ℤ)) := dvd_trans (pow_dvd_pow (p : ℤ) (by omega : k ≤ L)) hdvd_L
    have hcoe : ‖((Wn : ℚ_[p]) - (wp : ℚ_[p]))‖ = ‖((Wn : ℤ_[p]) - wp : ℤ_[p])‖ := by
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast]
    rw [hcoe]
    exact lt_of_le_of_lt (padicInt_norm_sub_le_of_mod_b12 (p := p) hdvd_k) hpk_lt
  exact ⟨n, Wn, qrat, hn_pos, hn_reach, rfl, hq_Q2, hnorm2, hn_modM, hWn_modM, hnorm_zp, hnorm_wp⟩

/-- **Collatz `3x + 1` Grand Full Adelic Graph Density Theorem (`[JH3B]` ALL-TIME CROWN JEWEL!)**:
For EVERY `M ≥ 1` with `Nat.Coprime M 6` (covering **100% of ALL primes `ℓ ≥ 5` with ZERO missing primes!**),
EVERY `(z_2, x_M, y_M, z_3, w_3) ∈ ℤ_[2] × ZMod M × ZMod M × ℤ_[3] × ℤ_[3]^×` (`‖w_3‖ = 1`), and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne 3 n`), `Z : ℤ`, and `q : ℚ` with `q = -(Z : ℚ) / 3` and `(q : ℚ_[2]) = Φ_3(n)`
satisfying ALL FIVE conditions simultaneously:
`‖n - z_2‖ < ε ∧ (n : ZMod M) = x_M ∧ (Z : ZMod M) = y_M ∧ ‖n - z_3‖ < ε ∧ ‖-3 q - w_3‖ < ε`! -/
theorem collatz_grand_full_adelic_graph_density {M : ℕ}
    (hM : 1 ≤ M) (hcopM : Nat.Coprime M 6) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ha3 : Odd (3 : ℤ) := by decide
    ∀ (z2 : ℤ_[2]) (xM yM : ZMod M) (z3 w3 : ℤ_[3]),
      ‖w3‖ = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (Z : ℤ) (q : ℚ),
          0 < n ∧
          affReachesOne 3 n ∧
          q = -(Z : ℚ) / 3 ∧
          (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          (n : ZMod M) = xM ∧
          (Z : ZMod M) = yM ∧
          ‖(n : ℤ_[3]) - z3‖ < ε ∧
          ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcop12 : Nat.Coprime M (2 * (2 ^ 2 - 1) * (2 ^ 2 - 1 - 1)) := by
    have hcop2 : Nat.Coprime M 2 := hcopM.coprime_dvd_right (by decide : 2 ∣ 6)
    have h12 : 2 * (2 ^ 2 - 1) * (2 ^ 2 - 1 - 1) = 6 * 2 := by decide
    rw [h12]; exact hcopM.mul_right hcop2
  intro z2 xM yM z3 w3 hw3 ε hε
  have hw3_sub : ∃ j < 2, ‖w3 - ((2 ^ j : ℕ) : ℤ_[3])‖ < 1 := by
    have hndvd : ¬ (3 : ℤ_[3]) ∣ w3 := fun hd => by
      have := (PadicInt.norm_lt_one_iff_dvd w3).mpr hd; linarith
    have happr_dvd : (3 : ℤ_[3]) ∣ (w3 - (w3.appr 1 : ℤ_[3])) := by
      have hmem := PadicInt.appr_spec 1 w3; rw [Ideal.mem_span_singleton] at hmem; simpa using hmem
    have happr_ndvd : w3.appr 1 % 3 ≠ 0 := by
      intro h0; apply hndvd
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      have h3_appr : (3 : ℤ_[3]) ∣ (w3.appr 1 : ℤ_[3]) := ⟨(q : ℤ_[3]), by exact_mod_cast hq⟩
      have hrew : w3 = (w3 - (w3.appr 1 : ℤ_[3])) + (w3.appr 1 : ℤ_[3]) := by ring
      rw [hrew]; exact dvd_add happr_dvd h3_appr
    by_cases h1 : w3.appr 1 % 3 = 1
    · refine ⟨0, by decide, (PadicInt.norm_lt_one_iff_dvd _).mpr ?_⟩
      rcases (by omega : 3 ∣ (w3.appr 1 - 1)) with ⟨q, hq⟩
      have h3_sub : (3 : ℤ_[3]) ∣ ((w3.appr 1 : ℤ_[3]) - 1) := by
        refine ⟨(q : ℤ_[3]), ?_⟩
        have hc : (w3.appr 1 : ℤ_[3]) = 1 + 3 * (q : ℤ_[3]) := by
          have hn : w3.appr 1 = 1 + 3 * q := by omega
          exact_mod_cast hn
        linear_combination hc
      have hrew : w3 - ((2 ^ 0 : ℕ) : ℤ_[3]) = (w3 - (w3.appr 1 : ℤ_[3])) + ((w3.appr 1 : ℤ_[3]) - 1) := by norm_num
      rw [hrew]; exact dvd_add happr_dvd h3_sub
    · refine ⟨1, by decide, (PadicInt.norm_lt_one_iff_dvd _).mpr ?_⟩
      rcases (by omega : 3 ∣ (w3.appr 1 - 2)) with ⟨q, hq⟩
      have h3_sub : (3 : ℤ_[3]) ∣ ((w3.appr 1 : ℤ_[3]) - 2) := by
        refine ⟨(q : ℤ_[3]), ?_⟩
        have hc : (w3.appr 1 : ℤ_[3]) = 2 + 3 * (q : ℤ_[3]) := by
          have hn : w3.appr 1 = 2 + 3 * q := by omega
          exact_mod_cast hn
        linear_combination hc
      have hrew : w3 - ((2 ^ 1 : ℕ) : ℤ_[3]) = (w3 - (w3.appr 1 : ℤ_[3])) + ((w3.appr 1 : ℤ_[3]) - 2) := by norm_num
      rw [hrew]; exact dvd_add happr_dvd h3_sub
  simpa using mersenne_prime_grand_full_adelic_graph_density (r := 2) (by decide) (by decide)
    hM hcop12 z2 xM yM z3 w3 hw3_sub hε

/-- A single prime-place target `(p, x, y) ∈ ℤ_[p] × ℤ_[p]` for multi-prime adelic graph density. -/
structure AdelicPrimeTarget where
  p : ℕ
  [hp : Fact (Nat.Prime p)]
  x : ℤ_[p]
  y : ℤ_[p]

attribute [instance] AdelicPrimeTarget.hp

/-- General multi-prime CRT lift over any finite `Nodup` list of prime-place targets coprime to `D`. -/
private theorem crt_prime_list_b12 (D : ℕ) (c : ℤ)
    (L : List AdelicPrimeTarget)
    (hL_cop : ∀ t ∈ L, Nat.Coprime t.p D)
    (hL_nodup : (L.map AdelicPrimeTarget.p).Nodup)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (xM yM : ZMod M),
      1 ≤ M ∧ Nat.Coprime M D ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ M → q ∈ L.map AdelicPrimeTarget.p) ∧
      ∀ (n : ℕ) (Z : ℤ), (n : ZMod M) = xM → (Z : ZMod M) = yM →
        ∀ t ∈ L,
          ‖(n : ℤ_[t.p]) - t.x‖ < ε ∧
          ‖(Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * t.y‖ < ε := by
  induction L with
  | nil =>
    refine ⟨1, 0, 0, by decide, Nat.coprime_one_left D, ?_, ?_⟩
    · intro q hq hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
    · intro _ _ _ _ t ht; cases ht
  | cons t rest ih =>
    rcases List.nodup_cons.mp hL_nodup with ⟨ht_not_mem, hrest_nodup⟩
    have hrest_cop : ∀ s ∈ rest, Nat.Coprime s.p D := fun s hs => hL_cop s (List.mem_cons_of_mem t hs)
    obtain ⟨M1, x1, y1, hM1_ge1, hM1_cop, hM1_primes, hM1_spec⟩ := ih hrest_cop hrest_nodup
    have ht_prime : Nat.Prime t.p := t.hp.out
    have ht_inv_lt1 : (1 / (t.p : ℝ)) < 1 := by
      have h1 : (1 : ℝ) < (t.p : ℝ) := by exact_mod_cast ht_prime.one_lt
      exact (div_lt_one (by linarith)).mpr h1
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hε ht_inv_lt1
    set k : ℕ := max k0 1
    have htk_lt : (1 / (t.p : ℝ)) ^ k < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (le_of_lt ht_inv_lt1) (le_max_left k0 1)) hk0
    have hnd_M1 : ¬ t.p ∣ M1 := fun hd => ht_not_mem (hM1_primes t.p ht_prime hd)
    have hcop_tM1 : Nat.Coprime (t.p ^ k) M1 :=
      ((Nat.Prime.coprime_iff_not_dvd ht_prime).mpr hnd_M1).pow_left k
    set x0 : ℕ := t.x.appr k
    set y0_Z : ℤ := c * (t.y.appr k : ℤ)
    set y0 : ℕ := (y0_Z % (t.p ^ k : ℕ)).toNat
    have htk_ne0 : ((t.p ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero k ht_prime.ne_zero
    have hy0_Zmod : (y0 : ZMod (t.p ^ k)) = (y0_Z : ZMod (t.p ^ k)) := by
      have hnn : 0 ≤ y0_Z % (t.p ^ k : ℕ) := Int.emod_nonneg y0_Z htk_ne0
      have hZ : ((y0 : ℕ) : ℤ) = y0_Z % (t.p ^ k : ℕ) := Int.toNat_of_nonneg hnn
      have hdiv := (Int.emod_add_mul_ediv y0_Z (t.p ^ k : ℕ)).symm
      have hc := congrArg (Int.cast : ℤ → ZMod (t.p ^ k)) hdiv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
      rw [← hZ] at hc; simpa only [Int.cast_natCast] using hc.symm
    have : NeZero M1 := ⟨by omega⟩
    have : NeZero (t.p ^ k) := ⟨pow_ne_zero k ht_prime.ne_zero⟩
    set crX := Nat.chineseRemainder hcop_tM1 x0 x1.val
    set crY := Nat.chineseRemainder hcop_tM1 y0 y1.val
    set M : ℕ := t.p ^ k * M1
    have hM_ge1 : 1 ≤ M := Nat.mul_pos (Nat.pow_pos ht_prime.pos) hM1_ge1
    have hM_cop : Nat.Coprime M D := ((hL_cop t (List.mem_cons_self ..)).pow_left k).mul_left hM1_cop
    refine ⟨M, (crX.val : ZMod M), (crY.val : ZMod M), hM_ge1, hM_cop, ?_, ?_⟩
    · intro q hq hdvd
      rcases hq.dvd_mul.mp hdvd with hq1 | hq2
      · have hqt : q ∣ t.p := hq.dvd_of_dvd_pow hq1
        have hqeq : q = t.p := (Nat.prime_dvd_prime_iff_eq hq ht_prime).mp hqt
        rw [hqeq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem t.p (hM1_primes q hq hq2)
    · intro n Z hn_M hZ_M s hs
      have hn_modM : n ≡ crX.val [MOD M] := (ZMod.natCast_eq_natCast_iff n crX.val M).mp hn_M
      have hZ_dvdM : (M : ℤ) ∣ (Z - (crY.val : ℤ)) := by
        have h0 : ((Z - (crY.val : ℤ) : ℤ) : ZMod M) = 0 := by
          push_cast; linear_combination hZ_M
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h0
      rcases List.mem_cons.mp hs with hst | hs_rest
      · rw [hst]
        have hn_mod_tk : n ≡ x0 [MOD t.p ^ k] :=
          (hn_modM.of_dvd (dvd_mul_right (t.p ^ k) M1)).trans crX.2.1
        have hnorm_n : ‖(n : ℤ_[t.p]) - t.x‖ < ε :=
          lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b12 (p := t.p) hn_mod_tk) htk_lt
        have hZ_dvd_tk : (t.p : ℤ) ^ k ∣ (Z - y0_Z) := by
          have h1 : (t.p : ℤ) ^ k ∣ (Z - (crY.val : ℤ)) :=
            dvd_trans (by exact_mod_cast dvd_mul_right (t.p ^ k) M1) hZ_dvdM
          have h2 : (t.p : ℤ) ^ k ∣ ((crY.val : ℤ) - (y0 : ℤ)) := by
            have hmod : crY.val ≡ y0 [MOD t.p ^ k] := crY.2.1
            have hc := (ZMod.natCast_eq_natCast_iff crY.val y0 (t.p ^ k)).mpr hmod
            have h0 : (((crY.val : ℤ) - (y0 : ℤ) : ℤ) : ZMod (t.p ^ k)) = 0 := by
              push_cast; linear_combination hc
            simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (t.p ^ k)).mp h0
          have h3 : (t.p : ℤ) ^ k ∣ ((y0 : ℤ) - y0_Z) := by
            have h0 : (((y0 : ℤ) - y0_Z : ℤ) : ZMod (t.p ^ k)) = 0 := by
              push_cast; linear_combination hy0_Zmod
            simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (t.p ^ k)).mp h0
          have hrew : Z - y0_Z = (Z - (crY.val : ℤ)) + ((crY.val : ℤ) - (y0 : ℤ)) + ((y0 : ℤ) - y0_Z) := by ring
          rw [hrew]; exact dvd_add (dvd_add h1 h2) h3
        have htk_Z : ((t.p : ℤ_[t.p]) ^ k) ∣ ((Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * (t.y.appr k : ℤ_[t.p])) := by
          rcases hZ_dvd_tk with ⟨q0, hq0⟩
          refine ⟨(q0 : ℤ_[t.p]), ?_⟩
          have hc := congrArg (Int.cast : ℤ → ℤ_[t.p]) hq0
          dsimp only [y0_Z] at hc; push_cast at hc; exact hc
        have htk_appr : ((t.p : ℤ_[t.p]) ^ k) ∣ (t.y - (t.y.appr k : ℤ_[t.p])) := by
          have hmem := PadicInt.appr_spec k t.y
          rw [Ideal.mem_span_singleton] at hmem; simpa using hmem
        have htk_tot : ((t.p : ℤ_[t.p]) ^ k) ∣ ((Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * t.y) := by
          have hrew : (Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * t.y =
              ((Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * (t.y.appr k : ℤ_[t.p])) -
                (c : ℤ_[t.p]) * (t.y - (t.y.appr k : ℤ_[t.p])) := by ring
          rw [hrew]; exact dvd_sub htk_Z (dvd_mul_of_dvd_right htk_appr _)
        have hnorm_Z : ‖(Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * t.y‖ < ε := by
          rcases htk_tot with ⟨q0, hq0⟩
          have hle : ‖(Z : ℤ_[t.p]) - (c : ℤ_[t.p]) * t.y‖ ≤ (1 / (t.p : ℝ)) ^ k := by
            rw [hq0, norm_mul, norm_pow, PadicInt.norm_p, ← one_div]
            calc (1 / (t.p : ℝ)) ^ k * ‖q0‖ ≤ (1 / (t.p : ℝ)) ^ k * 1 :=
                  mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q0) (by positivity)
              _ = (1 / (t.p : ℝ)) ^ k := mul_one _
          exact lt_of_le_of_lt hle htk_lt
        exact ⟨hnorm_n, hnorm_Z⟩
      · have hn_M1 : (n : ZMod M1) = x1 := by
          have hmod : n ≡ x1.val [MOD M1] := (hn_modM.of_dvd (dvd_mul_left M1 (t.p ^ k))).trans crX.2.2
          have hc := (ZMod.natCast_eq_natCast_iff n x1.val M1).mpr hmod
          rwa [ZMod.natCast_zmod_val] at hc
        have hZ_M1 : (Z : ZMod M1) = y1 := by
          have h1 : (M1 : ℤ) ∣ (Z - (crY.val : ℤ)) :=
            dvd_trans (by exact_mod_cast dvd_mul_left M1 (t.p ^ k)) hZ_dvdM
          have h0 : ((Z - (crY.val : ℤ) : ℤ) : ZMod M1) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ M1).mpr h1
          have hcr_M1 : (crY.val : ZMod M1) = y1 := by
            have hc := (ZMod.natCast_eq_natCast_iff crY.val y1.val M1).mpr crY.2.2
            rwa [ZMod.natCast_zmod_val] at hc
          push_cast at h0; linear_combination h0 + hcr_M1
        exact hM1_spec n Z hn_M1 hZ_M1 s hs_rest

/-- **Collatz `3x + 1` Grand Full Adelic Multi-Prime Product Density Theorem (`[JH3B]` + `[JI3]`)**:
For EVERY finite list `L : List AdelicPrimeTarget` of distinct primes `p ≥ 5` with arbitrary targets
`(x, y) ∈ ℤ_[p] × ℤ_[p]`, EVERY `z_2 ∈ ℤ_[2]`, `z_3 ∈ ℤ_[3]`, `w_3 ∈ ℤ_[3]^×` (`‖w_3‖ = 1`), and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne 3 n`) and `q : ℚ` matching `Φ_3(n)` in `ℚ_[2]` such that SIMULTANEOUSLY:
1. **`‖(n : ℤ_[2]) - z_2‖ < ε`**,
2. **`‖(n : ℤ_[3]) - z_3‖ < ε` AND `‖(-3 * q : ℚ_[3]) - w_3‖ < ε`**, AND
3. **For EVERY `t ∈ L`: `‖(n : ℤ_[t.p]) - t.x‖ < ε ∧ ‖(q : ℚ_[t.p]) - (t.y : ℚ_[t.p])‖ < ε`**!!
This proves `{(n, Φ_3(n)) : n ∈ B_3(1)}` is dense in **`100%` of the maximal adelic target space
`Γ_2(Φ_3) × (ℤ_[3] × ℤ_[3]^×) × ∏_{ℓ ≥ 5} (ℤ_[ℓ] × ℤ_[ℓ])`** with ZERO missing primes! -/
theorem collatz_grand_full_adelic_finite_prime_product_density
    (L : List AdelicPrimeTarget)
    (hL_ge5 : ∀ t ∈ L, 5 ≤ t.p)
    (hL_nodup : (L.map AdelicPrimeTarget.p).Nodup) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ha3 : Odd (3 : ℤ) := by decide
    ∀ (z2 : ℤ_[2]) (z3 w3 : ℤ_[3]), ‖w3‖ = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne 3 n ∧
          (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          ‖(n : ℤ_[3]) - z3‖ < ε ∧
          ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε ∧
          ∀ t ∈ L,
            ‖(n : ℤ_[t.p]) - t.x‖ < ε ∧
            ‖(q : ℚ_[t.p]) - (t.y : ℚ_[t.p])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro z2 z3 w3 hw3 ε hε
  have hL_cop6 : ∀ t ∈ L, Nat.Coprime t.p 6 := by
    intro t ht
    have hp : Nat.Prime t.p := t.hp.out
    have hge5 : 5 ≤ t.p := hL_ge5 t ht
    have h2 : Nat.Coprime t.p 2 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by
      have := Nat.le_of_dvd (by decide) hd; omega)
    have h3 : Nat.Coprime t.p 3 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by
      have := Nat.le_of_dvd (by decide) hd; omega)
    exact h2.mul_right h3
  obtain ⟨M, xM, yM, hM_ge1, hM_cop6, _, hCRT⟩ := crt_prime_list_b12 6 (-3) L hL_cop6 hL_nodup hε
  obtain ⟨n, Z, q, hn_pos, hn_reach, hq_eq, hq_Q2, h2, hn_M, hZ_M, h3, hw3_norm⟩ :=
    collatz_grand_full_adelic_graph_density hM_ge1 hM_cop6 z2 xM yM z3 w3 hw3 hε
  refine ⟨n, q, hn_pos, hn_reach, hq_Q2, h2, h3, hw3_norm, ?_⟩
  intro t ht
  have ht_ge5 : 5 ≤ t.p := hL_ge5 t ht
  obtain ⟨hn_t, hZ_t⟩ := hCRT n Z hn_M hZ_M t ht
  refine ⟨hn_t, ?_⟩
  have h3_norm : ‖(-3 : ℚ_[t.p])‖ = 1 := by
    change ‖((-3 : ℤ) : ℚ_[t.p])‖ = 1
    rw [← PadicInt.norm_intCast_eq_padic_norm (p := t.p) (-3)]
    have hnd : ¬ ((t.p : ℤ) ∣ (-3 : ℤ)) := by
      intro hd
      have hpos : (t.p : ℤ) ∣ 3 := by simpa using dvd_neg.mp hd
      have hle := Int.le_of_dvd (by decide) hpos
      omega
    have hnot_lt : ¬ ‖((-3 : ℤ) : ℤ_[t.p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact hnd
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
  have hrel : (q : ℚ_[t.p]) - (t.y : ℚ_[t.p]) =
      (((Z : ℤ_[t.p]) - ((-3 : ℤ) : ℤ_[t.p]) * t.y : ℤ_[t.p]) : ℚ_[t.p]) / (-3 : ℚ_[t.p]) := by
    rw [hq_eq]
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast]
    have h3ne : (-3 : ℚ_[t.p]) ≠ 0 := by norm_num
    push_cast; field_simp [h3ne]; ring
  rw [hrel, norm_div, h3_norm, div_one, ← PadicInt.norm_def]
  exact hZ_t

end GrandFullAdelicMersenne

/-!
## §4. `5x + 1` Grand Full Adelic Graph Density (`∀ gcd(M, 310) = 1`, `∀ ℓ ∉ {2, 5, 31}`, Zero-Branch!) (`[JI3]`)
-/

section GrandFullAdelicFiveXPlusOne

/-- Closed-form `(0, 0, 1) mod (M, M, 5)` anchor `n00 ∈ B_5(1)` for EVERY `M ≥ 1` coprime to `310` (ZERO search!). -/
private theorem five_anchor_001_mod_M_b12 {M : ℕ} (hM : 1 ≤ M) (hcopM : Nat.Coprime M 310) :
    let ha5 : Odd (5 : ℤ) := by decide
    ∃ (n00 : ℕ) (Kn00 : ℤ),
      0 < n00 ∧
      affReachesOne 5 n00 ∧
      (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n00 : ℤ_[2]) = (Kn00 : ℤ_[2]) ∧
      (n00 : ZMod M) = 0 ∧
      (Kn00 : ZMod M) = 0 ∧
      (Kn00 : ZMod 5) = 1 := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : NeZero M := ⟨by omega⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (by decide : 2 ∣ 310)).symm
  have hcop5M : Nat.Coprime 5 M := (hcopM.coprime_dvd_right (by decide : 5 ∣ 310)).symm
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
  -- Step 1: Obtain `3D` commutator word `WA` sending `(0, 28, 3) ↦ (0, 0, 1)` in `(ZMod M)^2 × ZMod 5`!
  obtain ⟨WA, hWA_u, hWA_z, hWA_k⟩ :=
    five_x_plus_one_3d_commutator_and_transitivity hM hcopM 0 28 0 0 3 1
  simp only [mul_zero, zero_sub] at hWA_u
  set NA : ℕ := WA.length
  set rA : ℕ := revWordRCount WA
  set CA : ℕ := revWordConst 5 WA
  set PhiA : ℕ := revWordPhi WA
  have hCA_modM : (CA : ZMod M) = 0 := by linear_combination hWA_u
  -- Step 2: Build `v` (`t = 0`) with `v ≡ 0 (mod M)`, `Kv ≡ 28 (mod M)`, `Kv ≡ 3 (mod 5)`, `v ≡ CA / 2^NA (mod 5^LA)`!
  set LA : ℕ := max rA 1
  have hLA1 : 1 ≤ LA := le_max_right rA 1
  have : NeZero (5 ^ LA) := ⟨pow_ne_zero LA (by decide)⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ NA) (5 ^ LA)).mpr
    (((by decide : Nat.Coprime 2 5).pow_left NA).pow_right LA) with ⟨u2NAL, hu2NAL⟩
  set Xv : ℕ := ((CA : ZMod (5 ^ LA)) * ((u2NAL⁻¹ : (ZMod (5 ^ LA))ˣ) : ZMod (5 ^ LA))).val
  have h2NA_Xv : ((2 ^ NA : ℕ) : ZMod (5 ^ LA)) * (Xv : ZMod (5 ^ LA)) = (CA : ZMod (5 ^ LA)) := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val, ← hu2NAL, mul_left_comm, Units.mul_inv, mul_one]
  set EM : ℕ := orderOf (16 : ZMod M)
  have hEM1 : 1 ≤ EM := orderOf_unit_zmod_pos_b12 hM (by
    change Nat.Coprime (2 ^ 4) M; exact hcop2M.pow_left 4)
  set e : ℕ := EM.factorization 5
  set m : ℕ := (e + 1) / 2
  have h2m_ge : e ≤ 2 * m := by dsimp only [m]; omega
  set u0Word5 : List Bool := true :: List.replicate (4 * EM - 1) false
  set f5Word : List Bool := [true, true, false, false, false]
  set fmWord : List Bool := (List.replicate m f5Word).flatten
  set w11 : List Bool := u0Word5 ++ fmWord
  have hu0_len : u0Word5.length = 4 * EM := by simp [u0Word5]; omega
  have hu0_R : revWordRCount u0Word5 = 1 := by
    simp [u0Word5, revWordRCount, (revWord_replicate_false_b12 5 (4 * EM - 1)).1]
  have hu0_C : revWordConst 5 u0Word5 = 1 := by
    simp [u0Word5, revWordConst, (revWord_replicate_false_b12 5 (4 * EM - 1)).1,
      (revWord_replicate_false_b12 5 (4 * EM - 1)).2.1]
  have hu0_Phi : revWordPhi u0Word5 = 1 := by
    simp [u0Word5, revWordPhi, (revWord_replicate_false_b12 5 (4 * EM - 1)).2.2]
  have hf5_R : revWordRCount f5Word = 2 := rfl
  have hfm_fix : revWordRCount fmWord = 2 * m ∧
      revWordConst 5 fmWord ≤ 2 ^ fmWord.length * 1 ∧
      5 ^ revWordRCount fmWord * 1 = 2 ^ fmWord.length * 1 - revWordConst 5 fmWord := by
    dsimp only [fmWord]
    induction m with
    | zero => simp [revWordRCount, revWordConst]
    | succ m' ihm =>
      rw [List.replicate_succ, List.flatten_cons]
      have h1_le : revWordConst 5 f5Word ≤ 2 ^ f5Word.length * 1 := by decide
      have h1_eq : 5 ^ revWordRCount f5Word * 1 = 2 ^ f5Word.length * 1 - revWordConst 5 f5Word := by decide
      obtain ⟨hcomp_le, hcomp_eq⟩ := revWord_fixed_compose_b12 ihm.2.2 ihm.2.1 h1_eq h1_le
      have hR := (revWord_append_b12 5 f5Word (List.replicate m' f5Word).flatten).1
      rw [hR, hf5_R, ihm.1]
      exact ⟨by omega, hcomp_le, by rw [hR, hf5_R, ihm.1] at hcomp_eq; exact hcomp_eq⟩
  set z0 : ℕ := (16 ^ EM - 1) / 5
  have h5_dvd_z0 : 5 ∣ (16 ^ EM - 1) := dvd_trans (by decide : 5 ∣ 16 - 1) (Nat.sub_one_dvd_pow_sub_one 16 EM)
  have h5z0 : 5 * z0 = 16 ^ EM - 1 := Nat.mul_div_cancel' h5_dvd_z0
  have h16EM_eq : 2 ^ (4 * EM) = 16 ^ EM := by rw [pow_mul]; norm_num
  have h16EM_M : ((16 : ℕ) : ZMod M) ^ EM = 1 := pow_orderOf_eq_one (16 : ZMod M)
  have hz0_modM : (z0 : ZMod M) = 0 := by
    have hge1 := Nat.one_le_pow EM 16 (by decide)
    have h5z0_M : (5 : ZMod M) * (z0 : ZMod M) = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod M) h5z0
      rw [Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, h16EM_M, sub_self] at hc
      exact hc
    exact ((ZMod.isUnit_iff_coprime 5 M).mpr hcop5M).mul_left_cancel (by rw [mul_zero]; exact h5z0_M)
  have hu0_to_z0 : revWordConst 5 u0Word5 ≤ 2 ^ u0Word5.length * 1 ∧
      5 ^ revWordRCount u0Word5 * z0 = 2 ^ u0Word5.length * 1 - revWordConst 5 u0Word5 := by
    rw [hu0_C, hu0_len, hu0_R, pow_one, mul_one, h16EM_eq]
    exact ⟨Nat.one_le_pow EM 16 (by decide), h5z0⟩
  obtain ⟨hw11_le, hw11_z0⟩ := revWord_fixed_compose_b12 hfm_fix.2.2 hfm_fix.2.1 hu0_to_z0.2 hu0_to_z0.1
  set N11 : ℕ := w11.length
  set C11 : ℕ := revWordConst 5 w11
  set Phi11 : ℕ := revWordPhi w11
  have hw11_R : revWordRCount w11 = 2 * m + 1 := by
    dsimp only [w11]; rw [(revWord_append_b12 5 u0Word5 fmWord).1, hu0_R, hfm_fix.1, add_comm]
  have hw11_z0' : 5 ^ (2 * m + 1) * z0 = 2 ^ N11 - C11 := by
    change 5 ^ revWordRCount w11 * z0 = 2 ^ N11 * 1 - C11 at hw11_z0
    rwa [hw11_R, mul_one] at hw11_z0
  have hKv0_eq : 31 * (Phi11 : ℤ) - 3 * (2 : ℤ) ^ N11 = 31 - 3 * (16 : ℤ) ^ EM := by
    have hz0_pos : 0 < z0 := by
      have hge16 : 16 ≤ 16 ^ EM := by
        calc 16 = 16 ^ 1 := by decide
          _ ≤ 16 ^ EM := Nat.pow_le_pow_right (by decide) hEM1
      by_contra h0; have hz00 : z0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz00, mul_zero] at h5z0; omega
    have hlt_11 : C11 < 2 ^ N11 * 1 := by
      have h1 : 0 < 5 ^ (2 * m + 1) * z0 := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 5)) hz0_pos
      rw [mul_one]; omega
    have hdvd_11 : 5 ^ revWordRCount w11 ∣ (2 ^ N11 * 1 - C11) := by
      rw [hw11_R, mul_one]; exact ⟨z0, hw11_z0'.symm⟩
    have hpb_11 := revWord_pullback_law (by decide : 5 % 2 = 1) w11 1 hlt_11 hdvd_11
    have hz0_eq_11 : (2 ^ N11 * 1 - C11) / 5 ^ revWordRCount w11 = z0 := by
      rw [hw11_R, mul_one, ← hw11_z0', Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 5))]
    rw [hz0_eq_11] at hpb_11
    have hlt_u0 : revWordConst 5 u0Word5 < 2 ^ u0Word5.length * 1 := by
      rw [hu0_C, hu0_len, mul_one, h16EM_eq]
      calc 1 < 16 := by decide
        _ = 16 ^ 1 := by decide
        _ ≤ 16 ^ EM := Nat.pow_le_pow_right (by decide) hEM1
    have hdvd_u0 : 5 ^ revWordRCount u0Word5 ∣ (2 ^ u0Word5.length * 1 - revWordConst 5 u0Word5) :=
      ⟨z0, hu0_to_z0.2.symm⟩
    have hpb_u0 := revWord_pullback_law (by decide : 5 % 2 = 1) u0Word5 1 hlt_u0 hdvd_u0
    have hz0_eq_u0 : (2 ^ u0Word5.length * 1 - revWordConst 5 u0Word5) / 5 ^ revWordRCount u0Word5 = z0 := by
      rw [← hu0_to_z0.2, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 5))]
    rw [hz0_eq_u0, hu0_len, hu0_Phi] at hpb_u0
    have hu1 := affPhi_nat_unroll_b12 ha5 N11 z0
    rw [hpb_11.2.1, hpb_11.2.2, Nat.cast_one] at hu1
    have hu2 := affPhi_nat_unroll_b12 ha5 (4 * EM) z0
    rw [hpb_u0.2.1, hpb_u0.2.2, Nat.cast_one] at hu2
    have hm1 := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu1
    have hm2 := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu2
    have h2_4EM : (2 : ℤ_[2]) ^ (4 * EM) = (16 : ℤ_[2]) ^ EM := by
      rw [pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num]
    rw [h2_4EM] at hm2
    have hEq2 : ((31 * (Phi11 : ℤ) - 3 * (2 : ℤ) ^ N11 : ℤ) : ℤ_[2]) =
        ((31 - 3 * (16 : ℤ) ^ EM : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination (hm2 - hm1) - ((2 : ℤ_[2]) ^ N11 - (16 : ℤ_[2]) ^ EM) * hPhi1
    exact Int.cast_injective hEq2
  set Nbig : ℕ := LA + 2 * m + 2
  set Nstep : ℕ := LA + 2 * m + 1 - e
  have hNbig_eq : e + 1 + Nstep = Nbig := by dsimp only [Nbig, Nstep]; omega
  have : NeZero (5 ^ Nbig) := ⟨pow_ne_zero Nbig (by decide)⟩
  have hcop6N11 : Nat.Coprime (6 * 2 ^ N11) (5 ^ Nbig) :=
    ((by decide : Nat.Coprime 6 5).mul_left ((by decide : Nat.Coprime 2 5).pow_left N11)).pow_right Nbig
  rcases (ZMod.isUnit_iff_coprime (6 * 2 ^ N11) (5 ^ Nbig)).mpr hcop6N11 with ⟨u6N11, hu6N11⟩
  set rhs_q_Z : ZMod (5 ^ Nbig) :=
    1 + (((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
      ((u6N11⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))
  have h6N11_rhsq : ((6 * 2 ^ N11 : ℕ) : ZMod (5 ^ Nbig)) * (rhs_q_Z - 1) =
      ((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (5 ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu6N11, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod : rhs_q_Z.val % 5 ^ (e + 1) = 1 := by
    have : NeZero (5 ^ (e + 1)) := ⟨pow_ne_zero (e + 1) (by decide)⟩
    have hproj : ZMod.castHom (pow_dvd_pow 5 (by omega : e + 1 ≤ Nbig)) (ZMod (5 ^ (e + 1))) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow 5 (by omega : e + 1 ≤ Nbig)) (ZMod (5 ^ (e + 1)))
          (1 + (((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
            ((u6N11⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))) := rfl
    conv at hproj => lhs; rw [← ZMod.natCast_zmod_val rhs_q_Z, map_natCast]
    conv at hproj => rhs; rw [map_add, map_one, map_mul, map_mul, map_natCast]
    have h5_0 : ((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ (e + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 5 (by omega))
    rw [h5_0, zero_mul, zero_mul, add_zero] at hproj
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_q_Z.val 1 (5 ^ (e + 1))).mp (by simpa using hproj)
    have h5e1_gt1 : 1 < 5 ^ (e + 1) := by
      calc 1 < 5 := by decide
        _ = 5 ^ 1 := by decide
        _ ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h5e1_gt1] at hmod
  have hsylow := odd_prime_pow_E_sylow_surj_b12 (p := 5) (u := 3) (E := EM)
    Nat.prime_five (by decide) (by decide) hEM1 Nstep
  dsimp only at hsylow
  rw [show (1 + 5 * 3 : ℕ) = 16 by decide, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod
  set S : ℕ := (CA + 2) * 5 ^ (2 * m + 2)
  set q : ℕ := q0 + S * 5 ^ Nstep
  have hB_q_mod : (16 ^ EM) ^ q ≡ rhs_q_Z.val [MOD 5 ^ Nbig] := by
    have hpow1 : (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ (5 ^ Nstep)) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ q) =
        (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * 5 ^ Nstep), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    have hmod_shift : (16 ^ EM) ^ q ≡ (16 ^ EM) ^ q0 [MOD 5 ^ Nbig] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using hZ
    exact hmod_shift.trans hq0_mod
  set u0 : ℕ := fiveUnitSeedNat (q * EM) 0
  have hu0_spec := fiveUnitSeedNat_formula_b12 (q * EM)
  have h5u0 : 5 * u0 = 6 * 16 ^ (q * EM) - 1 := hu0_spec.1
  have h16_qEM_eq : (16 ^ EM) ^ q = 16 ^ (q * EM) := by rw [← pow_mul]; congr 1; ring
  have hqEM_ge1 : 1 ≤ 16 ^ (q * EM) := Nat.one_le_pow _ 16 (by decide)
  have hrel_u0 : 5 * (2 ^ N11 * u0 - C11) =
      6 * 2 ^ N11 * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 := by
    have hle_u0 : C11 ≤ 2 ^ N11 * u0 := by
      have hu0_ge1 : 1 ≤ u0 := by
        by_contra h0; have hu00 : u0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hu00, mul_zero] at h5u0; omega
      calc C11 ≤ 2 ^ N11 * 1 := hw11_le
        _ ≤ 2 ^ N11 * u0 := Nat.mul_le_mul_left _ hu0_ge1
    have h5e2Z : (5 : ℤ) ^ (2 * m + 2) = 5 * (5 : ℤ) ^ (2 * m + 1) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ']
    zify [hle_u0, hqEM_ge1]
    have h5u0Z : 5 * (u0 : ℤ) = 6 * (16 : ℤ) ^ (q * EM) - 1 := by
      have hge : 1 ≤ 6 * 16 ^ (q * EM) := by omega
      zify [hge] at h5u0; exact h5u0
    have hz0Z : (5 : ℤ) ^ (2 * m + 1) * (z0 : ℤ) = (2 : ℤ) ^ N11 - (C11 : ℤ) := by
      have hle' : C11 ≤ 2 ^ N11 := by simpa using hw11_le
      zify [hle'] at hw11_z0'; exact hw11_z0'
    rw [h5e2Z]
    linear_combination (2 : ℤ) ^ N11 * h5u0Z - 5 * hz0Z
  have hcong_Nbig : (5 : ℤ) ^ Nbig ∣
      (6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) := by
    have hz0 : (((6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) -
        (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) : ℤ) : ZMod (5 ^ Nbig)) = 0 := by
      have hB_Z : ((16 ^ (q * EM) : ℕ) : ZMod (5 ^ Nbig)) = rhs_q_Z := by
        rw [← h16_qEM_eq]
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB_q_mod
        rwa [ZMod.natCast_zmod_val] at hc
      have h2' := h6N11_rhsq
      push_cast at h2' ⊢
      rw [← hB_Z] at h2'
      push_cast at h2'
      linear_combination h2'
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ Nbig)).mp hz0
  have h5_2m2_dvd : 5 ^ (2 * m + 2) ∣ (6 * 2 ^ N11 * (16 ^ (q * EM) - 1)) := by
    have hd_Z : (5 : ℤ) ^ (2 * m + 2) ∣
        (6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : 2 * m + 2 ≤ Nbig)) hcong_Nbig
    have hd_Z' : (5 : ℤ) ^ (2 * m + 2) ∣ (6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1)) := by
      have hrew : 6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) =
          (6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) +
            (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by ring
      rw [hrew]; exact dvd_add hd_Z (dvd_mul_right _ _)
    have hcast : ((6 * 2 ^ N11 * (16 ^ (q * EM) - 1) : ℕ) : ℤ) =
        6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqEM_ge1]; push_cast; rfl
    rw [← hcast] at hd_Z'; exact_mod_cast hd_Z'
  have h5_dvd_u0 : 5 ^ revWordRCount w11 ∣ (2 ^ N11 * u0 - C11) := by
    rw [hw11_R]
    have hdiv5 : 5 * 5 ^ (2 * m + 1) ∣ 5 * (2 ^ N11 * u0 - C11) := by
      rw [hrel_u0, ← pow_succ']
      exact dvd_add h5_2m2_dvd (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left (by decide : 5 ≠ 0)).mp hdiv5
  have hq_ge_S : S ≤ q := by
    dsimp only [q]
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * 5 ^ Nstep := Nat.mul_le_mul_left S (Nat.one_le_pow Nstep 5 (by decide))
      _ ≤ q0 + S * 5 ^ Nstep := Nat.le_add_left _ _
  have h16_gt_S : S < 16 ^ (q * EM) := by
    calc S ≤ q := hq_ge_S
      _ < 2 ^ q := Nat.lt_two_pow_self
      _ ≤ 16 ^ q := Nat.pow_le_pow_left (by decide) q
      _ ≤ 16 ^ (q * EM) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right q hEM1)
  have hlt_u0_C11 : C11 < 2 ^ N11 * u0 := by
    have h1 : 1 ≤ 2 ^ N11 := Nat.one_le_pow _ 2 (by decide)
    have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide : 0 < 5))
    have hsub1 : 1 ≤ 16 ^ (q * EM) - 1 := by omega
    have hpos : 0 < 6 * 2 ^ N11 * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 :=
      Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) h1) hsub1) _
    have h5_mul : 0 < 5 * (2 ^ N11 * u0 - C11) := by rw [hrel_u0]; exact hpos
    by_contra hle; push Not at hle
    have hsub0 : 2 ^ N11 * u0 - C11 = 0 := by omega
    rw [hsub0, mul_zero] at h5_mul; omega
  obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law (by decide : 5 % 2 = 1) w11 u0 hlt_u0_C11 h5_dvd_u0
  set v : ℕ := (2 ^ N11 * u0 - C11) / 5 ^ revWordRCount w11
  have h5_2m2_v : 5 ^ (2 * m + 2) * v = 6 * 2 ^ N11 * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 := by
    have h1 : 5 ^ (2 * m + 1) * v = 2 ^ N11 * u0 - C11 := by
      have h := Nat.mul_div_cancel' h5_dvd_u0
      change 5 ^ revWordRCount w11 * v = 2 ^ N11 * u0 - C11 at h
      rwa [hw11_R] at h
    calc 5 ^ (2 * m + 2) * v = 5 * (5 ^ (2 * m + 1) * v) := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ']; ring
      _ = 5 * (2 ^ N11 * u0 - C11) := by rw [h1]
      _ = 6 * 2 ^ N11 * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 := hrel_u0
  have hv_gt_CA : CA < v := by
    have h1 : 1 ≤ 2 ^ N11 := Nat.one_le_pow _ 2 (by decide)
    have h2 : S ≤ 16 ^ (q * EM) - 1 := by omega
    have h3 : S ≤ 5 ^ (2 * m + 2) * v := by
      rw [h5_2m2_v]
      exact le_trans (le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 6) h1))) (Nat.le_add_right _ _)
    dsimp only [S] at h3; rw [mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide : 0 < 5))
    omega
  have h16qEM_M : ((16 ^ (q * EM) : ℕ) : ZMod M) = 1 := by
    rw [← h16_qEM_eq, Nat.cast_pow, Nat.cast_pow, h16EM_M, one_pow]
  have hv_modM : (v : ZMod M) = 0 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) h5_2m2_v
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqEM_ge1, Nat.cast_one,
        h16qEM_M, sub_self, mul_zero, zero_add, Nat.cast_mul, hz0_modM, mul_zero] at hcast
    exact ((ZMod.isUnit_iff_coprime (5 ^ (2 * m + 2)) M).mpr (hcop5M.pow_left (2 * m + 2))).mul_left_cancel
      (by rw [mul_zero]; exact hcast)
  have hv_modLA : (v : ZMod (5 ^ LA)) = (Xv : ZMod (5 ^ LA)) := by
    have hdiff_Z : (5 : ℤ) ^ Nbig ∣ ((5 : ℤ) ^ (2 * m + 2) * ((v : ℤ) - (Xv : ℤ))) := by
      have hrew : (5 : ℤ) ^ (2 * m + 2) * ((v : ℤ) - (Xv : ℤ)) =
          6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by
        have h5Z : (5 : ℤ) ^ (2 * m + 2) * (v : ℤ) =
            6 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) + (5 : ℤ) ^ (2 * m + 2) * (z0 : ℤ) := by
          zify [hqEM_ge1] at h5_2m2_v; exact h5_2m2_v
        linarith
      rw [hrew]; exact hcong_Nbig
    have hLA_dvd : (5 : ℤ) ^ LA ∣ ((v : ℤ) - (Xv : ℤ)) := by
      have hsplit : (5 : ℤ) ^ Nbig = (5 : ℤ) ^ (2 * m + 2) * (5 : ℤ) ^ LA := by
        dsimp only [Nbig]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * m + 2) (by decide : (5 : ℤ) ≠ 0))).mp hdiff_Z
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - (Xv : ℤ)) (5 ^ LA)).mpr (by simpa using hLA_dvd)
    push_cast at hz0; linear_combination hz0
  have hv_reach : affReachesOne 5 v := by
    rcases hu0_spec.2.1 with ⟨su, hsu⟩
    exact ⟨su + N11, by rw [Function.iterate_add_apply, hv_iter, hsu]⟩
  set Kv : ℤ := 31 * (Phi11 : ℤ) + (2 : ℤ) ^ N11 * (31 - 34 * (16 : ℤ) ^ (q * EM))
  have h31_Phi_v : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = (Kv : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha5 N11 v
    rw [hv_iter, hv_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Kv]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ N11 * hu0_spec.2.2
  have hKv_rew : Kv = (31 - 3 * (16 : ℤ) ^ EM) - 34 * (2 : ℤ) ^ N11 * ((16 : ℤ) ^ (q * EM) - 1) := by
    dsimp only [Kv]; rw [← hKv0_eq]; ring
  have hKv_modM : (Kv : ZMod M) = 28 := by
    rw [hKv_rew]
    have h16EM_Z : (16 : ZMod M) ^ EM = 1 := by simpa only [Nat.cast_ofNat] using h16EM_M
    have h16qEM_Z : (16 : ZMod M) ^ (q * EM) = 1 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h16qEM_M
    push_cast; rw [h16EM_Z, h16qEM_Z]; ring
  have hKv_mod5 : (Kv : ZMod 5) = 3 := by
    rw [hKv_rew]
    have h16_5 : (16 : ZMod 5) = 1 := rfl
    push_cast; rw [h16_5, one_pow, one_pow, sub_self, mul_zero, sub_zero, mul_one]; rfl
  -- Step 3: Pull back `v` through `WA` to get `(n00, Kn00) ≡ (0, 0) (mod M)` AND `(Kn00 : ZMod 5) = 1`!
  have hCA_lt : CA < 2 ^ NA * v :=
    lt_of_lt_of_le hv_gt_CA (Nat.le_mul_of_pos_left v (Nat.one_le_pow NA 2 (by decide)))
  have h5rA_dvd : 5 ^ rA ∣ (2 ^ NA * v - CA) := by
    have hdiff0 : ((2 ^ NA * v - CA : ℕ) : ZMod (5 ^ LA)) = 0 := by
      rw [Nat.cast_sub (le_of_lt hCA_lt), Nat.cast_mul, hv_modLA, h2NA_Xv, sub_self]
    have hd_LA : 5 ^ LA ∣ (2 ^ NA * v - CA) := (ZMod.natCast_eq_zero_iff _ _).mp hdiff0
    exact dvd_trans (pow_dvd_pow 5 (le_max_left rA 1)) hd_LA
  obtain ⟨hn00_pos, hn00_iter, hn00_phi⟩ := revWord_pullback_law (by decide : 5 % 2 = 1) WA v hCA_lt h5rA_dvd
  set n00 : ℕ := (2 ^ NA * v - CA) / 5 ^ rA
  have h5rA_n00 : 5 ^ rA * n00 + CA = 2 ^ NA * v := by
    have h := Nat.mul_div_cancel' h5rA_dvd
    change 5 ^ rA * n00 = 2 ^ NA * v - CA at h; omega
  have hn00_reach : affReachesOne 5 n00 := by
    rcases hv_reach with ⟨sv, hsv⟩
    exact ⟨sv + NA, by rw [Function.iterate_add_apply, hn00_iter, hsv]⟩
  set Kn00 : ℤ := 31 * (PhiA : ℤ) + (2 : ℤ) ^ NA * Kv
  have h31_Phi_n00 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n00 : ℤ_[2]) = (Kn00 : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha5 NA n00
    rw [hn00_iter, hn00_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Kn00]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ NA * h31_Phi_v
  have hn00_modM : (n00 : ZMod M) = 0 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) h5rA_n00
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hv_modM, hCA_modM, add_zero, mul_zero] at hc
    exact ((ZMod.isUnit_iff_coprime (5 ^ rA) M).mpr (hcop5M.pow_left rA)).mul_left_cancel
      (by rw [mul_zero]; exact hc)
  have hKn00_modM : (Kn00 : ZMod M) = 0 := by
    dsimp only [Kn00]; push_cast; rw [hKv_modM]
    have h1 := hWA_z; push_cast at h1; linear_combination h1
  have hKn00_mod5 : (Kn00 : ZMod 5) = 1 := by
    dsimp only [Kn00]; push_cast; rw [hKv_mod5]
    have h31_5 : (31 : ZMod 5) = 1 := rfl
    rw [h31_5, one_mul]
    have h1 := hWA_k; push_cast at h1; linear_combination h1
  exact ⟨n00, Kn00, hn00_pos, hn00_reach, h31_Phi_n00, hn00_modM, hKn00_modM, hKn00_mod5⟩

/-- Closed-form `(0, 0) mod M` joint `5`-adic family (`y ≡ 0 mod M`, `Ky ≡ 0 mod M`, `y ≡ Yt mod 5^L`, `Ky ≡ Zt mod 5^L`)! -/
private theorem five_zero_zero_mod_M_family_b12 {M L : ℕ}
    (hM : 1 ≤ M) (hcopM : Nat.Coprime M 310) (hL1 : 1 ≤ L)
    (B : ℕ) (Yt Zt : ZMod (5 ^ L)) (hZt_mod5 : (Zt.val : ZMod 5) = 1) :
    let ha5 : Odd (5 : ℤ) := by decide
    ∃ (y : ℕ) (Ky : ℤ),
      B ≤ y ∧
      affReachesOne 5 y ∧
      (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = (Ky : ℤ_[2]) ∧
      (y : ZMod M) = 0 ∧
      (Ky : ZMod M) = 0 ∧
      (y : ZMod (5 ^ L)) = Yt ∧
      (Ky : ZMod (5 ^ L)) = Zt := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero (5 ^ L) := ⟨pow_ne_zero L (by decide)⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (by decide : 2 ∣ 310)).symm
  have hcop5M : Nat.Coprime 5 M := (hcopM.coprime_dvd_right (by decide : 5 ∣ 310)).symm
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
  -- Step 1: Obtain `(n00, Kn00) ≡ (0, 0) (mod M)` with `(Kn00 : ZMod 5) = 1` and its reverse word `U0`!
  obtain ⟨n00, Kn00, hn00_pos, hn00_reach, h31_Phi_n00, hn00_modM, hKn00_modM, hKn00_mod5⟩ :=
    five_anchor_001_mod_M_b12 hM hcopM
  obtain ⟨U0, hU0_lt, hU0_eq, _, _⟩ := revWord_of_affReachesOne_b12 (by decide : 5 % 2 = 1) hn00_pos hn00_reach
  -- Step 2: Build `wTot := U0 ++ f5Word^m` (`m := (e + 1) / 2`, `rt := revWordRCount U0 + 2 * m ≥ e`)!
  set EM : ℕ := orderOf (16 : ZMod M)
  have hEM1 : 1 ≤ EM := orderOf_unit_zmod_pos_b12 hM (by
    change Nat.Coprime (2 ^ 4) M; exact hcop2M.pow_left 4)
  set e : ℕ := EM.factorization 5
  set m : ℕ := (e + 1) / 2
  set f5Word : List Bool := [true, true, false, false, false]
  set fmWord : List Bool := (List.replicate m f5Word).flatten
  set wTot : List Bool := U0 ++ fmWord
  have hf5_R : revWordRCount f5Word = 2 := rfl
  have hfm_fix : revWordRCount fmWord = 2 * m ∧
      revWordConst 5 fmWord ≤ 2 ^ fmWord.length * 1 ∧
      5 ^ revWordRCount fmWord * 1 = 2 ^ fmWord.length * 1 - revWordConst 5 fmWord := by
    dsimp only [fmWord]
    induction m with
    | zero => simp [revWordRCount, revWordConst]
    | succ m' ihm =>
      rw [List.replicate_succ, List.flatten_cons]
      have h1_le : revWordConst 5 f5Word ≤ 2 ^ f5Word.length * 1 := by decide
      have h1_eq : 5 ^ revWordRCount f5Word * 1 = 2 ^ f5Word.length * 1 - revWordConst 5 f5Word := by decide
      obtain ⟨hcomp_le, hcomp_eq⟩ := revWord_fixed_compose_b12 ihm.2.2 ihm.2.1 h1_eq h1_le
      have hR := (revWord_append_b12 5 f5Word (List.replicate m' f5Word).flatten).1
      rw [hR, hf5_R, ihm.1]
      exact ⟨by omega, hcomp_le, by rw [hR, hf5_R, ihm.1] at hcomp_eq; exact hcomp_eq⟩
  have hU0_to_n00 : revWordConst 5 U0 ≤ 2 ^ U0.length * 1 ∧
      5 ^ revWordRCount U0 * n00 = 2 ^ U0.length * 1 - revWordConst 5 U0 := by
    rw [mul_one]; exact ⟨le_of_lt hU0_lt, hU0_eq⟩
  obtain ⟨hwtot_le, hwtot_n00⟩ := revWord_fixed_compose_b12 hfm_fix.2.2 hfm_fix.2.1 hU0_to_n00.2 hU0_to_n00.1
  set Nt : ℕ := wTot.length
  set rt : ℕ := revWordRCount U0 + 2 * m
  set Ct : ℕ := revWordConst 5 wTot
  set Phit : ℕ := revWordPhi wTot
  have hrt_ge_e : e ≤ rt := by dsimp only [rt, m]; omega
  have hwtot_R : revWordRCount wTot = rt := by
    dsimp only [wTot, rt]; rw [(revWord_append_b12 5 U0 fmWord).1, hfm_fix.1]
  have hwtot_n00' : 5 ^ rt * n00 = 2 ^ Nt - Ct := by
    change 5 ^ revWordRCount wTot * n00 = 2 ^ Nt * 1 - Ct at hwtot_n00
    rwa [hwtot_R, mul_one] at hwtot_n00
  have hKn00_tot : 31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt = Kn00 := by
    have hlt_tot : Ct < 2 ^ Nt * 1 := by
      have h1 : 0 < 5 ^ rt * n00 := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 5)) hn00_pos
      rw [mul_one]; omega
    have hdvd_tot : 5 ^ revWordRCount wTot ∣ (2 ^ Nt * 1 - Ct) := by
      rw [hwtot_R, mul_one]; exact ⟨n00, hwtot_n00'.symm⟩
    have hpb_tot := revWord_pullback_law (by decide : 5 % 2 = 1) wTot 1 hlt_tot hdvd_tot
    have hn00_eq_tot : (2 ^ Nt * 1 - Ct) / 5 ^ revWordRCount wTot = n00 := by
      rw [hwtot_R, mul_one, ← hwtot_n00', Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 5))]
    rw [hn00_eq_tot] at hpb_tot
    have hu1 := affPhi_nat_unroll_b12 ha5 Nt n00
    rw [hpb_tot.2.1, hpb_tot.2.2, Nat.cast_one] at hu1
    have hm1 := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu1
    have hEq2 : ((31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt : ℤ) : ℤ_[2]) = (Kn00 : ℤ_[2]) := by
      push_cast
      linear_combination h31_Phi_n00 - hm1 - (2 : ℤ_[2]) ^ Nt * hPhi1
    exact Int.cast_injective hEq2
  -- Step 3: `K0 := 17 * 5^(rt+1) * n00 + 3 * Kn00 ≡ 3 (mod 5)` — a `5`-adic unit!
  set K0 : ℤ := 17 * (5 : ℤ) ^ (rt + 1) * (n00 : ℤ) + 3 * Kn00
  have hK0_mod5 : (K0 : ZMod 5) = 3 := by
    dsimp only [K0]; push_cast
    have h5z : (5 : ZMod 5) = 0 := rfl
    rw [h5z, zero_pow (by omega : rt + 1 ≠ 0), mul_zero, zero_mul, zero_add, hKn00_mod5, mul_one]
  have huK0_is : IsUnit (K0 : ZMod (5 ^ L)) := by
    have hK0_mod : ((K0 % (5 ^ L : ℕ)).toNat : ZMod (5 ^ L)) = (K0 : ZMod (5 ^ L)) := by
      have hnn : 0 ≤ K0 % (5 ^ L : ℕ) := Int.emod_nonneg K0 (by positivity)
      have hZ : ((K0 % (5 ^ L : ℕ)).toNat : ℤ) = K0 % (5 ^ L : ℕ) := Int.toNat_of_nonneg hnn
      have hdiv := (Int.emod_add_mul_ediv K0 (5 ^ L : ℕ)).symm
      have hc := congrArg (Int.cast : ℤ → ZMod (5 ^ L)) hdiv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
      rw [← hZ] at hc; simpa only [Int.cast_natCast] using hc.symm
    rw [← hK0_mod, ZMod.isUnit_iff_coprime]
    have hnd5 : ¬ 5 ∣ (K0 % (5 ^ L : ℕ)).toNat := by
      intro h5_rem
      have hproj := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5)) hK0_mod
      rw [map_natCast, map_intCast, hK0_mod5] at hproj
      have h0 : (((K0 % (5 ^ L : ℕ)).toNat : ℕ) : ZMod 5) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 5).mpr h5_rem
      rw [h0] at hproj
      have hv : (0 : ZMod 5).val = (3 : ZMod 5).val := congrArg ZMod.val hproj
      change 0 = 3 at hv; omega
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5).symm.pow_right L
  rcases huK0_is with ⟨uK0, huK0⟩
  -- Step 4: Solve for `t < 4 * 5^(L - 1)` in `ZMod (5 ^ L)`!
  set rhs_t : ZMod (5 ^ L) :=
    (((17 * 5 ^ (rt + 1) : ℕ) : ZMod (5 ^ L)) * Yt + 3 * Zt) * ((uK0⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
  have hK0_rhst : (K0 : ZMod (5 ^ L)) * rhs_t = ((17 * 5 ^ (rt + 1) : ℕ) : ZMod (5 ^ L)) * Yt + 3 * Zt := by
    dsimp only [rhs_t]; rw [← huK0, mul_left_comm, Units.mul_inv, mul_one]
  have hrhst_unit : rhs_t.val % 5 ≠ 0 := by
    intro h0
    have hrcast : ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5) rhs_t = (rhs_t.val : ZMod 5) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val rhs_t]; rw [map_natCast]
    have hZcast : ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5) Zt = (Zt.val : ZMod 5) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Zt]; rw [map_natCast]
    have hproj := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5)) hK0_rhst
    simp only [map_mul, map_add, map_intCast, map_natCast, map_ofNat] at hproj
    have hr0 : (rhs_t.val : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero h0)
    have h17_0 : ((17 * 5 ^ (rt + 1) : ℕ) : ZMod 5) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 5).mpr (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 17)
    rw [hrcast, hZcast, hK0_mod5, hr0, mul_zero, h17_0, zero_mul, zero_add, hZt_mod5, mul_one] at hproj
    have hv : (0 : ZMod 5).val = (3 : ZMod 5).val := congrArg ZMod.val hproj
    change 0 = 3 at hv; omega
  obtain ⟨t, _, ht_eq⟩ := five_two_pow_surj_units_b12 hL1 rhs_t hrhst_unit
  have h2t_K0 : (2 : ZMod (5 ^ L)) ^ t * (K0 : ZMod (5 ^ L)) =
      ((17 * 5 ^ (rt + 1) : ℕ) : ZMod (5 ^ L)) * Yt + 3 * Zt := by
    rw [ht_eq, mul_comm]; exact hK0_rhst
  -- Step 5: Solve for `q` at level `Nbig := L + rt + 1 = (e + 1) + (L + rt - e)`!
  set Nbig : ℕ := L + rt + 1
  set Nstep : ℕ := L + rt - e
  have hNbig_eq : e + 1 + Nstep = Nbig := by dsimp only [Nbig, Nstep]; omega
  have : NeZero (5 ^ Nbig) := ⟨pow_ne_zero Nbig (by decide)⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ t) (5 ^ L)).mpr (((by decide : Nat.Coprime 2 5).pow_left t).pow_right L) with ⟨u2tL, hu2tL⟩
  set Xv : ℕ := (Yt * ((u2tL⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))).val
  have h2t_Xv : ((2 ^ t : ℕ) : ZMod (5 ^ L)) * (Xv : ZMod (5 ^ L)) = Yt := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val, ← hu2tL, mul_left_comm, Units.mul_inv, mul_one]
  have hcop6Nt : Nat.Coprime (6 * 2 ^ Nt) (5 ^ Nbig) :=
    ((by decide : Nat.Coprime 6 5).mul_left ((by decide : Nat.Coprime 2 5).pow_left Nt)).pow_right Nbig
  rcases (ZMod.isUnit_iff_coprime (6 * 2 ^ Nt) (5 ^ Nbig)).mpr hcop6Nt with ⟨u6Nt, hu6Nt⟩
  set rhs_q_Z : ZMod (5 ^ Nbig) :=
    1 + (((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
      ((u6Nt⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))
  have h6Nt_rhsq : ((6 * 2 ^ Nt : ℕ) : ZMod (5 ^ Nbig)) * (rhs_q_Z - 1) =
      ((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (5 ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu6Nt, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod : rhs_q_Z.val % 5 ^ (e + 1) = 1 := by
    have : NeZero (5 ^ (e + 1)) := ⟨pow_ne_zero (e + 1) (by decide)⟩
    have hproj : ZMod.castHom (pow_dvd_pow 5 (by omega : e + 1 ≤ Nbig)) (ZMod (5 ^ (e + 1))) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow 5 (by omega : e + 1 ≤ Nbig)) (ZMod (5 ^ (e + 1)))
          (1 + (((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
            ((u6Nt⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))) := rfl
    conv at hproj => lhs; rw [← ZMod.natCast_zmod_val rhs_q_Z, map_natCast]
    conv at hproj => rhs; rw [map_add, map_one, map_mul, map_mul, map_natCast]
    have h5_0 : ((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ (e + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 5 (by omega))
    rw [h5_0, zero_mul, zero_mul, add_zero] at hproj
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_q_Z.val 1 (5 ^ (e + 1))).mp (by simpa using hproj)
    have h5e1_gt1 : 1 < 5 ^ (e + 1) := by
      calc 1 < 5 := by decide
        _ = 5 ^ 1 := by decide
        _ ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h5e1_gt1] at hmod
  have hsylow := odd_prime_pow_E_sylow_surj_b12 (p := 5) (u := 3) (E := EM)
    Nat.prime_five (by decide) (by decide) hEM1 Nstep
  dsimp only at hsylow
  rw [show (1 + 5 * 3 : ℕ) = 16 by decide, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod
  set S : ℕ := (B + 1) * 5 ^ (rt + 1)
  set q : ℕ := q0 + S * 5 ^ Nstep
  have hB_q_mod : (16 ^ EM) ^ q ≡ rhs_q_Z.val [MOD 5 ^ Nbig] := by
    have hpow1 : (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ (5 ^ Nstep)) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ q) =
        (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * 5 ^ Nstep), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    have hmod_shift : (16 ^ EM) ^ q ≡ (16 ^ EM) ^ q0 [MOD 5 ^ Nbig] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using hZ
    exact hmod_shift.trans hq0_mod
  -- Step 6: Construct `u0 → v → y` with BOTH `(y : ZMod M) = 0` AND `(Ky : ZMod M) = 0`!
  set u0 : ℕ := fiveUnitSeedNat (q * EM) 0
  have hu0_spec := fiveUnitSeedNat_formula_b12 (q * EM)
  have h5u0 : 5 * u0 = 6 * 16 ^ (q * EM) - 1 := hu0_spec.1
  have h16_qEM_eq : (16 ^ EM) ^ q = 16 ^ (q * EM) := by rw [← pow_mul]; congr 1; ring
  have hqEM_ge1 : 1 ≤ 16 ^ (q * EM) := Nat.one_le_pow _ 16 (by decide)
  have hrel_u0 : 5 * (2 ^ Nt * u0 - Ct) =
      6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (rt + 1) * n00 := by
    have hle_u0 : Ct ≤ 2 ^ Nt * u0 := by
      have hu0_ge1 : 1 ≤ u0 := by
        by_contra h0; have hu00 : u0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hu00, mul_zero] at h5u0; omega
      calc Ct ≤ 2 ^ Nt * 1 := hwtot_le
        _ ≤ 2 ^ Nt * u0 := Nat.mul_le_mul_left _ hu0_ge1
    have h5rt1Z : (5 : ℤ) ^ (rt + 1) = 5 * (5 : ℤ) ^ rt := by rw [pow_succ']
    zify [hle_u0, hqEM_ge1]
    have h5u0Z : 5 * (u0 : ℤ) = 6 * (16 : ℤ) ^ (q * EM) - 1 := by
      have hge : 1 ≤ 6 * 16 ^ (q * EM) := by omega
      zify [hge] at h5u0; exact h5u0
    have hn00Z : (5 : ℤ) ^ rt * (n00 : ℤ) = (2 : ℤ) ^ Nt - (Ct : ℤ) := by
      have hle' : Ct ≤ 2 ^ Nt := by simpa using hwtot_le
      zify [hle'] at hwtot_n00'; exact hwtot_n00'
    rw [h5rt1Z]
    linear_combination (2 : ℤ) ^ Nt * h5u0Z - 5 * hn00Z
  have hcong_Nbig : (5 : ℤ) ^ Nbig ∣
      (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) := by
    have hz0 : (((6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) -
        (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) : ℤ) : ZMod (5 ^ Nbig)) = 0 := by
      have hB_Z : ((16 ^ (q * EM) : ℕ) : ZMod (5 ^ Nbig)) = rhs_q_Z := by
        rw [← h16_qEM_eq]
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB_q_mod
        rwa [ZMod.natCast_zmod_val] at hc
      have h2' := h6Nt_rhsq
      push_cast at h2' ⊢
      rw [← hB_Z] at h2'
      push_cast at h2'
      linear_combination h2'
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ Nbig)).mp hz0
  have h5rt1_dvd : 5 ^ (rt + 1) ∣ (6 * 2 ^ Nt * (16 ^ (q * EM) - 1)) := by
    have hd_Z : (5 : ℤ) ^ (rt + 1) ∣
        (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : rt + 1 ≤ Nbig)) hcong_Nbig
    have hd_Z' : (5 : ℤ) ^ (rt + 1) ∣ (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1)) := by
      have hrew : 6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) =
          (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) +
            (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ)) := by ring
      rw [hrew]; exact dvd_add hd_Z (dvd_mul_right _ _)
    have hcast : ((6 * 2 ^ Nt * (16 ^ (q * EM) - 1) : ℕ) : ℤ) =
        6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqEM_ge1]; push_cast; rfl
    rw [← hcast] at hd_Z'; exact_mod_cast hd_Z'
  have h5_dvd_u0 : 5 ^ revWordRCount wTot ∣ (2 ^ Nt * u0 - Ct) := by
    rw [hwtot_R]
    have hdiv5 : 5 * 5 ^ rt ∣ 5 * (2 ^ Nt * u0 - Ct) := by
      rw [hrel_u0, ← pow_succ']
      exact dvd_add h5rt1_dvd (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left (by decide : 5 ≠ 0)).mp hdiv5
  have hq_ge_S : S ≤ q := by
    dsimp only [q]
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * 5 ^ Nstep := Nat.mul_le_mul_left S (Nat.one_le_pow Nstep 5 (by decide))
      _ ≤ q0 + S * 5 ^ Nstep := Nat.le_add_left _ _
  have h16_gt_S : S < 16 ^ (q * EM) := by
    calc S ≤ q := hq_ge_S
      _ < 2 ^ q := Nat.lt_two_pow_self
      _ ≤ 16 ^ q := Nat.pow_le_pow_left (by decide) q
      _ ≤ 16 ^ (q * EM) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right q hEM1)
  have hlt_u0_Ct : Ct < 2 ^ Nt * u0 := by
    have h1 : 1 ≤ 2 ^ Nt := Nat.one_le_pow _ 2 (by decide)
    have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos B) (Nat.pow_pos (by decide : 0 < 5))
    have hsub1 : 1 ≤ 16 ^ (q * EM) - 1 := by omega
    have hpos : 0 < 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (rt + 1) * n00 :=
      Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) h1) hsub1) _
    have h5_mul : 0 < 5 * (2 ^ Nt * u0 - Ct) := by rw [hrel_u0]; exact hpos
    by_contra hle; push Not at hle
    have hsub0 : 2 ^ Nt * u0 - Ct = 0 := by omega
    rw [hsub0, mul_zero] at h5_mul; omega
  obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law (by decide : 5 % 2 = 1) wTot u0 hlt_u0_Ct h5_dvd_u0
  set v : ℕ := (2 ^ Nt * u0 - Ct) / 5 ^ revWordRCount wTot
  have h5rt1_v : 5 ^ (rt + 1) * v = 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (rt + 1) * n00 := by
    have h1 : 5 ^ rt * v = 2 ^ Nt * u0 - Ct := by
      have h := Nat.mul_div_cancel' h5_dvd_u0
      change 5 ^ revWordRCount wTot * v = 2 ^ Nt * u0 - Ct at h
      rwa [hwtot_R] at h
    calc 5 ^ (rt + 1) * v = 5 * (5 ^ rt * v) := by rw [pow_succ']; ring
      _ = 5 * (2 ^ Nt * u0 - Ct) := by rw [h1]
      _ = 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (rt + 1) * n00 := hrel_u0
  have hv_ge : B ≤ v := by
    have h1 : 1 ≤ 2 ^ Nt := Nat.one_le_pow _ 2 (by decide)
    have h2 : S ≤ 16 ^ (q * EM) - 1 := by omega
    have h3 : S ≤ 5 ^ (rt + 1) * v := by
      rw [h5rt1_v]
      exact le_trans (le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 6) h1))) (Nat.le_add_right _ _)
    dsimp only [S] at h3; rw [mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide : 0 < 5))
    omega
  have h16EM_M : ((16 : ℕ) : ZMod M) ^ EM = 1 := pow_orderOf_eq_one (16 : ZMod M)
  have h16qEM_M : ((16 ^ (q * EM) : ℕ) : ZMod M) = 1 := by
    rw [← h16_qEM_eq, Nat.cast_pow, Nat.cast_pow, h16EM_M, one_pow]
  have hv_modM : (v : ZMod M) = 0 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) h5rt1_v
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqEM_ge1, Nat.cast_one,
        h16qEM_M, sub_self, mul_zero, zero_add, Nat.cast_mul, hn00_modM, mul_zero] at hcast
    exact ((ZMod.isUnit_iff_coprime (5 ^ (rt + 1)) M).mpr (hcop5M.pow_left (rt + 1))).mul_left_cancel
      (by rw [mul_zero]; exact hcast)
  have hv_modL : (v : ZMod (5 ^ L)) = (Xv : ZMod (5 ^ L)) := by
    have hdiff_Z : (5 : ℤ) ^ Nbig ∣ ((5 : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ))) := by
      have hrew : (5 : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ)) =
          6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ)) := by
        have h5Z : (5 : ℤ) ^ (rt + 1) * (v : ℤ) =
            6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) + (5 : ℤ) ^ (rt + 1) * (n00 : ℤ) := by
          zify [hqEM_ge1] at h5rt1_v; exact h5rt1_v
        linarith
      rw [hrew]; exact hcong_Nbig
    have hL_dvd : (5 : ℤ) ^ L ∣ ((v : ℤ) - (Xv : ℤ)) := by
      have hsplit : (5 : ℤ) ^ Nbig = (5 : ℤ) ^ (rt + 1) * (5 : ℤ) ^ L := by
        dsimp only [Nbig]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (rt + 1) (by decide : (5 : ℤ) ≠ 0))).mp hdiff_Z
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - (Xv : ℤ)) (5 ^ L)).mpr (by simpa using hL_dvd)
    push_cast at hz0; linear_combination hz0
  have hv_reach : affReachesOne 5 v := by
    rcases hu0_spec.2.1 with ⟨su, hsu⟩
    exact ⟨su + Nt, by rw [Function.iterate_add_apply, hv_iter, hsu]⟩
  set Kv : ℤ := 31 * (Phit : ℤ) + (2 : ℤ) ^ Nt * (31 - 34 * (16 : ℤ) ^ (q * EM))
  have h31_Phi_v : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = (Kv : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha5 Nt v
    rw [hv_iter, hv_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Kv]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ Nt * hu0_spec.2.2
  have hKv_rew : Kv = Kn00 - 34 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) := by
    dsimp only [Kv]; rw [← hKn00_tot]; ring
  have hKv_modM : (Kv : ZMod M) = 0 := by
    rw [hKv_rew]
    have h16qEM_Z : (16 : ZMod M) ^ (q * EM) = 1 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h16qEM_M
    push_cast; rw [h16qEM_Z, hKn00_modM]; ring
  have hKv_inv : 17 * (5 : ℤ) ^ (rt + 1) * (v : ℤ) + 3 * Kv = K0 := by
    have h5Z : (5 : ℤ) ^ (rt + 1) * (v : ℤ) =
        6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) + (5 : ℤ) ^ (rt + 1) * (n00 : ℤ) := by
      zify [hqEM_ge1] at h5rt1_v; exact h5rt1_v
    dsimp only [K0]
    rw [mul_assoc 17, h5Z, hKv_rew]; ring
  set y : ℕ := 2 ^ t * v
  set Ky : ℤ := (2 : ℤ) ^ t * Kv
  have hy_ge : B ≤ y := le_trans hv_ge (Nat.le_mul_of_pos_left v (Nat.one_le_pow t 2 (by decide)))
  have hy_reach : affReachesOne 5 y := by
    rcases hv_reach with ⟨sv, hsv⟩
    exact ⟨sv + t, by rw [Function.iterate_add_apply, (affCompStepNat_two_pow_mul_b12 5 t v).1, hsv]⟩
  have h31_Phi_y : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = (Ky : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha5 t y
    rw [(affCompStepNat_two_pow_mul_b12 5 t v).1, (affCompStepNat_two_pow_mul_b12 5 t v).2,
        Nat.cast_zero, zero_add] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Ky]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ t * h31_Phi_v
  have hy_modM : (y : ZMod M) = 0 := by dsimp only [y]; rw [Nat.cast_mul, hv_modM, mul_zero]
  have hKy_modM : (Ky : ZMod M) = 0 := by dsimp only [Ky]; push_cast; rw [hKv_modM, mul_zero]
  have hy_modL : (y : ZMod (5 ^ L)) = Yt := by dsimp only [y]; rw [Nat.cast_mul, hv_modL, h2t_Xv]
  have hKy_modL : (Ky : ZMod (5 ^ L)) = Zt := by
    have hinv_L := congrArg (Int.cast : ℤ → ZMod (5 ^ L)) hKv_inv
    push_cast at hinv_L
    have hmul_L := congrArg (fun x : ZMod (5 ^ L) => (2 : ZMod (5 ^ L)) ^ t * x) hinv_L
    dsimp only [Ky]; push_cast
    have hy' : (2 : ZMod (5 ^ L)) ^ t * (v : ZMod (5 ^ L)) = Yt := by
      rw [hv_modL]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2t_Xv
    have h2t_K0' : (2 : ZMod (5 ^ L)) ^ t * (K0 : ZMod (5 ^ L)) =
        17 * (5 : ZMod (5 ^ L)) ^ (rt + 1) * Yt + 3 * Zt := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2t_K0
    have h3eq : (3 : ZMod (5 ^ L)) * ((2 : ZMod (5 ^ L)) ^ t * (Kv : ZMod (5 ^ L))) = (3 : ZMod (5 ^ L)) * Zt := by
      linear_combination hmul_L + h2t_K0' - 17 * (5 : ZMod (5 ^ L)) ^ (rt + 1) * hy'
    exact ((ZMod.isUnit_iff_coprime 3 (5 ^ L)).mpr ((by decide : Nat.Coprime 3 5).pow_right L)).mul_left_cancel h3eq
  exact ⟨y, Ky, hy_ge, hy_reach, h31_Phi_y, hy_modM, hKy_modM, hy_modL, hKy_modL⟩

/-- **`5x + 1` Grand Full Adelic Graph Density Theorem (`∀ gcd(M, 310) = 1`, ALL Zero-Fibers `5 ∣ w_5`)**:
For EVERY `M ≥ 1` with `Nat.Coprime M 310`, EVERY `(z_2, x_M, y_M, z_5, w_5) ∈ ℤ_[2] × ZMod M × ZMod M × ℤ_[5] × ℤ_[5]`,
and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne 5 n`), `K : ℤ`, and `q : ℚ` with `q = (K : ℚ) / 31` and `(q : ℚ_[2]) = Φ_5(n)`
satisfying ALL FIVE conditions simultaneously:
`‖n - z_2‖ < ε ∧ (n : ZMod M) = x_M ∧ (K : ZMod M) = y_M ∧ ‖n - z_5‖ < ε ∧ ‖q - w_5‖ < ε`! -/
theorem five_x_plus_one_grand_full_adelic_graph_density {M : ℕ}
    (hM : 1 ≤ M) (hcopM : Nat.Coprime M 310) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha5 : Odd (5 : ℤ) := by decide
    ∀ (z2 : ℤ_[2]) (xM yM : ZMod M) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (K : ℤ) (q : ℚ),
        0 < n ∧
        affReachesOne 5 n ∧
        q = (K : ℚ) / 31 ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(n : ℤ_[2]) - z2‖ < ε ∧
        (n : ZMod M) = xM ∧
        (K : ZMod M) = yM ∧
        ‖(n : ℤ_[5]) - z5‖ < ε ∧
        ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : NeZero M := ⟨by omega⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (by decide : 2 ∣ 310)).symm
  have hcop5M : Nat.Coprime 5 M := (hcopM.coprime_dvd_right (by decide : 5 ∣ 310)).symm
  intro z2 xM yM z5 w5 ε hε
  obtain ⟨a0, ha0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set a : ℕ := max a0 1
  have h2a_lt : (1 / 2 : ℝ) ^ a < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left a0 1)) ha0
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 5 : ℝ) < 1)
  set k : ℕ := max k0 1
  have hk1 : 1 ≤ k := le_max_right k0 1
  have h5k_lt : (1 / 5 : ℝ) ^ k < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k0 1)) hk0
  set X2 : ℕ := z2.appr a
  set X5 : ℕ := z5.appr k
  set W5 : ℕ := w5.appr k
  set d : ℕ := affOddCountPrefixNat 5 a X2
  set C2 : ℕ := affConstPrefixNat 5 a X2
  set M2 : ℕ := affPhiPrefixNat 5 a X2
  -- Step 2: Route `(0, 0, 1)` to `(YM, ZM, Ku_mod5)` in `(ZMod M)^2 × ZMod 5`!
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) M).mpr (hcop2M.pow_left a) with ⟨u2aM, hu2aM⟩
  set YM : ZMod M := (((5 ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M)) * ((u2aM⁻¹ : (ZMod M)ˣ) : ZMod M)
  set ZM : ZMod M := (yM - (31 : ZMod M) * (M2 : ZMod M)) * ((u2aM⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2a_YM : ((2 ^ a : ℕ) : ZMod M) * YM = ((5 ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M) := by
    dsimp only [YM]; rw [← hu2aM, mul_left_comm, Units.mul_inv, mul_one]
  have h2a_ZM : ((2 ^ a : ℕ) : ZMod M) * ZM = yM - (31 : ZMod M) * (M2 : ZMod M) := by
    dsimp only [ZM]; rw [← hu2aM, mul_left_comm, Units.mul_inv, mul_one]
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) 5).mpr ((by decide : Nat.Coprime 2 5).pow_left a) with ⟨u2a5, hu2a5⟩
  set Ku_mod5 : ZMod 5 := ((W5 : ZMod 5) - (M2 : ZMod 5)) * ((u2a5⁻¹ : (ZMod 5)ˣ) : ZMod 5)
  have h2a_Ku5 : ((2 ^ a : ℕ) : ZMod 5) * Ku_mod5 = (W5 : ZMod 5) - (M2 : ZMod 5) := by
    dsimp only [Ku_mod5]; rw [← hu2a5, mul_left_comm, Units.mul_inv, mul_one]
  obtain ⟨WM, hWM_u, hWM_z, hWM_k⟩ :=
    five_x_plus_one_3d_commutator_and_transitivity hM hcopM 0 0 YM ZM 1 Ku_mod5
  simp only [mul_zero, zero_sub, zero_add, mul_one] at hWM_u hWM_z hWM_k
  set NM : ℕ := WM.length
  set rM : ℕ := revWordRCount WM
  set CM : ℕ := revWordConst 5 WM
  set PhiM : ℕ := revWordPhi WM
  -- Step 3: Pull back `(X5, W5)` to `(Yt, Zt)` at `L := k + d + rM` (`Zt ≡ 1 (mod 5)` AUTOMATICALLY!)
  set L : ℕ := k + d + rM
  have hL1 : 1 ≤ L := by omega
  have : NeZero (5 ^ L) := ⟨pow_ne_zero L (by decide)⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) (5 ^ L)).mpr (((by decide : Nat.Coprime 2 5).pow_left a).pow_right L) with ⟨u2aL, hu2aL⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ NM) (5 ^ L)).mpr (((by decide : Nat.Coprime 2 5).pow_left NM).pow_right L) with ⟨u2NML, hu2NML⟩
  set WM_t : ZMod (5 ^ L) := ((C2 + 5 ^ d * X5 : ℕ) : ZMod (5 ^ L)) * ((u2aL⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
  set Yt : ZMod (5 ^ L) := ((CM : ZMod (5 ^ L)) + ((5 ^ rM : ℕ) : ZMod (5 ^ L)) * WM_t) * ((u2NML⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
  set zWM_t : ZMod (5 ^ L) := (((31 * (W5 : ℤ) - 31 * (M2 : ℤ) : ℤ) : ZMod (5 ^ L))) * ((u2aL⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
  set Zt : ZMod (5 ^ L) := (zWM_t - ((31 * PhiM : ℕ) : ZMod (5 ^ L))) * ((u2NML⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
  have h2a_WMt : ((2 ^ a : ℕ) : ZMod (5 ^ L)) * WM_t = ((C2 + 5 ^ d * X5 : ℕ) : ZMod (5 ^ L)) := by
    dsimp only [WM_t]; rw [← hu2aL, mul_left_comm, Units.mul_inv, mul_one]
  have h2NM_Yt : ((2 ^ NM : ℕ) : ZMod (5 ^ L)) * Yt = (CM : ZMod (5 ^ L)) + ((5 ^ rM : ℕ) : ZMod (5 ^ L)) * WM_t := by
    dsimp only [Yt]; rw [← hu2NML, mul_left_comm, Units.mul_inv, mul_one]
  have h2a_zWMt : ((2 ^ a : ℕ) : ZMod (5 ^ L)) * zWM_t = ((31 * (W5 : ℤ) - 31 * (M2 : ℤ) : ℤ) : ZMod (5 ^ L)) := by
    dsimp only [zWM_t]; rw [← hu2aL, mul_left_comm, Units.mul_inv, mul_one]
  have h2NM_Zt : ((2 ^ NM : ℕ) : ZMod (5 ^ L)) * Zt = zWM_t - ((31 * PhiM : ℕ) : ZMod (5 ^ L)) := by
    dsimp only [Zt]; rw [← hu2NML, mul_left_comm, Units.mul_inv, mul_one]
  have hZt_mod5 : (Zt.val : ZMod 5) = 1 := by
    have hcomb : ((2 ^ (a + NM) : ℕ) : ZMod (5 ^ L)) * Zt =
        ((31 * (W5 : ℤ) - 31 * (M2 : ℤ) : ℤ) : ZMod (5 ^ L)) -
          ((2 ^ a : ℕ) : ZMod (5 ^ L)) * ((31 * PhiM : ℕ) : ZMod (5 ^ L)) := by
      have hsplit : ((2 ^ (a + NM) : ℕ) : ZMod (5 ^ L)) =
          ((2 ^ a : ℕ) : ZMod (5 ^ L)) * ((2 ^ NM : ℕ) : ZMod (5 ^ L)) := by
        push_cast [pow_add]; rfl
      rw [hsplit, mul_assoc, h2NM_Zt, mul_sub, h2a_zWMt]
    have hZcast : ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5) Zt = (Zt.val : ZMod 5) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Zt]; rw [map_natCast]
    have hproj := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : L ≠ 0)) (ZMod 5)) hcomb
    simp only [map_mul, map_sub, map_natCast, map_intCast] at hproj
    rw [hZcast] at hproj
    have h31_5 : (31 : ZMod 5) = 1 := rfl
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat, h31_5, one_mul] at hproj
    have hRHS : ((W5 : ZMod 5) - (M2 : ZMod 5)) - ((2 ^ a : ℕ) : ZMod 5) * (PhiM : ZMod 5) =
        ((2 ^ (a + NM) : ℕ) : ZMod 5) * 1 := by
      rw [← h2a_Ku5, ← hWM_k, pow_add, Nat.cast_mul, mul_one]; push_cast; ring
    rw [hRHS] at hproj
    have hu2 : IsUnit ((2 ^ (a + NM) : ℕ) : ZMod 5) :=
      (ZMod.isUnit_iff_coprime (2 ^ (a + NM)) 5).mpr ((by decide : Nat.Coprime 2 5).pow_left (a + NM))
    exact hu2.mul_left_cancel hproj
  -- Step 4: Obtain `(y, Ky)` from the closed-form `(0, 0) mod M` family and pull back `y → w → n`!
  obtain ⟨y, Ky, hy_ge, hy_reach, h31_Phi_y, hy_modM, hKy_modM, hy_modL, hKy_modL⟩ :=
    five_zero_zero_mod_M_family_b12 hM hcopM hL1 ((C2 + 1) * 5 ^ rM + CM + 1) Yt Zt hZt_mod5
  have h2NMy_modL : ((2 ^ NM * y : ℕ) : ZMod (5 ^ L)) =
      (CM : ZMod (5 ^ L)) + ((5 ^ rM : ℕ) : ZMod (5 ^ L)) * WM_t := by
    rw [Nat.cast_mul, hy_modL, h2NM_Yt]
  have hCM_lt : CM < 2 ^ NM * y := by
    have hy_gt : CM < y := by omega
    exact lt_of_lt_of_le hy_gt (Nat.le_mul_of_pos_left y (Nat.one_le_pow NM 2 (by decide)))
  have h5rM_dvd : 5 ^ rM ∣ (2 ^ NM * y - CM) := by
    have hdiff0 : (((2 ^ NM * y - CM : ℕ) : ZMod (5 ^ L))) = ((5 ^ rM : ℕ) : ZMod (5 ^ L)) * WM_t := by
      rw [Nat.cast_sub (le_of_lt hCM_lt), h2NMy_modL]; ring
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow 5 (by omega : rM ≤ L)) (ZMod (5 ^ rM))) hdiff0
    rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hproj
    exact (ZMod.natCast_eq_zero_iff _ _).mp hproj
  obtain ⟨hw_pos, hw_iter, hw_phi⟩ := revWord_pullback_law (by decide : 5 % 2 = 1) WM y hCM_lt h5rM_dvd
  set w : ℕ := (2 ^ NM * y - CM) / 5 ^ rM
  have h5rM_w : 5 ^ rM * w + CM = 2 ^ NM * y := by
    have h := Nat.mul_div_cancel' h5rM_dvd; change 5 ^ rM * w = 2 ^ NM * y - CM at h; omega
  have hw_ge_C2 : C2 < w := by
    have h1 : (C2 + 1) * 5 ^ rM + CM ≤ 2 ^ NM * y :=
      le_trans (by omega : (C2 + 1) * 5 ^ rM + CM ≤ y) (Nat.le_mul_of_pos_left y (Nat.one_le_pow NM 2 (by decide)))
    have h2 : (C2 + 1) * 5 ^ rM ≤ 5 ^ rM * w := by omega
    rw [mul_comm] at h2
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide : 0 < 5))
    omega
  have hw_reach : affReachesOne 5 w := by
    rcases hy_reach with ⟨sy, hsy⟩
    exact ⟨sy + NM, by rw [Function.iterate_add_apply, hw_iter, hsy]⟩
  have hw_modM : (w : ZMod M) = YM := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) h5rM_w
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hy_modM, mul_zero] at hc
    have hEq : ((5 ^ rM : ℕ) : ZMod M) * (w : ZMod M) = ((5 ^ rM : ℕ) : ZMod M) * YM := by
      rw [hWM_u]; linear_combination hc
    exact ((ZMod.isUnit_iff_coprime (5 ^ rM) M).mpr (hcop5M.pow_left rM)).mul_left_cancel hEq
  have hw_mod_kd : (w : ZMod (5 ^ (k + d))) =
      ZMod.castHom (pow_dvd_pow 5 (by omega : k + d ≤ L)) (ZMod (5 ^ (k + d))) WM_t := by
    set wmtVal : ℕ := WM_t.val
    have hmod_L : 5 ^ rM * w ≡ 5 ^ rM * wmtVal [MOD 5 ^ L] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hc := congrArg (Nat.cast : ℕ → ZMod (5 ^ L)) h5rM_w
      rw [Nat.cast_add, Nat.cast_mul, h2NMy_modL] at hc
      rw [Nat.cast_mul, Nat.cast_mul]; dsimp only [wmtVal]; rw [ZMod.natCast_zmod_val]
      linear_combination hc
    have hL_split : 5 ^ L = 5 ^ rM * 5 ^ (k + d) := by dsimp only [L]; rw [add_comm, pow_add]
    rw [hL_split] at hmod_L
    have hmod_kd := nat_modEq_cancel_mul_left_b12 (Nat.pow_pos (by decide : 0 < 5)) hmod_L
    have hc := (ZMod.natCast_eq_natCast_iff w wmtVal (5 ^ (k + d))).mpr hmod_kd
    have hWcast : ZMod.castHom (pow_dvd_pow 5 (by omega : k + d ≤ L)) (ZMod (5 ^ (k + d))) WM_t =
        (wmtVal : ZMod (5 ^ (k + d))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val WM_t]; rw [map_natCast]
    rw [hWcast]; exact hc
  set Kw : ℤ := 31 * (PhiM : ℤ) + (2 : ℤ) ^ NM * Ky
  have h31_Phi_w : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (w : ℤ_[2]) = (Kw : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b12 ha5 NM w
    rw [hw_iter, hw_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Kw]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ NM * h31_Phi_y
  have hKw_modM : (Kw : ZMod M) = ZM := by
    dsimp only [Kw]; push_cast; rw [hKy_modM, mul_zero, add_zero]; exact hWM_z
  have h2aw_mod_kd : ((2 ^ a * w : ℕ) : ZMod (5 ^ (k + d))) = ((C2 + 5 ^ d * X5 : ℕ) : ZMod (5 ^ (k + d))) := by
    rw [Nat.cast_mul, hw_mod_kd]
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow 5 (by omega : k + d ≤ L)) (ZMod (5 ^ (k + d)))) h2a_WMt
    simpa only [map_mul, map_natCast] using hproj
  have hC2_lt : C2 < 2 ^ a * w :=
    lt_of_lt_of_le hw_ge_C2 (Nat.le_mul_of_pos_left w (Nat.one_le_pow a 2 (by decide)))
  have h5d_dvd : 5 ^ d ∣ (2 ^ a * w - C2) := by
    have hmod_kd : 2 ^ a * w ≡ C2 + 5 ^ d * X5 [MOD 5 ^ (k + d)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h2aw_mod_kd
    have hmod_d : 2 ^ a * w ≡ C2 + 5 ^ d * X5 [MOD 5 ^ d] :=
      hmod_kd.of_dvd (pow_dvd_pow 5 (by omega : d ≤ k + d))
    have hmod_C : 2 ^ a * w ≡ C2 [MOD 5 ^ d] :=
      hmod_d.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
    exact (Nat.modEq_iff_dvd' (le_of_lt hC2_lt)).mp hmod_C.symm
  obtain ⟨hn_pos, hn_mod2, hn_iter, hn_phi_pre⟩ :=
    affPrefix_pullback_law (a := 5) (by decide) a X2 w hC2_lt h5d_dvd
  set n : ℕ := (2 ^ a * w - C2) / 5 ^ d
  have h5d_n : 5 ^ d * n + C2 = 2 ^ a * w := by
    have h := Nat.mul_div_cancel' h5d_dvd; change 5 ^ d * n = 2 ^ a * w - C2 at h; omega
  have hn_reach : affReachesOne 5 n := by
    rcases hw_reach with ⟨sw, hsw⟩
    exact ⟨sw + a, by rw [Function.iterate_add_apply, hn_iter, hsw]⟩
  set Kn : ℤ := 31 * (M2 : ℤ) + (2 : ℤ) ^ a * Kw
  set qrat : ℚ := (Kn : ℚ) / 31
  have hq_Q2 : (qrat : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hu := affPhi_nat_unroll_b12 ha5 a n
    rw [hn_iter, hn_phi_pre] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
    have h31_n : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (Kn : ℤ_[2]) := by
      dsimp only [Kn]; push_cast
      linear_combination hmul + (2 : ℤ_[2]) ^ a * h31_Phi_w
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h31_n
    simp only [PadicInt.coe_mul] at hZ
    rw [show ((31 : ℤ_[2]) : ℚ_[2]) = 31 by norm_cast] at hZ
    dsimp only [qrat]; push_cast at hZ ⊢
    rw [div_eq_iff (by norm_num : (31 : ℚ_[2]) ≠ 0)]
    linear_combination -hZ
  have hnorm2 : ‖(n : ℤ_[2]) - z2‖ < ε :=
    lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b12 (p := 2) hn_mod2) h2a_lt
  have hn_modM : (n : ZMod M) = xM := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) h5d_n
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hw_modM, h2a_YM] at hc
    have hEq : ((5 ^ d : ℕ) : ZMod M) * (n : ZMod M) = ((5 ^ d : ℕ) : ZMod M) * xM := by linear_combination hc
    exact ((ZMod.isUnit_iff_coprime (5 ^ d) M).mpr (hcop5M.pow_left d)).mul_left_cancel hEq
  have hKn_modM : (Kn : ZMod M) = yM := by
    dsimp only [Kn]; push_cast; rw [hKw_modM]
    have h1 : (2 : ZMod M) ^ a * ZM = yM - 31 * (M2 : ZMod M) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2a_ZM
    linear_combination h1
  have hnorm5 : ‖(n : ℤ_[5]) - z5‖ < ε := by
    have hmod_kd : 5 ^ d * n + C2 ≡ 5 ^ d * X5 + C2 [MOD 5 ^ (k + d)] := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2aw_mod_kd
      rw [← h5d_n, add_comm C2] at h1; exact h1
    have hmod_5d : 5 ^ d * n ≡ 5 ^ d * X5 [MOD 5 ^ (k + d)] := Nat.ModEq.add_right_cancel' C2 hmod_kd
    have hmod_5k : n ≡ X5 [MOD 5 ^ k] := by
      rw [add_comm k d, pow_add] at hmod_5d
      exact nat_modEq_cancel_mul_left_b12 (Nat.pow_pos (by decide : 0 < 5)) hmod_5d
    exact lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b12 (p := 5) hmod_5k) h5k_lt
  have hnorm_w5 : ‖(qrat : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
    have hdvd_L : (5 : ℤ) ^ L ∣ (Kn - 31 * (W5 : ℤ)) := by
      have hz0 : ((Kn - 31 * (W5 : ℤ) : ℤ) : ZMod (5 ^ L)) = 0 := by
        dsimp only [Kn, Kw]; push_cast; rw [hKy_modL]
        have h1 : (2 : ZMod (5 ^ L)) ^ NM * Zt = zWM_t - 31 * (PhiM : ZMod (5 ^ L)) := by
          simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h2NM_Zt
        have h2 : (2 : ZMod (5 ^ L)) ^ a * zWM_t = 31 * (W5 : ZMod (5 ^ L)) - 31 * (M2 : ZMod (5 ^ L)) := by
          simpa only [Nat.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
            Nat.cast_ofNat] using h2a_zWMt
        linear_combination (2 : ZMod (5 ^ L)) ^ a * h1 + h2
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Kn - 31 * (W5 : ℤ)) (5 ^ L)).mp hz0
    have hdvd_k : (5 : ℤ) ^ k ∣ (Kn - 31 * (W5 : ℤ)) := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : k ≤ L)) hdvd_L
    have h5k_appr : ((5 : ℤ_[5]) ^ k) ∣ (w5 - (W5 : ℤ_[5])) := by
      have hmem := PadicInt.appr_spec k w5; rw [Ideal.mem_span_singleton] at hmem; simpa [W5] using hmem
    have h5k_K : ((5 : ℤ_[5]) ^ k) ∣ ((Kn : ℤ_[5]) - 31 * (W5 : ℤ_[5])) := by
      rcases hdvd_k with ⟨q1, hq1⟩
      refine ⟨(q1 : ℤ_[5]), ?_⟩
      have hc := congrArg (Int.cast : ℤ → ℤ_[5]) hq1; push_cast at hc; exact hc
    have h5k_tot : ((5 : ℤ_[5]) ^ k) ∣ ((Kn : ℤ_[5]) - 31 * w5) := by
      have hrew : (Kn : ℤ_[5]) - 31 * w5 =
          ((Kn : ℤ_[5]) - 31 * (W5 : ℤ_[5])) - 31 * (w5 - (W5 : ℤ_[5])) := by ring
      rw [hrew]; exact dvd_sub h5k_K (dvd_mul_of_dvd_right h5k_appr 31)
    have hnorm_num : ‖((Kn : ℤ_[5]) - 31 * w5 : ℤ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
      rcases h5k_tot with ⟨q1, hq1⟩
      rw [hq1, norm_mul, norm_pow]
      have h5n : ‖(5 : ℤ_[5])‖ = 1 / 5 := by
        change ‖((5 : ℕ) : ℤ_[5])‖ = 1 / 5; rw [PadicInt.norm_p]; norm_num
      rw [h5n]
      calc (1 / 5 : ℝ) ^ k * ‖q1‖ ≤ (1 / 5 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q1) (by positivity)
        _ = (1 / 5 : ℝ) ^ k := mul_one _
    have h31_n5 : ‖(31 : ℚ_[5])‖ = 1 := by
      change ‖((31 : ℤ) : ℚ_[5])‖ = 1
      rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) 31]
      have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[5])‖ < 1 := by rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
    have hrel : (qrat : ℚ_[5]) - (w5 : ℚ_[5]) =
        (((Kn : ℤ_[5]) - 31 * w5 : ℤ_[5]) : ℚ_[5]) / (31 : ℚ_[5]) := by
      dsimp only [qrat]
      simp only [PadicInt.coe_sub, PadicInt.coe_mul]
      rw [show ((31 : ℤ_[5]) : ℚ_[5]) = 31 by norm_cast]
      have h31ne : (31 : ℚ_[5]) ≠ 0 := by norm_num
      push_cast; field_simp [h31ne]
    rw [hrel, norm_div, h31_n5, div_one, ← PadicInt.norm_def]
    exact lt_of_le_of_lt hnorm_num h5k_lt
  exact ⟨n, Kn, qrat, hn_pos, hn_reach, rfl, hq_Q2, hnorm2, hn_modM, hKn_modM, hnorm5, hnorm_w5⟩

/-- **`5x + 1` Grand Full Adelic Multi-Prime Product Density Theorem (`∀ ℓ ∉ {2, 5, 31}`)**:
For EVERY finite list `L` of distinct primes `ℓ ∉ {2, 5, 31}` with arbitrary targets `(x_ℓ, y_ℓ) ∈ ℤ_[ℓ] × ℤ_[ℓ]`,
EVERY `z_2 ∈ ℤ_[2]`, `(z_5, w_5) ∈ ℤ_[5] × ℤ_[5]`, and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne 5 n`) and `q : ℚ` matching `Φ_5(n)` in `ℚ_[2]` such that SIMULTANEOUSLY:
`‖n - z_2‖ < ε ∧ ‖n - z_5‖ < ε ∧ ‖q - w_5‖ < ε` AND for EVERY `⟨ℓ, hℓ, x_ℓ, y_ℓ⟩ ∈ L`:
`‖(n : ℤ_[ℓ]) - x_ℓ‖ < ε ∧ ‖(q : ℚ_[ℓ]) - (y_ℓ : ℚ_[ℓ])‖ < ε`! -/
theorem five_x_plus_one_grand_full_adelic_finite_prime_product_density
    (L : List AdelicPrimeTarget)
    (hL_cop : ∀ t ∈ L, t.p ≠ 2 ∧ t.p ≠ 5 ∧ t.p ≠ 31)
    (hL_nodup : (L.map AdelicPrimeTarget.p).Nodup) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha5 : Odd (5 : ℤ) := by decide
    ∀ (z2 : ℤ_[2]) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        0 < n ∧
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(n : ℤ_[2]) - z2‖ < ε ∧
        ‖(n : ℤ_[5]) - z5‖ < ε ∧
        ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε ∧
        ∀ t ∈ L,
          ‖(n : ℤ_[t.p]) - t.x‖ < ε ∧
          ‖(q : ℚ_[t.p]) - (t.y : ℚ_[t.p])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro z2 z5 w5 ε hε
  have hL_cop310 : ∀ t ∈ L, Nat.Coprime t.p 310 := by
    intro t ht
    have hp : Nat.Prime t.p := t.hp.out
    obtain ⟨hne2, hne5, hne31⟩ := hL_cop t ht
    have h2 : Nat.Coprime t.p 2 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
    have h5 : Nat.Coprime t.p 5 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd =>
      hne5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd))
    have h31 : Nat.Coprime t.p 31 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd =>
      hne31 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp hd))
    have h310_eq : 310 = 2 * 5 * 31 := by decide
    rw [h310_eq]; exact (h2.mul_right h5).mul_right h31
  obtain ⟨M, xM, yM, hM_ge1, hM_cop310, _, hCRT⟩ := crt_prime_list_b12 310 31 L hL_cop310 hL_nodup hε
  obtain ⟨n, K, q, hn_pos, hn_reach, hq_eq, hq_Q2, h2, hn_M, hK_M, h5, hw5_norm⟩ :=
    five_x_plus_one_grand_full_adelic_graph_density hM_ge1 hM_cop310 z2 xM yM z5 w5 hε
  refine ⟨n, q, hn_pos, hn_reach, hq_Q2, h2, h5, hw5_norm, ?_⟩
  intro t ht
  have ht_prime : Nat.Prime t.p := t.hp.out
  obtain ⟨_, _, hne31⟩ := hL_cop t ht
  obtain ⟨hn_t, hK_t⟩ := hCRT n K hn_M hK_M t ht
  refine ⟨hn_t, ?_⟩
  have h31_norm : ‖(31 : ℚ_[t.p])‖ = 1 := by
    change ‖((31 : ℤ) : ℚ_[t.p])‖ = 1
    rw [← PadicInt.norm_intCast_eq_padic_norm (p := t.p) 31]
    have hnd : ¬ ((t.p : ℤ) ∣ (31 : ℤ)) := by
      intro hd
      have hnat : t.p ∣ 31 := by exact_mod_cast hd
      exact hne31 ((Nat.prime_dvd_prime_iff_eq ht_prime (by decide : Nat.Prime 31)).mp hnat)
    have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[t.p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact hnd
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
  have hrel : (q : ℚ_[t.p]) - (t.y : ℚ_[t.p]) =
      (((K : ℤ_[t.p]) - ((31 : ℤ) : ℤ_[t.p]) * t.y : ℤ_[t.p]) : ℚ_[t.p]) / (31 : ℚ_[t.p]) := by
    rw [hq_eq]
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast]
    have h31ne : (31 : ℚ_[t.p]) ≠ 0 := by norm_num
    push_cast; field_simp [h31ne]
  rw [hrel, norm_div, h31_norm, div_one, ← PadicInt.norm_def]
  exact hK_t

end GrandFullAdelicFiveXPlusOne

/-!
## §5. Master Capstone
-/

/-- **Phase 25 Pillar 3 Batch 12 Master Capstone — Grand Full Adelic Graph Density & Prime-by-Prime Adelic Anatomy**:
Unifies:
1. **Exact Prime-by-Prime Adelic Obstructions & Unique-`3x + 1` Adelic Completeness**:
   - Every Mersenne prime `p = 2^r - 1` and divisor `q ∣ (p - 1)` obeys the permanent diagonal lock
     `-p · Φ_p(n) ≡ n (mod q)` on `100%` of `B_p(1)`, with `p = 3` (`r = 2`) UNIQUE in having ZERO odd prime locks,
   - `5x + 1` suffers the permanent `q = 31` `5/31` coset lock `31 · Φ_5(n) ∈ -3 · ⟨2⟩_{31}`,
2. **Collatz `3x + 1` Grand Full Adelic Multi-Prime Product Density**:
   `{(n, Φ_3(n)) : n ∈ B_3(1)}` is dense in **`100%` of the maximal adelic target space
   `Γ_2(Φ_3) × (ℤ_[3] × ℤ_[3]^×) × ∏_{ℓ ≥ 5} (ℤ_[ℓ] × ℤ_[ℓ])`** with ZERO missing primes!
3. **Universal All-Mersenne-Prime Grand Full Adelic Graph Density (`∀ gcd(M, 2 p (p - 1)) = 1`)**,
4. **`5x + 1` Grand Full Adelic Multi-Prime Product Density (`100%` of
   `Γ_2(Φ_5) × (ℤ_[5] × ℤ_[5]) × ∏_{ℓ ∉ {2, 5, 31}} (ℤ_[ℓ] × ℤ_[ℓ])`, ALL zero-fibers!)**! -/
theorem grand_full_adelic_collatz_mersenne_and_five_x_plus_one_master :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha3 : Odd (3 : ℤ) := by decide
    let ha5 : Odd (5 : ℤ) := by decide
    -- (1) Unique-3x+1 odd-lock-free criterion & 5x+1 mod-31 coset lock
    (∀ r : ℕ, 2 ≤ r → ((∀ q : ℕ, Nat.Prime q → 3 ≤ q → ¬ q ∣ (2 ^ r - 1 - 1)) ↔ r = 2)) ∧
    (∀ (n : ℕ), affReachesOne 5 n → ∀ Kn : ℤ,
      (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (Kn : ℤ_[2]) →
      ∃ j < 5, (Kn : ZMod 31) = (-3 : ZMod 31) * (2 : ZMod 31) ^ j) ∧
    -- (2) Collatz 3x+1 Grand Full Adelic Multi-Prime Product Density (100% of ALL primes ℓ ≥ 5!)
    (∀ (L : List AdelicPrimeTarget),
      (∀ t ∈ L, 5 ≤ t.p) → (L.map AdelicPrimeTarget.p).Nodup →
      ∀ (z2 : ℤ_[2]) (z3 w3 : ℤ_[3]), ‖w3‖ = 1 → ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧ affReachesOne 3 n ∧
          (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧ ‖(n : ℤ_[3]) - z3‖ < ε ∧
          ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε ∧
          ∀ t ∈ L, ‖(n : ℤ_[t.p]) - t.x‖ < ε ∧ ‖(q : ℚ_[t.p]) - (t.y : ℚ_[t.p])‖ < ε) ∧
    -- (3) 5x+1 Grand Full Adelic Multi-Prime Product Density (100% of ALL primes ℓ ∉ {2, 5, 31}!)
    (∀ (L : List AdelicPrimeTarget),
      (∀ t ∈ L, t.p ≠ 2 ∧ t.p ≠ 5 ∧ t.p ≠ 31) → (L.map AdelicPrimeTarget.p).Nodup →
      ∀ (z2 : ℤ_[2]) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧ affReachesOne 5 n ∧
          (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧ ‖(n : ℤ_[5]) - z5‖ < ε ∧
          ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε ∧
          ∀ t ∈ L, ‖(n : ℤ_[t.p]) - t.x‖ < ε ∧ ‖(q : ℚ_[t.p]) - (t.y : ℚ_[t.p])‖ < ε) := by
  refine ⟨fun r hr => unique_collatz_mersenne_odd_lock_free hr,
    fun n hn => (five_x_plus_one_mod31_coset_lock.1 n hn).2,
    fun L h5 hnd => collatz_grand_full_adelic_finite_prime_product_density L h5 hnd,
    fun L hc hnd => five_x_plus_one_grand_full_adelic_finite_prime_product_density L hc hnd⟩

end GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity

end
