module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity

/-!
# Phase 25 Pillar 3 Batch 10: Universal All-Mersenne-Prime Exact `2`-Parameter `p`-Adic Graph Bijection & Sphere-Fraction Law + Complete Joint `(2, p)`-Adic & Joint `(2, 5)`-Adic Graph Density (`[JD3]` + `[JE3A–C]`)

This module formalizes three pure-theory Phase 25 Pillar 3 breakthroughs (zero Krasikov certificates,
zero search, zero Wieferich hypothesis, zero `set_option`, zero `sorry`/`axiom`/`native_decide`):

1. **§1 Universal All-Mersenne-Prime Exact `2`-Parameter `p`-Adic Graph Bijection & Sphere-Fraction Law (`[JE3A]`++)**:
   - General odd-prime Lifting-the-Exponent (`(1 + p u)^{p^k} - 1` has exact `p`-adic valuation `k + 1`
     whenever `p ≥ 3` is prime and `p ∤ u`) applied simultaneously to `2^r = 1 + p` (every Mersenne prime
     `p = 2^r - 1`, **ZERO Wieferich hypothesis!**) and to `16 = 1 + 5 · 3` (`5x + 1`).
   - `mersenne_prime_automatic_order_laws`: for EVERY `r ≥ 2` with `p := 2^r - 1` prime and ALL `k ≥ 1`,
     `orderOf (2 : ZMod p) = r`, `orderOf ((2 ^ r : ℕ) : ZMod (p ^ k)) = p ^ (k - 1)`, and
     `orderOf (2 : ZMod (p ^ k)) = r * p ^ (k - 1)`.
   - `mersenne_prime_upper_subgroup_lock`: for EVERY `n ∈ B_p(1)`, the unique rational `q` matching
     `Φ_p(n)` satisfies `-p · q ∈ ℤ` with `-p · q mod p ∈ ⟨2⟩_p := {2^j : j < r}` (equivalently
     `∃ j < r, ‖(-p · q : ℚ_[p]) - (2^j : ℚ_[p])‖ < 1`).
   - `mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction`: the `1`-odd-step family
     `n_p(m, t) := 2^t * ((2^{r(m+1)} - 1) / p) ∈ B_p(1)` induces an **EXACT BIJECTION**
     `mersenneGraphMapMod r k : Fin (p ^ k) × Fin (r * p ^ (k - 1)) → ZMod (p ^ k) × ZMod (p ^ k)`
     onto `{(X, Z) : Z mod p ∈ ⟨2⟩_p}` for ALL `k ≥ 1`, with exact sphere fraction `r / (p - 1)`.
   - `mersenne_full_sphere_unique_to_three`: `∀ r ≥ 2, (r = 2^r - 2 ↔ r = 2)`, proving **`3x + 1` is the
     UNIQUE full-sphere Mersenne map** (`100%` of `ℤ_[3]^×`, vs `7x + 1` exact `50%` `QR_7`, `31x + 1`
     exact `1/6`-sphere, `127x + 1` exact `1/18`-sphere).

2. **§2 Universal Prefix Pullback Engine & Complete Joint `(2, p)`-Adic Graph Density for ALL Mersenne Primes + `3x + 1` Full `ℤ_[2] × ℤ_[3] × ℤ_[3]^×` (`[JE3B]`++)**:
   - `affPrefix_pullback_law`: exact `k`-step forward-prefix pullback for ANY odd `a`:
     if `C < 2^k · y` and `a^d ∣ (2^k · y - C)`, then `n := (2^k · y - C) / a^d > 0` satisfies
     `n % 2^k = x_2 % 2^k`, `(affCompStepNat a)^[k] n = y`, and `affPhiPrefixNat a k n = affPhiPrefixNat a k x_2`.
   - `mersenne_prime_joint_two_p_adic_graph_density`: for EVERY Mersenne prime `p = 2^r - 1` (`r ≥ 2`),
     `{(n, n, -p · Φ_p(n)) : n ∈ B_p(1)}` is jointly dense in **`100%` of `ℤ_[2] × ℤ_[p] × H_p`**
     (where `H_p := {w ∈ ℤ_[p] : ∃ j < r, ‖w - 2^j‖ < 1}`), proving **complete `(2, p)`-adic decoupling**!
   - `collatz_joint_two_three_adic_full_sphere_graph_density`: immediate corollary at `r = 2, p = 3`:
     `{(n, n, -3 · Φ_3(n)) : n ∈ B_3(1)}` is dense in **`100%` of `ℤ_[2] × ℤ_[3] × ℤ_[3]^×`**!

3. **§3 `5x + 1` Exact `2`-Parameter Unit Bijection (Tiny Seed `n_0 = 3`) + `1`-Step `R`-Pullback Zero-Fiber Cover + Complete Joint `(2, 5)`-Adic Graph Density in `100%` of `ℤ_[2] × ℤ_[5] × ℤ_[5]` (`[JD3]` + `[JE3C]`++)**:
   - From the `4`-step seed `n_0 = 3 ∈ B_5(1)` (`31 · Φ_5(3) = -17`), the `2`-parameter family
     `fiveUnitSeedNat m t := 2^t * ((6 * 16^m - 1) / 5) ∈ B_5(1)` obeys the exact integer identity
     `85 · n_5(m, t) + 3 · (31 · Φ_5(n_5(m, t))) = 76 · 2^t` and induces an **EXACT BIJECTION** onto
     `(ZMod (5^k)) × (ZMod (5^k))ˣ` for ALL `k ≥ 1`.
   - Combining with a single backward odd step `y = (2 u - 1) / 5` covering `100%` of the zero-fiber
     `(ZMod (5^k)) × (5 ℤ / 5^k ℤ)` and the `a`-step prefix pullback proves
     `five_x_plus_one_unit_bijection_and_joint_two_five_adic_density`:
     `{(n, n, Φ_5(n)) : n ∈ B_5(1)}` is jointly dense in **`100%` of `ℤ_[2] × ℤ_[5] × ℤ_[5]`**!

4. **§4 Master Capstone**:
   - `universal_mersenne_bijection_sphere_fraction_and_joint_two_three_five_adic_density_master`.
-/

@[expose] public section

namespace UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity

open scoped BigOperators Classical
open TwoAdicBitFlipInvolutionAndLocalization
open ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity

/-!
## Shared Private Helpers: General Odd-Prime LTE, `ℤ_[p]` Norm Control, & `affPhi` Unrolling
-/

section SharedHelpers

private theorem two_dvd_natCast_b10 (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h1 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ ‖((n : ℤ) : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).symm
  rw [h1, PadicInt.norm_int_lt_one_iff_dvd]
  omega

private theorem affStep2_nat_eq_b10 {a : ℕ} (ha : Odd (a : ℤ)) (n : ℕ) :
    affStep2 (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  by_cases hev : n % 2 = 0
  · have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b10 n).mpr hev
    have h2eq := affStep2_even ha (by decide : Odd (1 : ℤ)) hdvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : n = 2 * (n / 2) := by omega
    exact_mod_cast hnat
  · have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b10 n).mp hd)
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

private theorem affPhi_nat_unroll_b10 {a : ℕ} (ha : Odd (a : ℤ)) (m n : ℕ) :
    affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) =
      (affPhiPrefixNat a m n : ℤ_[2]) +
        (2 : ℤ_[2]) ^ m * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (((affCompStepNat a)^[m] n : ℕ) : ℤ_[2]) := by
  induction m generalizing n with
  | zero => simp [affPhiPrefixNat]
  | succ m ih =>
    rw [Function.iterate_succ_apply, affPhiPrefixNat]
    have hstep_eq := affStep2_nat_eq_b10 ha n
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b10 n).mpr hev
      rw [affPhi_step_even ha (by decide : Odd (1 : ℤ)) hdvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring
    · simp only [hev, ↓reduceIte]
      have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b10 n).mp hd)
      rw [affPhi_step_odd ha (by decide : Odd (1 : ℤ)) hndvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring

private theorem affCompStepNat_two_pow_mul_b10 (a t u : ℕ) :
    (affCompStepNat a)^[t] (2 ^ t * u) = u ∧ affPhiPrefixNat a t (2 ^ t * u) = 0 := by
  induction t with
  | zero => simp [affPhiPrefixNat]
  | succ t ih =>
    have hev : (2 ^ (t + 1) * u) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hstep : affCompStepNat a (2 ^ (t + 1) * u) = 2 ^ t * u := by
      unfold affCompStepNat; simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc]; omega
    rw [Function.iterate_succ_apply, affPhiPrefixNat, hstep]
    simp only [hev, ↓reduceIte, zero_add, ih.1, ih.2, mul_zero, and_self]

/-- General odd-prime Lifting-the-Exponent (`p ≥ 3` prime, `p ∤ u`):
`p ^ (k + 1) ∣ ((1 + p * u) ^ (p ^ k) - 1)` AND `¬ p ^ (k + 2) ∣ ((1 + p * u) ^ (p ^ k) - 1)`! -/
private theorem odd_prime_lte_b10 {p u : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hu : ¬ p ∣ u) (k : ℕ) :
    p ^ (k + 1) ∣ ((1 + p * u) ^ (p ^ k) - 1) ∧ ¬ p ^ (k + 2) ∣ ((1 + p * u) ^ (p ^ k) - 1) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, Nat.add_sub_cancel_left]
    refine ⟨dvd_mul_right p u, ?_⟩
    intro h
    rw [sq] at h
    exact hu ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
  | succ k ih =>
    obtain ⟨hd, hnd⟩ := ih
    set A : ℕ := (1 + p * u) ^ (p ^ k)
    have hA_ge : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
    rcases hd with ⟨v, hv⟩
    have hv_nd : ¬ p ∣ v := by
      intro hpv
      rcases hpv with ⟨w, hw⟩
      apply hnd
      refine ⟨w, ?_⟩
      rw [hv, hw, pow_succ]; ring
    have hA_eq : A = 1 + p ^ (k + 1) * v := by omega
    set X : ℕ := p ^ (k + 1) * v
    have hAp : (1 + p * u) ^ (p ^ (k + 1)) = (1 + X) ^ p := by
      rw [pow_succ, pow_mul]
      exact congrArg (· ^ p) hA_eq
    -- Binomial expansion of `(1 + X) ^ p`: split off `j = 0` and `j = 1`!
    have hbinom : (1 + X) ^ p = 1 + p * X + ∑ j ∈ Finset.Ico 2 (p + 1), X ^ j * p.choose j := by
      rw [add_comm 1 X, add_pow]
      have hsplit : Finset.range (p + 1) =
          insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one,
        one_pow, Nat.choose_one_right, Nat.cast_id]
      ring
    -- Every tail term `j ∈ [2, p]` is divisible by `p ^ (k + 3)`!
    have htail_dvd : p ^ (k + 3) ∣ ∑ j ∈ Finset.Ico 2 (p + 1), X ^ j * p.choose j := by
      apply Finset.dvd_sum
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hXj : p ^ ((k + 1) * j) ∣ X ^ j := by
        dsimp only [X]; rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
      by_cases hjp : j = p
      · rw [hjp] at hXj ⊢
        have hexp : k + 3 ≤ (k + 1) * p := by
          calc k + 3 ≤ 3 * (k + 1) := by omega
            _ = (k + 1) * 3 := by ring
            _ ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp3
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow p hexp) hXj) _
      · have hch : p ∣ p.choose j := by
          have hj_lt : j < p := by omega
          have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hj_lt)
          have hp_fac : p ∣ p.factorial := Nat.dvd_factorial hp.pos (le_refl p)
          rw [← hfac] at hp_fac
          have hnd_fac : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
            intro m hm
            induction m with
            | zero => intro hd; rw [Nat.factorial_zero] at hd; exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
            | succ m ih =>
              rw [Nat.factorial_succ]
              intro hd
              rcases hp.dvd_mul.mp hd with h1 | h2
              · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
              · exact ih (by omega) h2
          rcases hp.dvd_mul.mp hp_fac with h1 | h2
          · exact (hp.dvd_mul.mp h1).resolve_right (hnd_fac j hj_lt)
          · exact absurd h2 (hnd_fac (p - j) (by omega))
        have hexp : k + 2 ≤ (k + 1) * j := by
          calc k + 2 ≤ 2 * (k + 1) := by omega
            _ = (k + 1) * 2 := by ring
            _ ≤ (k + 1) * j := Nat.mul_le_mul_left (k + 1) hj.1
        have hX2 : p ^ (k + 2) ∣ X ^ j := dvd_trans (pow_dvd_pow p hexp) hXj
        have hmul : p ^ (k + 2) * p ∣ X ^ j * p.choose j := mul_dvd_mul hX2 hch
        simpa [pow_succ] using hmul
    set S : ℕ := ∑ j ∈ Finset.Ico 2 (p + 1), X ^ j * p.choose j
    have hdiff : (1 + p * u) ^ (p ^ (k + 1)) - 1 = p ^ (k + 2) * v + S := by
      rw [hAp, hbinom]
      have hpX : p * X = p ^ (k + 2) * v := by
        dsimp only [X]; rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
      omega
    rw [hdiff]
    refine ⟨dvd_add (dvd_mul_right _ _) (dvd_trans (pow_dvd_pow p (by omega)) htail_dvd), ?_⟩
    intro hbad
    have hfirst : p ^ (k + 3) ∣ p ^ (k + 2) * v := (Nat.dvd_add_left htail_dvd).mp hbad
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ] at hfirst
    exact hv_nd ((mul_dvd_mul_iff_left (pow_ne_zero (k + 2) hp.ne_zero)).mp hfirst)

/-- From odd-prime LTE, `orderOf ((1 + p * u : ℕ) : ZMod (p ^ k)) = p ^ (k - 1)` for all `k ≥ 1`! -/
private theorem odd_prime_sylow_orderOf_b10 {p u k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hu : ¬ p ∣ u) (hk : 1 ≤ k) :
    orderOf (((1 + p * u : ℕ) : ZMod (p ^ k))) = p ^ (k - 1) := by
  set a : ℕ := 1 + p * u
  have ha_ge : 1 ≤ a := by omega
  -- First show `(a : ZMod (p ^ k)) ^ (p ^ (k - 1)) = 1`
  have hpow1 : ((a : ZMod (p ^ k)) ^ (p ^ (k - 1))) = 1 := by
    have hd := (odd_prime_lte_b10 hp hp3 hu (k - 1)).1
    rw [show k - 1 + 1 = k by omega] at hd
    have hmod : a ^ (p ^ (k - 1)) ≡ 1 [MOD p ^ k] := by
      have hge := Nat.one_le_pow (p ^ (k - 1)) a (by omega)
      exact ((Nat.modEq_iff_dvd' hge).mpr hd).symm
    have hc := (ZMod.natCast_eq_natCast_iff (a ^ (p ^ (k - 1))) 1 (p ^ k)).mpr hmod
    simpa using hc
  have hdvd : orderOf (a : ZMod (p ^ k)) ∣ p ^ (k - 1) := orderOf_dvd_of_pow_eq_one hpow1
  obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  by_cases hlt : e < k - 1
  · exfalso
    have hpow_e : ((a : ZMod (p ^ k)) ^ (p ^ e)) = 1 := by
      rw [← he_eq]; exact pow_orderOf_eq_one _
    have hmod_e : a ^ (p ^ e) ≡ 1 [MOD p ^ k] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using hpow_e
    have hdvd_e : p ^ k ∣ (a ^ (p ^ e) - 1) := by
      have hge := Nat.one_le_pow (p ^ e) a (by omega)
      exact (Nat.modEq_iff_dvd' hge).mp hmod_e.symm
    have hbad : p ^ (e + 2) ∣ (a ^ (p ^ e) - 1) :=
      dvd_trans (pow_dvd_pow p (by omega)) hdvd_e
    exact (odd_prime_lte_b10 hp hp3 hu e).2 hbad
  · have he_eq' : e = k - 1 := by omega
    rw [he_eq, he_eq']

/-- General `ℤ_[p]` norm control from integer congruence modulo `p ^ k`. -/
private theorem padicInt_norm_sub_le_of_mod_b10 {p : ℕ} [Fact (Nat.Prime p)]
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
  have hpn : ‖(p : ℤ_[p])‖ = 1 / (p : ℝ) := by
    rw [PadicInt.norm_p, one_div]
  rw [hpn]
  calc (1 / (p : ℝ)) ^ k * ‖q‖ ≤ (1 / (p : ℝ)) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
    _ = (1 / (p : ℝ)) ^ k := mul_one _

private theorem nat_modEq_cancel_mul_left_b10 {c a b m : ℕ} (hc : 0 < c)
    (h : c * a ≡ c * b [MOD c * m]) : a ≡ b [MOD m] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left hc h

/-- Natural-number version of `ℤ_[p]` norm control from `n % p ^ k = z.appr k % p ^ k`. -/
private theorem padicInt_norm_natCast_sub_le_of_mod_b10 {p : ℕ} [Fact (Nat.Prime p)]
    {k n : ℕ} {z : ℤ_[p]} (hmod : n % p ^ k = z.appr k % p ^ k) :
    ‖(n : ℤ_[p]) - z‖ ≤ (1 / (p : ℝ)) ^ k := by
  have hdvd : (p : ℤ) ^ k ∣ ((n : ℤ) - (z.appr k : ℤ)) := by
    have h1 : ((n : ℤ) - (z.appr k : ℤ)) % ((p ^ k : ℕ) : ℤ) = 0 := by
      have hn : ((n : ℤ) % ((p ^ k : ℕ) : ℤ)) = ((z.appr k : ℤ) % ((p ^ k : ℕ) : ℤ)) := by
        exact_mod_cast hmod
      rw [Int.sub_emod, hn, sub_self, Int.zero_emod]
    have hd := Int.dvd_of_emod_eq_zero h1
    simpa using hd
  simpa using padicInt_norm_sub_le_of_mod_b10 (p := p) hdvd

end SharedHelpers

/-!
## §1. Universal All-Mersenne-Prime Exact `2`-Parameter `p`-Adic Graph Bijection & Sphere-Fraction Law (`[JE3A]`++)
-/

section UniversalMersenneGraphBijection

/-- The `1`-odd-step Mersenne-prime family `n_p(m, t) = 2^t * ((2^{r(m+1)} - 1) / (2^r - 1)) ∈ B_p(1)`. -/
def mersenneOneOddNat (r m t : ℕ) : ℕ :=
  2 ^ t * ((2 ^ (r * (m + 1)) - 1) / (2 ^ r - 1))

/-- Subgroup predicate on `ZMod ((2^r - 1)^k)`: reduction mod `p = 2^r - 1` lies in `⟨2⟩_p = {2^j : j < r}`. -/
def mersenneSubgroupPred (r k : ℕ) (z : ZMod ((2 ^ r - 1) ^ k)) : Prop :=
  ∃ j < r, z.val % (2 ^ r - 1) = 2 ^ j

/-- The exact `2`-parameter Mersenne graph map
`(m, t) ↦ (n_p(m, t) mod p^k, (-p · Φ_p(n_p(m, t))) mod p^k)`. -/
def mersenneGraphMapMod (r k : ℕ)
    (x : Fin ((2 ^ r - 1) ^ k) × Fin (r * (2 ^ r - 1) ^ (k - 1))) :
    ZMod ((2 ^ r - 1) ^ k) × ZMod ((2 ^ r - 1) ^ k) :=
  let p : ℕ := 2 ^ r - 1
  let m : ℕ := x.1.val
  let t : ℕ := x.2.val
  ((mersenneOneOddNat r m t : ZMod (p ^ k)),
    ((2 ^ t * (2 ^ (r * (m + 1)) - p) : ℕ) : ZMod (p ^ k)))

private theorem two_pow_lt_mersenne_b10 {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    2 ^ j < 2 ^ r - 1 := by
  have h1 : 2 ^ j ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h3 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem mersenne_odd_b10 {r : ℕ} (hr : 2 ≤ r) : Odd ((2 ^ r - 1 : ℕ) : ℤ) := by
  have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
  refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
  omega

private theorem mersenne_ge_three_b10 {r : ℕ} (hr : 2 ≤ r) : 3 ≤ 2 ^ r - 1 := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  omega

private theorem mersenne_dvd_two_pow_mul_sub_one_b10 (r s : ℕ) :
    (2 ^ r - 1) ∣ (2 ^ (r * s) - 1) := by
  rw [pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one (2 ^ r) s

private theorem mersenneOneOddNat_spec_b10 {r : ℕ} (hr : 2 ≤ r) (hp : Nat.Prime (2 ^ r - 1))
    (m t : ℕ) :
    let p : ℕ := 2 ^ r - 1
    have ha : Odd (p : ℤ) := mersenne_odd_b10 hr
    p * mersenneOneOddNat r m t = 2 ^ t * (2 ^ (r * (m + 1)) - 1) ∧
    (affCompStepNat p)^[t + r * (m + 1)] (mersenneOneOddNat r m t) = 1 ∧
    affPhiPrefixNat p (t + r * (m + 1)) (mersenneOneOddNat r m t) = 2 ^ t ∧
    affReachesOne p (mersenneOneOddNat r m t) ∧
    (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (mersenneOneOddNat r m t : ℤ_[2]) =
      -((2 ^ t * (2 ^ (r * (m + 1)) - p) : ℕ) : ℤ_[2]) := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b10 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b10 hr
  set u : ℕ := (2 ^ (r * (m + 1)) - 1) / p
  have hdvd : p ∣ (2 ^ (r * (m + 1)) - 1) := mersenne_dvd_two_pow_mul_sub_one_b10 r (m + 1)
  have hpu : p * u = 2 ^ (r * (m + 1)) - 1 := Nat.mul_div_cancel' hdvd
  have hmul_eq : p * mersenneOneOddNat r m t = 2 ^ t * (2 ^ (r * (m + 1)) - 1) := by
    unfold mersenneOneOddNat; dsimp only [p, u] at hpu ⊢
    calc p * (2 ^ t * u) = 2 ^ t * (p * u) := by ring
      _ = 2 ^ t * (2 ^ (r * (m + 1)) - 1) := by rw [hpu]
  have hge4 : 4 ≤ 2 ^ (r * (m + 1)) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hu_odd : u % 2 = 1 := by
    have hpu_odd : (p * u) % 2 = 1 := by
      rw [hpu]
      have h2even : 2 ∣ 2 ^ (r * (m + 1)) := dvd_pow_self 2 (by nlinarith)
      omega
    rw [Nat.mul_mod] at hpu_odd
    have hp_odd : p % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
    rw [hp_odd] at hpu_odd
    omega
  have hrm_pos : 1 ≤ r * (m + 1) := by nlinarith
  have hstep_u : affCompStepNat p u = 2 ^ (r * (m + 1) - 1) := by
    unfold affCompStepNat
    simp only [hu_odd, one_ne_zero, ↓reduceIte]
    have h1 : p * u + 1 = 2 ^ (r * (m + 1)) := by omega
    have h2 : 2 ^ (r * (m + 1)) = 2 * 2 ^ (r * (m + 1) - 1) := by
      conv_lhs => rw [show r * (m + 1) = (r * (m + 1) - 1) + 1 by omega, pow_succ']
    omega
  -- Run `t` even steps from `2^t * u` to `u`, then `1` odd step to `2^{r(m+1)-1}`, then `r(m+1)-1` even steps to `1`!
  have hhalve_t := affCompStepNat_two_pow_mul_b10 p t u
  have hhalve_rem := affCompStepNat_two_pow_mul_b10 p (r * (m + 1) - 1) 1
  simp only [mul_one] at hhalve_rem
  have hiter_u : (affCompStepNat p)^[r * (m + 1)] u = 1 := by
    rw [show r * (m + 1) = (r * (m + 1) - 1) + 1 by omega, Function.iterate_succ_apply, hstep_u]
    exact hhalve_rem.1
  have hpre_u : affPhiPrefixNat p (r * (m + 1)) u = 1 := by
    rw [show r * (m + 1) = (r * (m + 1) - 1) + 1 by omega, affPhiPrefixNat, hstep_u, hhalve_rem.2]
    simp [hu_odd]
  have hiter_n : (affCompStepNat p)^[t + r * (m + 1)] (mersenneOneOddNat r m t) = 1 := by
    have hsplit : (affCompStepNat p)^[r * (m + 1) + t] (2 ^ t * u) =
        (affCompStepNat p)^[r * (m + 1)] ((affCompStepNat p)^[t] (2 ^ t * u)) :=
      Function.iterate_add_apply (affCompStepNat p) (r * (m + 1)) t (2 ^ t * u)
    rw [add_comm t (r * (m + 1))]
    change (affCompStepNat p)^[r * (m + 1) + t] (2 ^ t * u) = 1
    rw [hsplit, hhalve_t.1, hiter_u]
  -- Compute `affPhiPrefixNat p (t' + s) (2 ^ t' * u) = 2 ^ t' * affPhiPrefixNat p s u`
  have hpre_shift : ∀ t' s : ℕ,
      affPhiPrefixNat p (t' + s) (2 ^ t' * u) = 2 ^ t' * affPhiPrefixNat p s u := by
    intro t' s
    induction t' with
    | zero => simp
    | succ t' iht =>
      have hev : (2 ^ (t' + 1) * u) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hst : affCompStepNat p (2 ^ (t' + 1) * u) = 2 ^ t' * u := by
        unfold affCompStepNat; simp only [hev, ↓reduceIte]; rw [pow_succ', mul_assoc]; omega
      rw [show t' + 1 + s = (t' + s) + 1 by omega, affPhiPrefixNat]
      simp only [hev, ↓reduceIte, zero_add]
      rw [hst, iht, pow_succ']
      ring
  have hpre_n : affPhiPrefixNat p (t + r * (m + 1)) (mersenneOneOddNat r m t) = 2 ^ t := by
    change affPhiPrefixNat p (t + r * (m + 1)) (2 ^ t * u) = 2 ^ t
    rw [hpre_shift t (r * (m + 1)), hpre_u, mul_one]
  -- Exact `2`-adic identity using `mersenne_prime_affPhi_exact_a_adic_sphere`!
  have hPhi1 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 := by
    have hsp := (mersenne_prime_affPhi_exact_a_adic_sphere hr hp).1
    exact hsp
  have hPhi_n : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (mersenneOneOddNat r m t : ℤ_[2]) =
      -((2 ^ t * (2 ^ (r * (m + 1)) - p) : ℕ) : ℤ_[2]) := by
    have hu_unroll := affPhi_nat_unroll_b10 ha (t + r * (m + 1)) (mersenneOneOddNat r m t)
    rw [hiter_n, hpre_n, Nat.cast_one] at hu_unroll
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_unroll
    have hle : p ≤ 2 ^ (r * (m + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    have hcast_sub : ((2 ^ t * (2 ^ (r * (m + 1)) - p) : ℕ) : ℤ_[2]) =
        (2 : ℤ_[2]) ^ t * ((2 : ℤ_[2]) ^ (r * (m + 1)) - (p : ℤ_[2])) := by
      push_cast [Nat.cast_sub hle]
      ring
    rw [hcast_sub]
    push_cast at hmul
    rw [pow_add] at hmul
    linear_combination hmul + (2 : ℤ_[2]) ^ t * (2 : ℤ_[2]) ^ (r * (m + 1)) * hPhi1
  exact ⟨hmul_eq, hiter_n, hpre_n, ⟨t + r * (m + 1), hiter_n⟩, hPhi_n⟩

/-- **Automatic Order Laws for EVERY Mersenne Prime `p = 2^r - 1` (`[JE3A]`, ZERO Wieferich Hypothesis!)**:
For EVERY `r ≥ 2` with `p := 2^r - 1` prime and ALL `k ≥ 1`:
1. `orderOf (2 : ZMod p) = r`,
2. `orderOf ((2 ^ r : ℕ) : ZMod (p ^ k)) = p ^ (k - 1)`,
3. `orderOf (2 : ZMod (p ^ k)) = r * p ^ (k - 1)`! -/
theorem mersenne_prime_automatic_order_laws {r k : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hk : 1 ≤ k) :
    let p : ℕ := 2 ^ r - 1
    orderOf (2 : ZMod p) = r ∧
    orderOf (((2 ^ r : ℕ) : ZMod (p ^ k))) = p ^ (k - 1) ∧
    orderOf (2 : ZMod (p ^ k)) = r * p ^ (k - 1) := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b10 hr
  have h2r_eq : 2 ^ r = 1 + p * 1 := by omega
  -- Part 1: `orderOf (2 : ZMod p) = r`
  have hord_p : orderOf (2 : ZMod p) = r := by
    have hpow : (2 : ZMod p) ^ r = 1 := by
      have hmod : 2 ^ r ≡ 1 [MOD p] := by
        rw [h2r_eq, mul_one, Nat.ModEq, Nat.add_mod_right]
      have hc := (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
      simpa using hc
    have hdvd : orderOf (2 : ZMod p) ∣ r := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf (2 : ZMod p) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, by omega, hpow⟩)
    have hle : orderOf (2 : ZMod p) ≤ r := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : orderOf (2 : ZMod p) < r := lt_of_le_of_ne hle hne
    have hpow_d : (2 : ZMod p) ^ (orderOf (2 : ZMod p)) = 1 := pow_orderOf_eq_one _
    have hmod_d : 2 ^ (orderOf (2 : ZMod p)) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp [hpow_d]
    have hge1 : 1 ≤ 2 ^ (orderOf (2 : ZMod p)) := Nat.one_le_pow _ 2 (by decide)
    have hdvd_p : p ∣ (2 ^ (orderOf (2 : ZMod p)) - 1) := (Nat.modEq_iff_dvd' hge1).mp hmod_d.symm
    have hlt_p : 2 ^ (orderOf (2 : ZMod p)) - 1 < p := by
      have h := two_pow_lt_mersenne_b10 hr hlt
      omega
    have hpos_sub : 0 < 2 ^ (orderOf (2 : ZMod p)) - 1 := by
      have h2 : 2 ≤ 2 ^ (orderOf (2 : ZMod p)) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (orderOf (2 : ZMod p)) := Nat.pow_le_pow_right (by decide) hpos
      omega
    exact absurd (Nat.le_of_dvd hpos_sub hdvd_p) (by omega)
  -- Part 2: `orderOf ((2^r : ℕ) : ZMod (p^k)) = p^(k-1)` directly from `odd_prime_sylow_orderOf_b10`!
  have hnd1 : ¬ p ∣ 1 := by
    intro h; exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
  have hord_2r : orderOf (((2 ^ r : ℕ) : ZMod (p ^ k))) = p ^ (k - 1) := by
    rw [h2r_eq]
    exact odd_prime_sylow_orderOf_b10 hp hp3 hnd1 hk
  -- Part 3: `orderOf (2 : ZMod (p^k)) = r * p^(k-1)`
  have hord_2 : orderOf (2 : ZMod (p ^ k)) = r * p ^ (k - 1) := by
    have hpow : (2 : ZMod (p ^ k)) ^ (r * p ^ (k - 1)) = 1 := by
      rw [pow_mul]
      have hcast : ((2 : ZMod (p ^ k)) ^ r) = ((2 ^ r : ℕ) : ZMod (p ^ k)) := by push_cast; rfl
      rw [hcast, ← hord_2r]
      exact pow_orderOf_eq_one _
    have hdvd1 : orderOf (2 : ZMod (p ^ k)) ∣ r * p ^ (k - 1) := orderOf_dvd_of_pow_eq_one hpow
    -- Conversely, reducing mod `p` gives `r ∣ orderOf (2 : ZMod (p ^ k))`!
    set d : ℕ := orderOf (2 : ZMod (p ^ k))
    have hcast_d : (2 : ZMod p) ^ d = 1 := by
      have hpow_d : (2 : ZMod (p ^ k)) ^ d = 1 := pow_orderOf_eq_one _
      have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) hpow_d
      rw [map_pow, map_ofNat, map_one] at hmap
      exact hmap
    have hr_dvd_d : r ∣ d := by
      rw [← hord_p]; exact orderOf_dvd_of_pow_eq_one hcast_d
    rcases hr_dvd_d with ⟨q, hq⟩
    have h2r_q : (((2 ^ r : ℕ) : ZMod (p ^ k))) ^ q = 1 := by
      have hcast : (((2 ^ r : ℕ) : ZMod (p ^ k))) ^ q = (2 : ZMod (p ^ k)) ^ d := by
        rw [hq, pow_mul]; push_cast; rfl
      rw [hcast]; exact pow_orderOf_eq_one _
    have hpk1_dvd_q : p ^ (k - 1) ∣ q := by
      rw [← hord_2r]; exact orderOf_dvd_of_pow_eq_one h2r_q
    have hdvd2 : r * p ^ (k - 1) ∣ d := by
      rw [hq]; exact mul_dvd_mul_left r hpk1_dvd_q
    exact Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨hord_p, hord_2r, hord_2⟩

/-- **Exact Upper Subgroup Lock for EVERY Mersenne Prime `p = 2^r - 1` (`[JE3A]`)**:
For EVERY `n ∈ B_p(1)`, the unique rational `q` matching `Φ_p(n)` satisfies `-p · q ∈ ℤ` AND
its residue mod `p` is locked inside the multiplicative cyclic subgroup `⟨2⟩_p = {2^j : j < r}`
(exact fraction `r / (p - 1)` of the unit sphere `ℤ_[p]^×`)! -/
theorem mersenne_prime_upper_subgroup_lock {r : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) :
    let p : ℕ := 2 ^ r - 1
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ n : ℕ, affReachesOne p n →
      ∃! q : ℚ,
        (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        (∃ W : ℤ, -(p : ℚ) * q = (W : ℚ) ∧ ∃ j < r, (p : ℤ) ∣ (W - (2 : ℤ) ^ j)) ∧
        (∃ j < r, ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - ((2 ^ j : ℕ) : ℚ_[p])‖ < 1) := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b10 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b10 hr
  have hPhi1 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 :=
    (mersenne_prime_affPhi_exact_a_adic_sphere hr hp).1
  intro n ⟨m, hm⟩
  set M : ℕ := affPhiPrefixNat p m n
  set W : ℤ := (2 : ℤ) ^ m - (p : ℤ) * (M : ℤ)
  set q : ℚ := -(W : ℚ) / (p : ℚ)
  have hp_ne_Q : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne_Q2 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_Phi : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(W : ℤ_[2]) := by
    have hu := affPhi_nat_unroll_b10 ha m n
    rw [hm, Nat.cast_one] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu
    dsimp only [W, M]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ m * hPhi1
  have hq_Q2 : (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hp_Phi
    simp only [PadicInt.coe_mul, PadicInt.coe_neg] at hZ
    dsimp only [q]; push_cast at hZ ⊢
    rw [div_eq_iff hp_ne_Q2]
    linear_combination -hZ
  have hneg_pq : -(p : ℚ) * q = (W : ℚ) := by
    dsimp only [q]; field_simp [hp_ne_Q]
  -- `j := m % r < r` satisfies `p ∣ (W - 2 ^ j)` because `2 ^ r ≡ 1 (mod p)`!
  set j : ℕ := m % r
  have hj_lt : j < r := Nat.mod_lt m (by omega)
  have hp_dvd_W : (p : ℤ) ∣ (W - (2 : ℤ) ^ j) := by
    have hm_split : m = j + r * (m / r) := by
      dsimp only [j]; linarith [Nat.mod_add_div m r]
    have hd_nat : p ∣ (2 ^ (r * (m / r)) - 1) := mersenne_dvd_two_pow_mul_sub_one_b10 r (m / r)
    have hd_int : (p : ℤ) ∣ ((2 : ℤ) ^ (r * (m / r)) - 1) := by
      have hge := Nat.one_le_pow (r * (m / r)) 2 (by decide)
      have hcast : ((2 ^ (r * (m / r)) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (r * (m / r)) - 1 := by
        rw [Nat.cast_sub hge]; push_cast; rfl
      rw [← hcast]; exact_mod_cast hd_nat
    have hrew : W - (2 : ℤ) ^ j =
        (2 : ℤ) ^ j * ((2 : ℤ) ^ (r * (m / r)) - 1) - (p : ℤ) * (M : ℤ) := by
      dsimp only [W]
      conv_lhs => rw [hm_split, pow_add]
      ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hd_int _) (dvd_mul_right _ _)
  have hnorm_lt : ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - ((2 ^ j : ℕ) : ℚ_[p])‖ < 1 := by
    have hcast_eq : -(p : ℚ_[p]) * (q : ℚ_[p]) = (W : ℚ_[p]) := by
      have h := congrArg (Rat.cast : ℚ → ℚ_[p]) hneg_pq
      simpa using h
    rw [hcast_eq]
    have hrew : (W : ℚ_[p]) - ((2 ^ j : ℕ) : ℚ_[p]) = ((W - (2 : ℤ) ^ j : ℤ) : ℚ_[p]) := by
      push_cast; rfl
    rw [hrew, ← PadicInt.norm_intCast_eq_padic_norm (p := p), PadicInt.norm_int_lt_one_iff_dvd]
    exact hp_dvd_W
  refine ⟨q, ⟨hq_Q2, ⟨W, hneg_pq, j, hj_lt, hp_dvd_W⟩, ⟨j, hj_lt, hnorm_lt⟩⟩, ?_⟩
  intro q' ⟨hq'_Q2, _⟩
  exact Rat.cast_injective (α := ℚ_[2]) (hq'_Q2.trans hq_Q2.symm)

/-- **Universal All-Mersenne-Prime Exact `2`-Parameter `p`-Adic Graph Bijection & Sphere-Fraction Law (`[JE3A]`++)**:
For EVERY `r ≥ 2` with `p := 2^r - 1` prime and ALL `k ≥ 1`:
1. Every `(m, t)` in `mersenneOneOddNat r m t` lies in `B_p(1)` with exact `2`-adic value
   `(p : ℤ_[2]) * Φ_p(n_p(m, t)) = -(2^t * (2^{r(m+1)} - p))`,
2. `mersenneGraphMapMod r k` is **INJECTIVE** on `Fin (p^k) × Fin (r * p^{k-1})` and has **EXACT RANGE**
   `{(X, Z) ∈ ZMod (p^k) × ZMod (p^k) | mersenneSubgroupPred r k Z}`,
3. The subgroup `H_{p, k} := {Z ∈ ZMod (p^k) | mersenneSubgroupPred r k Z}` has exact cardinality
   `r * p^(k - 1)` and exact sphere fraction **`r / (p - 1)`** inside `(ZMod (p^k))ˣ`! -/
theorem mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction {r k : ℕ}
    (hr : 2 ≤ r) (hp : Nat.Prime (2 ^ r - 1)) (hk : 1 ≤ k) :
    let p : ℕ := 2 ^ r - 1
    let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    (∀ m t : ℕ,
      affReachesOne p (mersenneOneOddNat r m t) ∧
      (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (mersenneOneOddNat r m t : ℤ_[2]) =
        -((2 ^ t * (2 ^ (r * (m + 1)) - p) : ℕ) : ℤ_[2])) ∧
    Function.Injective (mersenneGraphMapMod r k) ∧
    (∀ pair : ZMod (p ^ k) × ZMod (p ^ k),
      (∃ x, mersenneGraphMapMod r k x = pair) ↔ mersenneSubgroupPred r k pair.2) ∧
    ((Finset.univ : Finset (ZMod (p ^ k))).filter (mersenneSubgroupPred r k)).card = r * p ^ (k - 1) ∧
    (((Finset.univ : Finset (ZMod (p ^ k))).filter (mersenneSubgroupPred r k)).card : ℚ) /
        (((p - 1) * p ^ (k - 1) : ℕ) : ℚ) = (r : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b10 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b10 hr
  -- Part 1: Every `(m, t)` lies in `B_p(1)` with exact `Φ_p` formula!
  have hmem : ∀ m t : ℕ,
      affReachesOne p (mersenneOneOddNat r m t) ∧
      (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (mersenneOneOddNat r m t : ℤ_[2]) =
        -((2 ^ t * (2 ^ (r * (m + 1)) - p) : ℕ) : ℤ_[2]) := fun m t =>
    let hs := mersenneOneOddNat_spec_b10 hr hp m t
    ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  -- Key coprimality units in `ZMod (p^k)` and `ZMod (p^(k+1))`:
  have hcop2 : Nat.Coprime 2 p := by
    have hodd : p % 2 = 1 := by rcases ha with ⟨q, hq⟩; omega
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop_pm1 : Nat.Coprime (p - 1) p := by
    have h1 : Nat.Coprime (p - 1) ((p - 1) + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [show p - 1 + 1 = p by omega] at h1
  have hu_pm1 : IsUnit ((p - 1 : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime (p - 1) (p ^ k)).mpr (hcop_pm1.pow_right k)
  have hu_2k : IsUnit (2 : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (hcop2.pow_right k)
  have hu_2r_k1 : IsUnit (((2 ^ r : ℕ) : ZMod (p ^ (k + 1)))) :=
    (ZMod.isUnit_iff_coprime (2 ^ r) (p ^ (k + 1))).mpr ((hcop2.pow_left r).pow_right (k + 1))
  -- Exact order laws at `k` and `k + 1`!
  have hord_2k : orderOf (2 : ZMod (p ^ k)) = r * p ^ (k - 1) :=
    (mersenne_prime_automatic_order_laws hr hp hk).2.2
  have hord_2rk1 : orderOf (((2 ^ r : ℕ) : ZMod (p ^ (k + 1)))) = p ^ k := by
    simpa [Nat.add_sub_cancel] using (mersenne_prime_automatic_order_laws hr hp (by omega : 1 ≤ k + 1)).2.1
  -- Helper: exact linear relation `p * n_p(m, t) = Z_p(m, t) + (p - 1) * 2^t` in `ℕ`!
  have hlin_nat : ∀ m t : ℕ,
      p * mersenneOneOddNat r m t = 2 ^ t * (2 ^ (r * (m + 1)) - p) + (p - 1) * 2 ^ t := by
    intro m t
    have hmul := (mersenneOneOddNat_spec_b10 hr hp m t).1
    have hle : p ≤ 2 ^ (r * (m + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    rw [hmul]
    zify [hle, (by omega : 1 ≤ 2 ^ (r * (m + 1))), (by omega : 1 ≤ p)]
    ring
  -- Part 2: Injectivity of `mersenneGraphMapMod r k`!
  have hinj : Function.Injective (mersenneGraphMapMod r k) := by
    intro ⟨⟨m1, hm1⟩, ⟨t1, ht1⟩⟩ ⟨⟨m2, hm2⟩, ⟨t2, ht2⟩⟩ heq
    have h1 : (mersenneOneOddNat r m1 t1 : ZMod (p ^ k)) = (mersenneOneOddNat r m2 t2 : ZMod (p ^ k)) :=
      congrArg Prod.fst heq
    have h2 : ((2 ^ t1 * (2 ^ (r * (m1 + 1)) - p) : ℕ) : ZMod (p ^ k)) =
        ((2 ^ t2 * (2 ^ (r * (m2 + 1)) - p) : ℕ) : ZMod (p ^ k)) :=
      congrArg Prod.snd heq
    -- Step A: `t1 = t2` from `(p - 1) * 2^t1 = (p - 1) * 2^t2` in `ZMod (p ^ k)`!
    have ht_eq : t1 = t2 := by
      have hrel1 := congrArg (Nat.cast : ℕ → ZMod (p ^ k)) (hlin_nat m1 t1)
      have hrel2 := congrArg (Nat.cast : ℕ → ZMod (p ^ k)) (hlin_nat m2 t2)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hrel1 hrel2
      have hpm1_eq : ((p - 1 : ℕ) : ZMod (p ^ k)) * (2 : ZMod (p ^ k)) ^ t1 =
          ((p - 1 : ℕ) : ZMod (p ^ k)) * (2 : ZMod (p ^ k)) ^ t2 := by
        have hLHS : (p : ZMod (p ^ k)) * (mersenneOneOddNat r m1 t1 : ZMod (p ^ k)) =
            (p : ZMod (p ^ k)) * (mersenneOneOddNat r m2 t2 : ZMod (p ^ k)) := by rw [h1]
        rw [hrel1, hrel2] at hLHS
        have h2' : (2 : ZMod (p ^ k)) ^ t1 * ((2 ^ (r * (m1 + 1)) - p : ℕ) : ZMod (p ^ k)) =
            (2 : ZMod (p ^ k)) ^ t2 * ((2 ^ (r * (m2 + 1)) - p : ℕ) : ZMod (p ^ k)) := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2
        linear_combination hLHS - h2'
      have h2t_eq : (2 : ZMod (p ^ k)) ^ t1 = (2 : ZMod (p ^ k)) ^ t2 :=
        hu_pm1.mul_left_cancel hpm1_eq
      rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
      · exfalso
        have hpow_diff : (2 : ZMod (p ^ k)) ^ (t2 - t1) = 1 := by
          apply (hu_2k.pow t1).mul_left_cancel
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), h2t_eq]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow_diff
        rw [hord_2k] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        dsimp only [p] at hle; omega
      · exact heqt
      · exfalso
        have hpow_diff : (2 : ZMod (p ^ k)) ^ (t1 - t2) = 1 := by
          apply (hu_2k.pow t2).mul_left_cancel
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), h2t_eq]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow_diff
        rw [hord_2k] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        dsimp only [p] at hle; omega
    subst ht_eq
    -- Step B: `m1 = m2` by cancelling `2^t1` mod `p^k` and multiplying by `p` to lift to `ZMod (p^(k+1))`!
    have hm_eq : m1 = m2 := by
      have hu_eq : (((2 ^ (r * (m1 + 1)) - 1) / p : ℕ) : ZMod (p ^ k)) =
          (((2 ^ (r * (m2 + 1)) - 1) / p : ℕ) : ZMod (p ^ k)) := by
        apply (hu_2k.pow t1).mul_left_cancel
        simpa [mersenneOneOddNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
      have hmod_u : ((2 ^ (r * (m1 + 1)) - 1) / p) ≡ ((2 ^ (r * (m2 + 1)) - 1) / p) [MOD p ^ k] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hu_eq
      have hmod_pu : p * ((2 ^ (r * (m1 + 1)) - 1) / p) ≡ p * ((2 ^ (r * (m2 + 1)) - 1) / p) [MOD p ^ (k + 1)] := by
        rw [pow_succ']
        exact hmod_u.mul_left' p
      rw [Nat.mul_div_cancel' (mersenne_dvd_two_pow_mul_sub_one_b10 r (m1 + 1)),
          Nat.mul_div_cancel' (mersenne_dvd_two_pow_mul_sub_one_b10 r (m2 + 1))] at hmod_pu
      have hmod_pow : 2 ^ (r * (m1 + 1)) ≡ 2 ^ (r * (m2 + 1)) [MOD p ^ (k + 1)] := by
        have h1ge := Nat.one_le_pow (r * (m1 + 1)) 2 (by decide)
        have h2ge := Nat.one_le_pow (r * (m2 + 1)) 2 (by decide)
        have hadd := hmod_pu.add_right 1
        rwa [Nat.sub_add_cancel h1ge, Nat.sub_add_cancel h2ge] at hadd
      have hcast_k1 : (((2 ^ r : ℕ) : ZMod (p ^ (k + 1))) ^ (m1 + 1)) =
          (((2 ^ r : ℕ) : ZMod (p ^ (k + 1))) ^ (m2 + 1)) := by
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_pow
        simpa only [pow_mul, Nat.cast_pow] using hc
      have h2r_eq : (((2 ^ r : ℕ) : ZMod (p ^ (k + 1))) ^ m1) =
          (((2 ^ r : ℕ) : ZMod (p ^ (k + 1))) ^ m2) := by
        apply hu_2r_k1.mul_right_cancel
        simpa [pow_succ] using hcast_k1
      rcases lt_trichotomy m1 m2 with hlt | heqm | hgt
      · exfalso
        have hpow_diff : (((2 ^ r : ℕ) : ZMod (p ^ (k + 1))) ^ (m2 - m1)) = 1 := by
          apply (hu_2r_k1.pow m1).mul_left_cancel
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), h2r_eq]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow_diff
        rw [hord_2rk1] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        dsimp only [p] at hle; omega
      · exact heqm
      · exfalso
        have hpow_diff : (((2 ^ r : ℕ) : ZMod (p ^ (k + 1))) ^ (m1 - m2)) = 1 := by
          apply (hu_2r_k1.pow m2).mul_left_cancel
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), h2r_eq]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow_diff
        rw [hord_2rk1] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        dsimp only [p] at hle; omega
    subst hm_eq
    rfl
  -- Part 3: Exact cardinality of `H := univ.filter (mersenneSubgroupPred r k)`!
  set H : Finset (ZMod (p ^ k)) :=
    (Finset.univ : Finset (ZMod (p ^ k))).filter (mersenneSubgroupPred r k)
  have hH_card : H.card = r * p ^ (k - 1) := by
    have hpk_split : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    set f : ℕ × ℕ → ZMod (p ^ k) := fun qj => ((qj.1 * p + 2 ^ qj.2 : ℕ) : ZMod (p ^ k))
    have hH_eq : H = ((Finset.range (p ^ (k - 1))) ×ˢ (Finset.range r)).image f := by
      ext z
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, mersenneSubgroupPred]
      constructor
      · rintro ⟨j, hj_lt, hz_mod⟩
        refine ⟨(z.val / p, j), ⟨?_, hj_lt⟩, ?_⟩
        · have hz_lt : z.val < p ^ (k - 1) * p := by
            rw [← hpk_split]; exact z.val_lt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · dsimp only [f]
          have hrecon : z.val / p * p + 2 ^ j = z.val := by
            rw [← hz_mod, mul_comm]; exact Nat.div_add_mod z.val p
          rw [hrecon, ZMod.natCast_zmod_val]
      · rintro ⟨⟨q, j⟩, ⟨hq_lt, hj_lt⟩, rfl⟩
        dsimp only [f]
        have hlt_pk : q * p + 2 ^ j < p ^ k := by
          have h2j : 2 ^ j < p := two_pow_lt_mersenne_b10 hr hj_lt
          rw [hpk_split]
          have h1 : (q + 1) * p ≤ p ^ (k - 1) * p := Nat.mul_le_mul_right p hq_lt
          linarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pk]
        refine ⟨j, hj_lt, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr hj_lt)]
    have hf_inj : Set.InjOn f (((Finset.range (p ^ (k - 1))) ×ˢ (Finset.range r) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨q1, j1⟩ h1 ⟨q2, j2⟩ h2 hfeq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have hlt1 : q1 * p + 2 ^ j1 < p ^ k := by
        have h2j := two_pow_lt_mersenne_b10 hr h1.2
        rw [hpk_split]; have := Nat.mul_le_mul_right p h1.1; linarith
      have hlt2 : q2 * p + 2 ^ j2 < p ^ k := by
        have h2j := two_pow_lt_mersenne_b10 hr h2.2
        rw [hpk_split]; have := Nat.mul_le_mul_right p h2.1; linarith
      have hval := congrArg ZMod.val hfeq
      dsimp only [f] at hval
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      have hmod := congrArg (· % p) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr h1.2),
          Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr h2.2)] at hmod
      have hj_eq : j1 = j2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hmod
      subst hj_eq
      have hq_eq : q1 = q2 := by
        have hqp : q1 * p = q2 * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp.pos hqp
      subst hq_eq; rfl
    rw [hH_eq, Finset.card_image_of_injOn hf_inj, Finset.card_product,
        Finset.card_range, Finset.card_range, mul_comm]
  -- Part 4: Every image of `mersenneGraphMapMod r k` lies in `univ ×ˢ H`, so pigeonhole gives EXACT equality!
  have hmaps : ∀ x, (mersenneGraphMapMod r k x).2 ∈ H := by
    intro ⟨⟨m, hm⟩, ⟨t, ht⟩⟩
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, mersenneSubgroupPred, mersenneGraphMapMod]
    set j : ℕ := t % r
    refine ⟨j, Nat.mod_lt t (by omega), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    -- Show `(2^t * (2^{r(m+1)} - p)) % p = 2 ^ j`!
    have hle : p ≤ 2 ^ (r * (m + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    have hmod1 : (2 ^ (r * (m + 1)) - p) % p = 1 := by
      have hd := mersenne_dvd_two_pow_mul_sub_one_b10 r (m + 1)
      rcases hd with ⟨q, hq⟩
      have hge := Nat.one_le_pow (r * (m + 1)) 2 (by decide)
      have hrew : 2 ^ (r * (m + 1)) - p = p * (q - 1) + 1 := by
        have hq1 : 1 ≤ q := by
          by_contra hq0; push Not at hq0
          have hq0' : q = 0 := by omega
          rw [hq0', mul_zero] at hq
          have : 4 ≤ 2 ^ (r * (m + 1)) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
          omega
        zify [hle, hge, hq1] at hq ⊢
        linarith
      rw [hrew, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : 2 ^ t % p = 2 ^ j := by
      have ht_split : t = j + r * (t / r) := by dsimp only [j]; linarith [Nat.mod_add_div t r]
      have hd := mersenne_dvd_two_pow_mul_sub_one_b10 r (t / r)
      rcases hd with ⟨q, hq⟩
      have hge := Nat.one_le_pow (r * (t / r)) 2 (by decide)
      have h2eq : 2 ^ (r * (t / r)) = p * q + 1 := by dsimp only [p] at hq ⊢; omega
      rw [ht_split, pow_add, h2eq, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ j) p, mul_assoc,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr (Nat.mod_lt t (by omega)))]
    rw [Nat.mul_mod, hmod1, hmod2, mul_one,
        Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr (Nat.mod_lt t (by omega)))]
  have himg_eq : Finset.univ.image (mersenneGraphMapMod r k) = (Finset.univ : Finset (ZMod (p ^ k))) ×ˢ H := by
    apply Finset.eq_of_subset_of_card_le
    · intro pair hpair
      rcases Finset.mem_image.mp hpair with ⟨x, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmaps x⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Finset.card_product, Finset.card_univ,
          ZMod.card (p ^ k), hH_card]
  have hrange : ∀ pair : ZMod (p ^ k) × ZMod (p ^ k),
      (∃ x, mersenneGraphMapMod r k x = pair) ↔ mersenneSubgroupPred r k pair.2 := by
    intro pair
    have hiff : (∃ x, mersenneGraphMapMod r k x = pair) ↔ pair ∈ Finset.univ.image (mersenneGraphMapMod r k) := by
      simp [Finset.mem_image]
    rw [hiff, himg_eq, Finset.mem_product]
    simp [H]
  -- Part 5: Exact sphere fraction `r / (p - 1)`!
  have hfrac : (H.card : ℚ) / (((p - 1) * p ^ (k - 1) : ℕ) : ℚ) = (r : ℚ) / ((p - 1 : ℕ) : ℚ) := by
    rw [hH_card]
    have hpk1_ne : ((p ^ (k - 1) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast pow_ne_zero (k - 1) hp.ne_zero
    have hpm1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
    push_cast
    field_simp [hpk1_ne, hpm1_ne]
  exact ⟨hmem, hinj, hrange, hH_card, hfrac⟩

/-- **Uniqueness of `3x + 1` as the ONLY Full-Sphere Mersenne Map (`[JE3A]`)**:
1. `∀ r ≥ 2, (r = 2 ^ r - 2 ↔ r = 2)` (and `r < 2 ^ r - 2` for ALL `r ≥ 3`!),
2. Exact sphere fractions for the first four Mersenne primes:
   `p = 3` (`r = 2`): `1` (`100%` FULL SPHERE),
   `p = 7` (`r = 3`): `1 / 2` (`50%` half-sphere `QR_7`),
   `p = 31` (`r = 5`): `1 / 6`,
   `p = 127` (`r = 7`): `1 / 18`! -/
theorem mersenne_full_sphere_unique_to_three :
    (∀ r : ℕ, 2 ≤ r → (r = 2 ^ r - 2 ↔ r = 2)) ∧
    (∀ r : ℕ, 3 ≤ r → r < 2 ^ r - 2) ∧
    ((2 : ℚ) / ((2 ^ 2 - 2 : ℕ) : ℚ) = 1) ∧
    ((3 : ℚ) / ((2 ^ 3 - 2 : ℕ) : ℚ) = 1 / 2) ∧
    ((5 : ℚ) / ((2 ^ 5 - 2 : ℕ) : ℚ) = 1 / 6) ∧
    ((7 : ℚ) / ((2 ^ 7 - 2 : ℕ) : ℚ) = 1 / 18) := by
  have hlt3 : ∀ r : ℕ, 3 ≤ r → r < 2 ^ r - 2 := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr3 : r = 2
      · subst hr3; decide
      · have h := ih (by omega)
        rw [pow_succ']
        omega
  refine ⟨?_, hlt3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro r hr
  constructor
  · intro heq
    by_contra hne
    have hlt := hlt3 r (by omega)
    omega
  · rintro rfl; decide

end UniversalMersenneGraphBijection

/-!
## §2. Universal Prefix Pullback Engine & Complete Joint `(2, p)`-Adic Graph Density for ALL Mersenne Primes (`[JE3B]`++)
-/

section UniversalPrefixPullbackAndJointTwoPAdicDensity

/-- Odd-step count along the first `k` compressed steps of `affCompStepNat a` starting at `n`. -/
def affOddCountPrefixNat (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + affOddCountPrefixNat a k (affCompStepNat a n)

/-- Affine trajectory constant `C(a, k, n) ∈ ℕ` satisfying `2^k * T_a^k(n) = a^d * n + C`. -/
def affConstPrefixNat (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      (if n % 2 = 0 then 0 else a ^ affOddCountPrefixNat a k (affCompStepNat a n)) +
        2 * affConstPrefixNat a k (affCompStepNat a n)

private theorem affPrefix_affine_eq_b10 {a : ℕ} (ha_odd : a % 2 = 1) (k n : ℕ) :
    2 ^ k * (affCompStepNat a)^[k] n =
      a ^ (affOddCountPrefixNat a k n) * n + affConstPrefixNat a k n := by
  induction k generalizing n with
  | zero => simp [affOddCountPrefixNat, affConstPrefixNat]
  | succ k ih =>
    rw [Function.iterate_succ_apply, affOddCountPrefixNat, affConstPrefixNat]
    have hih := ih (affCompStepNat a n)
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hstep : 2 * affCompStepNat a n = n := by
        unfold affCompStepNat; simp only [hev, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * (affCompStepNat a)^[k] (affCompStepNat a n)
          = 2 * (2 ^ k * (affCompStepNat a)^[k] (affCompStepNat a n)) := by rw [pow_succ']; ring
        _ = 2 * (a ^ affOddCountPrefixNat a k (affCompStepNat a n) * affCompStepNat a n +
              affConstPrefixNat a k (affCompStepNat a n)) := by rw [hih]
        _ = a ^ affOddCountPrefixNat a k (affCompStepNat a n) * (2 * affCompStepNat a n) +
              2 * affConstPrefixNat a k (affCompStepNat a n) := by ring
        _ = a ^ affOddCountPrefixNat a k (affCompStepNat a n) * n +
              2 * affConstPrefixNat a k (affCompStepNat a n) := by rw [hstep]
    · simp only [hev, ↓reduceIte]
      have hstep : 2 * affCompStepNat a n = a * n + 1 := by
        unfold affCompStepNat; simp only [hev, ↓reduceIte]
        have hn1 : n % 2 = 1 := by omega
        have hmul : (a * n) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hn1]
        omega
      calc 2 ^ (k + 1) * (affCompStepNat a)^[k] (affCompStepNat a n)
          = 2 * (2 ^ k * (affCompStepNat a)^[k] (affCompStepNat a n)) := by rw [pow_succ']; ring
        _ = 2 * (a ^ affOddCountPrefixNat a k (affCompStepNat a n) * affCompStepNat a n +
              affConstPrefixNat a k (affCompStepNat a n)) := by rw [hih]
        _ = a ^ affOddCountPrefixNat a k (affCompStepNat a n) * (2 * affCompStepNat a n) +
              2 * affConstPrefixNat a k (affCompStepNat a n) := by ring
        _ = a ^ affOddCountPrefixNat a k (affCompStepNat a n) * (a * n + 1) +
              2 * affConstPrefixNat a k (affCompStepNat a n) := by rw [hstep]
        _ = a ^ (1 + affOddCountPrefixNat a k (affCompStepNat a n)) * n +
              (a ^ affOddCountPrefixNat a k (affCompStepNat a n) +
                2 * affConstPrefixNat a k (affCompStepNat a n)) := by
            rw [add_comm 1, pow_succ]; ring

private theorem affPrefix_congr_mod_two_pow_b10 {a : ℕ} (ha_odd : a % 2 = 1) (k n1 n2 : ℕ)
    (hmod : n1 % 2 ^ k = n2 % 2 ^ k) :
    affOddCountPrefixNat a k n1 = affOddCountPrefixNat a k n2 ∧
    affConstPrefixNat a k n1 = affConstPrefixNat a k n2 ∧
    affPhiPrefixNat a k n1 = affPhiPrefixNat a k n2 := by
  induction k generalizing n1 n2 with
  | zero => simp [affOddCountPrefixNat, affConstPrefixNat, affPhiPrefixNat]
  | succ k ih =>
    have h2dvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    have hpar : n1 % 2 = n2 % 2 := by
      rw [← Nat.mod_mod_of_dvd n1 h2dvd, ← Nat.mod_mod_of_dvd n2 h2dvd, hmod]
    have hstep_mod : affCompStepNat a n1 % 2 ^ k = affCompStepNat a n2 % 2 ^ k := by
      by_cases hev : n1 % 2 = 0
      · have hev2 : n2 % 2 = 0 := by omega
        unfold affCompStepNat; simp only [hev, hev2, ↓reduceIte]
        have h1 : n1 = 2 * (n1 / 2) := by omega
        have h2 : n2 = 2 * (n2 / 2) := by omega
        have hmod' : (2 * (n1 / 2)) % (2 * 2 ^ k) = (2 * (n2 / 2)) % (2 * 2 ^ k) := by
          simpa [← h1, ← h2, pow_succ'] using hmod
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod'
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmod'
      · have hev2 : n2 % 2 ≠ 0 := by omega
        unfold affCompStepNat; simp only [hev, hev2, ↓reduceIte]
        have h1 : 2 * ((a * n1 + 1) / 2) = a * n1 + 1 := by
          have hm : (a * n1) % 2 = 1 := by rw [Nat.mul_mod, ha_odd]; omega
          omega
        have h2 : 2 * ((a * n2 + 1) / 2) = a * n2 + 1 := by
          have hm : (a * n2) % 2 = 1 := by rw [Nat.mul_mod, ha_odd]; omega
          omega
        have hmod_an : (a * n1 + 1) % (2 * 2 ^ k) = (a * n2 + 1) % (2 * 2 ^ k) := by
          have hmod_eq : n1 ≡ n2 [MOD 2 * 2 ^ k] := by
            rw [Nat.ModEq]; simpa [pow_succ'] using hmod
          exact (hmod_eq.mul_left a).add_right 1
        rw [← h1, ← h2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod_an
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmod_an
    obtain ⟨hd, hC, hM⟩ := ih (affCompStepNat a n1) (affCompStepNat a n2) hstep_mod
    simp only [affOddCountPrefixNat, affConstPrefixNat, affPhiPrefixNat, hpar, hd, hC, hM, and_self]

/-- **Universal `k`-Step Forward-Prefix Pullback Law (`[JE3B–C]`)**:
For ANY odd `a` and ANY `k, x_2, y : ℕ`, if `C := affConstPrefixNat a k x_2 < 2^k * y` and
`a ^ d ∣ (2^k * y - C)` (where `d := affOddCountPrefixNat a k x_2`), then
`n := (2^k * y - C) / a ^ d` satisfies:
1. `0 < n`,
2. `n % 2 ^ k = x_2 % 2 ^ k`,
3. `(affCompStepNat a)^[k] n = y`, AND
4. `affPhiPrefixNat a k n = affPhiPrefixNat a k x_2`! -/
theorem affPrefix_pullback_law {a : ℕ} (ha_odd : a % 2 = 1) (k x2 y : ℕ)
    (hlt : affConstPrefixNat a k x2 < 2 ^ k * y)
    (hdvd : a ^ affOddCountPrefixNat a k x2 ∣ (2 ^ k * y - affConstPrefixNat a k x2)) :
    let d : ℕ := affOddCountPrefixNat a k x2
    let C : ℕ := affConstPrefixNat a k x2
    let n : ℕ := (2 ^ k * y - C) / a ^ d
    0 < n ∧
    n % 2 ^ k = x2 % 2 ^ k ∧
    (affCompStepNat a)^[k] n = y ∧
    affPhiPrefixNat a k n = affPhiPrefixNat a k x2 := by
  dsimp only
  set d : ℕ := affOddCountPrefixNat a k x2
  set C : ℕ := affConstPrefixNat a k x2
  set n : ℕ := (2 ^ k * y - C) / a ^ d
  have ha_pos : 0 < a := by omega
  have had_pos : 0 < a ^ d := Nat.pow_pos ha_pos
  have hmul_eq : a ^ d * n = 2 ^ k * y - C := Nat.mul_div_cancel' hdvd
  have haff_n : a ^ d * n + C = 2 ^ k * y := by omega
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0, mul_zero] at hmul_eq
    omega
  -- Prove `n % 2^k = x2 % 2^k` by comparing `a^d * n + C ≡ 0 ≡ a^d * x2 + C (mod 2^k)`!
  have hn_mod2 : n % 2 ^ k = x2 % 2 ^ k := by
    have haff_x2 := affPrefix_affine_eq_b10 ha_odd k x2
    have hcop : Nat.Coprime (a ^ d) (2 ^ k) :=
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm.pow_left d).pow_right k
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hu : IsUnit ((a ^ d : ℕ) : ZMod (2 ^ k)) :=
      (ZMod.isUnit_iff_coprime (a ^ d) (2 ^ k)).mpr hcop
    have hZ_n : ((a ^ d : ℕ) : ZMod (2 ^ k)) * (n : ZMod (2 ^ k)) + (C : ZMod (2 ^ k)) = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod (2 ^ k)) haff_n
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul] at hc
      exact hc
    have hZ_x2 : ((a ^ d : ℕ) : ZMod (2 ^ k)) * (x2 : ZMod (2 ^ k)) + (C : ZMod (2 ^ k)) = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod (2 ^ k)) haff_x2.symm
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul] at hc
      exact hc
    have hZ_eq : (n : ZMod (2 ^ k)) = (x2 : ZMod (2 ^ k)) := by
      apply hu.mul_left_cancel
      linear_combination hZ_n - hZ_x2
    exact (ZMod.natCast_eq_natCast_iff n x2 (2 ^ k)).mp hZ_eq
  -- By `affPrefix_congr_mod_two_pow_b10`, `n` has the EXACT SAME `(d, C, M)` prefix as `x2`!
  obtain ⟨hd_eq, hC_eq, hM_eq⟩ := affPrefix_congr_mod_two_pow_b10 ha_odd k n x2 hn_mod2
  have hiter_eq : (affCompStepNat a)^[k] n = y := by
    have haff := affPrefix_affine_eq_b10 ha_odd k n
    rw [hd_eq, hC_eq] at haff
    have h2k_eq : 2 ^ k * (affCompStepNat a)^[k] n = 2 ^ k * y := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h2k_eq
  exact ⟨hn_pos, hn_mod2, hiter_eq, hM_eq⟩

/-- **Universal All-Mersenne-Prime Complete Joint `(2, p)`-Adic Graph Density Theorem (`[JE3A–B]`++)**:
For EVERY `r ≥ 2` with `p := 2^r - 1` prime (`3, 7, 31, 127, ...`), EVERY
`(z_2, z_p, w_p) ∈ ℤ_[2] × ℤ_[p] × ℤ_[p]` with `∃ j < r, ‖w_p - 2^j‖ < 1`
(the exact `r / (p - 1)`-fraction subgroup `H_p ⊆ ℤ_[p]^×`!), and EVERY `ε > 0`:
there exist `n : ℕ` (`0 < n`, `affReachesOne p n`) and `q : ℚ` with
`(q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha hb1 (n : ℤ_[2]) : ℚ_[2])` such that simultaneously:
1. **`‖(n : ℤ_[2]) - z_2‖ < ε`**,
2. **`‖(n : ℤ_[p]) - z_p‖ < ε`**, AND
3. **`‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (w_p : ℚ_[p])‖ < ε`**! -/
theorem mersenne_prime_joint_two_p_adic_graph_density {r : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) :
    let p : ℕ := 2 ^ r - 1
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ (z2 : ℤ_[2]) (zp wp : ℤ_[p]),
      (∃ j < r, ‖wp - ((2 ^ j : ℕ) : ℤ_[p])‖ < 1) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne p n ∧
          (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          ‖(n : ℤ_[p]) - zp‖ < ε ∧
          ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b10 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b10 hr
  have ha_odd : p % 2 = 1 := by rcases ha with ⟨q, hq⟩; omega
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  intro z2 zp wp ⟨jw, hjw_lt, hwp_ball⟩ ε hε
  -- Step 1: Choose precisions `a ≥ 1` (`(1/2)^a < ε`) and `k ≥ 1` (`(1/p)^k < ε`)!
  obtain ⟨a0, ha0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set a : ℕ := max a0 1
  have ha1 : 1 ≤ a := le_max_right a0 1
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
  -- Step 2: Extract `X2 := z2.appr a`, `Xp := zp.appr k`, `Wp := wp.appr k`, and prefix `(d, C, M)`!
  set X2 : ℕ := z2.appr a
  set Xp : ℕ := zp.appr k
  set Wp : ℕ := wp.appr k
  set d : ℕ := affOddCountPrefixNat p a X2
  set C : ℕ := affConstPrefixNat p a X2
  set M : ℕ := affPhiPrefixNat p a X2
  set L : ℕ := k + d
  have hL1 : 1 ≤ L := by omega
  have : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  have : NeZero (p ^ (L + 1)) := ⟨pow_ne_zero (L + 1) hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Step 3: Build target pair `(Xy, Zy) ∈ ZMod (p^L) × ZMod (p^L)` and verify `mersenneSubgroupPred r L Zy`!
  have hu2a_is : IsUnit ((2 ^ a : ℕ) : ZMod (p ^ L)) :=
    (ZMod.isUnit_iff_coprime (2 ^ a) (p ^ L)).mpr ((hcop2p.pow_left a).pow_right L)
  rcases hu2a_is with ⟨u2a, hu2a⟩
  set Xy : ZMod (p ^ L) := ((C + p ^ d * Xp : ℕ) : ZMod (p ^ L)) * ((u2a⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  set Zy : ZMod (p ^ L) := ((Wp + p * M : ℕ) : ZMod (p ^ L)) * ((u2a⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  have h2a_Xy : ((2 ^ a : ℕ) : ZMod (p ^ L)) * Xy = ((C + p ^ d * Xp : ℕ) : ZMod (p ^ L)) := by
    dsimp only [Xy]; rw [← hu2a, mul_left_comm, Units.mul_inv, mul_one]
  have h2a_Zy : ((2 ^ a : ℕ) : ZMod (p ^ L)) * Zy = ((Wp + p * M : ℕ) : ZMod (p ^ L)) := by
    dsimp only [Zy]; rw [← hu2a, mul_left_comm, Units.mul_inv, mul_one]
  -- Prove `Wp ≡ 2^jw (mod p)` from `‖wp - 2^jw‖ < 1` and `PadicInt.appr_spec`!
  have hWp_mod : Wp % p = 2 ^ jw := by
    have h1 : (p : ℤ_[p]) ∣ (wp - ((2 ^ jw : ℕ) : ℤ_[p])) :=
      (PadicInt.norm_lt_one_iff_dvd _).mp hwp_ball
    have h2 : (p : ℤ_[p]) ∣ (wp - (Wp : ℤ_[p])) := by
      have hmem := PadicInt.appr_spec k wp
      rw [Ideal.mem_span_singleton] at hmem
      have hpk : ((p : ℤ_[p]) ^ k) ∣ (wp - (Wp : ℤ_[p])) := hmem
      exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega)) hpk
    have h3 : (p : ℤ_[p]) ∣ (((Wp : ℤ) - (2 ^ jw : ℤ) : ℤ) : ℤ_[p]) := by
      have hrew : (((Wp : ℤ) - (2 ^ jw : ℤ) : ℤ) : ℤ_[p]) =
          (wp - ((2 ^ jw : ℕ) : ℤ_[p])) - (wp - (Wp : ℤ_[p])) := by push_cast; ring
      rw [hrew]; exact dvd_sub h1 h2
    have h4 : (p : ℤ) ∣ ((Wp : ℤ) - (2 ^ jw : ℤ)) := by
      have hlt : ‖(((Wp : ℤ) - (2 ^ jw : ℤ) : ℤ) : ℤ_[p])‖ < 1 :=
        (PadicInt.norm_lt_one_iff_dvd _).mpr h3
      exact (PadicInt.norm_int_lt_one_iff_dvd _).mp hlt
    have hlt2j : 2 ^ jw < p := two_pow_lt_mersenne_b10 hr hjw_lt
    rcases h4 with ⟨q, hq⟩
    have hmodZ : (Wp : ℤ) % (p : ℤ) = (2 ^ jw : ℤ) % (p : ℤ) := by
      have hrew : (Wp : ℤ) = (2 ^ jw : ℤ) + (p : ℤ) * q := by linarith
      rw [hrew, Int.add_mul_emod_self_left]
    have hmodN : Wp % p = (2 ^ jw) % p := by exact_mod_cast hmodZ
    rwa [Nat.mod_eq_of_lt hlt2j] at hmodN
  have hZy_sub : mersenneSubgroupPred r L Zy := by
    set j' : ℕ := (jw + (r - a % r)) % r
    have hj'_lt : j' < r := Nat.mod_lt _ (by omega)
    refine ⟨j', hj'_lt, ?_⟩
    -- Project `h2a_Zy` from `ZMod (p ^ L)` to `ZMod p`!
    have hproj := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) h2a_Zy
    rw [map_mul, map_natCast, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hproj
    have hZcast : ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p) Zy = (Zy.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Zy]
      rw [map_natCast]
    rw [hZcast] at hproj
    have hWp_Z : (Wp : ZMod p) = ((2 ^ jw : ℕ) : ZMod p) := by
      apply (ZMod.natCast_eq_natCast_iff Wp (2 ^ jw) p).mpr
      rw [Nat.ModEq, hWp_mod, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr hjw_lt)]
    rw [hWp_Z] at hproj
    -- Show `(2^a : ZMod p) * (2^j' : ZMod p) = (2^jw : ZMod p)` since `2^r = 1` in `ZMod p`!
    have h2r_one : (2 : ZMod p) ^ r = 1 := by
      have hmod : 2 ^ r ≡ 1 [MOD p] := by
        have h1 : 2 ^ r = 1 + p := by omega
        rw [h1, Nat.ModEq, Nat.add_mod_right]
      simpa using (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
    have h2_shift : ((2 ^ a : ℕ) : ZMod p) * ((2 ^ j' : ℕ) : ZMod p) = ((2 ^ jw : ℕ) : ZMod p) := by
      push_cast
      rw [← pow_add]
      have hmod_r : (a + j') % r = jw % r := by
        have hrem_lt : a % r < r := Nat.mod_lt a (by omega)
        have hdiv : a = r * (a / r) + a % r := (Nat.div_add_mod a r).symm
        have hsum : a + (jw + (r - a % r)) = jw + r * (a / r + 1) := by
          rw [mul_add, mul_one]; omega
        dsimp only [j']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left]
      have hsplit1 : a + j' = (a + j') % r + r * ((a + j') / r) := by linarith [Nat.mod_add_div (a + j') r]
      have hsplit2 : jw = jw % r + r * (jw / r) := by linarith [Nat.mod_add_div jw r]
      conv_lhs => rw [hsplit1, pow_add, pow_mul, h2r_one, one_pow, mul_one]
      conv_rhs => rw [hsplit2, pow_add, pow_mul, h2r_one, one_pow, mul_one]
      rw [hmod_r]
    have hu2a_p : IsUnit ((2 ^ a : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime (2 ^ a) p).mpr (hcop2p.pow_left a)
    have hZy_Z : (Zy.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) :=
      hu2a_p.mul_left_cancel (hproj.trans h2_shift.symm)
    have hZy_mod := (ZMod.natCast_eq_natCast_iff Zy.val (2 ^ j') p).mp hZy_Z
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b10 hr hj'_lt)] at hZy_mod
  -- Step 4: Invert `mersenneGraphMapMod r L` at `(Xy, Zy)` and shift `m` by `(C + 1) * p^L`!
  have hbij := mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction hr hp hL1
  obtain ⟨⟨⟨m0, hm0_lt⟩, ⟨t, ht_lt⟩⟩, hmap_eq⟩ := (hbij.2.2.1 (Xy, Zy)).mpr hZy_sub
  set m : ℕ := m0 + (C + 1) * p ^ L
  set y : ℕ := mersenneOneOddNat r m t
  set Zy_nat : ℕ := 2 ^ t * (2 ^ (r * (m + 1)) - p)
  -- Show shifting `m0` by `(C + 1) * p^L` leaves BOTH `y mod p^L` and `Zy_nat mod p^L` unchanged!
  have h2r_shift : 2 ^ (r * (m + 1)) ≡ 2 ^ (r * (m0 + 1)) [MOD p ^ (L + 1)] := by
    have hord := (mersenne_prime_automatic_order_laws hr hp (by omega : 1 ≤ L + 1)).2.1
    simp only [Nat.add_sub_cancel] at hord
    have hpow1 : (((2 ^ r : ℕ) : ZMod (p ^ (L + 1))) ^ (p ^ L)) = 1 := by
      rw [← hord]; exact pow_orderOf_eq_one _
    have hZ : (((2 ^ r : ℕ) : ZMod (p ^ (L + 1))) ^ (m + 1)) =
        (((2 ^ r : ℕ) : ZMod (p ^ (L + 1))) ^ (m0 + 1)) := by
      have hrew : m + 1 = (m0 + 1) + p ^ L * (C + 1) := by dsimp only [m]; ring
      rw [hrew, pow_add _ (m0 + 1) (p ^ L * (C + 1)), pow_mul, hpow1, one_pow, mul_one]
    have hZ' : ((2 ^ (r * (m + 1)) : ℕ) : ZMod (p ^ (L + 1))) =
        ((2 ^ (r * (m0 + 1)) : ℕ) : ZMod (p ^ (L + 1))) := by
      simpa only [pow_mul, Nat.cast_pow] using hZ
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ'
  have hy_mod_pL : (y : ZMod (p ^ L)) = Xy := by
    have hmod_sub : (2 ^ (r * (m + 1)) - 1) ≡ (2 ^ (r * (m0 + 1)) - 1) [MOD p ^ (L + 1)] := by
      have h1 := Nat.one_le_pow (r * (m + 1)) 2 (by decide)
      have h2 := Nat.one_le_pow (r * (m0 + 1)) 2 (by decide)
      have hZ1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2r_shift
      have hZ2 : ((2 ^ (r * (m + 1)) - 1 : ℕ) : ZMod (p ^ (L + 1))) =
          ((2 ^ (r * (m0 + 1)) - 1 : ℕ) : ZMod (p ^ (L + 1))) := by
        rw [Nat.cast_sub h1, Nat.cast_sub h2, hZ1]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ2
    have hdiv_mod : ((2 ^ (r * (m + 1)) - 1) / p) ≡ ((2 ^ (r * (m0 + 1)) - 1) / p) [MOD p ^ L] := by
      have hd1 := mersenne_dvd_two_pow_mul_sub_one_b10 r (m + 1)
      have hd2 := mersenne_dvd_two_pow_mul_sub_one_b10 r (m0 + 1)
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, pow_succ'] at hmod_sub
      exact nat_modEq_cancel_mul_left_b10 hp.pos hmod_sub
    have hy_mod_m0 : mersenneOneOddNat r m t ≡ mersenneOneOddNat r m0 t [MOD p ^ L] :=
      hdiv_mod.mul_left (2 ^ t)
    have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy_mod_m0
    exact hc.trans (congrArg Prod.fst hmap_eq)
  have hZy_mod_pL : (Zy_nat : ZMod (p ^ L)) = Zy := by
    have hmod_L : 2 ^ (r * (m + 1)) ≡ 2 ^ (r * (m0 + 1)) [MOD p ^ L] :=
      h2r_shift.of_dvd (by rw [pow_succ]; exact dvd_mul_right _ _)
    have hle1 : p ≤ 2 ^ (r * (m + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    have hle2 : p ≤ 2 ^ (r * (m0 + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (m0 + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    have hZ1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_L
    have hZ2 : (Zy_nat : ZMod (p ^ L)) = ((2 ^ t * (2 ^ (r * (m0 + 1)) - p) : ℕ) : ZMod (p ^ L)) := by
      dsimp only [Zy_nat]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_sub hle2, hZ1]
    exact hZ2.trans (congrArg Prod.snd hmap_eq)
  -- Step 5: Verify `C < 2^a * y` and `p^d ∣ (2^a * y - C)`, then apply `affPrefix_pullback_law`!
  have hy_gt_C : C < 2 ^ a * y := by
    have hpow_ge : (m + 1) * p < 2 ^ (r * (m + 1)) := by
      -- Since `p = 2^r - 1 < 2^r`, `2^{r(m+1)} = (2^r)^{m+1} ≥ (m+1) * 2^r > (m+1) * p`!
      have h1 : ∀ s : ℕ, 1 ≤ s → s * 2 ^ r ≤ (2 ^ r) ^ s := by
        intro s hs
        induction s with
        | zero => omega
        | succ s ih =>
          by_cases hs0 : s = 0
          · subst hs0; simp
          · have hs1 : 1 ≤ s := by omega
            have hih := ih hs1
            have h2r4 : 4 ≤ 2 ^ r := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
            rw [pow_succ]
            calc (s + 1) * 2 ^ r ≤ (s * 2 ^ r) * 2 ^ r := Nat.mul_le_mul_right _ (by nlinarith)
              _ ≤ (2 ^ r) ^ s * 2 ^ r := Nat.mul_le_mul_right _ hih
      have h2 := h1 (m + 1) (by omega)
      rw [← pow_mul] at h2
      have h3 : (m + 1) * p < (m + 1) * 2 ^ r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact lt_of_lt_of_le h3 h2
    have hu_ge : m < (2 ^ (r * (m + 1)) - 1) / p := by
      have hle : (m + 1) * p ≤ 2 ^ (r * (m + 1)) - 1 := by omega
      exact (Nat.le_div_iff_mul_le hp.pos).mpr hle
    have hm_ge : C < m := by
      have h1 : 1 ≤ p ^ L := Nat.one_le_pow L p hp.pos
      dsimp only [m]; nlinarith
    have h2t_ge : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    have h2a_ge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have hy_ge : m < y := by
      dsimp only [y, mersenneOneOddNat]
      calc m < (2 ^ (r * (m + 1)) - 1) / p := hu_ge
        _ = 1 * ((2 ^ (r * (m + 1)) - 1) / p) := (one_mul _).symm
        _ ≤ 2 ^ t * ((2 ^ (r * (m + 1)) - 1) / p) := Nat.mul_le_mul_right _ h2t_ge
    nlinarith
  have h2ay_mod_pL : ((2 ^ a * y : ℕ) : ZMod (p ^ L)) = ((C + p ^ d * Xp : ℕ) : ZMod (p ^ L)) := by
    rw [Nat.cast_mul, hy_mod_pL, h2a_Xy]
  have hpd_dvd : p ^ d ∣ (2 ^ a * y - C) := by
    have hmod_L : 2 ^ a * y ≡ C + p ^ d * Xp [MOD p ^ L] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h2ay_mod_pL
    have hmod_d : 2 ^ a * y ≡ C + p ^ d * Xp [MOD p ^ d] :=
      hmod_L.of_dvd (pow_dvd_pow p (by omega : d ≤ L))
    have hmod_C : 2 ^ a * y ≡ C [MOD p ^ d] := by
      have hC_eq : C + p ^ d * Xp ≡ C [MOD p ^ d] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact hmod_d.trans hC_eq
    exact (Nat.modEq_iff_dvd' (le_of_lt hy_gt_C)).mp hmod_C.symm
  -- Apply `affPrefix_pullback_law`!
  obtain ⟨hn_pos, hn_mod2, hn_iter, hn_phi_pre⟩ := affPrefix_pullback_law ha_odd a X2 y hy_gt_C hpd_dvd
  set n : ℕ := (2 ^ a * y - C) / p ^ d
  have hspec_y := mersenneOneOddNat_spec_b10 hr hp m t
  have hn_reach : affReachesOne p n := by
    rcases hspec_y.2.2.2.1 with ⟨sy, hsy⟩
    refine ⟨sy + a, ?_⟩
    rw [Function.iterate_add_apply, hn_iter, hsy]
  -- Exact rational value `q` for `Φ_p(n)`!
  set Wn : ℤ := (2 : ℤ) ^ a * (Zy_nat : ℤ) - (p : ℤ) * (M : ℤ)
  set q : ℚ := -(Wn : ℚ) / (p : ℚ)
  have hp_ne_Q : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne_Q2 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq_Q2 : (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hu := affPhi_nat_unroll_b10 ha a n
    rw [hn_iter, hn_phi_pre] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu
    have hPhi_y : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = -(Zy_nat : ℤ_[2]) :=
      hspec_y.2.2.2.2
    have hp_Phi_n : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(Wn : ℤ_[2]) := by
      dsimp only [Wn]; push_cast
      linear_combination hmul + (2 : ℤ_[2]) ^ a * hPhi_y
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hp_Phi_n
    simp only [PadicInt.coe_mul, PadicInt.coe_neg] at hZ
    dsimp only [q]; push_cast at hZ ⊢
    rw [div_eq_iff hp_ne_Q2]
    linear_combination -hZ
  -- Bound 1: `‖(n : ℤ_[2]) - z2‖ < ε`!
  have hnorm2 : ‖(n : ℤ_[2]) - z2‖ < ε :=
    lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b10 (p := 2) hn_mod2) h2a_lt
  -- Bound 2: `‖(n : ℤ_[p]) - zp‖ < ε`!
  have hnorm_zp : ‖(n : ℤ_[p]) - zp‖ < ε := by
    have hpn_eq : p ^ d * n + C = 2 ^ a * y := by
      dsimp only [n]; rw [Nat.mul_div_cancel' hpd_dvd]; omega
    have hmod_pL : p ^ d * n + C ≡ p ^ d * Xp + C [MOD p ^ L] := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2ay_mod_pL
      rw [← hpn_eq, add_comm C] at h1
      exact h1
    have hmod_pd : p ^ d * n ≡ p ^ d * Xp [MOD p ^ L] :=
      Nat.ModEq.add_right_cancel' C hmod_pL
    have hmod_pk : n ≡ Xp [MOD p ^ k] := by
      have hL_split : p ^ L = p ^ d * p ^ k := by dsimp only [L]; rw [add_comm, pow_add]
      rw [hL_split] at hmod_pd
      exact nat_modEq_cancel_mul_left_b10 (Nat.pow_pos hp.pos) hmod_pd
    exact lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b10 (p := p) hmod_pk) hpk_lt
  -- Bound 3: `‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε`!
  have hnorm_wp : ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
    have hneg_pq : -(p : ℚ) * q = (Wn : ℚ) := by
      dsimp only [q]; field_simp [hp_ne_Q]
    have hcast_eq : -(p : ℚ_[p]) * (q : ℚ_[p]) = (Wn : ℚ_[p]) := by
      have h := congrArg (Rat.cast : ℚ → ℚ_[p]) hneg_pq
      simpa using h
    rw [hcast_eq]
    have h2a_Zy_eq : ((2 ^ a * Zy_nat : ℕ) : ZMod (p ^ L)) = ((Wp + p * M : ℕ) : ZMod (p ^ L)) := by
      rw [Nat.cast_mul, hZy_mod_pL, h2a_Zy]
    have hdvd_L : (p : ℤ) ^ L ∣ (Wn - (Wp : ℤ)) := by
      have hz0 : ((Wn - (Wp : ℤ) : ℤ) : ZMod (p ^ L)) = 0 := by
        have hcast := congrArg (fun x : ZMod (p ^ L) => x) h2a_Zy_eq
        dsimp only [Wn]
        push_cast at hcast ⊢
        linear_combination hcast
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Wn - (Wp : ℤ)) (p ^ L)).mp hz0
    have hdvd_k : (p : ℤ) ^ k ∣ (Wn - (Wp : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : k ≤ L)) hdvd_L
    have hle := padicInt_norm_sub_le_of_mod_b10 (p := p) hdvd_k
    have hcoe : ‖((Wn : ℚ_[p]) - (wp : ℚ_[p]))‖ = ‖((Wn : ℤ_[p]) - wp : ℤ_[p])‖ := by
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast]
    rw [hcoe]
    exact lt_of_le_of_lt hle hpk_lt
  exact ⟨n, q, hn_pos, hn_reach, hq_Q2, hnorm2, hnorm_zp, hnorm_wp⟩

/-- **Complete Joint `(2, 3)`-Adic Full-Sphere Graph Density of `B_3(1)` (`[JE3B]`)**:
`{(n, n, -3 · Φ_3(n)) : n ∈ B_3(1)}` is dense in **`100%` of `ℤ_[2] × ℤ_[3] × ℤ_[3]^×`**! -/
theorem collatz_joint_two_three_adic_full_sphere_graph_density :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ha3 : Odd (3 : ℤ) := by decide
    ∀ (z2 : ℤ_[2]) (z3 w3 : ℤ_[3]),
      ‖w3‖ = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne 3 n ∧
          (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          ‖(n : ℤ_[3]) - z3‖ < ε ∧
          ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro z2 z3 w3 hw3 ε hε
  -- For `p = 3`, `‖w3‖ = 1` means `w3.appr 1 % 3 ∈ {1, 2} = {2^0, 2^1}` (`100%` of the unit sphere!)
  have hw3_sub : ∃ j < 2, ‖w3 - ((2 ^ j : ℕ) : ℤ_[3])‖ < 1 := by
    have hndvd : ¬ (3 : ℤ_[3]) ∣ w3 := by
      intro hd
      have hlt : ‖w3‖ < 1 := (PadicInt.norm_lt_one_iff_dvd w3).mpr hd
      linarith
    have happr_dvd : (3 : ℤ_[3]) ∣ (w3 - (w3.appr 1 : ℤ_[3])) := by
      have hmem := PadicInt.appr_spec 1 w3
      rw [Ideal.mem_span_singleton] at hmem
      simpa using hmem
    have happr_ndvd : w3.appr 1 % 3 ≠ 0 := by
      intro h0
      apply hndvd
      have h3_appr : (3 : ℤ_[3]) ∣ (w3.appr 1 : ℤ_[3]) := by
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
        exact ⟨(q : ℤ_[3]), by exact_mod_cast hq⟩
      have hrew : w3 = (w3 - (w3.appr 1 : ℤ_[3])) + (w3.appr 1 : ℤ_[3]) := by ring
      rw [hrew]; exact dvd_add happr_dvd h3_appr
    by_cases h1 : w3.appr 1 % 3 = 1
    · refine ⟨0, by decide, (PadicInt.norm_lt_one_iff_dvd _).mpr ?_⟩
      have h3_sub : (3 : ℤ_[3]) ∣ ((w3.appr 1 : ℤ_[3]) - 1) := by
        have hnat : 3 ∣ (w3.appr 1 - 1) := by omega
        rcases hnat with ⟨q, hq⟩
        have hge : 1 ≤ w3.appr 1 := by omega
        have hZ : (w3.appr 1 : ℤ_[3]) - 1 = 3 * (q : ℤ_[3]) := by
          have hc : (w3.appr 1 : ℤ_[3]) = 1 + 3 * (q : ℤ_[3]) := by
            have hn : w3.appr 1 = 1 + 3 * q := by omega
            exact_mod_cast hn
          linear_combination hc
        exact ⟨(q : ℤ_[3]), hZ⟩
      have hrew : w3 - ((2 ^ 0 : ℕ) : ℤ_[3]) = (w3 - (w3.appr 1 : ℤ_[3])) + ((w3.appr 1 : ℤ_[3]) - 1) := by
        norm_num
      rw [hrew]; exact dvd_add happr_dvd h3_sub
    · have h2 : w3.appr 1 % 3 = 2 := by omega
      refine ⟨1, by decide, (PadicInt.norm_lt_one_iff_dvd _).mpr ?_⟩
      have h3_sub : (3 : ℤ_[3]) ∣ ((w3.appr 1 : ℤ_[3]) - 2) := by
        have hnat : 3 ∣ (w3.appr 1 - 2) := by omega
        rcases hnat with ⟨q, hq⟩
        have hZ : (w3.appr 1 : ℤ_[3]) - 2 = 3 * (q : ℤ_[3]) := by
          have hn : w3.appr 1 = 2 + 3 * q := by omega
          have hc : (w3.appr 1 : ℤ_[3]) = 2 + 3 * (q : ℤ_[3]) := by exact_mod_cast hn
          linear_combination hc
        exact ⟨(q : ℤ_[3]), hZ⟩
      have hrew : w3 - ((2 ^ 1 : ℕ) : ℤ_[3]) = (w3 - (w3.appr 1 : ℤ_[3])) + ((w3.appr 1 : ℤ_[3]) - 2) := by
        norm_num
      rw [hrew]; exact dvd_add happr_dvd h3_sub
  have hmain := mersenne_prime_joint_two_p_adic_graph_density (r := 2) (by decide) (by decide)
    z2 z3 w3 hw3_sub hε
  simpa using hmain

end UniversalPrefixPullbackAndJointTwoPAdicDensity

/-!
## §3. `5x + 1` Exact `2`-Parameter Unit Bijection (Tiny Seed `n_0 = 3`) + `1`-Step `R`-Pullback Zero-Fiber Cover + Complete Joint `(2, 5)`-Adic Graph Density (`[JD3]` + `[JE3C]`++)
-/

section FiveXPlusOneJointTwoFiveAdicDensity

/-- The `5x + 1` `2`-parameter unit-bijection family rooted at seed `n_0 = 3 ∈ B_5(1)`:
`n_5(m, t) := 2^t * ((6 * 16^m - 1) / 5) ∈ B_5(1)`. -/
def fiveUnitSeedNat (m t : ℕ) : ℕ :=
  2 ^ t * ((6 * 16 ^ m - 1) / 5)

/-- The exact `2`-parameter `5x + 1` unit graph map
`(m, t) ↦ (n_5(m, t) mod 5^k, (31 · Φ_5(n_5(m, t))) mod 5^k)`. -/
def fiveUnitGraphMapMod (k : ℕ) (x : Fin (5 ^ k) × Fin (4 * 5 ^ (k - 1))) :
    ZMod (5 ^ k) × ZMod (5 ^ k) :=
  let m : ℕ := x.1.val
  let t : ℕ := x.2.val
  ((fiveUnitSeedNat m t : ZMod (5 ^ k)),
    (((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m) : ℤ) : ZMod (5 ^ k)))

private theorem five_dvd_six_mul_sixteen_pow_sub_one_b10 (m : ℕ) :
    5 ∣ (6 * 16 ^ m - 1) := by
  have h16 : 16 ^ m % 5 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hge : 1 ≤ 6 * 16 ^ m := by
    have := Nat.one_le_pow m 16 (by decide); omega
  have hmod : (6 * 16 ^ m) % 5 = 1 := by rw [Nat.mul_mod, h16]
  omega

private theorem orderOf_two_mod_five_pow_b10 {k : ℕ} (hk : 1 ≤ k) :
    orderOf (16 : ZMod (5 ^ k)) = 5 ^ (k - 1) ∧
    orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) := by
  have hord16 : orderOf (16 : ZMod (5 ^ k)) = 5 ^ (k - 1) := by
    have h := odd_prime_sylow_orderOf_b10 (p := 5) (u := 3) Nat.prime_five (by decide) (by decide) hk
    simpa using h
  have hord2_5 : orderOf (2 : ZMod 5) = 4 := by
    have hpow : (2 : ZMod 5) ^ 4 = 1 := by decide
    have hdvd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf (2 : ZMod 5) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hpow⟩)
    have hle : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf (2 : ZMod 5) ≠ 1 := by
      intro h; have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
    have hne2 : orderOf (2 : ZMod 5) ≠ 2 := by
      intro h; have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
    have hne3 : orderOf (2 : ZMod 5) ≠ 3 := by
      intro h; have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
    omega
  have hord2 : orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) := by
    have hpow : (2 : ZMod (5 ^ k)) ^ (4 * 5 ^ (k - 1)) = 1 := by
      rw [pow_mul, show (2 : ZMod (5 ^ k)) ^ 4 = 16 by norm_num, ← hord16]
      exact pow_orderOf_eq_one _
    have hdvd1 : orderOf (2 : ZMod (5 ^ k)) ∣ 4 * 5 ^ (k - 1) := orderOf_dvd_of_pow_eq_one hpow
    set d : ℕ := orderOf (2 : ZMod (5 ^ k))
    have hcast_d : (2 : ZMod 5) ^ d = 1 := by
      have hpow_d : (2 : ZMod (5 ^ k)) ^ d = 1 := pow_orderOf_eq_one _
      have hmap := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : k ≠ 0)) (ZMod 5)) hpow_d
      rw [map_pow, map_ofNat, map_one] at hmap
      exact hmap
    have h4_dvd : 4 ∣ d := by
      rw [← hord2_5]; exact orderOf_dvd_of_pow_eq_one hcast_d
    rcases h4_dvd with ⟨q, hq⟩
    have h16_q : (16 : ZMod (5 ^ k)) ^ q = 1 := by
      have hrew : (16 : ZMod (5 ^ k)) ^ q = (2 : ZMod (5 ^ k)) ^ d := by
        rw [hq, pow_mul, show (2 : ZMod (5 ^ k)) ^ 4 = 16 by norm_num]
      rw [hrew]; exact pow_orderOf_eq_one _
    have h5k1_dvd : 5 ^ (k - 1) ∣ q := by
      rw [← hord16]; exact orderOf_dvd_of_pow_eq_one h16_q
    have hdvd2 : 4 * 5 ^ (k - 1) ∣ d := by
      rw [hq]; exact mul_dvd_mul_left 4 h5k1_dvd
    exact Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨hord16, hord2⟩

private theorem fiveUnitSeedNat_spec_b10 (m t : ℕ) :
    let ha5 : Odd (5 : ℤ) := by decide
    5 * fiveUnitSeedNat m t = 2 ^ t * (6 * 16 ^ m - 1) ∧
    affReachesOne 5 (fiveUnitSeedNat m t) ∧
    (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (fiveUnitSeedNat m t : ℤ_[2]) =
      (2 : ℤ_[2]) ^ t * (31 - 34 * (16 : ℤ_[2]) ^ m) := by
  dsimp only
  have ha5 : Odd (5 : ℤ) := by decide
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
  -- Seed `3`: `3 → 8 → 4 → 2 → 1` (`4` steps, prefix `1`), so `31 * Φ_5(3) = -17`!
  have h3_iter : (affCompStepNat 5)^[4] 3 = 1 := by decide
  have h3_pre : affPhiPrefixNat 5 4 3 = 1 := by decide
  have h3_Phi : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 3 = -17 := by
    have hu := affPhi_nat_unroll_b10 ha5 4 3
    rw [h3_iter, h3_pre] at hu
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
    linear_combination hmul + (2 : ℤ_[2]) ^ 4 * hPhi1
  set u : ℕ := (6 * 16 ^ m - 1) / 5
  have hdvd : 5 ∣ (6 * 16 ^ m - 1) := five_dvd_six_mul_sixteen_pow_sub_one_b10 m
  have h5u : 5 * u = 6 * 16 ^ m - 1 := Nat.mul_div_cancel' hdvd
  have hmul_eq : 5 * fiveUnitSeedNat m t = 2 ^ t * (6 * 16 ^ m - 1) := by
    unfold fiveUnitSeedNat; dsimp only [u] at h5u ⊢
    calc 5 * (2 ^ t * u) = 2 ^ t * (5 * u) := by ring
      _ = 2 ^ t * (6 * 16 ^ m - 1) := by rw [h5u]
  have hge6 : 6 ≤ 6 * 16 ^ m := by
    have := Nat.one_le_pow m 16 (by decide); omega
  have hu_odd : u % 2 = 1 := by
    have h5u_odd : (5 * u) % 2 = 1 := by
      rw [h5u]; omega
    omega
  have hstep_u : affCompStepNat 5 u = 2 ^ (4 * m) * 3 := by
    unfold affCompStepNat
    simp only [hu_odd, one_ne_zero, ↓reduceIte]
    have h1 : 5 * u + 1 = 6 * 16 ^ m := by omega
    have h16_eq : 16 ^ m = 2 ^ (4 * m) := by
      rw [pow_mul]; norm_num
    rw [h1, h16_eq]; omega
  -- `u → 2^{4m} * 3 → 3 → 1` (`1 + 4m + 4` steps)!
  have hhalve_u := affCompStepNat_two_pow_mul_b10 5 (4 * m) 3
  have hhalve_t := affCompStepNat_two_pow_mul_b10 5 t u
  have hiter_u : (affCompStepNat 5)^[4 * m + 1] u = 3 := by
    rw [Function.iterate_succ_apply, hstep_u, hhalve_u.1]
  have hpre_u : affPhiPrefixNat 5 (4 * m + 1) u = 1 := by
    rw [affPhiPrefixNat, hstep_u, hhalve_u.2]
    simp [hu_odd]
  have hreach_n : affReachesOne 5 (fiveUnitSeedNat m t) := by
    refine ⟨4 + (4 * m + 1) + t, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    change (affCompStepNat 5)^[4] ((affCompStepNat 5)^[4 * m + 1] ((affCompStepNat 5)^[t] (2 ^ t * u))) = 1
    rw [hhalve_t.1, hiter_u, h3_iter]
  have hPhi_u : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (u : ℤ_[2]) =
      31 - 34 * (16 : ℤ_[2]) ^ m := by
    have hu_un := affPhi_nat_unroll_b10 ha5 (4 * m + 1) u
    rw [hiter_u, hpre_u] at hu_un
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    have hpow : (2 : ℤ_[2]) ^ (4 * m + 1) = 2 * (16 : ℤ_[2]) ^ m := by
      rw [pow_succ, pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num]; ring
    rw [hpow] at hmul
    linear_combination hmul + 2 * (16 : ℤ_[2]) ^ m * h3_Phi
  have hPhi_n : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (fiveUnitSeedNat m t : ℤ_[2]) =
      (2 : ℤ_[2]) ^ t * (31 - 34 * (16 : ℤ_[2]) ^ m) := by
    have hn_un := affPhi_nat_unroll_b10 ha5 t (fiveUnitSeedNat m t)
    change affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (fiveUnitSeedNat m t : ℤ_[2]) =
      (affPhiPrefixNat 5 t (2 ^ t * u) : ℤ_[2]) +
        (2 : ℤ_[2]) ^ t * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (((affCompStepNat 5)^[t] (2 ^ t * u) : ℕ) : ℤ_[2]) at hn_un
    rw [hhalve_t.1, hhalve_t.2, Nat.cast_zero, zero_add] at hn_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hn_un
    linear_combination hmul + (2 : ℤ_[2]) ^ t * hPhi_u
  exact ⟨hmul_eq, hreach_n, hPhi_n⟩

/-- **Exact `5x + 1` `2`-Parameter Unit Bijection (Seed `n_0 = 3`) & Complete Joint `(2, 5)`-Adic Graph Density (`[JD3]` + `[JE3C]`++)**:
1. Certified `4`-step seed `n_0 = 3 ∈ B_5(1)` with `(31 : ℤ_[2]) * Φ_5(3) = -17`,
2. For ALL `k ≥ 1`, `fiveUnitGraphMapMod k` is **INJECTIVE** on `Fin (5^k) × Fin (4 * 5^{k-1})` with
   **EXACT RANGE** `{(X, Z) ∈ ZMod (5^k) × ZMod (5^k) | Z.val % 5 ≠ 0}`,
3. **COMPLETE Joint `(2, 5)`-Adic Graph Density in `100%` of `ℤ_[2] × ℤ_[5] × ℤ_[5]`**:
   for EVERY `(z_2, z_5, w_5) ∈ ℤ_[2] × ℤ_[5] × ℤ_[5]` (INCLUDING ALL zero-fibers `5 ∣ w_5`!) and EVERY `ε > 0`,
   there exist `n : ℕ` (`0 < n`, `affReachesOne 5 n`) and `q : ℚ` with
   `(q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2])` such that simultaneously:
   **`‖(n : ℤ_[2]) - z_2‖ < ε ∧ ‖(n : ℤ_[5]) - z_5‖ < ε ∧ ‖(q : ℚ_[5]) - (w_5 : ℚ_[5])‖ < ε`**! -/
theorem five_x_plus_one_unit_bijection_and_joint_two_five_adic_density :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha5 : Odd (5 : ℤ) := by decide
    (affReachesOne 5 3 ∧ (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 3 = -17) ∧
    (∀ k : ℕ, 1 ≤ k →
      let _ : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      Function.Injective (fiveUnitGraphMapMod k) ∧
      ∀ pair : ZMod (5 ^ k) × ZMod (5 ^ k),
        (∃ x, fiveUnitGraphMapMod k x = pair) ↔ pair.2.val % 5 ≠ 0) ∧
    (∀ (z2 : ℤ_[2]) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        0 < n ∧
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(n : ℤ_[2]) - z2‖ < ε ∧
        ‖(n : ℤ_[5]) - z5‖ < ε ∧
        ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε) := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
  -- Part 1: Seed `3`
  have h3_iter : (affCompStepNat 5)^[4] 3 = 1 := by decide
  have h3_pre : affPhiPrefixNat 5 4 3 = 1 := by decide
  have h3_Phi : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 3 = -17 := by
    have hu := affPhi_nat_unroll_b10 ha5 4 3
    rw [h3_iter, h3_pre] at hu
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
    linear_combination hmul + (2 : ℤ_[2]) ^ 4 * hPhi1
  -- Part 2: Exact `2`-parameter unit bijection for ALL `k ≥ 1`!
  have hbij : ∀ k : ℕ, 1 ≤ k →
      let _ : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      Function.Injective (fiveUnitGraphMapMod k) ∧
      ∀ pair : ZMod (5 ^ k) × ZMod (5 ^ k),
        (∃ x, fiveUnitGraphMapMod k x = pair) ↔ pair.2.val % 5 ≠ 0 := by
    intro k hk
    dsimp only
    have : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have : NeZero (5 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
    have hord2 : orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) := (orderOf_two_mod_five_pow_b10 hk).2
    have hord16 : orderOf (16 : ZMod (5 ^ (k + 1))) = 5 ^ k := by
      simpa [Nat.add_sub_cancel] using (orderOf_two_mod_five_pow_b10 (k := k + 1) (by omega)).1
    have hu76 : IsUnit (76 : ZMod (5 ^ k)) :=
      (ZMod.isUnit_iff_coprime 76 (5 ^ k)).mpr ((by decide : Nat.Coprime 76 5).pow_right k)
    have hu2 : IsUnit (2 : ZMod (5 ^ k)) :=
      (ZMod.isUnit_iff_coprime 2 (5 ^ k)).mpr ((by decide : Nat.Coprime 2 5).pow_right k)
    have hu6 : IsUnit (6 : ZMod (5 ^ (k + 1))) :=
      (ZMod.isUnit_iff_coprime 6 (5 ^ (k + 1))).mpr ((by decide : Nat.Coprime 6 5).pow_right (k + 1))
    have hu16 : IsUnit (16 : ZMod (5 ^ (k + 1))) :=
      (ZMod.isUnit_iff_coprime 16 (5 ^ (k + 1))).mpr ((by decide : Nat.Coprime 16 5).pow_right (k + 1))
    -- Exact integer identity `85 * n_5(m, t) + 3 * K_5(m, t) = 76 * 2^t`!
    have hlin_Z : ∀ m t : ℕ,
        85 * (fiveUnitSeedNat m t : ℤ) + 3 * ((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m)) =
          76 * (2 : ℤ) ^ t := by
      intro m t
      have h5n := (fiveUnitSeedNat_spec_b10 m t).1
      have hge : 1 ≤ 6 * 16 ^ m := by have := Nat.one_le_pow m 16 (by decide); omega
      have h5nZ : 5 * (fiveUnitSeedNat m t : ℤ) = (2 : ℤ) ^ t * (6 * (16 : ℤ) ^ m - 1) := by
        zify [hge] at h5n; exact h5n
      linear_combination 17 * h5nZ
    have hinj : Function.Injective (fiveUnitGraphMapMod k) := by
      intro ⟨⟨m1, hm1⟩, ⟨t1, ht1⟩⟩ ⟨⟨m2, hm2⟩, ⟨t2, ht2⟩⟩ heq
      have h1 : (fiveUnitSeedNat m1 t1 : ZMod (5 ^ k)) = (fiveUnitSeedNat m2 t2 : ZMod (5 ^ k)) :=
        congrArg Prod.fst heq
      have h2 : (((2 : ℤ) ^ t1 * (31 - 34 * (16 : ℤ) ^ m1) : ℤ) : ZMod (5 ^ k)) =
          (((2 : ℤ) ^ t2 * (31 - 34 * (16 : ℤ) ^ m2) : ℤ) : ZMod (5 ^ k)) :=
        congrArg Prod.snd heq
      have ht_eq : t1 = t2 := by
        have hZ1 := congrArg (Int.cast : ℤ → ZMod (5 ^ k)) (hlin_Z m1 t1)
        have hZ2 := congrArg (Int.cast : ℤ → ZMod (5 ^ k)) (hlin_Z m2 t2)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_pow] at hZ1 hZ2
        have h2' : (2 : ZMod (5 ^ k)) ^ t1 * (31 - 34 * (16 : ZMod (5 ^ k)) ^ m1) =
            (2 : ZMod (5 ^ k)) ^ t2 * (31 - 34 * (16 : ZMod (5 ^ k)) ^ m2) := by
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat] using h2
        have h76_eq : (76 : ZMod (5 ^ k)) * (2 : ZMod (5 ^ k)) ^ t1 =
            (76 : ZMod (5 ^ k)) * (2 : ZMod (5 ^ k)) ^ t2 := by
          rw [← hZ1, ← hZ2, h1]
          push_cast at h2' ⊢
          linear_combination 3 * h2'
        have h2t_eq : (2 : ZMod (5 ^ k)) ^ t1 = (2 : ZMod (5 ^ k)) ^ t2 :=
          hu76.mul_left_cancel h76_eq
        rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
        · exfalso
          have hpow : (2 : ZMod (5 ^ k)) ^ (t2 - t1) = 1 := by
            apply (hu2.pow t1).mul_left_cancel
            rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), h2t_eq]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          rw [hord2] at hdvd
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        · exact heqt
        · exfalso
          have hpow : (2 : ZMod (5 ^ k)) ^ (t1 - t2) = 1 := by
            apply (hu2.pow t2).mul_left_cancel
            rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), h2t_eq]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          rw [hord2] at hdvd
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      subst ht_eq
      have hm_eq : m1 = m2 := by
        have hu_eq : (((6 * 16 ^ m1 - 1) / 5 : ℕ) : ZMod (5 ^ k)) =
            (((6 * 16 ^ m2 - 1) / 5 : ℕ) : ZMod (5 ^ k)) := by
          apply (hu2.pow t1).mul_left_cancel
          simpa [fiveUnitSeedNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
        have hmod_u : ((6 * 16 ^ m1 - 1) / 5) ≡ ((6 * 16 ^ m2 - 1) / 5) [MOD 5 ^ k] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp hu_eq
        have hmod_5u : 5 * ((6 * 16 ^ m1 - 1) / 5) ≡ 5 * ((6 * 16 ^ m2 - 1) / 5) [MOD 5 ^ (k + 1)] := by
          rw [pow_succ']; exact hmod_u.mul_left' 5
        rw [Nat.mul_div_cancel' (five_dvd_six_mul_sixteen_pow_sub_one_b10 m1),
            Nat.mul_div_cancel' (five_dvd_six_mul_sixteen_pow_sub_one_b10 m2)] at hmod_5u
        have hmod_6 : 6 * 16 ^ m1 ≡ 6 * 16 ^ m2 [MOD 5 ^ (k + 1)] := by
          have h1ge : 1 ≤ 6 * 16 ^ m1 := by have := Nat.one_le_pow m1 16 (by decide); omega
          have h2ge : 1 ≤ 6 * 16 ^ m2 := by have := Nat.one_le_pow m2 16 (by decide); omega
          have hadd := hmod_5u.add_right 1
          rwa [Nat.sub_add_cancel h1ge, Nat.sub_add_cancel h2ge] at hadd
        have hZ_6 : (6 : ZMod (5 ^ (k + 1))) * (16 : ZMod (5 ^ (k + 1))) ^ m1 =
            (6 : ZMod (5 ^ (k + 1))) * (16 : ZMod (5 ^ (k + 1))) ^ m2 := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_6
        have h16_eq : (16 : ZMod (5 ^ (k + 1))) ^ m1 = (16 : ZMod (5 ^ (k + 1))) ^ m2 :=
          hu6.mul_left_cancel hZ_6
        rcases lt_trichotomy m1 m2 with hlt | heqm | hgt
        · exfalso
          have hpow : (16 : ZMod (5 ^ (k + 1))) ^ (m2 - m1) = 1 := by
            apply (hu16.pow m1).mul_left_cancel
            rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), h16_eq]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          rw [hord16] at hdvd
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        · exact heqm
        · exfalso
          have hpow : (16 : ZMod (5 ^ (k + 1))) ^ (m1 - m2) = 1 := by
            apply (hu16.pow m2).mul_left_cancel
            rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), h16_eq]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          rw [hord16] at hdvd
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      subst hm_eq; rfl
    -- Exact cardinality of `U := univ.filter (fun z : ZMod (5^k) => z.val % 5 ≠ 0)` = `4 * 5^(k-1)`!
    set U : Finset (ZMod (5 ^ k)) :=
      (Finset.univ : Finset (ZMod (5 ^ k))).filter (fun z => z.val % 5 ≠ 0)
    have hU_card : U.card = 4 * 5 ^ (k - 1) := by
      have h5k_split : 5 ^ k = 5 ^ (k - 1) * 5 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      set f : ℕ × ℕ → ZMod (5 ^ k) := fun qr => ((qr.1 * 5 + (qr.2 + 1) : ℕ) : ZMod (5 ^ k))
      have hU_eq : U = ((Finset.range (5 ^ (k - 1))) ×ˢ (Finset.range 4)).image f := by
        ext z
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product, Finset.mem_range]
        constructor
        · intro hne0
          refine ⟨(z.val / 5, z.val % 5 - 1), ⟨?_, by omega⟩, ?_⟩
          · have hz_lt : z.val < 5 ^ (k - 1) * 5 := by
              rw [← h5k_split]; exact z.val_lt
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          · dsimp only [f]
            have hrecon : z.val / 5 * 5 + (z.val % 5 - 1 + 1) = z.val := by
              have h1 : 1 ≤ z.val % 5 := by omega
              have h2 := Nat.div_add_mod z.val 5
              omega
            rw [hrecon, ZMod.natCast_zmod_val]
        · rintro ⟨⟨q, r0⟩, ⟨hq_lt, hr_lt⟩, rfl⟩
          dsimp only [f]
          have hlt : q * 5 + (r0 + 1) < 5 ^ k := by
            rw [h5k_split]; have := Nat.mul_le_mul_right 5 hq_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_right]
          omega
      have hf_inj : Set.InjOn f (((Finset.range (5 ^ (k - 1))) ×ˢ (Finset.range 4) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨q1, r1⟩ h1 ⟨q2, r2⟩ h2 hfeq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
        have hlt1 : q1 * 5 + (r1 + 1) < 5 ^ k := by
          rw [h5k_split]; have := Nat.mul_le_mul_right 5 h1.1; omega
        have hlt2 : q2 * 5 + (r2 + 1) < 5 ^ k := by
          rw [h5k_split]; have := Nat.mul_le_mul_right 5 h2.1; omega
        have hval := congrArg ZMod.val hfeq
        dsimp only [f] at hval
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
        have hq : q1 = q2 := by omega
        have hr : r1 = r2 := by omega
        subst hq; subst hr; rfl
      rw [hU_eq, Finset.card_image_of_injOn hf_inj, Finset.card_product,
          Finset.card_range, Finset.card_range, mul_comm]
    have hmaps : ∀ x, (fiveUnitGraphMapMod k x).2 ∈ U := by
      intro ⟨⟨m, _⟩, ⟨t, _⟩⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, fiveUnitGraphMapMod]
      intro hdiv
      have hproj : ZMod.castHom (dvd_pow_self 5 (by omega : k ≠ 0)) (ZMod 5)
          ((((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m) : ℤ) : ZMod (5 ^ k))) = 0 := by
        have hcast_val := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : k ≠ 0)) (ZMod 5))
          (ZMod.natCast_zmod_val ((((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m) : ℤ) : ZMod (5 ^ k))))
        rw [map_natCast] at hcast_val
        rw [← hcast_val]
        exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero hdiv)
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat,
        map_mul, map_pow, map_sub, map_ofNat] at hproj
      have h16_5 : (16 : ZMod 5) = 1 := rfl
      rw [h16_5, one_pow, mul_one] at hproj
      have h31_34 : (31 - 34 : ZMod 5) = 2 := rfl
      rw [h31_34] at hproj
      have hpow_ne : (2 : ZMod 5) ^ t * 2 ≠ 0 := by
        have h2ne : (2 : ZMod 5) ≠ 0 := fun h => by
          have hv : (2 : ZMod 5).val = (0 : ZMod 5).val := congrArg ZMod.val h
          change 2 = 0 at hv
          omega
        exact mul_ne_zero (pow_ne_zero t h2ne) h2ne
      exact hpow_ne hproj
    have himg_eq : Finset.univ.image (fiveUnitGraphMapMod k) = (Finset.univ : Finset (ZMod (5 ^ k))) ×ˢ U := by
      apply Finset.eq_of_subset_of_card_le
      · intro pair hpair
        rcases Finset.mem_image.mp hpair with ⟨x, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmaps x⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, Finset.card_product, Finset.card_univ,
            ZMod.card (5 ^ k), hU_card]
    refine ⟨hinj, ?_⟩
    intro pair
    have hiff : (∃ x, fiveUnitGraphMapMod k x = pair) ↔ pair ∈ Finset.univ.image (fiveUnitGraphMapMod k) := by
      simp [Finset.mem_image]
    rw [hiff, himg_eq, Finset.mem_product]
    simp [U]
  -- Part 3: COMPLETE Joint `(2, 5)`-Adic Graph Density in `100%` of `ℤ_[2] × ℤ_[5] × ℤ_[5]`!
  have hdense : ∀ (z2 : ℤ_[2]) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        0 < n ∧
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(n : ℤ_[2]) - z2‖ < ε ∧
        ‖(n : ℤ_[5]) - z5‖ < ε ∧
        ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
    intro z2 z5 w5 ε hε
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
    set C : ℕ := affConstPrefixNat 5 a X2
    set M : ℕ := affPhiPrefixNat 5 a X2
    set L : ℕ := k + d
    have hL1 : 1 ≤ L := by omega
    have : NeZero (5 ^ L) := ⟨pow_ne_zero L (by decide)⟩
    have : NeZero (5 ^ (L + 1)) := ⟨pow_ne_zero (L + 1) (by decide)⟩
    have hu2a_is : IsUnit ((2 ^ a : ℕ) : ZMod (5 ^ L)) :=
      (ZMod.isUnit_iff_coprime (2 ^ a) (5 ^ L)).mpr (((by decide : Nat.Coprime 2 5).pow_left a).pow_right L)
    rcases hu2a_is with ⟨u2a, hu2a⟩
    set Xy : ZMod (5 ^ L) := ((C + 5 ^ d * X5 : ℕ) : ZMod (5 ^ L)) * ((u2a⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
    set Zy : ZMod (5 ^ L) := (((31 * (W5 : ℤ) - 31 * (M : ℤ) : ℤ) : ZMod (5 ^ L))) * ((u2a⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
    have h2a_Xy : ((2 ^ a : ℕ) : ZMod (5 ^ L)) * Xy = ((C + 5 ^ d * X5 : ℕ) : ZMod (5 ^ L)) := by
      dsimp only [Xy]; rw [← hu2a, mul_left_comm, Units.mul_inv, mul_one]
    have h2a_Zy : ((2 ^ a : ℕ) : ZMod (5 ^ L)) * Zy = ((31 * (W5 : ℤ) - 31 * (M : ℤ) : ℤ) : ZMod (5 ^ L)) := by
      dsimp only [Zy]; rw [← hu2a, mul_left_comm, Units.mul_inv, mul_one]
    -- Helper: shift invariance of `fiveUnitSeedNat` and its `K` when shifting `m` by `S * 5^N`!
    have hshift_unit : ∀ (N : ℕ), 1 ≤ N →
        ∀ (m0 t S : ℕ),
          fiveUnitSeedNat (m0 + S * 5 ^ N) t ≡ fiveUnitSeedNat m0 t [MOD 5 ^ N] ∧
          (5 : ℤ) ^ N ∣ (((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ (m0 + S * 5 ^ N))) -
              ((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m0))) := by
      intro N hN m0 t S
      have : NeZero (5 ^ (N + 1)) := ⟨pow_ne_zero (N + 1) (by decide)⟩
      have hord16 : orderOf (16 : ZMod (5 ^ (N + 1))) = 5 ^ N := by
        simpa [Nat.add_sub_cancel] using (orderOf_two_mod_five_pow_b10 (k := N + 1) (by omega)).1
      have hpow1 : (16 : ZMod (5 ^ (N + 1))) ^ (5 ^ N) = 1 := by
        rw [← hord16]; exact pow_orderOf_eq_one _
      have h16_eq : (16 : ZMod (5 ^ (N + 1))) ^ (m0 + S * 5 ^ N) = (16 : ZMod (5 ^ (N + 1))) ^ m0 := by
        rw [pow_add (16 : ZMod (5 ^ (N + 1))) m0 (S * 5 ^ N), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
      have h16_mod : 16 ^ (m0 + S * 5 ^ N) ≡ 16 ^ m0 [MOD 5 ^ (N + 1)] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h16_eq
      have h6_sub : (6 * 16 ^ (m0 + S * 5 ^ N) - 1) ≡ (6 * 16 ^ m0 - 1) [MOD 5 ^ (N + 1)] := by
        have h6 := h16_mod.mul_left 6
        have h1 : 1 ≤ 6 * 16 ^ (m0 + S * 5 ^ N) := by have := Nat.one_le_pow (m0 + S * 5 ^ N) 16 (by decide); omega
        have h2 : 1 ≤ 6 * 16 ^ m0 := by have := Nat.one_le_pow m0 16 (by decide); omega
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h6
        have hc2 : ((6 * 16 ^ (m0 + S * 5 ^ N) - 1 : ℕ) : ZMod (5 ^ (N + 1))) =
            ((6 * 16 ^ m0 - 1 : ℕ) : ZMod (5 ^ (N + 1))) := by
          rw [Nat.cast_sub h1, Nat.cast_sub h2, hc]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc2
      have hdiv_mod : ((6 * 16 ^ (m0 + S * 5 ^ N) - 1) / 5) ≡ ((6 * 16 ^ m0 - 1) / 5) [MOD 5 ^ N] := by
        have hd1 := five_dvd_six_mul_sixteen_pow_sub_one_b10 (m0 + S * 5 ^ N)
        have hd2 := five_dvd_six_mul_sixteen_pow_sub_one_b10 m0
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, pow_succ'] at h6_sub
        exact nat_modEq_cancel_mul_left_b10 (by decide) h6_sub
      have h16_N : (5 : ℤ) ^ N ∣ ((16 : ℤ) ^ (m0 + S * 5 ^ N) - (16 : ℤ) ^ m0) := by
        have hmod_N : 16 ^ (m0 + S * 5 ^ N) ≡ 16 ^ m0 [MOD 5 ^ N] :=
          h16_mod.of_dvd (by rw [pow_succ]; exact dvd_mul_right _ _)
        have hle : 16 ^ m0 ≤ 16 ^ (m0 + S * 5 ^ N) := Nat.pow_le_pow_right (by decide) (by omega)
        have hdN : 5 ^ N ∣ (16 ^ (m0 + S * 5 ^ N) - 16 ^ m0) := (Nat.modEq_iff_dvd' hle).mp hmod_N.symm
        have hcast : ((16 ^ (m0 + S * 5 ^ N) - 16 ^ m0 : ℕ) : ℤ) = (16 : ℤ) ^ (m0 + S * 5 ^ N) - (16 : ℤ) ^ m0 := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        rw [← hcast]; exact_mod_cast hdN
      refine ⟨hdiv_mod.mul_left (2 ^ t), ?_⟩
      have hrew : (2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ (m0 + S * 5 ^ N)) -
          (2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m0) =
          -((2 : ℤ) ^ t * 34) * ((16 : ℤ) ^ (m0 + S * 5 ^ N) - (16 : ℤ) ^ m0) := by ring
      rw [hrew]; exact dvd_mul_of_dvd_right h16_N _
    -- Size lower bound: `m < fiveUnitSeedNat m t`!
    have hunit_size : ∀ m t : ℕ, m < fiveUnitSeedNat m t := by
      intro m t
      have h16m : m < 16 ^ m := by
        induction m with
        | zero => decide
        | succ m ih => rw [pow_succ]; omega
      have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      have hu : m < (6 * 16 ^ m - 1) / 5 := by
        have h1 : (m + 1) * 5 ≤ 6 * 16 ^ m - 1 := by omega
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr h1
      dsimp only [fiveUnitSeedNat]
      calc m < (6 * 16 ^ m - 1) / 5 := hu
        _ = 1 * ((6 * 16 ^ m - 1) / 5) := (one_mul _).symm
        _ ≤ 2 ^ t * ((6 * 16 ^ m - 1) / 5) := Nat.mul_le_mul_right _ h2t
    -- Produce unified `(y : ℕ, Ky : ℤ)` covering BOTH unit-fiber and zero-fiber `Zy`!
    have hex_y : ∃ (y : ℕ) (Ky : ℤ),
        C < 2 ^ a * y ∧
        affReachesOne 5 y ∧
        (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = (Ky : ℤ_[2]) ∧
        (y : ZMod (5 ^ L)) = Xy ∧
        (Ky : ZMod (5 ^ L)) = Zy := by
      by_cases hZy_unit : Zy.val % 5 ≠ 0
      · -- Case A (Unit fiber): direct hit from `fiveUnitGraphMapMod L`!
        obtain ⟨⟨⟨m0, _⟩, ⟨t, _⟩⟩, hmap⟩ := (hbij L hL1).2 (Xy, Zy) |>.mpr hZy_unit
        set m : ℕ := m0 + (C + 1) * 5 ^ L
        set y : ℕ := fiveUnitSeedNat m t
        set Ky : ℤ := (2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m)
        obtain ⟨hmod_y, hdvd_K⟩ := hshift_unit L hL1 m0 t (C + 1)
        have hspec := fiveUnitSeedNat_spec_b10 m t
        have hgt : C < 2 ^ a * y := by
          have hm_gt : C < m := by have := Nat.one_le_pow L 5 (by decide); dsimp only [m]; nlinarith
          have hy_gt : m < y := hunit_size m t
          have h2a_ge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
          nlinarith
        have hy_Z : (y : ZMod (5 ^ L)) = Xy :=
          ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_y).trans (congrArg Prod.fst hmap)
        have hK_Z : (Ky : ZMod (5 ^ L)) = Zy := by
          have hsub0 : ((Ky - ((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m0)) : ℤ) : ZMod (5 ^ L)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ L)).mpr (by simpa using hdvd_K)
          push_cast at hsub0
          have hK_eq : (Ky : ZMod (5 ^ L)) = (((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m0) : ℤ) : ZMod (5 ^ L)) := by
            push_cast; linear_combination hsub0
          exact hK_eq.trans (congrArg Prod.snd hmap)
        exact ⟨y, Ky, hgt, hspec.2.1, by dsimp only [Ky]; push_cast; exact hspec.2.2, hy_Z, hK_Z⟩
      · -- Case B (Zero fiber `5 ∣ Zy.val`): `1`-step `R`-pullback `y = (2 u - 1) / 5` from level `L + 1`!
        push Not at hZy_unit
        have hu2_L1_is : IsUnit (2 : ZMod (5 ^ (L + 1))) :=
          (ZMod.isUnit_iff_coprime 2 (5 ^ (L + 1))).mpr ((by decide : Nat.Coprime 2 5).pow_right (L + 1))
        rcases hu2_L1_is with ⟨u2, hu2⟩
        set Xu : ZMod (5 ^ (L + 1)) :=
          ((5 * Xy.val + 1 : ℕ) : ZMod (5 ^ (L + 1))) * ((u2⁻¹ : (ZMod (5 ^ (L + 1)))ˣ) : ZMod (5 ^ (L + 1)))
        set Zu : ZMod (5 ^ (L + 1)) :=
          (((Zy.val : ℤ) - 31 : ℤ) : ZMod (5 ^ (L + 1))) * ((u2⁻¹ : (ZMod (5 ^ (L + 1)))ˣ) : ZMod (5 ^ (L + 1)))
        have h2_Xu : (2 : ZMod (5 ^ (L + 1))) * Xu = ((5 * Xy.val + 1 : ℕ) : ZMod (5 ^ (L + 1))) := by
          dsimp only [Xu]; rw [← hu2, mul_left_comm, Units.mul_inv, mul_one]
        have h2_Zu : (2 : ZMod (5 ^ (L + 1))) * Zu = (((Zy.val : ℤ) - 31 : ℤ) : ZMod (5 ^ (L + 1))) := by
          dsimp only [Zu]; rw [← hu2, mul_left_comm, Units.mul_inv, mul_one]
        have hZu_unit : Zu.val % 5 ≠ 0 := by
          intro h0
          have hproj := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : L + 1 ≠ 0)) (ZMod 5)) h2_Zu
          simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
            map_mul, map_sub, map_natCast, map_ofNat] at hproj
          have hZu0 : ZMod.castHom (dvd_pow_self 5 (by omega : L + 1 ≠ 0)) (ZMod 5) Zu = 0 := by
            have hv := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : L + 1 ≠ 0)) (ZMod 5)) (ZMod.natCast_zmod_val Zu)
            rw [map_natCast] at hv
            rw [← hv]
            exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero h0)
          have hZy0 : (Zy.val : ZMod 5) = 0 :=
            (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero hZy_unit)
          rw [hZu0, mul_zero, hZy0, zero_sub] at hproj
          have h31 : (-(31 : ZMod 5)) = (4 : ZMod 5) := rfl
          rw [h31] at hproj
          have hv : (0 : ZMod 5).val = (4 : ZMod 5).val := congrArg ZMod.val hproj
          change 0 = 4 at hv
          omega
        obtain ⟨⟨⟨m0, _⟩, ⟨t, _⟩⟩, hmap⟩ := (hbij (L + 1) (by omega)).2 (Xu, Zu) |>.mpr hZu_unit
        set m : ℕ := m0 + (5 * (C + 2)) * 5 ^ (L + 1)
        set u : ℕ := fiveUnitSeedNat m t
        set Ku : ℤ := (2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m)
        obtain ⟨hmod_u, hdvd_Ku⟩ := hshift_unit (L + 1) (by omega) m0 t (5 * (C + 2))
        have hspec_u := fiveUnitSeedNat_spec_b10 m t
        have hu_Z : (u : ZMod (5 ^ (L + 1))) = Xu :=
          ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_u).trans (congrArg Prod.fst hmap)
        have hKu_Z : (Ku : ZMod (5 ^ (L + 1))) = Zu := by
          have hsub0 : ((Ku - ((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m0)) : ℤ) : ZMod (5 ^ (L + 1))) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (L + 1))).mpr (by simpa using hdvd_Ku)
          push_cast at hsub0
          have hK_eq : (Ku : ZMod (5 ^ (L + 1))) =
              (((2 : ℤ) ^ t * (31 - 34 * (16 : ℤ) ^ m0) : ℤ) : ZMod (5 ^ (L + 1))) := by
            push_cast; linear_combination hsub0
          exact hK_eq.trans (congrArg Prod.snd hmap)
        have h2u_mod : 2 * u ≡ 5 * Xy.val + 1 [MOD 5 ^ (L + 1)] := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          rw [Nat.cast_mul, Nat.cast_ofNat, hu_Z, h2_Xu]
        have hu_ge : 5 * (C + 2) < u := by
          have hm_gt : 5 * (C + 2) ≤ m := by
            have := Nat.one_le_pow (L + 1) 5 (by decide); dsimp only [m]; nlinarith
          exact lt_of_le_of_lt hm_gt (hunit_size m t)
        have h5_dvd_2u : 5 ∣ (2 * u - 1) := by
          have hmod5 : 2 * u ≡ 5 * Xy.val + 1 [MOD 5] :=
            h2u_mod.of_dvd (dvd_pow_self 5 (by omega))
          have hrem : (2 * u) % 5 = 1 := by
            rw [Nat.ModEq] at hmod5; rw [hmod5, Nat.mul_add_mod_self_left]
          omega
        set y : ℕ := (2 * u - 1) / 5
        have h5y1 : 5 * y + 1 = 2 * u := by
          have h := Nat.mul_div_cancel' h5_dvd_2u; omega
        have hy_odd : y % 2 = 1 := by omega
        have hstep_y : affCompStepNat 5 y = u := by
          unfold affCompStepNat; simp only [hy_odd, one_ne_zero, ↓reduceIte]; omega
        have hy_reach : affReachesOne 5 y := by
          rcases hspec_u.2.1 with ⟨su, hsu⟩
          exact ⟨su + 1, by rw [Function.iterate_succ_apply, hstep_y, hsu]⟩
        set Ky : ℤ := 31 + 2 * Ku
        have hPhi_y : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = (Ky : ℤ_[2]) := by
          have hu_un := affPhi_nat_unroll_b10 ha5 1 y
          simp only [Function.iterate_one, affPhiPrefixNat, hy_odd, one_ne_zero, ↓reduceIte,
            mul_zero, add_zero, pow_one, hstep_y] at hu_un
          have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
          have hPhi_u : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (u : ℤ_[2]) = (Ku : ℤ_[2]) := by
            dsimp only [Ku]; push_cast; exact hspec_u.2.2
          dsimp only [Ky]; push_cast
          linear_combination hmul + 2 * hPhi_u
        have hgt : C < 2 ^ a * y := by
          have h2a_ge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
          have hy_gt : C < y := by omega
          nlinarith
        have hy_Z : (y : ZMod (5 ^ L)) = Xy := by
          have h5y_mod : 5 * y ≡ 5 * Xy.val [MOD 5 ^ (L + 1)] := by
            have h1 := h2u_mod
            rw [← h5y1] at h1
            exact Nat.ModEq.add_right_cancel' 1 h1
          have hy_mod_L : y ≡ Xy.val [MOD 5 ^ L] := by
            rw [pow_succ'] at h5y_mod
            exact nat_modEq_cancel_mul_left_b10 (by decide) h5y_mod
          have hc := (ZMod.natCast_eq_natCast_iff y Xy.val (5 ^ L)).mpr hy_mod_L
          rwa [ZMod.natCast_zmod_val] at hc
        have hKy_Z : (Ky : ZMod (5 ^ L)) = Zy := by
          have hKy_L1 : (Ky : ZMod (5 ^ (L + 1))) = (Zy.val : ZMod (5 ^ (L + 1))) := by
            dsimp only [Ky]
            push_cast
            rw [hKu_Z, h2_Zu]
            push_cast; ring
          have hproj := congrArg (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (5 ^ L))) hKy_L1
          simp only [map_intCast, map_natCast, ZMod.natCast_zmod_val] at hproj
          exact hproj
        exact ⟨y, Ky, hgt, hy_reach, hPhi_y, hy_Z, hKy_Z⟩
    -- Step 6: Pull back `y` across the `a`-step `2`-adic prefix via `affPrefix_pullback_law`!
    rcases hex_y with ⟨y, Ky, hy_gt_C, hy_reach, hPhi_y, hy_Z, hKy_Z⟩
    have h2ay_mod_5L : ((2 ^ a * y : ℕ) : ZMod (5 ^ L)) = ((C + 5 ^ d * X5 : ℕ) : ZMod (5 ^ L)) := by
      rw [Nat.cast_mul, hy_Z, h2a_Xy]
    have h5d_dvd : 5 ^ d ∣ (2 ^ a * y - C) := by
      have hmod_L : 2 ^ a * y ≡ C + 5 ^ d * X5 [MOD 5 ^ L] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h2ay_mod_5L
      have hmod_d : 2 ^ a * y ≡ C + 5 ^ d * X5 [MOD 5 ^ d] :=
        hmod_L.of_dvd (pow_dvd_pow 5 (by omega : d ≤ L))
      have hmod_C : 2 ^ a * y ≡ C [MOD 5 ^ d] :=
        hmod_d.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
      exact (Nat.modEq_iff_dvd' (le_of_lt hy_gt_C)).mp hmod_C.symm
    obtain ⟨hn_pos, hn_mod2, hn_iter, hn_phi_pre⟩ :=
      affPrefix_pullback_law (a := 5) (by decide) a X2 y hy_gt_C h5d_dvd
    set n : ℕ := (2 ^ a * y - C) / 5 ^ d
    have hn_reach : affReachesOne 5 n := by
      rcases hy_reach with ⟨sy, hsy⟩
      exact ⟨sy + a, by rw [Function.iterate_add_apply, hn_iter, hsy]⟩
    set Kn : ℤ := 31 * (M : ℤ) + (2 : ℤ) ^ a * Ky
    set q : ℚ := (Kn : ℚ) / 31
    have hq_Q2 : (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
      have hu := affPhi_nat_unroll_b10 ha5 a n
      rw [hn_iter, hn_phi_pre] at hu
      have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
      have h31_n : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (Kn : ℤ_[2]) := by
        dsimp only [Kn]; push_cast
        linear_combination hmul + (2 : ℤ_[2]) ^ a * hPhi_y
      have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h31_n
      simp only [PadicInt.coe_mul] at hZ
      rw [show ((31 : ℤ_[2]) : ℚ_[2]) = 31 by norm_cast] at hZ
      dsimp only [q]; push_cast at hZ ⊢
      rw [div_eq_iff (by norm_num : (31 : ℚ_[2]) ≠ 0)]
      linear_combination -hZ
    -- Bound 1: `‖(n : ℤ_[2]) - z2‖ < ε`
    have hnorm2 : ‖(n : ℤ_[2]) - z2‖ < ε :=
      lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b10 (p := 2) hn_mod2) h2a_lt
    -- Bound 2: `‖(n : ℤ_[5]) - z5‖ < ε`
    have hnorm5 : ‖(n : ℤ_[5]) - z5‖ < ε := by
      have h5n_eq : 5 ^ d * n + C = 2 ^ a * y := by
        dsimp only [n]; rw [Nat.mul_div_cancel' h5d_dvd]; omega
      have hmod_5L : 5 ^ d * n + C ≡ 5 ^ d * X5 + C [MOD 5 ^ L] := by
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2ay_mod_5L
        rw [← h5n_eq, add_comm C] at h1
        exact h1
      have hmod_5d : 5 ^ d * n ≡ 5 ^ d * X5 [MOD 5 ^ L] :=
        Nat.ModEq.add_right_cancel' C hmod_5L
      have hmod_5k : n ≡ X5 [MOD 5 ^ k] := by
        have hL_split : 5 ^ L = 5 ^ d * 5 ^ k := by dsimp only [L]; rw [add_comm, pow_add]
        rw [hL_split] at hmod_5d
        exact nat_modEq_cancel_mul_left_b10 (Nat.pow_pos (by decide : 0 < 5)) hmod_5d
      exact lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b10 (p := 5) hmod_5k) h5k_lt
    -- Bound 3: `‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε`
    have hnorm_w5 : ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
      have hdvd_L : (5 : ℤ) ^ L ∣ (Kn - 31 * (W5 : ℤ)) := by
        have hz0 : ((Kn - 31 * (W5 : ℤ) : ℤ) : ZMod (5 ^ L)) = 0 := by
          dsimp only [Kn]
          have h2a_Ky : ((2 : ℤ) ^ a : ZMod (5 ^ L)) * (Ky : ZMod (5 ^ L)) =
              ((31 * (W5 : ℤ) - 31 * (M : ℤ) : ℤ) : ZMod (5 ^ L)) := by
            rw [hKy_Z]
            simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] using h2a_Zy
          push_cast at h2a_Ky ⊢
          linear_combination h2a_Ky
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Kn - 31 * (W5 : ℤ)) (5 ^ L)).mp hz0
      have hdvd_k : (5 : ℤ) ^ k ∣ (Kn - 31 * (W5 : ℤ)) :=
        dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : k ≤ L)) hdvd_L
      have h5k_appr : ((5 : ℤ_[5]) ^ k) ∣ (w5 - (W5 : ℤ_[5])) := by
        have hmem := PadicInt.appr_spec k w5
        rw [Ideal.mem_span_singleton] at hmem
        simpa [W5] using hmem
      have h5k_K : ((5 : ℤ_[5]) ^ k) ∣ ((Kn : ℤ_[5]) - 31 * (W5 : ℤ_[5])) := by
        rcases hdvd_k with ⟨q0, hq0⟩
        refine ⟨(q0 : ℤ_[5]), ?_⟩
        have hc := congrArg (Int.cast : ℤ → ℤ_[5]) hq0
        push_cast at hc; exact hc
      have h5k_tot : ((5 : ℤ_[5]) ^ k) ∣ ((Kn : ℤ_[5]) - 31 * w5) := by
        have hrew : (Kn : ℤ_[5]) - 31 * w5 =
            ((Kn : ℤ_[5]) - 31 * (W5 : ℤ_[5])) - 31 * (w5 - (W5 : ℤ_[5])) := by ring
        rw [hrew]; exact dvd_sub h5k_K (dvd_mul_of_dvd_right h5k_appr 31)
      have hnorm_num : ‖((Kn : ℤ_[5]) - 31 * w5 : ℤ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
        rcases h5k_tot with ⟨q0, hq0⟩
        rw [hq0, norm_mul, norm_pow]
        have h5n : ‖(5 : ℤ_[5])‖ = 1 / 5 := by
          change ‖((5 : ℕ) : ℤ_[5])‖ = 1 / 5; rw [PadicInt.norm_p]; norm_num
        rw [h5n]
        calc (1 / 5 : ℝ) ^ k * ‖q0‖ ≤ (1 / 5 : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q0) (by positivity)
          _ = (1 / 5 : ℝ) ^ k := mul_one _
      have h31_n5 : ‖(31 : ℚ_[5])‖ = 1 := by
        change ‖((31 : ℤ) : ℚ_[5])‖ = 1
        rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) 31]
        have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[5])‖ < 1 := by
          rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
        exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
      have hrel : (q : ℚ_[5]) - (w5 : ℚ_[5]) =
          (((Kn : ℤ_[5]) - 31 * w5 : ℤ_[5]) : ℚ_[5]) / (31 : ℚ_[5]) := by
        dsimp only [q]
        simp only [PadicInt.coe_sub, PadicInt.coe_mul]
        rw [show ((31 : ℤ_[5]) : ℚ_[5]) = 31 by norm_cast]
        have h31ne : (31 : ℚ_[5]) ≠ 0 := by norm_num
        push_cast
        field_simp [h31ne]
      rw [hrel, norm_div, h31_n5, div_one, ← PadicInt.norm_def]
      exact lt_of_le_of_lt hnorm_num h5k_lt
    exact ⟨n, q, hn_pos, hn_reach, hq_Q2, hnorm2, hnorm5, hnorm_w5⟩
  exact ⟨⟨⟨4, h3_iter⟩, h3_Phi⟩, hbij, hdense⟩

end FiveXPlusOneJointTwoFiveAdicDensity

/-!
## §4. Master Capstone
-/

/-- **Phase 25 Pillar 3 Batch 10 Master Capstone**:
Unifies:
1. Universal All-Mersenne-Prime (`∀ r ≥ 2`, prime `p = 2^r - 1`) automatic order laws (`ZERO` Wieferich!),
   exact upper subgroup lock `⟨2⟩_p`, exact `2`-parameter graph bijection onto `ZMod (p^k) × H_{p, k}`,
   exact sphere fraction `r / (p - 1)`, and uniqueness of `3x + 1` as the ONLY full-sphere Mersenne map,
2. Universal All-Mersenne-Prime Complete Joint `(2, p)`-Adic Graph Density in `100%` of `ℤ_[2] × ℤ_[p] × H_p`,
   with immediate corollary `3x + 1` Complete Joint `(2, 3)`-Adic Full-Sphere Graph Density in `ℤ_[2] × ℤ_[3] × ℤ_[3]^×`,
3. `5x + 1` Exact `2`-Parameter Unit Bijection (seed `n_0 = 3`) + `1`-Step `R`-Pullback Zero-Fiber Cover +
   Complete Joint `(2, 5)`-Adic Graph Density in `100%` of `ℤ_[2] × ℤ_[5] × ℤ_[5]`! -/
theorem universal_mersenne_bijection_sphere_fraction_and_joint_two_three_five_adic_density_master :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha3 : Odd (3 : ℤ) := by decide
    let ha5 : Odd (5 : ℤ) := by decide
    (∀ (r k : ℕ) (_hr : 2 ≤ r) (hp : Nat.Prime (2 ^ r - 1)) (_hk : 1 ≤ k),
      let p : ℕ := 2 ^ r - 1
      let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      orderOf (2 : ZMod p) = r ∧
      orderOf (((2 ^ r : ℕ) : ZMod (p ^ k))) = p ^ (k - 1) ∧
      orderOf (2 : ZMod (p ^ k)) = r * p ^ (k - 1) ∧
      Function.Injective (mersenneGraphMapMod r k) ∧
      (∀ pair : ZMod (p ^ k) × ZMod (p ^ k),
        (∃ x, mersenneGraphMapMod r k x = pair) ↔ mersenneSubgroupPred r k pair.2) ∧
      (((Finset.univ : Finset (ZMod (p ^ k))).filter (mersenneSubgroupPred r k)).card : ℚ) /
          (((p - 1) * p ^ (k - 1) : ℕ) : ℚ) = (r : ℚ) / ((p - 1 : ℕ) : ℚ)) ∧
    (∀ r : ℕ, 2 ≤ r → (r = 2 ^ r - 2 ↔ r = 2)) ∧
    (∀ (r : ℕ) (hr : 2 ≤ r) (hp : Nat.Prime (2 ^ r - 1)),
      let p : ℕ := 2 ^ r - 1
      let _ : Fact (Nat.Prime p) := ⟨hp⟩
      have ha : Odd (p : ℤ) := by
        have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
        refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
        dsimp only [p]; omega
      ∀ (z2 : ℤ_[2]) (zp wp : ℤ_[p]),
        (∃ j < r, ‖wp - ((2 ^ j : ℕ) : ℤ_[p])‖ < 1) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (n : ℕ) (q : ℚ),
            0 < n ∧
            affReachesOne p n ∧
            (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
            ‖(n : ℤ_[2]) - z2‖ < ε ∧
            ‖(n : ℤ_[p]) - zp‖ < ε ∧
            ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε) ∧
    (∀ (z2 : ℤ_[2]) (z3 w3 : ℤ_[3]),
      ‖w3‖ = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne 3 n ∧
          (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          ‖(n : ℤ_[3]) - z3‖ < ε ∧
          ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε) ∧
    (∀ (z2 : ℤ_[2]) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        0 < n ∧
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(n : ℤ_[2]) - z2‖ < ε ∧
        ‖(n : ℤ_[5]) - z5‖ < ε ∧
        ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε) := by
  refine ⟨?_, mersenne_full_sphere_unique_to_three.1, ?_,
    collatz_joint_two_three_adic_full_sphere_graph_density,
    five_x_plus_one_unit_bijection_and_joint_two_five_adic_density.2.2⟩
  · intro r k hr hp hk
    have hord := mersenne_prime_automatic_order_laws hr hp hk
    have hbij := mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction hr hp hk
    exact ⟨hord.1, hord.2.1, hord.2.2, hbij.2.1, hbij.2.2.1, hbij.2.2.2.2⟩
  · intro r hr hp
    exact mersenne_prime_joint_two_p_adic_graph_density hr hp

end UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity

end
