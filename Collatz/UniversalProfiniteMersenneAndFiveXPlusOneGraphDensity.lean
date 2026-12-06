module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
public import Collatz.UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity

/-!
# Phase 25 Pillar 3 Batch 11: Universal All-Odd-Prime Profinite Commutator + Complete Profinite `ℤ̂ × H_p` Graph Density for ALL Mersenne Primes (`3x + 1` → `ℤ̂ × ℤ_3^×`) & Complete Profinite `ℤ̂ × ℤ_5` Graph Density for `5x + 1` (`[JF3]` + `[JG3A–C]`)

This module establishes the complete profinite (`ℤ̂`) graph density theorems for BOTH all Mersenne-prime
affine maps `p x + 1` (`p = 2^r - 1`, `r ≥ 2`, including Collatz `3x + 1` on `100%` of `ℤ̂ × ℤ_[3]^×`!)
AND `5x + 1` on `100%` of `ℤ̂ × ℤ_[5]`, with ZERO search, ZERO BFS, ZERO `e = 0` restriction, ZERO
Wieferich hypothesis, ZERO `set_option`, and ZERO `sorry`/`axiom`/`native_decide`:

1. **§1 Universal Reverse-Word Pullback Engine & All-Odd-Prime Pure Translation Commutator (`[JF3A]` + `[JG3A]`++)**:
   - `revWordRCount`, `revWordConst`, `revWordPhi`: exact head-last reverse-word algebra (`false = D`, `true = R`).
   - `revWord_pullback_law`: for EVERY odd `p`, EVERY word `w : List Bool`, and EVERY `y : ℕ`,
     `revWordConst p w < 2 ^ w.length * y ∧ p ^ revWordRCount w ∣ (2 ^ w.length * y - revWordConst p w)`
     is **SUFFICIENT** for `x := (2 ^ w.length * y - revWordConst p w) / p ^ revWordRCount w` to be a
     100% valid positive-integer reverse-`T_p` path (`0 < x`, `(affCompStepNat p)^[w.length] x = y`,
     `affPhiPrefixNat p w.length x = revWordPhi w`)!
   - `all_odd_prime_commutator_and_word_transitivity`: for EVERY odd `p` and EVERY `M ≥ 1` with
     `Nat.Coprime M (2 * p)`, the commutator `τ := T_p ∘ D ∘ T_p⁻¹ ∘ D⁻¹` acts on `ZMod M` as the
     pure translation **`u ↦ u + (2 * p)⁻¹`**, proving complete reverse-word transitivity on `ZMod M`!
   - `five_x_plus_one_joint_modM_mod5_commutator_transitivity`: for EVERY `M ≥ 1` with `Nat.Coprime M 10`,
     the SAME commutator acts on `(ZMod M) × (ZMod 5)` as **`(u, k) ↦ (u + 10⁻¹, k + 2)`** (`τ^5` translates `u`
     fixing `k`, `τ^M` translates `k` fixing `u`), proving **100% joint reverse-word transitivity on
     `(ZMod M) × (ZMod 5)`** (eliminating the zero-fiber case split completely!).

2. **§2 Universal All-Mersenne-Prime (`∀ r ≥ 2`, prime `p = 2^r - 1`) Complete Profinite `ℤ̂ × H_p` Graph Density & `3x + 1` Full-Sphere `ℤ̂ × ℤ_[3]^×` Theorem (`[JF3]` + `[JG3B]`++)**:
   - General shifted odd-prime Lifting-the-Exponent (`v_p((1 + p^a c)^{p^k} - 1) = a + k`) handles ALL
     `e := v_p(ord_M(2^r)) ≥ 0` uniformly via the closed-form word `w_tot := U_0 ++ f_p^e` (`U_0 = R ∘ D^{r E_M - 1}`,
     `f_p = R ∘ D^{r - 1}`), giving `p^{e+2} v(q) - z_v(q) = K_0` with **`-K_0 ≡ 1 (mod p)`** identically!
   - `mersenne_prime_profinite_joint_graph_density`: simultaneous `(ℤ_[2] × ZMod M × ℤ_[p] × H_p)` graph density
     for EVERY Mersenne prime `p = 2^r - 1` and EVERY `M ≥ 1` with `Nat.Coprime M (2 * p)`.
   - `mersenne_prime_all_modulus_profinite_graph_density`: for EVERY positive modulus `N ≥ 1`, EVERY `a_0 : ℕ`,
     EVERY `w_p ∈ H_p`, and EVERY `ε > 0`, `∃ n > 0, affReachesOne p n ∧ n ≡ a_0 [MOD N] ∧ ‖-p · Φ_p(n) - w_p‖ < ε`!
   - `collatz_complete_profinite_zhat_times_z3_units_graph_density`: immediate `r = 2, p = 3` corollary proving
     **`{(n, -3 · Φ_3(n)) : n ∈ B_3(1)}` is dense in `100%` of `ℤ̂ × ℤ_[3]^×`**!

3. **§3 `5x + 1` Complete Profinite `ℤ̂ × ℤ_[5]` Graph Density (`∀ M` Coprime to `10`, ALL `e = v_5(ord_M(16)) ≥ 0`, Zero-Branch!) (`[JG3C]`++)**:
   - Unified all-`e` closed-form word `w_tot := U_0 ++ f_5^m` (`m := (e + 1) / 2`, `f_5 = [R, R, D, D, D]`,
     `U_0 = R ∘ D^{4 E_M - 1}`) gives `17 · 5^{2m+2} v(q) + 3 K_v(q) = K_0` with **`K_0 ≡ 4 (mod 5)`** ALWAYS!
   - Combined with `five_x_plus_one_joint_modM_mod5_commutator_transitivity` (routing `(0 mod M, 1 mod 5)`
     directly to `(Y_M mod M, Z_u mod 5)`!) proves BOTH `five_x_plus_one_profinite_joint_graph_density`
     (`ℤ_[2] × ZMod M × ℤ_[5] × ℤ_[5]`) AND `five_x_plus_one_all_modulus_profinite_graph_density`
     (`∀ N ≥ 1, a_0 : ℕ, w_5 : ℤ_[5], ε > 0, ∃ n > 0, affReachesOne 5 n ∧ n ≡ a_0 [MOD N] ∧ ‖Φ_5(n) - w_5‖ < ε`)!

4. **§4 Master Capstone**:
   - `universal_profinite_mersenne_and_five_x_plus_one_graph_density_master`.
-/

@[expose] public section

namespace UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity

open scoped BigOperators Classical
open TwoAdicBitFlipInvolutionAndLocalization
open ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
open UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity

/-!
## Shared Private Helpers: Shifted Odd-Prime LTE, `ℤ_[p]` Congruence Control, & `affPhi` Unrolling
-/

section SharedHelpers

private theorem two_dvd_natCast_b11 (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h1 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ ‖((n : ℤ) : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).symm
  rw [h1, PadicInt.norm_int_lt_one_iff_dvd]
  omega

private theorem affStep2_nat_eq_b11 {a : ℕ} (ha : Odd (a : ℤ)) (n : ℕ) :
    affStep2 (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  by_cases hev : n % 2 = 0
  · have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b11 n).mpr hev
    have h2eq := affStep2_even ha (by decide : Odd (1 : ℤ)) hdvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : n = 2 * (n / 2) := by omega
    exact_mod_cast hnat
  · have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b11 n).mp hd)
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

private theorem affPhi_nat_unroll_b11 {a : ℕ} (ha : Odd (a : ℤ)) (m n : ℕ) :
    affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) =
      (affPhiPrefixNat a m n : ℤ_[2]) +
        (2 : ℤ_[2]) ^ m * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (((affCompStepNat a)^[m] n : ℕ) : ℤ_[2]) := by
  induction m generalizing n with
  | zero => simp [affPhiPrefixNat]
  | succ m ih =>
    rw [Function.iterate_succ_apply, affPhiPrefixNat]
    have hstep_eq := affStep2_nat_eq_b11 ha n
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b11 n).mpr hev
      rw [affPhi_step_even ha (by decide : Odd (1 : ℤ)) hdvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring
    · simp only [hev, ↓reduceIte]
      have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b11 n).mp hd)
      rw [affPhi_step_odd ha (by decide : Odd (1 : ℤ)) hndvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring

private theorem affCompStepNat_two_pow_mul_b11 (a t u : ℕ) :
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

private theorem nat_modEq_cancel_mul_left_b11 {c a b m : ℕ} (hc : 0 < c)
    (h : c * a ≡ c * b [MOD c * m]) : a ≡ b [MOD m] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left hc h

/-- General shifted odd-prime Lifting-the-Exponent (`p ≥ 3` prime, `a ≥ 1`, `p ∤ c`):
`p ^ (a + k) ∣ ((1 + p ^ a * c) ^ (p ^ k) - 1)` AND `¬ p ^ (a + k + 1) ∣ ((1 + p ^ a * c) ^ (p ^ k) - 1)`! -/
private theorem odd_prime_lte_shift_b11 {p a c : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (ha : 1 ≤ a) (hc : ¬ p ∣ c) (k : ℕ) :
    p ^ (a + k) ∣ ((1 + p ^ a * c) ^ (p ^ k) - 1) ∧
    ¬ p ^ (a + k + 1) ∣ ((1 + p ^ a * c) ^ (p ^ k) - 1) := by
  induction k with
  | zero =>
    simp only [add_zero, pow_zero, pow_one, Nat.add_sub_cancel_left]
    refine ⟨dvd_mul_right (p ^ a) c, ?_⟩
    intro h
    rw [pow_succ] at h
    exact hc ((mul_dvd_mul_iff_left (pow_ne_zero a hp.ne_zero)).mp h)
  | succ k ih =>
    obtain ⟨hd, hnd⟩ := ih
    set A : ℕ := (1 + p ^ a * c) ^ (p ^ k)
    have hA_ge : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
    rcases hd with ⟨v, hv⟩
    have hv_nd : ¬ p ∣ v := by
      intro hpv
      rcases hpv with ⟨w, hw⟩
      apply hnd
      refine ⟨w, ?_⟩
      rw [hv, hw, pow_succ]; ring
    have hA_eq : A = 1 + p ^ (a + k) * v := by omega
    set X : ℕ := p ^ (a + k) * v
    have hAp : (1 + p ^ a * c) ^ (p ^ (k + 1)) = (1 + X) ^ p := by
      rw [pow_succ, pow_mul]
      exact congrArg (· ^ p) hA_eq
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
    have htail_dvd : p ^ (a + k + 2) ∣ ∑ j ∈ Finset.Ico 2 (p + 1), X ^ j * p.choose j := by
      apply Finset.dvd_sum
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hXj : p ^ ((a + k) * j) ∣ X ^ j := by
        dsimp only [X]; rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
      by_cases hjp : j = p
      · rw [hjp] at hXj ⊢
        have hexp : a + k + 2 ≤ (a + k) * p := by
          calc a + k + 2 ≤ 3 * (a + k) := by omega
            _ = (a + k) * 3 := by ring
            _ ≤ (a + k) * p := Nat.mul_le_mul_left (a + k) hp3
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow p hexp) hXj) _
      · have hch : p ∣ p.choose j := by
          have hj_lt : j < p := by omega
          have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hj_lt)
          have hp_fac : p ∣ p.factorial := Nat.dvd_factorial hp.pos (le_refl p)
          rw [← hfac] at hp_fac
          have hnd_fac : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
            intro m hm
            induction m with
            | zero => intro hd0; rw [Nat.factorial_zero] at hd0; exact absurd (Nat.le_of_dvd (by decide) hd0) (by omega)
            | succ m ihm =>
              rw [Nat.factorial_succ]
              intro hd0
              rcases hp.dvd_mul.mp hd0 with h1 | h2
              · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
              · exact ihm (by omega) h2
          rcases hp.dvd_mul.mp hp_fac with h1 | h2
          · exact (hp.dvd_mul.mp h1).resolve_right (hnd_fac j hj_lt)
          · exact absurd h2 (hnd_fac (p - j) (by omega))
        have hexp : a + k + 1 ≤ (a + k) * j := by
          calc a + k + 1 ≤ 2 * (a + k) := by omega
            _ = (a + k) * 2 := by ring
            _ ≤ (a + k) * j := Nat.mul_le_mul_left (a + k) hj.1
        have hX2 : p ^ (a + k + 1) ∣ X ^ j := dvd_trans (pow_dvd_pow p hexp) hXj
        have hmul : p ^ (a + k + 1) * p ∣ X ^ j * p.choose j := mul_dvd_mul hX2 hch
        simpa [pow_succ] using hmul
    set S : ℕ := ∑ j ∈ Finset.Ico 2 (p + 1), X ^ j * p.choose j
    have hdiff : (1 + p ^ a * c) ^ (p ^ (k + 1)) - 1 = p ^ (a + k + 1) * v + S := by
      rw [hAp, hbinom]
      have hpX : p * X = p ^ (a + k + 1) * v := by
        dsimp only [X]; rw [show a + k + 1 = (a + k) + 1 by omega, pow_succ']; ring
      omega
    rw [show a + (k + 1) = a + k + 1 by omega, hdiff]
    refine ⟨dvd_add (dvd_mul_right _ _) (dvd_trans (pow_dvd_pow p (by omega)) htail_dvd), ?_⟩
    intro hbad
    have hfirst : p ^ (a + k + 2) ∣ p ^ (a + k + 1) * v := (Nat.dvd_add_left htail_dvd).mp hbad
    rw [show a + k + 2 = (a + k + 1) + 1 by omega, pow_succ] at hfirst
    exact hv_nd ((mul_dvd_mul_iff_left (pow_ne_zero (a + k + 1) hp.ne_zero)).mp hfirst)

/-- Raising `1 + p^a * c` (`a ≥ 1, p ∤ c`) to a coprime power `s` (`p ∤ s`) preserves exact valuation `a`! -/
private theorem odd_prime_lte_coprime_pow_b11 {p a c s : ℕ} (hp : Nat.Prime p)
    (ha : 1 ≤ a) (hc : ¬ p ∣ c) (hs : ¬ p ∣ s) :
    ∃ c' : ℕ, ¬ p ∣ c' ∧ (1 + p ^ a * c) ^ s = 1 + p ^ a * c' := by
  have hs_ge1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs; exact hs (dvd_zero p)
  set X : ℕ := p ^ a * c
  have hbinom : (1 + X) ^ s = 1 + s * X + ∑ j ∈ Finset.Ico 2 (s + 1), X ^ j * s.choose j := by
    rw [add_comm 1 X, add_pow]
    have hsplit : Finset.range (s + 1) =
        insert 0 (insert 1 (Finset.Ico 2 (s + 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one,
      one_pow, Nat.choose_one_right, Nat.cast_id]
    ring
  have htail : p ^ (a + 1) ∣ ∑ j ∈ Finset.Ico 2 (s + 1), X ^ j * s.choose j := by
    apply Finset.dvd_sum
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hXj : p ^ (a * j) ∣ X ^ j := by
      dsimp only [X]; rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
    have hexp : a + 1 ≤ a * j := by
      calc a + 1 ≤ a * 2 := by omega
        _ ≤ a * j := Nat.mul_le_mul_left a hj.1
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow p hexp) hXj) _
  rcases htail with ⟨T, hT⟩
  refine ⟨s * c + p * T, ?_, ?_⟩
  · intro hd
    have hsc : p ∣ s * c := (Nat.dvd_add_left (dvd_mul_right p T)).mp hd
    rcases hp.dvd_mul.mp hsc with h1 | h2
    · exact hs h1
    · exact hc h2
  · rw [hbinom, hT]
    dsimp only [X]
    rw [pow_succ]; ring

/-- Exact Sylow-subgroup surjectivity & order law for `B := (1 + p * u) ^ E` where `E = p^e * s` (`p ∤ s`):
1. `orderOf (B : ZMod (p ^ (e + 1 + N))) = p ^ N` for ALL `N : ℕ`,
2. For EVERY `y : ℕ` with `y % p ^ (e + 1) = 1`, there exists `q < p ^ N` with
   `B ^ q ≡ y [MOD p ^ (e + 1 + N)]`! -/
private theorem odd_prime_pow_E_sylow_surj_b11 {p u E : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hu : ¬ p ∣ u) (hE : 1 ≤ E) (N : ℕ) :
    let e : ℕ := E.factorization p
    let B : ℕ := (1 + p * u) ^ E
    orderOf (B : ZMod (p ^ (e + 1 + N))) = p ^ N ∧
    ∀ y : ℕ, y % p ^ (e + 1) = 1 →
      ∃ q : ℕ, q < p ^ N ∧ B ^ q ≡ y [MOD p ^ (e + 1 + N)] := by
  dsimp only
  set e : ℕ := E.factorization p
  set B : ℕ := (1 + p * u) ^ E
  have he_dvd : p ^ e ∣ E := Nat.ordProj_dvd E p
  set s : ℕ := E / p ^ e
  have hE_eq : E = p ^ e * s := (Nat.mul_div_cancel' he_dvd).symm
  have hs_nd : ¬ p ∣ s := by
    intro hps
    have hsucc : p ^ (e + 1) ∣ E := by
      rcases hps with ⟨w, hw⟩
      exact ⟨w, by rw [hE_eq, hw, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hsucc
    omega
  obtain ⟨hd1, hnd1⟩ := odd_prime_lte_shift_b11 hp hp3 (by decide : 1 ≤ 1) hu e
  simp only [pow_one] at hd1 hnd1
  rcases hd1 with ⟨c1, hc1⟩
  have hc1_nd : ¬ p ∣ c1 := by
    intro hpc1
    rcases hpc1 with ⟨w, hw⟩
    apply hnd1
    exact ⟨w, by rw [hc1, hw, show 1 + e + 1 = (1 + e) + 1 by omega, pow_succ]; ring⟩
  have h1pu_pe : (1 + p * u) ^ (p ^ e) = 1 + p ^ (e + 1) * c1 := by
    have hge := Nat.one_le_pow (p ^ e) (1 + p * u) (by omega)
    rw [show 1 + e = e + 1 by omega] at hc1
    omega
  obtain ⟨c, hc_nd, hc_eq⟩ := odd_prime_lte_coprime_pow_b11 hp (by omega : 1 ≤ e + 1) hc1_nd hs_nd
  have hB_eq : B = 1 + p ^ (e + 1) * c := by
    dsimp only [B]; rw [hE_eq, pow_mul, h1pu_pe, hc_eq]
  have hord : orderOf (B : ZMod (p ^ (e + 1 + N))) = p ^ N := by
    have hpow1 : (B : ZMod (p ^ (e + 1 + N))) ^ (p ^ N) = 1 := by
      have hd := (odd_prime_lte_shift_b11 hp hp3 (by omega : 1 ≤ e + 1) hc_nd N).1
      rw [← hB_eq] at hd
      have hge := Nat.one_le_pow (p ^ N) B (by rw [hB_eq]; omega)
      have hmod : B ^ (p ^ N) ≡ 1 [MOD p ^ (e + 1 + N)] := ((Nat.modEq_iff_dvd' hge).mpr hd).symm
      simpa using (ZMod.natCast_eq_natCast_iff (B ^ (p ^ N)) 1 (p ^ (e + 1 + N))).mpr hmod
    have hdvd : orderOf (B : ZMod (p ^ (e + 1 + N))) ∣ p ^ N := orderOf_dvd_of_pow_eq_one hpow1
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    by_cases hlt : j < N
    · exfalso
      have hpow_j : (B : ZMod (p ^ (e + 1 + N))) ^ (p ^ j) = 1 := by
        rw [← hj_eq]; exact pow_orderOf_eq_one _
      have hmod_j : B ^ (p ^ j) ≡ 1 [MOD p ^ (e + 1 + N)] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp [hpow_j]
      have hge := Nat.one_le_pow (p ^ j) B (by rw [hB_eq]; omega)
      have hdvd_j : p ^ (e + 1 + N) ∣ (B ^ (p ^ j) - 1) := (Nat.modEq_iff_dvd' hge).mp hmod_j.symm
      have hbad : p ^ (e + 1 + j + 1) ∣ (B ^ (p ^ j) - 1) :=
        dvd_trans (pow_dvd_pow p (by omega)) hdvd_j
      rw [hB_eq] at hbad
      exact (odd_prime_lte_shift_b11 hp hp3 (by omega : 1 ≤ e + 1) hc_nd j).2 hbad
    · have hj_eq' : j = N := by omega
      rw [hj_eq, hj_eq']
  refine ⟨hord, ?_⟩
  intro y hy
  set M : ℕ := p ^ (e + 1 + N)
  set S : Finset ℕ := (Finset.range M).filter (fun x => x % p ^ (e + 1) = 1)
  have hS_card : S.card = p ^ N := by
    have hM_split : M = p ^ (e + 1) * p ^ N := by dsimp only [M]; rw [pow_add]
    have hpe1_ge2 : 2 ≤ p ^ (e + 1) := by
      calc 2 ≤ p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hbij : S = (Finset.range (p ^ N)).image (fun j => p ^ (e + 1) * j + 1) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hlt, hmod⟩
        refine ⟨x / p ^ (e + 1), ?_, ?_⟩
        · rw [hM_split] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        · have h := Nat.div_add_mod x (p ^ (e + 1)); omega
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hM_split]
          have h1 : p ^ (e + 1) * (j + 1) ≤ p ^ (e + 1) * p ^ N := Nat.mul_le_mul_left _ hj
          have h2 : p ^ (e + 1) * (j + 1) = p ^ (e + 1) * j + p ^ (e + 1) := by ring
          omega
        · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
      have h1 : p ^ (e + 1) * a = p ^ (e + 1) * b := by omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1), Finset.card_range]
  have hB_mod : ∀ q : ℕ, B ^ q % p ^ (e + 1) = 1 := by
    intro q
    have hpe1_ge2 : 2 ≤ p ^ (e + 1) := by
      calc 2 ≤ p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    induction q with
    | zero => rw [pow_zero, Nat.mod_eq_of_lt (by omega)]
    | succ q ih =>
      have hlt1 : 1 < p ^ (e + 1) := by omega
      rw [pow_succ, Nat.mul_mod, ih, hB_eq, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt1, one_mul, Nat.mod_eq_of_lt hlt1]
  have hcop_BM : Nat.Coprime B M := by
    have hnd_B : ¬ p ∣ B := by
      intro hd
      have h1 : p ∣ p ^ (e + 1) * c := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c
      rw [hB_eq] at hd
      have h1' : p ∣ 1 := (Nat.dvd_add_left h1).mp hd
      exact absurd (Nat.le_of_dvd (by decide) h1') (by omega)
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd_B).symm.pow_right _
  have huB : IsUnit (B : ZMod M) := (ZMod.isUnit_iff_coprime B M).mpr hcop_BM
  have hf_inj : Set.InjOn (fun q => B ^ q % M) (Finset.range (p ^ N) : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hq1 hq2
    have hZ : (B : ZMod M) ^ q1 = (B : ZMod M) ^ q2 := by
      have hc := (ZMod.natCast_eq_natCast_iff (B ^ q1) (B ^ q2) M).mpr heq
      simpa only [Nat.cast_pow] using hc
    rcases lt_trichotomy q1 q2 with hlt | heqq | hgt
    · exfalso
      have hpow : (B : ZMod M) ^ (q2 - q1) = 1 := by
        apply (huB.pow q1).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hZ]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · exact heqq
    · exfalso
      have hpow : (B : ZMod M) ^ (q1 - q2) = 1 := by
        apply (huB.pow q2).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hZ]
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

private theorem orderOf_unit_zmod_pos_b11 {a M : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime a M) :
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

private theorem padicInt_norm_sub_le_of_mod_b11 {p : ℕ} [Fact (Nat.Prime p)]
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

private theorem padicInt_norm_natCast_sub_le_of_mod_b11 {p : ℕ} [Fact (Nat.Prime p)]
    {k n : ℕ} {z : ℤ_[p]} (hmod : n % p ^ k = z.appr k % p ^ k) :
    ‖(n : ℤ_[p]) - z‖ ≤ (1 / (p : ℝ)) ^ k := by
  have hdvd : (p : ℤ) ^ k ∣ ((n : ℤ) - (z.appr k : ℤ)) := by
    have h1 : ((n : ℤ) - (z.appr k : ℤ)) % ((p ^ k : ℕ) : ℤ) = 0 := by
      have hn : ((n : ℤ) % ((p ^ k : ℕ) : ℤ)) = ((z.appr k : ℤ) % ((p ^ k : ℕ) : ℤ)) := by
        exact_mod_cast hmod
      rw [Int.sub_emod, hn, sub_self, Int.zero_emod]
    have hd := Int.dvd_of_emod_eq_zero h1
    simpa using hd
  simpa using padicInt_norm_sub_le_of_mod_b11 (p := p) hdvd

private theorem int_pow_dvd_of_padicInt_norm_le_b11 {p : ℕ} [Fact (Nat.Prime p)]
    (k : ℕ) (A : ℤ) (hle : ‖(A : ℤ_[p])‖ ≤ (1 / (p : ℝ)) ^ k) :
    (p : ℤ) ^ k ∣ A := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    have h1p_lt1 : (1 / (p : ℝ)) < 1 := by
      have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      exact (div_lt_one hp_pos).mpr h1
    have hlt1 : ‖(A : ℤ_[p])‖ < 1 := by
      have hpow_lt : (1 / (p : ℝ)) ^ (k + 1) < 1 :=
        pow_lt_one₀ (by positivity) h1p_lt1 (by omega)
      exact lt_of_le_of_lt hle hpow_lt
    have hpA : (p : ℤ) ∣ A := (PadicInt.norm_int_lt_one_iff_dvd A).mp hlt1
    rcases hpA with ⟨B, rfl⟩
    have hB_le : ‖(B : ℤ_[p])‖ ≤ (1 / (p : ℝ)) ^ k := by
      rw [Int.cast_mul, norm_mul] at hle
      have hpn : ‖((p : ℤ) : ℤ_[p])‖ = 1 / (p : ℝ) := by
        rw [Int.cast_natCast, PadicInt.norm_p, one_div]
      rw [hpn, pow_succ'] at hle
      exact le_of_mul_le_mul_left hle (by positivity)
    have hdvdB := ih B hB_le
    rw [pow_succ']
    exact mul_dvd_mul_left (p : ℤ) hdvdB

private theorem nat_modEq_of_padicInt_norm_lt_b11 {p : ℕ} [Fact (Nat.Prime p)]
    {k n a0 : ℕ} (hlt : ‖(n : ℤ_[p]) - (a0 : ℤ_[p])‖ < (1 / (p : ℝ)) ^ k) :
    n ≡ a0 [MOD p ^ k] := by
  have hcast : (((n : ℤ) - (a0 : ℤ) : ℤ) : ℤ_[p]) = (n : ℤ_[p]) - (a0 : ℤ_[p]) := by push_cast; rfl
  have hdvd : (p : ℤ) ^ k ∣ ((n : ℤ) - (a0 : ℤ)) :=
    int_pow_dvd_of_padicInt_norm_le_b11 k ((n : ℤ) - (a0 : ℤ)) (by rw [hcast]; exact le_of_lt hlt)
  have hZ : (((n : ℤ) - (a0 : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr (by simpa using hdvd)
  have hEq : (n : ZMod (p ^ k)) = (a0 : ZMod (p ^ k)) := by
    push_cast at hZ; linear_combination hZ
  exact (ZMod.natCast_eq_natCast_iff n a0 (p ^ k)).mp hEq

/-- Factor any positive `N ≥ 1` into `2^a * p^b * M` with `1 ≤ M` and `Nat.Coprime M (2 * p)` (for odd prime `p`). -/
private theorem factor_two_prime_coprime_b11 {p N : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hN : 1 ≤ N) :
    ∃ a b M : ℕ, 1 ≤ M ∧ Nat.Coprime M (2 * p) ∧ 2 ^ a * p ^ b * M = N := by
  set a : ℕ := N.factorization 2
  set b : ℕ := N.factorization p
  have h2a : 2 ^ a ∣ N := Nat.ordProj_dvd N 2
  have hpb : p ^ b ∣ N := Nat.ordProj_dvd N p
  have hcop2p : Nat.Coprime (2 ^ a) (p ^ b) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      intro h2p; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega)).pow_left a).pow_right b
  have h2apb : 2 ^ a * p ^ b ∣ N := hcop2p.mul_dvd_of_dvd_of_dvd h2a hpb
  set M : ℕ := N / (2 ^ a * p ^ b)
  have hmul : 2 ^ a * p ^ b * M = N := Nat.mul_div_cancel' h2apb
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [hM0, mul_zero] at hmul; omega
  have hnd2 : ¬ 2 ∣ M := by
    intro h2M
    rcases h2M with ⟨w, hw⟩
    have hsucc : 2 ^ (a + 1) ∣ N :=
      ⟨p ^ b * w, by rw [← hmul, hw, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hsucc
    omega
  have hndp : ¬ p ∣ M := by
    intro hpM
    rcases hpM with ⟨w, hw⟩
    have hsucc : p ^ (b + 1) ∣ N :=
      ⟨2 ^ a * w, by rw [← hmul, hw, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hsucc
    omega
  have hcopM2 : Nat.Coprime M 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2).symm
  have hcopMp : Nat.Coprime M p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndp).symm
  exact ⟨a, b, M, hM1, hcopM2.mul_right hcopMp, hmul⟩

end SharedHelpers

/-!
## §1. Universal Reverse-Word Pullback Engine & All-Odd-Prime Pure Translation Commutator (`[JF3A]` + `[JG3A]`++)
-/

section UniversalReverseWordAndCommutator

/-- Number of `R`-steps (odd backward steps `true`) in a head-last reverse word `w : List Bool`. -/
def revWordRCount : List Bool → ℕ
  | [] => 0
  | false :: w => revWordRCount w
  | true :: w => revWordRCount w + 1

/-- Affine constant `C(p, w) ∈ ℕ` so head-last reverse word `w` acts as
`w(y) = (2 ^ w.length * y - C(p, w)) / p ^ revWordRCount w`. -/
def revWordConst (p : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * revWordConst p w
  | true :: w => 2 * revWordConst p w + p ^ revWordRCount w

/-- Prefix `Φ`-shift `Phi(w) ∈ ℕ` so `Φ_p(w(y)) = Phi(w) + 2 ^ w.length * Φ_p(y)`. -/
def revWordPhi : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * revWordPhi w
  | true :: w => 1 + 2 * revWordPhi w

private theorem revWord_append_b11 (p : ℕ) (w1 w2 : List Bool) :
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

private theorem revWord_replicate_false_b11 (p k : ℕ) :
    revWordRCount (List.replicate k false) = 0 ∧
    revWordConst p (List.replicate k false) = 0 ∧
    revWordPhi (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [revWordRCount, revWordConst, revWordPhi]
  | succ k ih =>
    simp [List.replicate_succ, revWordRCount, revWordConst, revWordPhi, ih.1, ih.2.1, ih.2.2]

private theorem revWord_fixed_compose_b11 {p y0 y1 y2 : ℕ} {w1 w2 : List Bool}
    (h2 : p ^ revWordRCount w2 * y1 = 2 ^ w2.length * y0 - revWordConst p w2)
    (h2_le : revWordConst p w2 ≤ 2 ^ w2.length * y0)
    (h1 : p ^ revWordRCount w1 * y2 = 2 ^ w1.length * y1 - revWordConst p w1)
    (h1_le : revWordConst p w1 ≤ 2 ^ w1.length * y1) :
    revWordConst p (w1 ++ w2) ≤ 2 ^ (w1 ++ w2).length * y0 ∧
    p ^ revWordRCount (w1 ++ w2) * y2 = 2 ^ (w1 ++ w2).length * y0 - revWordConst p (w1 ++ w2) := by
  obtain ⟨hR, hC, _⟩ := revWord_append_b11 p w1 w2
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

/-- **Universal Reverse-Word Integer Pullback Law (`[JF3]` + `[JG3]`)**:
For EVERY odd `p`, EVERY head-last reverse word `w : List Bool`, and EVERY `y : ℕ`,
if `revWordConst p w < 2 ^ w.length * y` AND `p ^ revWordRCount w ∣ (2 ^ w.length * y - revWordConst p w)`,
then `x := (2 ^ w.length * y - revWordConst p w) / p ^ revWordRCount w` is a 100% valid positive-integer
reverse-`T_p` path to `y` with exact `affPhiPrefixNat p w.length x = revWordPhi w`! -/
theorem revWord_pullback_law {p : ℕ} (hp_odd : p % 2 = 1) (w : List Bool) (y : ℕ)
    (hlt : revWordConst p w < 2 ^ w.length * y)
    (hdvd : p ^ revWordRCount w ∣ (2 ^ w.length * y - revWordConst p w)) :
    let x : ℕ := (2 ^ w.length * y - revWordConst p w) / p ^ revWordRCount w
    0 < x ∧
    (affCompStepNat p)^[w.length] x = y ∧
    affPhiPrefixNat p w.length x = revWordPhi w := by
  dsimp only
  have hp_pos : 0 < p := by omega
  induction w with
  | nil =>
    simp only [List.length_nil, revWordRCount, revWordConst, revWordPhi, pow_zero, one_mul,
      Nat.sub_zero, Nat.div_one, Function.iterate_zero_apply, affPhiPrefixNat] at hlt ⊢
    exact ⟨hlt, trivial, trivial⟩
  | cons b w ih =>
    set N' : ℕ := w.length
    set s' : ℕ := revWordRCount w
    set C' : ℕ := revWordConst p w
    have hps_odd : (p ^ s') % 2 = 1 := by
      induction s' with
      | zero => simp
      | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk, hp_odd]
    cases b
    · -- `D` step (`false :: w`): `p^s' * x = 2 * (2^N' * y - C')` ⇒ `x` is even and `x / 2` satisfies IH!
      simp only [List.length_cons, revWordRCount, revWordConst, revWordPhi] at hlt hdvd ⊢
      change 2 * C' < 2 ^ (N' + 1) * y at hlt
      change p ^ s' ∣ (2 ^ (N' + 1) * y - 2 * C') at hdvd
      set x : ℕ := (2 ^ (N' + 1) * y - 2 * C') / p ^ s'
      have hmul_x : p ^ s' * x = 2 ^ (N' + 1) * y - 2 * C' := Nat.mul_div_cancel' hdvd
      have hx_pos : 0 < x := by
        by_contra h0
        have hx0 : x = 0 := Nat.eq_zero_of_not_pos h0
        rw [hx0, mul_zero] at hmul_x; omega
      have hpow2 : 2 ^ (N' + 1) * y = 2 * (2 ^ N' * y) := by rw [pow_succ']; ring
      have h2_eq : p ^ s' * x = 2 * (2 ^ N' * y - C') := by omega
      have hx_even : x % 2 = 0 := by
        have hpar : (p ^ s' * x) % 2 = 0 := by rw [h2_eq]; omega
        rw [Nat.mul_mod, hps_odd] at hpar; omega
      have hlt' : C' < 2 ^ N' * y := by omega
      have hmul_half : p ^ s' * (x / 2) = 2 ^ N' * y - C' := by
        have hx2 : 2 * (x / 2) = x := by omega
        have h2mul : 2 * (p ^ s' * (x / 2)) = 2 * (2 ^ N' * y - C') := by
          calc 2 * (p ^ s' * (x / 2)) = p ^ s' * (2 * (x / 2)) := by ring
            _ = p ^ s' * x := by rw [hx2]
            _ = 2 * (2 ^ N' * y - C') := h2_eq
        omega
      have hdvd' : p ^ s' ∣ (2 ^ N' * y - C') := ⟨x / 2, hmul_half.symm⟩
      have hstep : affCompStepNat p x = (2 ^ N' * y - C') / p ^ s' := by
        unfold affCompStepNat; simp only [hx_even, ↓reduceIte]
        rw [← hmul_half, Nat.mul_div_cancel_left _ (Nat.pow_pos hp_pos)]
      obtain ⟨_, hiter', hphi'⟩ := ih hlt' hdvd'
      rw [Function.iterate_succ_apply, affPhiPrefixNat]
      simp only [hx_even, ↓reduceIte, zero_add, hstep]
      exact ⟨hx_pos, hiter', by rw [hphi']⟩
    · -- `R` step (`true :: w`): `p^s' * (p * x + 1) = 2 * (2^N' * y - C')` ⇒ `x` is odd and `(p*x+1)/2` satisfies IH!
      simp only [List.length_cons, revWordRCount, revWordConst, revWordPhi] at hlt hdvd ⊢
      change 2 * C' + p ^ s' < 2 ^ (N' + 1) * y at hlt
      change p ^ (s' + 1) ∣ (2 ^ (N' + 1) * y - (2 * C' + p ^ s')) at hdvd
      set x : ℕ := (2 ^ (N' + 1) * y - (2 * C' + p ^ s')) / p ^ (s' + 1)
      have hmul_x : p ^ (s' + 1) * x = 2 ^ (N' + 1) * y - (2 * C' + p ^ s') := Nat.mul_div_cancel' hdvd
      have hx_pos : 0 < x := by
        by_contra h0
        have hx0 : x = 0 := Nat.eq_zero_of_not_pos h0
        rw [hx0, mul_zero] at hmul_x; omega
      have hpow2 : 2 ^ (N' + 1) * y = 2 * (2 ^ N' * y) := by rw [pow_succ']; ring
      have hlt' : C' < 2 ^ N' * y := by omega
      have h2_eq : p ^ s' * (p * x + 1) = 2 * (2 ^ N' * y - C') := by
        have h1 : p ^ s' * (p * x) = p ^ (s' + 1) * x := by rw [pow_succ]; ring
        have h3 : p ^ s' * (p * x + 1) = p ^ (s' + 1) * x + p ^ s' := by rw [mul_add, mul_one, h1]
        omega
      have hx_odd : x % 2 = 1 := by
        have hpar : (p ^ s' * (p * x + 1)) % 2 = 0 := by rw [h2_eq]; omega
        rw [Nat.mul_mod, hps_odd] at hpar
        have hpx : (p * x + 1) % 2 = 0 := by omega
        have hm : (p * x) % 2 = 1 := by omega
        rw [Nat.mul_mod, hp_odd] at hm; omega
      have h2step : 2 * ((p * x + 1) / 2) = p * x + 1 := by
        have hm : (p * x) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hx_odd]
        omega
      have hmul_next : p ^ s' * ((p * x + 1) / 2) = 2 ^ N' * y - C' := by
        have h2mul : 2 * (p ^ s' * ((p * x + 1) / 2)) = 2 * (2 ^ N' * y - C') := by
          calc 2 * (p ^ s' * ((p * x + 1) / 2)) = p ^ s' * (2 * ((p * x + 1) / 2)) := by ring
            _ = p ^ s' * (p * x + 1) := by rw [h2step]
            _ = 2 * (2 ^ N' * y - C') := h2_eq
        omega
      have hdvd' : p ^ s' ∣ (2 ^ N' * y - C') := ⟨(p * x + 1) / 2, hmul_next.symm⟩
      have hstep : affCompStepNat p x = (2 ^ N' * y - C') / p ^ s' := by
        unfold affCompStepNat; simp only [hx_odd, one_ne_zero, ↓reduceIte]
        rw [← hmul_next, Nat.mul_div_cancel_left _ (Nat.pow_pos hp_pos)]
      obtain ⟨_, hiter', hphi'⟩ := ih hlt' hdvd'
      rw [Function.iterate_succ_apply, affPhiPrefixNat]
      simp only [hx_odd, one_ne_zero, ↓reduceIte, hstep]
      exact ⟨hx_pos, hiter', by rw [hphi']⟩

/-- **Universal All-Odd-Prime Pure Translation Commutator & Reverse-Word Transitivity (`[JF3A]` + `[JG3A]`)**:
For EVERY odd `p` (`p % 2 = 1`) and EVERY `M ≥ 1` with `Nat.Coprime M (2 * p)`:
1. The commutator `τ := T_p ∘ D ∘ T_p⁻¹ ∘ D⁻¹` on `ZMod M` equals pure translation `u ↦ u + (2 * p)⁻¹`,
2. For EVERY `u0, u1 : ZMod M`, there exists a head-last reverse word `w : List Bool` sending `u0 ↦ u1`
   in `ZMod M`, i.e., `((p ^ revWordRCount w : ℕ) : ZMod M) * u1 = ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst p w : ZMod M)`! -/
theorem all_odd_prime_commutator_and_word_transitivity {p M : ℕ}
    (hM : 1 ≤ M) (hcop : Nat.Coprime M (2 * p)) :
    let _ : NeZero M := ⟨by omega⟩
    let u2 : (ZMod M)ˣ := (ZMod.isUnit_iff_coprime 2 M).mpr (hcop.coprime_dvd_right (dvd_mul_right 2 p)).symm |>.unit
    let up : (ZMod M)ˣ := (ZMod.isUnit_iff_coprime p M).mpr (hcop.coprime_dvd_right (dvd_mul_left p 2)).symm |>.unit
    (∀ u : ZMod M,
      let D : ZMod M → ZMod M := fun x => 2 * x
      let Dinv : ZMod M → ZMod M := fun x => (u2⁻¹ : (ZMod M)ˣ) * x
      let R : ZMod M → ZMod M := fun x => (up⁻¹ : (ZMod M)ˣ) * (2 * x - 1)
      let T : ZMod M → ZMod M := fun x => Dinv (R x)
      let Tinv : ZMod M → ZMod M := fun x => (p : ZMod M) * x + (u2⁻¹ : (ZMod M)ˣ)
      T (D (Tinv (Dinv u))) = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)) ∧
    (∀ u0 u1 : ZMod M, ∃ w : List Bool,
      ((p ^ revWordRCount w : ℕ) : ZMod M) * u1 =
        ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst p w : ZMod M)) := by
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
  -- Define `permD` and `permR` in the finite group `Equiv.Perm (ZMod M)`!
  let permD : Equiv.Perm (ZMod M) :=
    { toFun := fun x => 2 * x
      invFun := fun x => (u2⁻¹ : (ZMod M)ˣ) * x
      left_inv := fun x => by
        calc (u2⁻¹ : (ZMod M)ˣ) * (2 * x) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * x := by ring
          _ = x := by rw [hu2_inv, one_mul]
      right_inv := fun x => by
        calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * x) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * x := by ring
          _ = x := by rw [hu2_inv, one_mul] }
  let permR : Equiv.Perm (ZMod M) :=
    { toFun := fun x => (up⁻¹ : (ZMod M)ˣ) * (2 * x - 1)
      invFun := fun x => (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * x + 1)
      left_inv := fun x => by
        calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * x - 1)) + 1)
            = (u2⁻¹ : (ZMod M)ˣ) * (((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * x - 1) + 1) := by ring
          _ = (u2⁻¹ : (ZMod M)ˣ) * (2 * x) := by rw [hup_inv, one_mul]; ring
          _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * x := by ring
          _ = x := by rw [hu2_inv, one_mul]
      right_inv := fun x => by
        calc (up⁻¹ : (ZMod M)ˣ) * (2 * ((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * x + 1)) - 1)
            = (up⁻¹ : (ZMod M)ˣ) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * x + 1) - 1) := by ring
          _ = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * x := by rw [hu2_inv, one_mul]; ring
          _ = x := by rw [hup_inv, one_mul] }
  -- Part 1: Pure translation commutator!
  have hcomm : ∀ u : ZMod M,
      (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * (2 * ((p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1)) =
        u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by
    intro u
    calc (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * (2 * ((p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1))
        = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * u + 1)) - 1)) := by ring
      _ = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * ((p : ZMod M) * u + 1) - 1)) := by rw [hu2_inv, one_mul]
      _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * u +
            (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by ring
      _ = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, hup_inv, mul_one, one_mul]
  refine ⟨hcomm, ?_⟩
  -- Part 2: Realize `permD`, `permR`, their inverses, `permTau`, and `permTau ^ j` by `List Bool` words!
  let Realizes (w : List Bool) (g : Equiv.Perm (ZMod M)) : Prop :=
    ∀ u : ZMod M, ((p ^ revWordRCount w : ℕ) : ZMod M) * (g u) =
      ((2 ^ w.length : ℕ) : ZMod M) * u - (revWordConst p w : ZMod M)
  have hReal_nil : Realizes [] 1 := by
    intro u; simp [revWordRCount, revWordConst]
  have hReal_D : Realizes [false] permD := by
    intro u; simp [permD, revWordRCount, revWordConst]
  have hReal_R : Realizes [true] permR := by
    intro u
    simp only [List.length_singleton, revWordRCount, revWordConst, pow_one, pow_zero, mul_zero, zero_add,
      Nat.cast_one, permR, Equiv.coe_fn_mk]
    calc (p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * u - 1))
        = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) := by ring
      _ = 2 * u - 1 := by rw [hup_inv, one_mul]
  have hReal_mul : ∀ {w1 w2 g1 g2}, Realizes w1 g1 → Realizes w2 g2 → Realizes (w1 ++ w2) (g1 * g2) := by
    intro w1 w2 g1 g2 h1 h2 u
    obtain ⟨hR, hC, _⟩ := revWord_append_b11 p w1 w2
    rw [List.length_append, hR, hC, Equiv.Perm.mul_apply]
    push_cast
    rw [pow_add, pow_add]
    have h1' := h1 (g2 u)
    have h2' := h2 u
    push_cast at h1' h2'
    calc (p : ZMod M) ^ revWordRCount w1 * (p : ZMod M) ^ revWordRCount w2 * g1 (g2 u)
        = (p : ZMod M) ^ revWordRCount w2 * ((p : ZMod M) ^ revWordRCount w1 * g1 (g2 u)) := by ring
      _ = (p : ZMod M) ^ revWordRCount w2 * ((2 : ZMod M) ^ w1.length * g2 u - (revWordConst p w1 : ZMod M)) := by rw [h1']
      _ = (2 : ZMod M) ^ w1.length * ((p : ZMod M) ^ revWordRCount w2 * g2 u) -
            (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M) := by ring
      _ = (2 : ZMod M) ^ w1.length * ((2 : ZMod M) ^ w2.length * u - (revWordConst p w2 : ZMod M)) -
            (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M) := by rw [h2']
      _ = (2 : ZMod M) ^ w1.length * (2 : ZMod M) ^ w2.length * u -
            ((2 : ZMod M) ^ w1.length * (revWordConst p w2 : ZMod M) +
              (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M)) := by ring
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
    rw [hinv]
    exact hReal_pow hw (orderOf g - 1)
  obtain ⟨wDinv, hDinv⟩ := hReal_inv hReal_D
  obtain ⟨wRinv, hRinv⟩ := hReal_inv hReal_R
  set permT : Equiv.Perm (ZMod M) := permD⁻¹ * permR
  have hReal_T : Realizes (wDinv ++ [true]) permT := hReal_mul hDinv hReal_R
  obtain ⟨wTinv, hTinv⟩ := hReal_inv hReal_T
  set permTau : Equiv.Perm (ZMod M) := permT * permD * permT⁻¹ * permD⁻¹
  have hReal_Tau : Realizes (((wDinv ++ [true]) ++ [false]) ++ wTinv ++ wDinv) permTau :=
    hReal_mul (hReal_mul (hReal_mul hReal_T hReal_D) hTinv) hDinv
  have hTau_eq : ∀ u : ZMod M, permTau u = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by
    intro u
    have hTinv_eq : ∀ x : ZMod M, permT⁻¹ x = (p : ZMod M) * x + (u2⁻¹ : (ZMod M)ˣ) := by
      intro x
      change (permR⁻¹ * permD) x = (p : ZMod M) * x + (u2⁻¹ : (ZMod M)ˣ)
      simp only [Equiv.Perm.mul_apply, permR, permD, Equiv.coe_fn_mk]
      calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * (2 * x) + 1)
          = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * x) + (u2⁻¹ : (ZMod M)ˣ) := by ring
        _ = (p : ZMod M) * x + (u2⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, one_mul]
    simp only [permTau, Equiv.Perm.mul_apply, hTinv_eq]
    exact hcomm u
  have hTau_pow : ∀ (j : ℕ) (u : ZMod M),
      (permTau ^ j) u = u + (j : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)) := by
    intro j
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hTau_eq]
      push_cast; ring
  intro u0 u1
  set j : ℕ := ((u1 - u0) * (2 * (p : ZMod M))).val
  obtain ⟨wj, hwj⟩ := hReal_pow hReal_Tau j
  refine ⟨wj, ?_⟩
  have hhit : (permTau ^ j) u0 = u1 := by
    rw [hTau_pow, ZMod.natCast_zmod_val]
    calc u0 + (u1 - u0) * (2 * (p : ZMod M)) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ))
        = u0 + (u1 - u0) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ))) := by ring
      _ = u1 := by rw [hu2_inv, hup_inv, mul_one, mul_one]; ring
  have hspec := hwj u0
  rwa [hhit] at hspec

/-- **`5x + 1` Joint `(ZMod M) × (ZMod 5)` Pure Translation Commutator & Complete Joint Reverse-Word Transitivity (`[JG3C]`++)**:
For EVERY `M ≥ 1` with `Nat.Coprime M 10`, the commutator `τ := T_5 ∘ D ∘ T_5⁻¹ ∘ D⁻¹` acts on
`ZMod M × ZMod 5` as **`(u, k) ↦ (u + 10⁻¹, k + 2)`** (`τ^5` translates `u` fixing `k`, `τ^M` translates `k`
fixing `u`), giving complete joint reverse-word transitivity for EVERY `(u0, k0)` and `(u1, k1)`! -/
theorem five_x_plus_one_joint_modM_mod5_commutator_transitivity {M : ℕ}
    (hM : 1 ≤ M) (hcop : Nat.Coprime M 10) :
    let _ : NeZero M := ⟨by omega⟩
    let u2 : (ZMod M)ˣ := (ZMod.isUnit_iff_coprime 2 M).mpr (hcop.coprime_dvd_right (by decide : 2 ∣ 10)).symm |>.unit
    let u5 : (ZMod M)ˣ := (ZMod.isUnit_iff_coprime 5 M).mpr (hcop.coprime_dvd_right (by decide : 5 ∣ 10)).symm |>.unit
    (∀ (u : ZMod M) (k : ZMod 5),
      let D : ZMod M × ZMod 5 → ZMod M × ZMod 5 := fun x => (2 * x.1, 2 * x.2)
      let Dinv : ZMod M × ZMod 5 → ZMod M × ZMod 5 := fun x => ((u2⁻¹ : (ZMod M)ˣ) * x.1, 3 * x.2)
      let R : ZMod M × ZMod 5 → ZMod M × ZMod 5 := fun x => ((u5⁻¹ : (ZMod M)ˣ) * (2 * x.1 - 1), 2 * x.2 + 1)
      let T : ZMod M × ZMod 5 → ZMod M × ZMod 5 := fun x => Dinv (R x)
      let Tinv : ZMod M × ZMod 5 → ZMod M × ZMod 5 := fun x => (5 * x.1 + (u2⁻¹ : (ZMod M)ˣ), x.2 - 3)
      T (D (Tinv (Dinv (u, k)))) = (u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ), k + 2)) ∧
    (∀ (u0 u1 : ZMod M) (k0 k1 : ZMod 5), ∃ w : List Bool,
      ((5 ^ revWordRCount w : ℕ) : ZMod M) * u1 =
        ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst 5 w : ZMod M) ∧
      (revWordPhi w : ZMod 5) + (2 : ZMod 5) ^ w.length * k0 = k1) := by
  dsimp only
  have : NeZero M := ⟨by omega⟩
  have hcop2 : Nat.Coprime 2 M := (hcop.coprime_dvd_right (by decide : 2 ∣ 10)).symm
  have hcop5 : Nat.Coprime 5 M := (hcop.coprime_dvd_right (by decide : 5 ∣ 10)).symm
  set u2 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime 2 M).mpr hcop2).unit
  set u5 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime 5 M).mpr hcop5).unit
  have hu2 : ((u2 : (ZMod M)ˣ) : ZMod M) = 2 := IsUnit.unit_spec _
  have hu5 : ((u5 : (ZMod M)ˣ) : ZMod M) = 5 := IsUnit.unit_spec _
  have hu2_inv : (2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u2
  have hu5_inv : (5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu5]; exact Units.mul_inv u5
  have h23_5 : (2 : ZMod 5) * 3 = 1 := rfl
  let permD : Equiv.Perm (ZMod M × ZMod 5) :=
    { toFun := fun x => (2 * x.1, 2 * x.2)
      invFun := fun x => ((u2⁻¹ : (ZMod M)ˣ) * x.1, 3 * x.2)
      left_inv := fun ⟨u, k⟩ => Prod.ext
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
              _ = u := by rw [hu2_inv, one_mul])
        (by calc (3 : ZMod 5) * (2 * k) = ((2 : ZMod 5) * 3) * k := by ring
              _ = k := by rw [h23_5, one_mul])
      right_inv := fun ⟨u, k⟩ => Prod.ext
        (by calc (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
              _ = u := by rw [hu2_inv, one_mul])
        (by calc (2 : ZMod 5) * (3 * k) = ((2 : ZMod 5) * 3) * k := by ring
              _ = k := by rw [h23_5, one_mul]) }
  let permR : Equiv.Perm (ZMod M × ZMod 5) :=
    { toFun := fun x => ((u5⁻¹ : (ZMod M)ˣ) * (2 * x.1 - 1), 2 * x.2 + 1)
      invFun := fun x => ((u2⁻¹ : (ZMod M)ˣ) * (5 * x.1 + 1), 3 * (x.2 - 1))
      left_inv := fun ⟨u, k⟩ => Prod.ext
        (by calc (u2⁻¹ : (ZMod M)ˣ) * (5 * ((u5⁻¹ : (ZMod M)ˣ) * (2 * u - 1)) + 1)
              = (u2⁻¹ : (ZMod M)ˣ) * (((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) + 1) := by ring
            _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by rw [hu5_inv, one_mul]; ring
            _ = u := by rw [hu2_inv, one_mul])
        (by calc (3 : ZMod 5) * (2 * k + 1 - 1) = ((2 : ZMod 5) * 3) * k := by ring
            _ = k := by rw [h23_5, one_mul])
      right_inv := fun ⟨u, k⟩ => Prod.ext
        (by calc (u5⁻¹ : (ZMod M)ˣ) * (2 * ((u2⁻¹ : (ZMod M)ˣ) * (5 * u + 1)) - 1)
              = (u5⁻¹ : (ZMod M)ˣ) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (5 * u + 1) - 1) := by ring
            _ = ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * u := by rw [hu2_inv, one_mul]; ring
            _ = u := by rw [hu5_inv, one_mul])
        (by calc (2 : ZMod 5) * (3 * (k - 1)) + 1 = ((2 : ZMod 5) * 3) * (k - 1) + 1 := by ring
            _ = k := by rw [h23_5, one_mul]; ring) }
  have hcomm : ∀ (u : ZMod M) (k : ZMod 5),
      ((u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * (2 * (5 * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1)),
        (3 : ZMod 5) * (2 * (2 * (3 * k - 3)) + 1)) =
      (u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ), k + 2) := by
    intro u k
    apply Prod.ext
    · calc (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * (2 * (5 * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1))
          = (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (5 * u + 1)) - 1)) := by ring
        _ = (u2⁻¹ : (ZMod M)ˣ) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * (5 * u + 1) - 1)) := by rw [hu2_inv, one_mul]
        _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * u +
              (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) := by ring
        _ = u + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, hu5_inv, mul_one, one_mul]
    · have h12 : (3 : ZMod 5) * 4 * 3 = 1 := rfl
      have h33 : (3 : ZMod 5) * (-11) = 2 := rfl
      calc (3 : ZMod 5) * (2 * (2 * (3 * k - 3)) + 1)
          = ((3 : ZMod 5) * 4 * 3) * k + (3 : ZMod 5) * (-11) := by ring
        _ = k + 2 := by rw [h12, h33, one_mul]
  refine ⟨hcomm, ?_⟩
  let Realizes (w : List Bool) (g : Equiv.Perm (ZMod M × ZMod 5)) : Prop :=
    ∀ x : ZMod M × ZMod 5,
      ((5 ^ revWordRCount w : ℕ) : ZMod M) * (g x).1 =
        ((2 ^ w.length : ℕ) : ZMod M) * x.1 - (revWordConst 5 w : ZMod M) ∧
      (revWordPhi w : ZMod 5) + (2 : ZMod 5) ^ w.length * x.2 = (g x).2
  have hReal_nil : Realizes [] 1 := by
    intro ⟨u, k⟩; simp [revWordRCount, revWordConst, revWordPhi]
  have hReal_D : Realizes [false] permD := by
    intro ⟨u, k⟩; simp [permD, revWordRCount, revWordConst, revWordPhi]
  have hReal_R : Realizes [true] permR := by
    intro ⟨u, k⟩
    simp only [List.length_singleton, revWordRCount, revWordConst, revWordPhi, pow_one, pow_zero,
      mul_zero, zero_add, add_zero, Nat.cast_one, permR, Equiv.coe_fn_mk]
    refine ⟨?_, by ring⟩
    calc (5 : ZMod M) * ((u5⁻¹ : (ZMod M)ˣ) * (2 * u - 1))
        = ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) := by ring
      _ = 2 * u - 1 := by rw [hu5_inv, one_mul]
  have hReal_mul : ∀ {w1 w2 g1 g2}, Realizes w1 g1 → Realizes w2 g2 → Realizes (w1 ++ w2) (g1 * g2) := by
    intro w1 w2 g1 g2 h1 h2 x
    obtain ⟨hR, hC, hP⟩ := revWord_append_b11 5 w1 w2
    rw [List.length_append, hR, hC, hP, Equiv.Perm.mul_apply]
    obtain ⟨h1a, h1b⟩ := h1 (g2 x)
    obtain ⟨h2a, h2b⟩ := h2 x
    push_cast at h1a h2a ⊢
    rw [pow_add, pow_add, pow_add]
    refine ⟨?_, ?_⟩
    · calc (5 : ZMod M) ^ revWordRCount w1 * (5 : ZMod M) ^ revWordRCount w2 * (g1 (g2 x)).1
          = (5 : ZMod M) ^ revWordRCount w2 * ((5 : ZMod M) ^ revWordRCount w1 * (g1 (g2 x)).1) := by ring
        _ = (5 : ZMod M) ^ revWordRCount w2 * ((2 : ZMod M) ^ w1.length * (g2 x).1 - (revWordConst 5 w1 : ZMod M)) := by rw [h1a]
        _ = (2 : ZMod M) ^ w1.length * ((5 : ZMod M) ^ revWordRCount w2 * (g2 x).1) -
              (5 : ZMod M) ^ revWordRCount w2 * (revWordConst 5 w1 : ZMod M) := by ring
        _ = (2 : ZMod M) ^ w1.length * ((2 : ZMod M) ^ w2.length * x.1 - (revWordConst 5 w2 : ZMod M)) -
              (5 : ZMod M) ^ revWordRCount w2 * (revWordConst 5 w1 : ZMod M) := by rw [h2a]
        _ = (2 : ZMod M) ^ w1.length * (2 : ZMod M) ^ w2.length * x.1 -
              ((2 : ZMod M) ^ w1.length * (revWordConst 5 w2 : ZMod M) +
                (5 : ZMod M) ^ revWordRCount w2 * (revWordConst 5 w1 : ZMod M)) := by ring
    · rw [← h1b, ← h2b]; ring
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
    rw [hinv]
    exact hReal_pow hw (orderOf g - 1)
  obtain ⟨wDinv, hDinv⟩ := hReal_inv hReal_D
  obtain ⟨wRinv, hRinv⟩ := hReal_inv hReal_R
  set permT : Equiv.Perm (ZMod M × ZMod 5) := permD⁻¹ * permR
  have hReal_T : Realizes (wDinv ++ [true]) permT := hReal_mul hDinv hReal_R
  obtain ⟨wTinv, hTinv⟩ := hReal_inv hReal_T
  set permTau : Equiv.Perm (ZMod M × ZMod 5) := permT * permD * permT⁻¹ * permD⁻¹
  have hReal_Tau : Realizes (((wDinv ++ [true]) ++ [false]) ++ wTinv ++ wDinv) permTau :=
    hReal_mul (hReal_mul (hReal_mul hReal_T hReal_D) hTinv) hDinv
  have hTau_eq : ∀ x : ZMod M × ZMod 5,
      permTau x = (x.1 + (u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ), x.2 + 2) := by
    intro ⟨u, k⟩
    have hTinv_eq : ∀ y : ZMod M × ZMod 5, permT⁻¹ y = (5 * y.1 + (u2⁻¹ : (ZMod M)ˣ), y.2 - 3) := by
      intro ⟨y1, y2⟩
      change (permR⁻¹ * permD) (y1, y2) = (5 * y1 + (u2⁻¹ : (ZMod M)ˣ), y2 - 3)
      simp only [Equiv.Perm.mul_apply, permR, permD, Equiv.coe_fn_mk]
      apply Prod.ext
      · calc (u2⁻¹ : (ZMod M)ˣ) * (5 * (2 * y1) + 1)
            = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (5 * y1) + (u2⁻¹ : (ZMod M)ˣ) := by ring
          _ = 5 * y1 + (u2⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, one_mul]
      · calc (3 : ZMod 5) * (2 * y2 - 1) = ((2 : ZMod 5) * 3) * y2 - 3 := by ring
          _ = y2 - 3 := by rw [h23_5, one_mul]
    simp only [permTau, Equiv.Perm.mul_apply, hTinv_eq]
    exact hcomm u k
  have hTau_pow : ∀ (j : ℕ) (x : ZMod M × ZMod 5),
      (permTau ^ j) x = (x.1 + (j : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ)), x.2 + 2 * (j : ZMod 5)) := by
    intro j
    induction j with
    | zero => intro ⟨u, k⟩; simp
    | succ j ih =>
      intro ⟨u, k⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hTau_eq]
      apply Prod.ext <;> (push_cast; ring)
  intro u0 u1 k0 k1
  -- Set `j := 5 * j1 + M * j2`: `5 * j1` shifts `u0 ↦ u1` fixing `k`, `M * j2` shifts `k0 ↦ k1` fixing `u`!
  have hcop2M5 : Nat.Coprime (2 * M) 5 := (by decide : Nat.Coprime 2 5).mul_left hcop5.symm
  rcases (ZMod.isUnit_iff_coprime (2 * M) 5).mpr hcop2M5 with ⟨u2M5, hu2M5⟩
  set j1 : ℕ := ((u1 - u0) * (2 : ZMod M)).val
  set j2 : ℕ := ((k1 - k0) * ((u2M5⁻¹ : (ZMod 5)ˣ) : ZMod 5)).val
  set j : ℕ := 5 * j1 + M * j2
  obtain ⟨wj, hwj⟩ := hReal_pow hReal_Tau j
  refine ⟨wj, ?_⟩
  have hhit : (permTau ^ j) (u0, k0) = (u1, k1) := by
    rw [hTau_pow]
    apply Prod.ext
    · dsimp only [j]; push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      calc u0 + 5 * ((u1 - u0) * 2) * ((u2⁻¹ : (ZMod M)ˣ) * (u5⁻¹ : (ZMod M)ˣ))
          = u0 + (u1 - u0) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((5 : ZMod M) * (u5⁻¹ : (ZMod M)ˣ))) := by ring
        _ = u1 := by rw [hu2_inv, hu5_inv, mul_one, mul_one]; ring
    · dsimp only [j]; push_cast
      have h5z : (5 : ZMod 5) = 0 := rfl
      rw [h5z, zero_mul, zero_add, ZMod.natCast_zmod_val]
      have h2M_inv : (2 * (M : ZMod 5)) * ((u2M5⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 1 := by
        have hcast : (2 * (M : ZMod 5)) = ((2 * M : ℕ) : ZMod 5) := by push_cast; rfl
        rw [hcast, ← hu2M5]; exact Units.mul_inv u2M5
      calc k0 + 2 * ((M : ZMod 5) * ((k1 - k0) * ((u2M5⁻¹ : (ZMod 5)ˣ) : ZMod 5)))
          = k0 + (k1 - k0) * ((2 * (M : ZMod 5)) * ((u2M5⁻¹ : (ZMod 5)ˣ) : ZMod 5)) := by ring
        _ = k1 := by rw [h2M_inv, mul_one]; ring
  have hspec := hwj (u0, k0)
  rw [hhit] at hspec
  exact hspec

end UniversalReverseWordAndCommutator

/-!
## §2. Universal All-Mersenne-Prime (`∀ r ≥ 2`, Prime `p = 2^r - 1`) Complete Profinite `ℤ̂ × H_p` Graph Density & `3x + 1` Full-Sphere `ℤ̂ × ℤ_[3]^×` (`[JF3]` + `[JG3B]`++)
-/

section UniversalProfiniteMersenneDensity

private theorem mersenne_odd_b11 {r : ℕ} (hr : 2 ≤ r) : Odd ((2 ^ r - 1 : ℕ) : ℤ) := by
  have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
  refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
  omega

private theorem mersenne_ge_three_b11 {r : ℕ} (hr : 2 ≤ r) : 3 ≤ 2 ^ r - 1 := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  omega

private theorem two_pow_lt_mersenne_b11 {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    2 ^ j < 2 ^ r - 1 := by
  have h1 : 2 ^ j ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h3 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Surjectivity of `t ↦ (2 : ZMod (p^L))^t` onto `H_{p, L}` (`mersenneSubgroupPred r L`) for ALL `L ≥ 1`! -/
private theorem mersenne_two_pow_surj_subgroup_b11 {r L : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hL : 1 ≤ L) :
    let p : ℕ := 2 ^ r - 1
    ∀ z : ZMod (p ^ L), mersenneSubgroupPred r L z →
      ∃ t < r * p ^ (L - 1), (2 : ZMod (p ^ L)) ^ t = z := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b11 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b11 hr
  have hcop2p : Nat.Coprime 2 p := by
    have hodd : p % 2 = 1 := by rcases ha with ⟨q, hq⟩; omega
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hu2 : IsUnit (2 : ZMod (p ^ L)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ L)).mpr (hcop2p.pow_right L)
  have hord := (mersenne_prime_automatic_order_laws hr hp hL).2.2
  have hH_card := (mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction hr hp hL).2.2.2.1
  set H : Finset (ZMod (p ^ L)) := (Finset.univ : Finset (ZMod (p ^ L))).filter (mersenneSubgroupPred r L)
  have hmaps : ∀ t ∈ Finset.range (r * p ^ (L - 1)), ((2 : ZMod (p ^ L)) ^ t) ∈ H := by
    intro t _
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, mersenneSubgroupPred]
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
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b11 hr (Nat.mod_lt t (by omega)))]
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
      change r * p ^ (L - 1) ≤ t2 - t1 at hle
      omega
    · exact heqt
    · exfalso
      have hpow : (2 : ZMod (p ^ L)) ^ (t1 - t2) = 1 := by
        apply (hu2.pow t2).mul_left_cancel
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), heq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      change r * p ^ (L - 1) ≤ t1 - t2 at hle
      omega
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

/-- **Universal All-Mersenne `0 mod M` Joint `p`-Adic Family (`[JF3]` + `[JG3B]`++)**:
For EVERY Mersenne prime `p = 2^r - 1`, `M ≥ 1` coprime to `2p`, `L ≥ 1`, lower bound `B`,
and `(Yt, Zt) ∈ ZMod (p^L) × H_{p, L}`, produces `y ≥ B` (`affReachesOne p y`) with
`p * Φ_p(y) = -zy`, `y ≡ 0 (mod M)`, `y ≡ Yt (mod p^L)`, AND `zy ≡ Zt (mod p^L)`! -/
private theorem mersenne_zero_mod_M_family_b11 {r M L : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hM : 1 ≤ M) (hcopM : Nat.Coprime M (2 * (2 ^ r - 1)))
    (hL1 : 1 ≤ L) :
    let p : ℕ := 2 ^ r - 1
    ∀ (B : ℕ) (Yt Zt : ZMod (p ^ L)) (j' : ℕ), j' < r →
      (Zt.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) →
      ∃ (y : ℕ) (zy : ℤ),
        B ≤ y ∧
        affReachesOne p y ∧
        (p : ℤ_[2]) * affPhi (p : ℤ) 1 (mersenne_odd_b11 hr) (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = -(zy : ℤ_[2]) ∧
        (y : ZMod M) = 0 ∧
        (y : ZMod (p ^ L)) = Yt ∧
        (zy : ZMod (p ^ L)) = Zt := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  intro B Yt Zt j' hj'_lt hZt_modp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b11 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b11 hr
  have ha_odd : p % 2 = 1 := by rcases ha with ⟨q, hq⟩; omega
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 (2 ^ r - 1))).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left (2 ^ r - 1) 2)).symm
  have hPhi1 : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 :=
    (mersenne_prime_affPhi_exact_a_adic_sphere hr hp).1
  have h2r_one_p : (2 : ZMod p) ^ r = 1 := by
    have hmod : 2 ^ r ≡ 1 [MOD p] := by
      have h1 : 2 ^ r = 1 + p := by omega
      rw [h1, Nat.ModEq, Nat.add_mod_right]
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
  -- Closed-form all-`e` `0 mod M` word `wTot := u0Word ++ f_p^e`!
  set EM : ℕ := orderOf (((2 ^ r : ℕ) : ZMod M))
  have hEM1 : 1 ≤ EM := orderOf_unit_zmod_pos_b11 hM (hcop2M.pow_left r)
  set e : ℕ := EM.factorization p
  set u0Word : List Bool := true :: List.replicate (r * EM - 1) false
  set fWord : List Bool := true :: List.replicate (r - 1) false
  set feWord : List Bool := (List.replicate e fWord).flatten
  set wTot : List Bool := u0Word ++ feWord
  have hEM_r_ge2 : 2 ≤ r * EM := by
    calc 2 ≤ r := hr
      _ = r * 1 := (mul_one r).symm
      _ ≤ r * EM := Nat.mul_le_mul_left r hEM1
  have hu0_len : u0Word.length = r * EM := by simp [u0Word]; omega
  have hu0_R : revWordRCount u0Word = 1 := by
    simp [u0Word, revWordRCount, (revWord_replicate_false_b11 p (r * EM - 1)).1]
  have hu0_C : revWordConst p u0Word = 1 := by
    simp [u0Word, revWordConst, (revWord_replicate_false_b11 p (r * EM - 1)).1,
      (revWord_replicate_false_b11 p (r * EM - 1)).2.1]
  have hu0_Phi : revWordPhi u0Word = 1 := by
    simp [u0Word, revWordPhi, (revWord_replicate_false_b11 p (r * EM - 1)).2.2]
  have hf_len : fWord.length = r := by simp [fWord]; omega
  have hf_R : revWordRCount fWord = 1 := by
    simp [fWord, revWordRCount, (revWord_replicate_false_b11 p (r - 1)).1]
  have hf_C : revWordConst p fWord = 1 := by
    simp [fWord, revWordConst, (revWord_replicate_false_b11 p (r - 1)).1,
      (revWord_replicate_false_b11 p (r - 1)).2.1]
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
        have : 4 ≤ 2 ^ r := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        omega
      have h1_eq : p ^ revWordRCount fWord * 1 = 2 ^ fWord.length * 1 - revWordConst p fWord := by
        rw [hf_R, hf_C, hf_len]; simp [p]
      obtain ⟨hcomp_le, hcomp_eq⟩ := revWord_fixed_compose_b11 ihe.2.2 ihe.2.1 h1_eq h1_le
      have hR := (revWord_append_b11 p fWord (List.replicate e' fWord).flatten).1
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
    have hupM : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).mpr hcoppM
    exact hupM.mul_left_cancel (by rw [mul_zero]; exact hpz0_M)
  have hu0_to_z0 : revWordConst p u0Word ≤ 2 ^ u0Word.length * 1 ∧
      p ^ revWordRCount u0Word * z0 = 2 ^ u0Word.length * 1 - revWordConst p u0Word := by
    rw [hu0_C, hu0_len, hu0_R, pow_one, mul_one]
    exact ⟨Nat.one_le_pow (r * EM) 2 (by decide), hpz0⟩
  obtain ⟨hwtot_le, hwtot_z0⟩ := revWord_fixed_compose_b11 hfe_fix.2.2 hfe_fix.2.1 hu0_to_z0.2 hu0_to_z0.1
  set Nt : ℕ := wTot.length
  set Ct : ℕ := revWordConst p wTot
  set Phit : ℕ := revWordPhi wTot
  have hwtot_R : revWordRCount wTot = e + 1 := by
    dsimp only [wTot]
    rw [(revWord_append_b11 p u0Word feWord).1, hu0_R, hfe_fix.1, add_comm]
  have hwtot_z0' : p ^ (e + 1) * z0 = 2 ^ Nt - Ct := by
    change p ^ revWordRCount wTot * z0 = 2 ^ Nt * 1 - Ct at hwtot_z0
    rwa [hwtot_R, mul_one] at hwtot_z0
  -- Compare `z0` along `wTot` vs `u0Word` via `Int.cast_injective` on `ℤ_[2]`!
  have hzv0_eq : (2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) = (2 : ℤ) ^ (r * EM) - (p : ℤ) := by
    have hz0_pos : 0 < z0 := by
      have hge4 : 4 ≤ 2 ^ (r * EM) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (r * EM) := Nat.pow_le_pow_right (by decide) hEM_r_ge2
      by_contra h0; have hz00 : z0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz00, mul_zero] at hpz0; omega
    have hlt_tot : Ct < 2 ^ Nt * 1 := by
      have h1 : 0 < p ^ (e + 1) * z0 := Nat.mul_pos (Nat.pow_pos hp.pos) hz0_pos
      rw [mul_one]; omega
    have hdvd_tot : p ^ revWordRCount wTot ∣ (2 ^ Nt * 1 - Ct) := by
      rw [hwtot_R, mul_one]; exact ⟨z0, hwtot_z0'.symm⟩
    have hpb_tot := revWord_pullback_law ha_odd wTot 1 hlt_tot hdvd_tot
    have hz0_eq_tot : (2 ^ Nt * 1 - Ct) / p ^ revWordRCount wTot = z0 := by
      rw [hwtot_R, mul_one, ← hwtot_z0', Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
    rw [hz0_eq_tot] at hpb_tot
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
    have hu1 := affPhi_nat_unroll_b11 ha Nt z0
    rw [hpb_tot.2.1, hpb_tot.2.2, Nat.cast_one] at hu1
    have hu2 := affPhi_nat_unroll_b11 ha (r * EM) z0
    rw [hpb_u0.2.1, hpb_u0.2.2, Nat.cast_one] at hu2
    have hm1 := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu1
    have hm2 := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu2
    have hEq2 : (((2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) : ℤ) : ℤ_[2]) =
        (((2 : ℤ) ^ (r * EM) - (p : ℤ) : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination (hm1 - hm2) + ((2 : ℤ_[2]) ^ Nt - (2 : ℤ_[2]) ^ (r * EM)) * hPhi1
    exact Int.cast_injective hEq2
  -- Define `K0 := p^(e+2) * z0 - (2^Nt - p * Phit)` and prove `(K0 : ZMod p) = -1`!
  set K0 : ℤ := (p : ℤ) ^ (e + 2) * (z0 : ℤ) - ((2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ))
  have hK0_modp : (K0 : ZMod p) = -1 := by
    dsimp only [K0]
    rw [hzv0_eq]
    push_cast
    rw [ZMod.natCast_self, zero_pow (by omega : e + 2 ≠ 0), zero_mul, zero_sub, sub_zero]
    rw [pow_mul, h2r_one_p, one_pow]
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
      have h10 : (1 : ZMod p) = 0 := by linear_combination hproj
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one] at hv; omega
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndp).symm.pow_right L
  rcases huK0_is with ⟨uK0, huK0⟩
  -- Solve for `t < r * p^(L - 1)` in `ZMod (p ^ L)`!
  set rhs_t : ZMod (p ^ L) :=
    (((p ^ (e + 2) : ℕ) : ZMod (p ^ L)) * Yt - Zt) * ((uK0⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  have hK0_rhst : (K0 : ZMod (p ^ L)) * rhs_t = ((p ^ (e + 2) : ℕ) : ZMod (p ^ L)) * Yt - Zt := by
    dsimp only [rhs_t]; rw [← huK0, mul_left_comm, Units.mul_inv, mul_one]
  have hrhst_sub : mersenneSubgroupPred r L rhs_t := by
    refine ⟨j', hj'_lt, ?_⟩
    have hrcast : ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p) rhs_t = (rhs_t.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val rhs_t]; rw [map_natCast]
    have hZcast : ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p) Zt = (Zt.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Zt]; rw [map_natCast]
    have hproj := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) hK0_rhst
    simp only [map_mul, map_sub, map_intCast, map_natCast] at hproj
    rw [hrcast, hZcast, hK0_modp, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega : e + 2 ≠ 0),
        zero_mul, zero_sub, hZt_modp] at hproj
    have hEq : (rhs_t.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) := by linear_combination -hproj
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_t.val (2 ^ j') p).mp hEq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b11 hr hj'_lt)] at hmod
  obtain ⟨t, _, ht_eq⟩ := mersenne_two_pow_surj_subgroup_b11 hr hp hL1 rhs_t hrhst_sub
  have h2t_K0 : (2 : ZMod (p ^ L)) ^ t * (K0 : ZMod (p ^ L)) =
      ((p ^ (e + 2) : ℕ) : ZMod (p ^ L)) * Yt - Zt := by
    rw [ht_eq, mul_comm]; exact hK0_rhst
  -- Solve for `q` at level `L + e + 2 = e + 1 + (L + 1)` via shifted odd-prime LTE!
  set Nbig : ℕ := L + e + 2
  have hNbig_eq : e + 1 + (L + 1) = Nbig := by dsimp only [Nbig]; omega
  have : NeZero (p ^ Nbig) := ⟨pow_ne_zero Nbig hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ t) (p ^ L)).mpr ((hcop2p.pow_left t).pow_right L) with ⟨u2tL, hu2tL⟩
  set Xv : ℕ := (Yt * ((u2tL⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))).val
  have h2t_Xv : ((2 ^ t : ℕ) : ZMod (p ^ L)) * (Xv : ZMod (p ^ L)) = Yt := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val, ← hu2tL, mul_left_comm, Units.mul_inv, mul_one]
  rcases (ZMod.isUnit_iff_coprime (2 ^ (Nt + r)) (p ^ Nbig)).mpr
    ((hcop2p.pow_left (Nt + r)).pow_right Nbig) with ⟨u2Ntr, hu2Ntr⟩
  set rhs_q_Z : ZMod (p ^ Nbig) :=
    1 + (((p ^ (e + 2) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
      ((u2Ntr⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))
  have h2Ntr_rhsq : ((2 ^ (Nt + r) : ℕ) : ZMod (p ^ Nbig)) * (rhs_q_Z - 1) =
      ((p ^ (e + 2) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (p ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu2Ntr, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod : rhs_q_Z.val % p ^ (e + 1) = 1 := by
    have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero (e + 1) hp.ne_zero⟩
    have hproj : ZMod.castHom (pow_dvd_pow p (by omega : e + 1 ≤ Nbig)) (ZMod (p ^ (e + 1))) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow p (by omega : e + 1 ≤ Nbig)) (ZMod (p ^ (e + 1)))
          (1 + (((p ^ (e + 2) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
            ((u2Ntr⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))) := rfl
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
  have hsylow := odd_prime_pow_E_sylow_surj_b11 hp hp3 hnd1 hEM1 (L + 1)
  dsimp only at hsylow
  rw [← h2r_1p, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod
  set S : ℕ := (B + 1) * p ^ (e + 2)
  set q : ℕ := q0 + S * p ^ (L + 1)
  have hB_q_mod : ((2 ^ r) ^ EM) ^ q ≡ rhs_q_Z.val [MOD p ^ Nbig] := by
    have hpow1 : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ (p ^ (L + 1))) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q) =
        ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * p ^ (L + 1)), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    have hmod_shift : ((2 ^ r) ^ EM) ^ q ≡ ((2 ^ r) ^ EM) ^ q0 [MOD p ^ Nbig] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using hZ
    exact hmod_shift.trans hq0_mod
  -- Construct `u0 → v → y`!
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
      2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 := by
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
    have hpe2Z : (p : ℤ) ^ (e + 2) = (p : ℤ) * (p : ℤ) ^ (e + 1) := by
      rw [show e + 2 = (e + 1) + 1 by omega, pow_succ']
    zify [hle_u0, hqEM_ge1]
    have hpu0Z : (p : ℤ) * (u0 : ℤ) = (2 : ℤ) ^ (r * (q * EM + 1)) - 1 := by
      have hge := Nat.one_le_pow (r * (q * EM + 1)) 2 (by decide)
      zify [hge] at hpu0; exact hpu0
    have hz0Z : (p : ℤ) ^ (e + 1) * (z0 : ℤ) = (2 : ℤ) ^ Nt - (Ct : ℤ) := by
      have hle' : Ct ≤ 2 ^ Nt := by simpa using hwtot_le
      zify [hle'] at hwtot_z0'; exact hwtot_z0'
    rw [hpe2Z]
    linear_combination (2 : ℤ) ^ Nt * hpu0Z + h1Z - (p : ℤ) * hz0Z
  have hcong_Nbig : (p : ℤ) ^ Nbig ∣
      ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) := by
    have hz0 : ((((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) -
        (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) : ℤ) : ZMod (p ^ Nbig)) = 0 := by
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
  have hpe2_dvd_num : p ^ (e + 2) ∣ (2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1)) := by
    have hd_Z : (p : ℤ) ^ (e + 2) ∣
        ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : e + 2 ≤ Nbig)) hcong_Nbig
    have hd_Z' : (p : ℤ) ^ (e + 2) ∣ ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1)) := by
      have hrew : (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) =
          ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ))) +
            (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by ring
      rw [hrew]; exact dvd_add hd_Z (dvd_mul_right _ _)
    have hcast : ((2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) : ℕ) : ℤ) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hqEM_ge1]; push_cast; rfl
    rw [← hcast] at hd_Z'; exact_mod_cast hd_Z'
  have hpe1_dvd_u0 : p ^ revWordRCount wTot ∣ (2 ^ Nt * u0 - Ct) := by
    rw [hwtot_R]
    have hdiv_p : p * p ^ (e + 1) ∣ p * (2 ^ Nt * u0 - Ct) := by
      rw [hrel_u0, ← pow_succ']
      exact dvd_add hpe2_dvd_num (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdiv_p
  have hq_ge_S : S ≤ q := by
    dsimp only [q]
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * p ^ (L + 1) := Nat.mul_le_mul_left S (Nat.one_le_pow (L + 1) p hp.pos)
      _ ≤ q0 + S * p ^ (L + 1) := Nat.le_add_left _ _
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
    have hpos : 0 < 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 :=
      Nat.add_pos_left (Nat.mul_pos h1 hsub1) _
    have hp_mul : 0 < p * (2 ^ Nt * u0 - Ct) := by rw [hrel_u0]; exact hpos
    by_contra hle; push Not at hle
    have hsub0 : 2 ^ Nt * u0 - Ct = 0 := by omega
    rw [hsub0, mul_zero] at hp_mul; omega
  obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law ha_odd wTot u0 hlt_u0_Ct hpe1_dvd_u0
  set v : ℕ := (2 ^ Nt * u0 - Ct) / p ^ revWordRCount wTot
  have hpe2_v : p ^ (e + 2) * v = 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 := by
    have h1 : p ^ (e + 1) * v = 2 ^ Nt * u0 - Ct := by
      have h := Nat.mul_div_cancel' hpe1_dvd_u0
      change p ^ revWordRCount wTot * v = 2 ^ Nt * u0 - Ct at h
      rwa [hwtot_R] at h
    calc p ^ (e + 2) * v = p * (p ^ (e + 1) * v) := by rw [show e + 2 = (e + 1) + 1 by omega, pow_succ']; ring
      _ = p * (2 ^ Nt * u0 - Ct) := by rw [h1]
      _ = 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (e + 2) * z0 := hrel_u0
  have hv_ge : B ≤ v := by
    have h1 : 1 ≤ 2 ^ (Nt + r) := Nat.one_le_pow _ 2 (by decide)
    have h2 : S ≤ 2 ^ (r * (q * EM)) - 1 := by omega
    have h3 : S ≤ p ^ (e + 2) * v := by
      rw [hpe2_v]
      exact le_trans (le_trans h2 (Nat.le_mul_of_pos_left _ h1)) (Nat.le_add_right _ _)
    dsimp only [S] at h3
    rw [mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hp.pos)
    omega
  have hv_modM : (v : ZMod M) = 0 := by
    have h2rEM_M : (((2 ^ r : ℕ) : ZMod M) ^ EM) = 1 := pow_orderOf_eq_one _
    have h2rqEM_M : ((2 ^ (r * (q * EM)) : ℕ) : ZMod M) = 1 := by
      rw [← h2_qEM_eq, Nat.cast_pow, Nat.cast_pow, h2rEM_M, one_pow]
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) hpe2_v
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqEM_ge1, Nat.cast_one,
        h2rqEM_M, sub_self, mul_zero, zero_add, Nat.cast_mul, hz0_modM, mul_zero] at hcast
    exact ((ZMod.isUnit_iff_coprime (p ^ (e + 2)) M).mpr (hcoppM.pow_left (e + 2))).mul_left_cancel
      (by rw [mul_zero]; exact hcast)
  have hv_modL : (v : ZMod (p ^ L)) = (Xv : ZMod (p ^ L)) := by
    have hdiff_Z : (p : ℤ) ^ Nbig ∣ ((p : ℤ) ^ (e + 2) * ((v : ℤ) - (Xv : ℤ))) := by
      have hrew : (p : ℤ) ^ (e + 2) * ((v : ℤ) - (Xv : ℤ)) =
          (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (e + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by
        have hpe2Z : (p : ℤ) ^ (e + 2) * (v : ℤ) =
            (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) ^ (e + 2) * (z0 : ℤ) := by
          zify [hqEM_ge1] at hpe2_v; exact hpe2_v
        linarith
      rw [hrew]; exact hcong_Nbig
    have hL_dvd : (p : ℤ) ^ L ∣ ((v : ℤ) - (Xv : ℤ)) := by
      have hsplit : (p : ℤ) ^ Nbig = (p : ℤ) ^ (e + 2) * (p : ℤ) ^ L := by
        dsimp only [Nbig]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (e + 2) (by exact_mod_cast hp.ne_zero))).mp hdiff_Z
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - (Xv : ℤ)) (p ^ L)).mpr (by simpa using hL_dvd)
    push_cast at hz0; linear_combination hz0
  have hu0_spec := (mersenne_prime_exact_two_param_graph_bijection_and_sphere_fraction hr hp hL1).1 (q * EM) 0
  have hv_reach : affReachesOne p v := by
    rcases hu0_spec.1 with ⟨su, hsu⟩
    exact ⟨su + Nt, by rw [Function.iterate_add_apply, hv_iter, hsu]⟩
  set zv : ℤ := (2 : ℤ) ^ Nt * ((2 : ℤ) ^ (r * (q * EM + 1)) - (p : ℤ)) - (p : ℤ) * (Phit : ℤ)
  have hp_Phi_v : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = -(zv : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b11 ha Nt v
    rw [hv_iter, hv_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    have hPhi_u0 := hu0_spec.2
    have hle_p : p ≤ 2 ^ (r * (q * EM + 1)) := by
      have h1 : 2 ^ r ≤ 2 ^ (r * (q * EM + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right r (Nat.succ_pos _))
      omega
    have hPhi_u0' : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (u0 : ℤ_[2]) =
        -((2 : ℤ_[2]) ^ (r * (q * EM + 1)) - (p : ℤ_[2])) := by
      dsimp only [u0]
      rw [hPhi_u0, pow_zero, one_mul, Nat.cast_sub hle_p]; push_cast; rfl
    dsimp only [zv]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ Nt * hPhi_u0'
  have hzv_inv : (p : ℤ) ^ (e + 2) * (v : ℤ) - zv = K0 := by
    have hpe2Z : (p : ℤ) ^ (e + 2) * (v : ℤ) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) ^ (e + 2) * (z0 : ℤ) := by
      zify [hqEM_ge1] at hpe2_v; exact hpe2_v
    dsimp only [zv, K0]
    rw [hpe2Z, h2splitZ, pow_add, hpZ]; ring
  set y : ℕ := 2 ^ t * v
  set zy : ℤ := (2 : ℤ) ^ t * zv
  have hy_ge : B ≤ y :=
    le_trans hv_ge (Nat.le_mul_of_pos_left v (Nat.one_le_pow t 2 (by decide)))
  have hy_reach : affReachesOne p y := by
    rcases hv_reach with ⟨sv, hsv⟩
    exact ⟨sv + t, by rw [Function.iterate_add_apply, (affCompStepNat_two_pow_mul_b11 p t v).1, hsv]⟩
  have hp_Phi_y : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = -(zy : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b11 ha t y
    rw [(affCompStepNat_two_pow_mul_b11 p t v).1, (affCompStepNat_two_pow_mul_b11 p t v).2,
        Nat.cast_zero, zero_add] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    dsimp only [zy]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ t * hp_Phi_v
  have hy_modM : (y : ZMod M) = 0 := by
    dsimp only [y]; rw [Nat.cast_mul, hv_modM, mul_zero]
  have hy_modL : (y : ZMod (p ^ L)) = Yt := by
    dsimp only [y]; rw [Nat.cast_mul, hv_modL, h2t_Xv]
  have hzy_modL : (zy : ZMod (p ^ L)) = Zt := by
    have hinv_L := congrArg (Int.cast : ℤ → ZMod (p ^ L)) hzv_inv
    push_cast at hinv_L
    have hmul_L := congrArg (fun x : ZMod (p ^ L) => (2 : ZMod (p ^ L)) ^ t * x) hinv_L
    dsimp only [zy]; push_cast
    have hy' : (2 : ZMod (p ^ L)) ^ t * (v : ZMod (p ^ L)) = Yt := by
      rw [hv_modL]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2t_Xv
    have h2t_K0' : (2 : ZMod (p ^ L)) ^ t * (K0 : ZMod (p ^ L)) = (p : ZMod (p ^ L)) ^ (e + 2) * Yt - Zt := by
      simpa only [Nat.cast_pow] using h2t_K0
    linear_combination -hmul_L - h2t_K0' + (p : ZMod (p ^ L)) ^ (e + 2) * hy'
  exact ⟨y, zy, hy_ge, hy_reach, hp_Phi_y, hy_modM, hy_modL, hzy_modL⟩

/-- **Universal All-Mersenne-Prime Complete Profinite `(ℤ_[2] × ZMod M × ℤ_[p] × H_p)` Graph Density Theorem (`[JF3]` + `[JG3B]`++)**:
For EVERY `r ≥ 2` with `p := 2^r - 1` prime, EVERY `M ≥ 1` with `Nat.Coprime M (2 * p)`,
EVERY `(z_2, x_M, z_p, w_p) ∈ ℤ_[2] × ZMod M × ℤ_[p] × ℤ_[p]` with `∃ j < r, ‖w_p - 2^j‖ < 1`,
and EVERY `ε > 0`:
there exist `n : ℕ` (`0 < n`, `affReachesOne p n`) and `q : ℚ` with
`(q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha hb1 (n : ℤ_[2]) : ℚ_[2])` such that simultaneously:
1. **`‖(n : ℤ_[2]) - z_2‖ < ε`**,
2. **`(n : ZMod M) = x_M`**,
3. **`‖(n : ℤ_[p]) - z_p‖ < ε`**, AND
4. **`‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (w_p : ℚ_[p])‖ < ε`**! -/
theorem mersenne_prime_profinite_joint_graph_density {r M : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) (hM : 1 ≤ M) (hcopM : Nat.Coprime M (2 * (2 ^ r - 1))) :
    let p : ℕ := 2 ^ r - 1
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ (z2 : ℤ_[2]) (xM : ZMod M) (zp wp : ℤ_[p]),
      (∃ j < r, ‖wp - ((2 ^ j : ℕ) : ℤ_[p])‖ < 1) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne p n ∧
          (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(n : ℤ_[2]) - z2‖ < ε ∧
          (n : ZMod M) = xM ∧
          ‖(n : ℤ_[p]) - zp‖ < ε ∧
          ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b11 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b11 hr
  have ha_odd : p % 2 = 1 := by rcases ha with ⟨q, hq⟩; omega
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 (2 ^ r - 1))).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left (2 ^ r - 1) 2)).symm
  intro z2 xM zp wp ⟨jw, hjw_lt, hwp_ball⟩ ε hε
  -- Step 1: Choose `2`-adic precision `a ≥ 1` and `p`-adic precision `k ≥ 1`!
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
  -- Step 2: Target `YM ∈ ZMod M` and reverse word `WM` sending `0 ↦ YM` in `ZMod M`!
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) M).mpr (hcop2M.pow_left a) with ⟨u2aM, hu2aM⟩
  set YM : ZMod M := (((p ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M)) * ((u2aM⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2a_YM : ((2 ^ a : ℕ) : ZMod M) * YM = ((p ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M) := by
    dsimp only [YM]; rw [← hu2aM, mul_left_comm, Units.mul_inv, mul_one]
  obtain ⟨WM, hWM_modM⟩ := (all_odd_prime_commutator_and_word_transitivity hM hcopM).2 0 YM
  simp only [mul_zero, zero_sub] at hWM_modM
  set NM : ℕ := WM.length
  set rM : ℕ := revWordRCount WM
  set CM : ℕ := revWordConst p WM
  set PhiM : ℕ := revWordPhi WM
  -- Step 3: Set level `L := k + d + rM` and pull back `(Xp, Wp)` to `(Yt, Zt) ∈ ZMod (p^L) × H_{p, L}`!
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
    have h4 : (p : ℤ) ∣ ((Wp : ℤ) - (2 ^ jw : ℤ)) :=
      (PadicInt.norm_int_lt_one_iff_dvd _).mp ((PadicInt.norm_lt_one_iff_dvd _).mpr h3)
    rcases h4 with ⟨q0, hq0⟩
    have hmodZ : (Wp : ℤ) % (p : ℤ) = (2 ^ jw : ℤ) % (p : ℤ) := by
      have hrew : (Wp : ℤ) = (2 ^ jw : ℤ) + (p : ℤ) * q0 := by linarith
      rw [hrew, Int.add_mul_emod_self_left]
    have hmodN : Wp % p = (2 ^ jw) % p := by exact_mod_cast hmodZ
    rwa [Nat.mod_eq_of_lt (two_pow_lt_mersenne_b11 hr hjw_lt)] at hmodN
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
      conv_lhs => rw [← ZMod.natCast_zmod_val Zt]
      rw [map_natCast]
    have hproj := congrArg (ZMod.castHom (dvd_pow_self p (by omega : L ≠ 0)) (ZMod p)) hcomb
    simp only [map_add, map_mul, map_natCast] at hproj
    rw [hZcast] at hproj
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, mul_zero] at hproj
    have hWp_Z : (Wp : ZMod p) = ((2 ^ jw : ℕ) : ZMod p) := by
      apply (ZMod.natCast_eq_natCast_iff Wp (2 ^ jw) p).mpr
      rw [Nat.ModEq, hWp_mod, Nat.mod_eq_of_lt (two_pow_lt_mersenne_b11 hr hjw_lt)]
    rw [hWp_Z] at hproj
    have h2_shift : ((2 ^ (a + NM) : ℕ) : ZMod p) * ((2 ^ j' : ℕ) : ZMod p) = ((2 ^ jw : ℕ) : ZMod p) := by
      push_cast
      rw [← pow_add]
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
  -- Step 4: Obtain `y` from the closed-form `0 mod M` family, then pull back `y → w → n`!
  obtain ⟨y, zy, hy_ge, hy_reach, hp_Phi_y, hy_modM, hy_modL, hzy_modL⟩ :=
    mersenne_zero_mod_M_family_b11 hr hp hM hcopM hL1 ((C2 + 1) * p ^ rM + CM + 1) Yt Zt j' hj'_lt hZt_modp
  -- Pull back `y` through `WM` to `w`!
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
      rw [hWM_modM]; linear_combination hc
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
    have hmod_kd := nat_modEq_cancel_mul_left_b11 (Nat.pow_pos hp.pos) hmod_L
    have hc := (ZMod.natCast_eq_natCast_iff w wmtVal (p ^ (k + d))).mpr hmod_kd
    have hWcast : ZMod.castHom (pow_dvd_pow p (by omega : k + d ≤ L)) (ZMod (p ^ (k + d))) WM_t =
        (wmtVal : ZMod (p ^ (k + d))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val WM_t]; rw [map_natCast]
    rw [hWcast]; exact hc
  set zw : ℤ := (2 : ℤ) ^ NM * zy - (p : ℤ) * (PhiM : ℤ)
  have hp_Phi_w : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (w : ℤ_[2]) = -(zw : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b11 ha NM w
    rw [hw_iter, hw_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (p : ℤ_[2]) * z) hu_un
    dsimp only [zw]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ NM * hp_Phi_y
  -- Pull back `w` through the `a`-step prefix to `n`!
  have h2aw_mod_kd : ((2 ^ a * w : ℕ) : ZMod (p ^ (k + d))) = ((C2 + p ^ d * Xp : ℕ) : ZMod (p ^ (k + d))) := by
    rw [Nat.cast_mul, hw_mod_kd]
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow p (by omega : k + d ≤ L)) (ZMod (p ^ (k + d)))) h2a_WMt
    simpa only [map_mul, map_natCast] using hproj
  have hC2_lt : C2 < 2 ^ a * w := by
    have h2a1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    nlinarith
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
    dsimp only [n]; rw [Nat.mul_div_cancel' hpd_dvd]; omega
  have hn_reach : affReachesOne p n := by
    rcases hw_reach with ⟨sw, hsw⟩
    exact ⟨sw + a, by rw [Function.iterate_add_apply, hn_iter, hsw]⟩
  set Wn : ℤ := (2 : ℤ) ^ a * zw - (p : ℤ) * (M2 : ℤ)
  set qrat : ℚ := -(Wn : ℚ) / (p : ℚ)
  have hp_ne_Q : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne_Q2 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq_Q2 : (qrat : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hu := affPhi_nat_unroll_b11 ha a n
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
  -- Verify all 4 target approximations!
  have hnorm2 : ‖(n : ℤ_[2]) - z2‖ < ε :=
    lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b11 (p := 2) hn_mod2) h2a_lt
  have hn_modM : (n : ZMod M) = xM := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) hpd_n
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hw_modM, h2a_YM] at hc
    have hEq : ((p ^ d : ℕ) : ZMod M) * (n : ZMod M) = ((p ^ d : ℕ) : ZMod M) * xM := by
      linear_combination hc
    exact ((ZMod.isUnit_iff_coprime (p ^ d) M).mpr (hcoppM.pow_left d)).mul_left_cancel hEq
  have hnorm_zp : ‖(n : ℤ_[p]) - zp‖ < ε := by
    have hmod_kd : p ^ d * n + C2 ≡ p ^ d * Xp + C2 [MOD p ^ (k + d)] := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2aw_mod_kd
      rw [← hpd_n, add_comm C2] at h1; exact h1
    have hmod_pd : p ^ d * n ≡ p ^ d * Xp [MOD p ^ (k + d)] :=
      Nat.ModEq.add_right_cancel' C2 hmod_kd
    have hmod_pk : n ≡ Xp [MOD p ^ k] := by
      rw [add_comm k d, pow_add] at hmod_pd
      exact nat_modEq_cancel_mul_left_b11 (Nat.pow_pos hp.pos) hmod_pd
    exact lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b11 (p := p) hmod_pk) hpk_lt
  have hnorm_wp : ‖(-(p : ℚ_[p]) * (qrat : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
    have hneg_pq : -(p : ℚ) * qrat = (Wn : ℚ) := by dsimp only [qrat]; field_simp [hp_ne_Q]
    have hcast_eq : -(p : ℚ_[p]) * (qrat : ℚ_[p]) = (Wn : ℚ_[p]) := by
      simpa using congrArg (Rat.cast : ℚ → ℚ_[p]) hneg_pq
    rw [hcast_eq]
    have hdvd_L : (p : ℤ) ^ L ∣ (Wn - (Wp : ℤ)) := by
      have hz0 : ((Wn - (Wp : ℤ) : ℤ) : ZMod (p ^ L)) = 0 := by
        dsimp only [Wn, zw]
        push_cast
        rw [hzy_modL]
        have h1 : (2 : ZMod (p ^ L)) ^ NM * Zt = zWM_t + (p : ZMod (p ^ L)) * (PhiM : ZMod (p ^ L)) := by
          simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h2NM_Zt
        have h2 : (2 : ZMod (p ^ L)) ^ a * zWM_t = (Wp : ZMod (p ^ L)) + (p : ZMod (p ^ L)) * (M2 : ZMod (p ^ L)) := by
          simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h2a_zWMt
        linear_combination (2 : ZMod (p ^ L)) ^ a * h1 + h2
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Wn - (Wp : ℤ)) (p ^ L)).mp hz0
    have hdvd_k : (p : ℤ) ^ k ∣ (Wn - (Wp : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : k ≤ L)) hdvd_L
    have hcoe : ‖((Wn : ℚ_[p]) - (wp : ℚ_[p]))‖ = ‖((Wn : ℤ_[p]) - wp : ℤ_[p])‖ := by
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast]
    rw [hcoe]
    exact lt_of_le_of_lt (padicInt_norm_sub_le_of_mod_b11 (p := p) hdvd_k) hpk_lt
  exact ⟨n, qrat, hn_pos, hn_reach, hq_Q2, hnorm2, hn_modM, hnorm_zp, hnorm_wp⟩

/-- **Universal All-Mersenne-Prime Arbitrary-Modulus `N ≥ 1` Profinite Graph Density (`[JF3]` + `[JG3B]`++)**:
For EVERY `r ≥ 2` with `p := 2^r - 1` prime, EVERY positive modulus `N ≥ 1`, EVERY `a0 : ℕ`,
EVERY `w_p : ℤ_[p]` in `H_p` (`∃ j < r, ‖w_p - 2^j‖ < 1`), and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne p n`) and `q : ℚ` matching `Φ_p(n)` with
**`n ≡ a0 [MOD N]` AND `‖(-p * q) - w_p‖ < ε`**! -/
theorem mersenne_prime_all_modulus_profinite_graph_density {r : ℕ} (hr : 2 ≤ r)
    (hp : Nat.Prime (2 ^ r - 1)) :
    let p : ℕ := 2 ^ r - 1
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ (N a0 : ℕ), 1 ≤ N →
      ∀ (wp : ℤ_[p]), (∃ j < r, ‖wp - ((2 ^ j : ℕ) : ℤ_[p])‖ < 1) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (n : ℕ) (q : ℚ),
            0 < n ∧
            affReachesOne p n ∧
            (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
            n ≡ a0 [MOD N] ∧
            ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b11 hr
  intro N a0 hN wp hwp ε hε
  obtain ⟨a, b, M, hM1, hcopM, hN_eq⟩ := factor_two_prime_coprime_b11 hp hp3 hN
  set ε' : ℝ := min ε (min ((1 / 2 : ℝ) ^ a) ((1 / (p : ℝ)) ^ b))
  have hε' : 0 < ε' := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    exact lt_min hε (lt_min (by positivity) (by positivity))
  obtain ⟨n, q, hn_pos, hn_reach, hq_Q2, h2, hM, hp_norm, hwp_norm⟩ :=
    mersenne_prime_profinite_joint_graph_density hr hp hM1 hcopM
      (a0 : ℤ_[2]) (a0 : ZMod M) (a0 : ℤ_[p]) wp hwp hε'
  have hmod2 : n ≡ a0 [MOD 2 ^ a] :=
    nat_modEq_of_padicInt_norm_lt_b11 (p := 2) (lt_of_lt_of_le h2 (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hmodp : n ≡ a0 [MOD p ^ b] :=
    nat_modEq_of_padicInt_norm_lt_b11 (p := p) (lt_of_lt_of_le hp_norm (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hmodM : n ≡ a0 [MOD M] := (ZMod.natCast_eq_natCast_iff n a0 M).mp hM
  have hcop2p : Nat.Coprime (2 ^ a) (p ^ b) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      intro h2p; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega)).pow_left a).pow_right b
  have hmod2p : n ≡ a0 [MOD 2 ^ a * p ^ b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2p).mp ⟨hmod2, hmodp⟩
  have hcop2pM : Nat.Coprime (2 ^ a * p ^ b) M :=
    ((hcopM.coprime_dvd_right (dvd_mul_right 2 (2 ^ r - 1))).symm.pow_left a).mul_left
      ((hcopM.coprime_dvd_right (dvd_mul_left (2 ^ r - 1) 2)).symm.pow_left b)
  have hmodN : n ≡ a0 [MOD N] := by
    rw [← hN_eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2pM).mp ⟨hmod2p, hmodM⟩
  exact ⟨n, q, hn_pos, hn_reach, hq_Q2, hmodN, lt_of_lt_of_le hwp_norm (min_le_left _ _)⟩

/-- **Collatz `3x + 1` Complete Profinite `ℤ̂ × ℤ_[3]^×` Graph Density Theorem (`[JF3]` CROWN JEWEL!)**:
1. Simultaneous `(ℤ_[2] × ZMod M × ℤ_[3] × ℤ_[3]^×)` density for EVERY `M ≥ 1` with `Nat.Coprime M 6`,
2. Arbitrary-modulus `N ≥ 1` profinite density: for EVERY `N ≥ 1`, EVERY `a0 : ℕ`, EVERY `w3 : ℤ_[3]`
   with `‖w3‖ = 1`, and EVERY `ε > 0`, `∃ n > 0, affReachesOne 3 n ∧ n ≡ a0 [MOD N] ∧ ‖-3 * q - w3‖ < ε`! -/
theorem collatz_complete_profinite_zhat_times_z3_units_graph_density :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ha3 : Odd (3 : ℤ) := by decide
    (∀ (M : ℕ), 1 ≤ M → Nat.Coprime M 6 →
      ∀ (z2 : ℤ_[2]) (xM : ZMod M) (z3 w3 : ℤ_[3]),
        ‖w3‖ = 1 →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (n : ℕ) (q : ℚ),
            0 < n ∧
            affReachesOne 3 n ∧
            (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
            ‖(n : ℤ_[2]) - z2‖ < ε ∧
            (n : ZMod M) = xM ∧
            ‖(n : ℤ_[3]) - z3‖ < ε ∧
            ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε) ∧
    (∀ (N a0 : ℕ), 1 ≤ N →
      ∀ (w3 : ℤ_[3]), ‖w3‖ = 1 →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (n : ℕ) (q : ℚ),
            0 < n ∧
            affReachesOne 3 n ∧
            (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
            n ≡ a0 [MOD N] ∧
            ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε) := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hw3_to_sub : ∀ w3 : ℤ_[3], ‖w3‖ = 1 → ∃ j < 2, ‖w3 - ((2 ^ j : ℕ) : ℤ_[3])‖ < 1 := by
    intro w3 hw3
    have hndvd : ¬ (3 : ℤ_[3]) ∣ w3 := fun hd => by
      have := (PadicInt.norm_lt_one_iff_dvd w3).mpr hd; linarith
    have happr_dvd : (3 : ℤ_[3]) ∣ (w3 - (w3.appr 1 : ℤ_[3])) := by
      have hmem := PadicInt.appr_spec 1 w3
      rw [Ideal.mem_span_singleton] at hmem; simpa using hmem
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
  refine ⟨?_, ?_⟩
  · intro M hM hcop z2 xM z3 w3 hw3 ε hε
    simpa using mersenne_prime_profinite_joint_graph_density (r := 2) (by decide) (by decide) hM hcop
      z2 xM z3 w3 (hw3_to_sub w3 hw3) hε
  · intro N a0 hN w3 hw3 ε hε
    simpa using mersenne_prime_all_modulus_profinite_graph_density (r := 2) (by decide) (by decide)
      N a0 hN w3 (hw3_to_sub w3 hw3) hε

end UniversalProfiniteMersenneDensity

/-!
## §3. `5x + 1` Complete Profinite `ℤ̂ × ℤ_[5]` Graph Density (`∀ M` Coprime to `10`, ALL `e ≥ 0`, Zero-Branch!) (`[JG3C]`++)
-/

section FiveXPlusOneProfiniteDensity

private theorem orderOf_two_mod_five_pow_b11 {k : ℕ} (hk : 1 ≤ k) :
    orderOf (16 : ZMod (5 ^ k)) = 5 ^ (k - 1) ∧
    orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) := by
  have hord16 : orderOf (16 : ZMod (5 ^ k)) = 5 ^ (k - 1) := by
    have h := (odd_prime_pow_E_sylow_surj_b11 (p := 5) (u := 3) (E := 1)
      Nat.prime_five (by decide) (by decide) (by decide) (k - 1)).1
    have hf0 : (1 : ℕ).factorization 5 = 0 := by simp
    rw [hf0, zero_add, show 1 + (k - 1) = k by omega, pow_one, show (1 + 5 * 3 : ℕ) = 16 by decide] at h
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
    have h4_dvd : 4 ∣ d := by rw [← hord2_5]; exact orderOf_dvd_of_pow_eq_one hcast_d
    rcases h4_dvd with ⟨q, hq⟩
    have h16_q : (16 : ZMod (5 ^ k)) ^ q = 1 := by
      have hrew : (16 : ZMod (5 ^ k)) ^ q = (2 : ZMod (5 ^ k)) ^ d := by
        rw [hq, pow_mul, show (2 : ZMod (5 ^ k)) ^ 4 = 16 by norm_num]
      rw [hrew]; exact pow_orderOf_eq_one _
    have h5k1_dvd : 5 ^ (k - 1) ∣ q := by rw [← hord16]; exact orderOf_dvd_of_pow_eq_one h16_q
    exact Nat.dvd_antisymm hdvd1 (by rw [hq]; exact mul_dvd_mul_left 4 h5k1_dvd)
  exact ⟨hord16, hord2⟩

/-- Surjectivity of `t ↦ (2 : ZMod (5^L))^t` onto `{z : ZMod (5^L) | z.val % 5 ≠ 0}` for ALL `L ≥ 1`! -/
private theorem five_two_pow_surj_units_b11 {L : ℕ} (hL : 1 ≤ L)
    (z : ZMod (5 ^ L)) (hz : z.val % 5 ≠ 0) :
    ∃ t < 4 * 5 ^ (L - 1), (2 : ZMod (5 ^ L)) ^ t = z := by
  have : NeZero (5 ^ L) := ⟨pow_ne_zero L (by decide)⟩
  have hu2 : IsUnit (2 : ZMod (5 ^ L)) :=
    (ZMod.isUnit_iff_coprime 2 (5 ^ L)).mpr ((by decide : Nat.Coprime 2 5).pow_right L)
  have hord2 := (orderOf_two_mod_five_pow_b11 hL).2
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

private theorem fiveUnitSeedNat_formula_b11 (m : ℕ) :
    let ha5 : Odd (5 : ℤ) := by decide
    5 * fiveUnitSeedNat m 0 = 6 * 16 ^ m - 1 ∧
    affReachesOne 5 (fiveUnitSeedNat m 0) ∧
    (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (fiveUnitSeedNat m 0 : ℤ_[2]) =
      31 - 34 * (16 : ℤ_[2]) ^ m := by
  dsimp only
  have ha5 : Odd (5 : ℤ) := by decide
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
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
  have hhalve := affCompStepNat_two_pow_mul_b11 5 (4 * m) 3
  have hiter_u : (affCompStepNat 5)^[4 * m + 1] u = 3 := by
    rw [Function.iterate_succ_apply, hstep_u, hhalve.1]
  have hpre_u : affPhiPrefixNat 5 (4 * m + 1) u = 1 := by
    rw [affPhiPrefixNat, hstep_u, hhalve.2]; simp [hu_odd]
  have hreach : affReachesOne 5 u :=
    ⟨4 + (4 * m + 1), by rw [Function.iterate_add_apply, hiter_u, h3_iter]⟩
  have hPhi_u : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (u : ℤ_[2]) =
      31 - 34 * (16 : ℤ_[2]) ^ m := by
    have hu_un := affPhi_nat_unroll_b11 ha5 (4 * m + 1) u
    rw [hiter_u, hpre_u] at hu_un
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    have hpow : (2 : ℤ_[2]) ^ (4 * m + 1) = 2 * (16 : ℤ_[2]) ^ m := by
      rw [pow_succ, pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num]; ring
    rw [hpow] at hmul
    linear_combination hmul + 2 * (16 : ℤ_[2]) ^ m * h3_Phi
  exact ⟨h5u, hreach, hPhi_u⟩

/-- **`5x + 1` Unified All-`e` `0 mod M` Joint `5`-Adic Family (`[JG3C]`++)**:
For EVERY `M ≥ 1` coprime to `10`, `L ≥ 1`, lower bound `B`, and `(Yt, Zt) ∈ ZMod (5^L)^2`
with `Zt ≡ 1 (mod 5)`, produces `y ≥ B` (`affReachesOne 5 y`) with
`31 * Φ_5(y) = Ky`, `y ≡ 0 (mod M)`, `y ≡ Yt (mod 5^L)`, AND `Ky ≡ Zt (mod 5^L)`! -/
private theorem five_zero_mod_M_family_b11 {M L : ℕ}
    (hM : 1 ≤ M) (hcopM : Nat.Coprime M 10)
    (hL1 : 1 ≤ L) (B : ℕ) (Yt Zt : ZMod (5 ^ L))
    (hZt_mod5 : (Zt.val : ZMod 5) = 1) :
    let ha5 : Odd (5 : ℤ) := by decide
    ∃ (y : ℕ) (Ky : ℤ),
      B ≤ y ∧
      affReachesOne 5 y ∧
      (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = (Ky : ℤ_[2]) ∧
      (y : ZMod M) = 0 ∧
      (y : ZMod (5 ^ L)) = Yt ∧
      (Ky : ZMod (5 ^ L)) = Zt := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero (5 ^ L) := ⟨pow_ne_zero L (by decide)⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (by decide : 2 ∣ 10)).symm
  have hcop5M : Nat.Coprime 5 M := (hcopM.coprime_dvd_right (by decide : 5 ∣ 10)).symm
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) 1 = -3 :=
    five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
  -- Unified ALL-`e` closed-form `0 mod M` word `wTot := u0Word5 ++ f5Word^m` (`m = (e + 1) / 2`)!
  set EM : ℕ := orderOf (16 : ZMod M)
  have hEM1 : 1 ≤ EM := orderOf_unit_zmod_pos_b11 hM (by
    change Nat.Coprime (2 ^ 4) M; exact hcop2M.pow_left 4)
  set e : ℕ := EM.factorization 5
  set m : ℕ := (e + 1) / 2
  have h2m_ge : e ≤ 2 * m := by dsimp only [m]; omega
  set u0Word5 : List Bool := true :: List.replicate (4 * EM - 1) false
  set f5Word : List Bool := [true, true, false, false, false]
  set fmWord : List Bool := (List.replicate m f5Word).flatten
  set wTot : List Bool := u0Word5 ++ fmWord
  have hu0_len : u0Word5.length = 4 * EM := by simp [u0Word5]; omega
  have hu0_R : revWordRCount u0Word5 = 1 := by
    simp [u0Word5, revWordRCount, (revWord_replicate_false_b11 5 (4 * EM - 1)).1]
  have hu0_C : revWordConst 5 u0Word5 = 1 := by
    simp [u0Word5, revWordConst, (revWord_replicate_false_b11 5 (4 * EM - 1)).1,
      (revWord_replicate_false_b11 5 (4 * EM - 1)).2.1]
  have hu0_Phi : revWordPhi u0Word5 = 1 := by
    simp [u0Word5, revWordPhi, (revWord_replicate_false_b11 5 (4 * EM - 1)).2.2]
  have hf5_len : f5Word.length = 5 := rfl
  have hf5_R : revWordRCount f5Word = 2 := rfl
  have hf5_C : revWordConst 5 f5Word = 7 := rfl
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
      obtain ⟨hcomp_le, hcomp_eq⟩ := revWord_fixed_compose_b11 ihm.2.2 ihm.2.1 h1_eq h1_le
      have hR := (revWord_append_b11 5 f5Word (List.replicate m' f5Word).flatten).1
      rw [hR, hf5_R, ihm.1]
      exact ⟨by omega, hcomp_le, by rw [hR, hf5_R, ihm.1] at hcomp_eq; exact hcomp_eq⟩
  set z0 : ℕ := (16 ^ EM - 1) / 5
  have h5_dvd_z0 : 5 ∣ (16 ^ EM - 1) := by
    have h1 : 5 ∣ (16 - 1) := by decide
    exact dvd_trans h1 (Nat.sub_one_dvd_pow_sub_one 16 EM)
  have h5z0 : 5 * z0 = 16 ^ EM - 1 := Nat.mul_div_cancel' h5_dvd_z0
  have h16EM_eq : 2 ^ (4 * EM) = 16 ^ EM := by rw [pow_mul]; norm_num
  have hz0_modM : (z0 : ZMod M) = 0 := by
    have h16EM_M : ((16 : ℕ) : ZMod M) ^ EM = 1 := pow_orderOf_eq_one (16 : ZMod M)
    have hge1 := Nat.one_le_pow EM 16 (by decide)
    have h5z0_M : (5 : ZMod M) * (z0 : ZMod M) = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod M) h5z0
      rw [Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one,
          h16EM_M, sub_self] at hc
      exact hc
    exact ((ZMod.isUnit_iff_coprime 5 M).mpr hcop5M).mul_left_cancel (by rw [mul_zero]; exact h5z0_M)
  have hu0_to_z0 : revWordConst 5 u0Word5 ≤ 2 ^ u0Word5.length * 1 ∧
      5 ^ revWordRCount u0Word5 * z0 = 2 ^ u0Word5.length * 1 - revWordConst 5 u0Word5 := by
    rw [hu0_C, hu0_len, hu0_R, pow_one, mul_one, h16EM_eq]
    exact ⟨Nat.one_le_pow EM 16 (by decide), h5z0⟩
  obtain ⟨hwtot_le, hwtot_z0⟩ := revWord_fixed_compose_b11 hfm_fix.2.2 hfm_fix.2.1 hu0_to_z0.2 hu0_to_z0.1
  set Nt : ℕ := wTot.length
  set Ct : ℕ := revWordConst 5 wTot
  set Phit : ℕ := revWordPhi wTot
  have hwtot_R : revWordRCount wTot = 2 * m + 1 := by
    dsimp only [wTot]
    rw [(revWord_append_b11 5 u0Word5 fmWord).1, hu0_R, hfm_fix.1, add_comm]
  have hwtot_z0' : 5 ^ (2 * m + 1) * z0 = 2 ^ Nt - Ct := by
    change 5 ^ revWordRCount wTot * z0 = 2 ^ Nt * 1 - Ct at hwtot_z0
    rwa [hwtot_R, mul_one] at hwtot_z0
  -- Compare `z0` along `wTot` vs `u0Word5` via `Int.cast_injective` on `ℤ_[2]`!
  have hKv0_eq : 31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt = 31 - 3 * (16 : ℤ) ^ EM := by
    have hz0_pos : 0 < z0 := by
      have hge16 : 16 ≤ 16 ^ EM := by
        calc 16 = 16 ^ 1 := by decide
          _ ≤ 16 ^ EM := Nat.pow_le_pow_right (by decide) hEM1
      by_contra h0; have hz00 : z0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz00, mul_zero] at h5z0; omega
    have hlt_tot : Ct < 2 ^ Nt * 1 := by
      have h1 : 0 < 5 ^ (2 * m + 1) * z0 := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 5)) hz0_pos
      rw [mul_one]; omega
    have hdvd_tot : 5 ^ revWordRCount wTot ∣ (2 ^ Nt * 1 - Ct) := by
      rw [hwtot_R, mul_one]; exact ⟨z0, hwtot_z0'.symm⟩
    have hpb_tot := revWord_pullback_law (by decide : 5 % 2 = 1) wTot 1 hlt_tot hdvd_tot
    have hz0_eq_tot : (2 ^ Nt * 1 - Ct) / 5 ^ revWordRCount wTot = z0 := by
      rw [hwtot_R, mul_one, ← hwtot_z0', Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 5))]
    rw [hz0_eq_tot] at hpb_tot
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
    have hu1 := affPhi_nat_unroll_b11 ha5 Nt z0
    rw [hpb_tot.2.1, hpb_tot.2.2, Nat.cast_one] at hu1
    have hu2 := affPhi_nat_unroll_b11 ha5 (4 * EM) z0
    rw [hpb_u0.2.1, hpb_u0.2.2, Nat.cast_one] at hu2
    have hm1 := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu1
    have hm2 := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu2
    have h2_4EM : (2 : ℤ_[2]) ^ (4 * EM) = (16 : ℤ_[2]) ^ EM := by
      rw [pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num]
    rw [h2_4EM] at hm2
    have hEq2 : ((31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt : ℤ) : ℤ_[2]) =
        ((31 - 3 * (16 : ℤ) ^ EM : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination (hm2 - hm1) - ((2 : ℤ_[2]) ^ Nt - (16 : ℤ_[2]) ^ EM) * hPhi1
    exact Int.cast_injective hEq2
  -- Define `K0 := 17 * 5^(2m+2) * z0 + 3 * (31 * Phit - 3 * 2^Nt)` and prove `(K0 : ZMod 5) = 4`!
  set K0 : ℤ := 17 * (5 : ℤ) ^ (2 * m + 2) * (z0 : ℤ) + 3 * (31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt)
  have hK0_mod5 : (K0 : ZMod 5) = 4 := by
    dsimp only [K0]
    rw [hKv0_eq]
    push_cast
    have h5z : (5 : ZMod 5) = 0 := rfl
    have h16z : (16 : ZMod 5) = 1 := rfl
    rw [h5z, h16z, zero_pow (by omega : 2 * m + 2 ≠ 0), mul_zero, zero_mul, zero_add, one_pow, mul_one]
    rfl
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
      have hv : (0 : ZMod 5).val = (4 : ZMod 5).val := congrArg ZMod.val hproj
      change 0 = 4 at hv; omega
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5).symm.pow_right L
  rcases huK0_is with ⟨uK0, huK0⟩
  -- Solve for `t < 4 * 5^(L - 1)` in `ZMod (5 ^ L)` (ZERO zero-fiber case split!)!
  set rhs_t : ZMod (5 ^ L) :=
    (((17 * 5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ L)) * Yt + 3 * Zt) * ((uK0⁻¹ : (ZMod (5 ^ L))ˣ) : ZMod (5 ^ L))
  have hK0_rhst : (K0 : ZMod (5 ^ L)) * rhs_t = ((17 * 5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ L)) * Yt + 3 * Zt := by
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
    have h17_0 : ((17 * 5 ^ (2 * m + 2) : ℕ) : ZMod 5) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 5).mpr (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 17)
    rw [hrcast, hZcast, hK0_mod5, hr0, mul_zero, h17_0, zero_mul, zero_add, hZt_mod5, mul_one] at hproj
    have hv : (0 : ZMod 5).val = (3 : ZMod 5).val := congrArg ZMod.val hproj
    change 0 = 3 at hv; omega
  obtain ⟨t, _, ht_eq⟩ := five_two_pow_surj_units_b11 hL1 rhs_t hrhst_unit
  have h2t_K0 : (2 : ZMod (5 ^ L)) ^ t * (K0 : ZMod (5 ^ L)) =
      ((17 * 5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ L)) * Yt + 3 * Zt := by
    rw [ht_eq, mul_comm]; exact hK0_rhst
  -- Solve for `q` at level `Nbig := L + 2 * m + 2 = (e + 1) + (L + 2 * m + 1 - e)`!
  set Nbig : ℕ := L + 2 * m + 2
  set Nstep : ℕ := L + 2 * m + 1 - e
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
    1 + (((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
      ((u6Nt⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))
  have h6Nt_rhsq : ((6 * 2 ^ Nt : ℕ) : ZMod (5 ^ Nbig)) * (rhs_q_Z - 1) =
      ((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (5 ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu6Nt, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod : rhs_q_Z.val % 5 ^ (e + 1) = 1 := by
    have : NeZero (5 ^ (e + 1)) := ⟨pow_ne_zero (e + 1) (by decide)⟩
    have hproj : ZMod.castHom (pow_dvd_pow 5 (by omega : e + 1 ≤ Nbig)) (ZMod (5 ^ (e + 1))) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow 5 (by omega : e + 1 ≤ Nbig)) (ZMod (5 ^ (e + 1)))
          (1 + (((5 ^ (2 * m + 2) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (z0 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
            ((u6Nt⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))) := rfl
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
  have hsylow := odd_prime_pow_E_sylow_surj_b11 (p := 5) (u := 3) (E := EM)
    Nat.prime_five (by decide) (by decide) hEM1 Nstep
  dsimp only at hsylow
  rw [show (1 + 5 * 3 : ℕ) = 16 by decide, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod
  set S : ℕ := (B + 1) * 5 ^ (2 * m + 2)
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
  -- Construct `u0 → v → y`!
  set u0 : ℕ := fiveUnitSeedNat (q * EM) 0
  have hu0_spec := fiveUnitSeedNat_formula_b11 (q * EM)
  have h5u0 : 5 * u0 = 6 * 16 ^ (q * EM) - 1 := hu0_spec.1
  have h16_qEM_eq : (16 ^ EM) ^ q = 16 ^ (q * EM) := by rw [← pow_mul]; congr 1; ring
  have hqEM_ge1 : 1 ≤ 16 ^ (q * EM) := Nat.one_le_pow _ 16 (by decide)
  have hrel_u0 : 5 * (2 ^ Nt * u0 - Ct) =
      6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 := by
    have hle_u0 : Ct ≤ 2 ^ Nt * u0 := by
      have hu0_ge1 : 1 ≤ u0 := by
        by_contra h0; have hu00 : u0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hu00, mul_zero] at h5u0; omega
      calc Ct ≤ 2 ^ Nt * 1 := hwtot_le
        _ ≤ 2 ^ Nt * u0 := Nat.mul_le_mul_left _ hu0_ge1
    have h5e2Z : (5 : ℤ) ^ (2 * m + 2) = 5 * (5 : ℤ) ^ (2 * m + 1) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ']
    zify [hle_u0, hqEM_ge1]
    have h5u0Z : 5 * (u0 : ℤ) = 6 * (16 : ℤ) ^ (q * EM) - 1 := by
      have hge : 1 ≤ 6 * 16 ^ (q * EM) := by omega
      zify [hge] at h5u0; exact h5u0
    have hz0Z : (5 : ℤ) ^ (2 * m + 1) * (z0 : ℤ) = (2 : ℤ) ^ Nt - (Ct : ℤ) := by
      have hle' : Ct ≤ 2 ^ Nt := by simpa using hwtot_le
      zify [hle'] at hwtot_z0'; exact hwtot_z0'
    rw [h5e2Z]
    linear_combination (2 : ℤ) ^ Nt * h5u0Z - 5 * hz0Z
  have hcong_Nbig : (5 : ℤ) ^ Nbig ∣
      (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) := by
    have hz0 : (((6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) -
        (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) : ℤ) : ZMod (5 ^ Nbig)) = 0 := by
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
  have h5_2m2_dvd : 5 ^ (2 * m + 2) ∣ (6 * 2 ^ Nt * (16 ^ (q * EM) - 1)) := by
    have hd_Z : (5 : ℤ) ^ (2 * m + 2) ∣
        (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : 2 * m + 2 ≤ Nbig)) hcong_Nbig
    have hd_Z' : (5 : ℤ) ^ (2 * m + 2) ∣ (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1)) := by
      have hrew : 6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) =
          (6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ))) +
            (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by ring
      rw [hrew]; exact dvd_add hd_Z (dvd_mul_right _ _)
    have hcast : ((6 * 2 ^ Nt * (16 ^ (q * EM) - 1) : ℕ) : ℤ) =
        6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqEM_ge1]; push_cast; rfl
    rw [← hcast] at hd_Z'; exact_mod_cast hd_Z'
  have h5_dvd_u0 : 5 ^ revWordRCount wTot ∣ (2 ^ Nt * u0 - Ct) := by
    rw [hwtot_R]
    have hdiv5 : 5 * 5 ^ (2 * m + 1) ∣ 5 * (2 ^ Nt * u0 - Ct) := by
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
  have hlt_u0_Ct : Ct < 2 ^ Nt * u0 := by
    have h1 : 1 ≤ 2 ^ Nt := Nat.one_le_pow _ 2 (by decide)
    have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos B) (Nat.pow_pos (by decide : 0 < 5))
    have hsub1 : 1 ≤ 16 ^ (q * EM) - 1 := by omega
    have hpos : 0 < 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 :=
      Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) h1) hsub1) _
    have h5_mul : 0 < 5 * (2 ^ Nt * u0 - Ct) := by rw [hrel_u0]; exact hpos
    by_contra hle; push Not at hle
    have hsub0 : 2 ^ Nt * u0 - Ct = 0 := by omega
    rw [hsub0, mul_zero] at h5_mul; omega
  obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law (by decide : 5 % 2 = 1) wTot u0 hlt_u0_Ct h5_dvd_u0
  set v : ℕ := (2 ^ Nt * u0 - Ct) / 5 ^ revWordRCount wTot
  have h5_2m2_v : 5 ^ (2 * m + 2) * v = 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 := by
    have h1 : 5 ^ (2 * m + 1) * v = 2 ^ Nt * u0 - Ct := by
      have h := Nat.mul_div_cancel' h5_dvd_u0
      change 5 ^ revWordRCount wTot * v = 2 ^ Nt * u0 - Ct at h
      rwa [hwtot_R] at h
    calc 5 ^ (2 * m + 2) * v = 5 * (5 ^ (2 * m + 1) * v) := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ']; ring
      _ = 5 * (2 ^ Nt * u0 - Ct) := by rw [h1]
      _ = 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (2 * m + 2) * z0 := hrel_u0
  have hv_ge : B ≤ v := by
    have h1 : 1 ≤ 2 ^ Nt := Nat.one_le_pow _ 2 (by decide)
    have h2 : S ≤ 16 ^ (q * EM) - 1 := by omega
    have h3 : S ≤ 5 ^ (2 * m + 2) * v := by
      rw [h5_2m2_v]
      exact le_trans (le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 6) h1))) (Nat.le_add_right _ _)
    dsimp only [S] at h3
    rw [mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide : 0 < 5))
    omega
  have hv_modM : (v : ZMod M) = 0 := by
    have h16EM_M : (16 : ZMod M) ^ EM = 1 := pow_orderOf_eq_one _
    have h16qEM_M : ((16 ^ (q * EM) : ℕ) : ZMod M) = 1 := by
      rw [← h16_qEM_eq]; push_cast; rw [h16EM_M, one_pow]
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) h5_2m2_v
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqEM_ge1, Nat.cast_one,
        h16qEM_M, sub_self, mul_zero, zero_add, Nat.cast_mul, hz0_modM, mul_zero] at hcast
    exact ((ZMod.isUnit_iff_coprime (5 ^ (2 * m + 2)) M).mpr (hcop5M.pow_left (2 * m + 2))).mul_left_cancel
      (by rw [mul_zero]; exact hcast)
  have hv_modL : (v : ZMod (5 ^ L)) = (Xv : ZMod (5 ^ L)) := by
    have hdiff_Z : (5 : ℤ) ^ Nbig ∣ ((5 : ℤ) ^ (2 * m + 2) * ((v : ℤ) - (Xv : ℤ))) := by
      have hrew : (5 : ℤ) ^ (2 * m + 2) * ((v : ℤ) - (Xv : ℤ)) =
          6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (2 * m + 2) * ((Xv : ℤ) - (z0 : ℤ)) := by
        have h5Z : (5 : ℤ) ^ (2 * m + 2) * (v : ℤ) =
            6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) + (5 : ℤ) ^ (2 * m + 2) * (z0 : ℤ) := by
          zify [hqEM_ge1] at h5_2m2_v; exact h5_2m2_v
        linarith
      rw [hrew]; exact hcong_Nbig
    have hL_dvd : (5 : ℤ) ^ L ∣ ((v : ℤ) - (Xv : ℤ)) := by
      have hsplit : (5 : ℤ) ^ Nbig = (5 : ℤ) ^ (2 * m + 2) * (5 : ℤ) ^ L := by
        dsimp only [Nbig]; rw [← pow_add]; congr 1; omega
      rw [hsplit] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * m + 2) (by decide : (5 : ℤ) ≠ 0))).mp hdiff_Z
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - (Xv : ℤ)) (5 ^ L)).mpr (by simpa using hL_dvd)
    push_cast at hz0; linear_combination hz0
  have hv_reach : affReachesOne 5 v := by
    rcases hu0_spec.2.1 with ⟨su, hsu⟩
    exact ⟨su + Nt, by rw [Function.iterate_add_apply, hv_iter, hsu]⟩
  set Kv : ℤ := 31 * (Phit : ℤ) + (2 : ℤ) ^ Nt * (31 - 34 * (16 : ℤ) ^ (q * EM))
  have h31_Phi_v : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = (Kv : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b11 ha5 Nt v
    rw [hv_iter, hv_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Kv]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ Nt * hu0_spec.2.2
  have hKv_inv : 17 * (5 : ℤ) ^ (2 * m + 2) * (v : ℤ) + 3 * Kv = K0 := by
    have h5Z : (5 : ℤ) ^ (2 * m + 2) * (v : ℤ) =
        6 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) + (5 : ℤ) ^ (2 * m + 2) * (z0 : ℤ) := by
      zify [hqEM_ge1] at h5_2m2_v; exact h5_2m2_v
    dsimp only [Kv, K0]
    rw [mul_assoc 17, h5Z]; ring
  set y : ℕ := 2 ^ t * v
  set Ky : ℤ := (2 : ℤ) ^ t * Kv
  have hy_ge : B ≤ y :=
    le_trans hv_ge (Nat.le_mul_of_pos_left v (Nat.one_le_pow t 2 (by decide)))
  have hy_reach : affReachesOne 5 y := by
    rcases hv_reach with ⟨sv, hsv⟩
    exact ⟨sv + t, by rw [Function.iterate_add_apply, (affCompStepNat_two_pow_mul_b11 5 t v).1, hsv]⟩
  have h31_Phi_y : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (y : ℤ_[2]) = (Ky : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b11 ha5 t y
    rw [(affCompStepNat_two_pow_mul_b11 5 t v).1, (affCompStepNat_two_pow_mul_b11 5 t v).2,
        Nat.cast_zero, zero_add] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Ky]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ t * h31_Phi_v
  have hy_modM : (y : ZMod M) = 0 := by
    dsimp only [y]; rw [Nat.cast_mul, hv_modM, mul_zero]
  have hy_modL : (y : ZMod (5 ^ L)) = Yt := by
    dsimp only [y]; rw [Nat.cast_mul, hv_modL, h2t_Xv]
  have hKy_modL : (Ky : ZMod (5 ^ L)) = Zt := by
    have hinv_L := congrArg (Int.cast : ℤ → ZMod (5 ^ L)) hKv_inv
    push_cast at hinv_L
    have hmul_L := congrArg (fun x : ZMod (5 ^ L) => (2 : ZMod (5 ^ L)) ^ t * x) hinv_L
    dsimp only [Ky]; push_cast
    have hy' : (2 : ZMod (5 ^ L)) ^ t * (v : ZMod (5 ^ L)) = Yt := by
      rw [hv_modL]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2t_Xv
    have h2t_K0' : (2 : ZMod (5 ^ L)) ^ t * (K0 : ZMod (5 ^ L)) =
        17 * (5 : ZMod (5 ^ L)) ^ (2 * m + 2) * Yt + 3 * Zt := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2t_K0
    have h3eq : (3 : ZMod (5 ^ L)) * ((2 : ZMod (5 ^ L)) ^ t * (Kv : ZMod (5 ^ L))) = (3 : ZMod (5 ^ L)) * Zt := by
      linear_combination hmul_L + h2t_K0' - 17 * (5 : ZMod (5 ^ L)) ^ (2 * m + 2) * hy'
    exact ((ZMod.isUnit_iff_coprime 3 (5 ^ L)).mpr ((by decide : Nat.Coprime 3 5).pow_right L)).mul_left_cancel h3eq
  exact ⟨y, Ky, hy_ge, hy_reach, h31_Phi_y, hy_modM, hy_modL, hKy_modL⟩

/-- **`5x + 1` Complete Profinite `(ℤ_[2] × ZMod M × ℤ_[5] × ℤ_[5])` Graph Density (`[JG3C]`++, ALL `M` Coprime to `10`, ALL `e ≥ 0`, Zero-Branch!)**:
For EVERY `M ≥ 1` with `Nat.Coprime M 10`, EVERY `(z_2, x_M, z_5, w_5) ∈ ℤ_[2] × ZMod M × ℤ_[5] × ℤ_[5]`
(INCLUDING ALL zero-fibers `5 ∣ w_5` AND ALL `5 ∣ ord_M(16)`!), and EVERY `ε > 0`:
there exist `n : ℕ` (`0 < n`, `affReachesOne 5 n`) and `q : ℚ` with
`(q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2])` such that simultaneously:
**`‖(n : ℤ_[2]) - z_2‖ < ε ∧ (n : ZMod M) = x_M ∧ ‖(n : ℤ_[5]) - z_5‖ < ε ∧ ‖(q : ℚ_[5]) - (w_5 : ℚ_[5])‖ < ε`**! -/
theorem five_x_plus_one_profinite_joint_graph_density {M : ℕ}
    (hM : 1 ≤ M) (hcopM : Nat.Coprime M 10) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha5 : Odd (5 : ℤ) := by decide
    ∀ (z2 : ℤ_[2]) (xM : ZMod M) (z5 w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        0 < n ∧
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(n : ℤ_[2]) - z2‖ < ε ∧
        (n : ZMod M) = xM ∧
        ‖(n : ℤ_[5]) - z5‖ < ε ∧
        ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : NeZero M := ⟨by omega⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (by decide : 2 ∣ 10)).symm
  have hcop5M : Nat.Coprime 5 M := (hcopM.coprime_dvd_right (by decide : 5 ∣ 10)).symm
  intro z2 xM z5 w5 ε hε
  -- Step 1: Choose `a ≥ 1` and `k ≥ 1`!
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
  -- Step 2: Route `(0 mod M, 1 mod 5)` DIRECTLY to `(YM mod M, Ku_mod5 mod 5)` via our joint commutator!
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) M).mpr (hcop2M.pow_left a) with ⟨u2aM, hu2aM⟩
  set YM : ZMod M := (((5 ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M)) * ((u2aM⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2a_YM : ((2 ^ a : ℕ) : ZMod M) * YM = ((5 ^ d : ℕ) : ZMod M) * xM + (C2 : ZMod M) := by
    dsimp only [YM]; rw [← hu2aM, mul_left_comm, Units.mul_inv, mul_one]
  rcases (ZMod.isUnit_iff_coprime (2 ^ a) 5).mpr ((by decide : Nat.Coprime 2 5).pow_left a) with ⟨u2a5, hu2a5⟩
  set Ku_mod5 : ZMod 5 := ((W5 : ZMod 5) - (M2 : ZMod 5)) * ((u2a5⁻¹ : (ZMod 5)ˣ) : ZMod 5)
  have h2a_Ku5 : ((2 ^ a : ℕ) : ZMod 5) * Ku_mod5 = (W5 : ZMod 5) - (M2 : ZMod 5) := by
    dsimp only [Ku_mod5]; rw [← hu2a5, mul_left_comm, Units.mul_inv, mul_one]
  obtain ⟨WM, hWM_modM, hWM_mod5⟩ :=
    (five_x_plus_one_joint_modM_mod5_commutator_transitivity hM hcopM).2 0 YM 1 Ku_mod5
  simp only [mul_zero, zero_sub, mul_one] at hWM_modM hWM_mod5
  set NM : ℕ := WM.length
  set rM : ℕ := revWordRCount WM
  set CM : ℕ := revWordConst 5 WM
  set PhiM : ℕ := revWordPhi WM
  -- Step 3: Pull back `(X5, W5)` to `(Yt, Zt)` at level `L := k + d + rM` — `Zt ≡ 1 (mod 5)` AUTOMATICALLY!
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
      rw [← h2a_Ku5, ← hWM_mod5, pow_add, Nat.cast_mul, mul_one]
      push_cast; ring
    rw [hRHS] at hproj
    have hu2 : IsUnit ((2 ^ (a + NM) : ℕ) : ZMod 5) :=
      (ZMod.isUnit_iff_coprime (2 ^ (a + NM)) 5).mpr ((by decide : Nat.Coprime 2 5).pow_left (a + NM))
    exact hu2.mul_left_cancel hproj
  -- Step 4: Obtain `y` from the unified ALL-`e` `0 mod M` family, then pull back `y → w → n`!
  obtain ⟨y, Ky, hy_ge, hy_reach, h31_Phi_y, hy_modM, hy_modL, hKy_modL⟩ :=
    five_zero_mod_M_family_b11 hM hcopM hL1 ((C2 + 1) * 5 ^ rM + CM + 1) Yt Zt hZt_mod5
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
      rw [hWM_modM]; linear_combination hc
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
    have hmod_kd := nat_modEq_cancel_mul_left_b11 (Nat.pow_pos (by decide : 0 < 5)) hmod_L
    have hc := (ZMod.natCast_eq_natCast_iff w wmtVal (5 ^ (k + d))).mpr hmod_kd
    have hWcast : ZMod.castHom (pow_dvd_pow 5 (by omega : k + d ≤ L)) (ZMod (5 ^ (k + d))) WM_t =
        (wmtVal : ZMod (5 ^ (k + d))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val WM_t]; rw [map_natCast]
    rw [hWcast]; exact hc
  set Kw : ℤ := 31 * (PhiM : ℤ) + (2 : ℤ) ^ NM * Ky
  have h31_Phi_w : (31 : ℤ_[2]) * affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (w : ℤ_[2]) = (Kw : ℤ_[2]) := by
    have hu_un := affPhi_nat_unroll_b11 ha5 NM w
    rw [hw_iter, hw_phi] at hu_un
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu_un
    dsimp only [Kw]; push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ NM * h31_Phi_y
  have h2aw_mod_kd : ((2 ^ a * w : ℕ) : ZMod (5 ^ (k + d))) = ((C2 + 5 ^ d * X5 : ℕ) : ZMod (5 ^ (k + d))) := by
    rw [Nat.cast_mul, hw_mod_kd]
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow 5 (by omega : k + d ≤ L)) (ZMod (5 ^ (k + d)))) h2a_WMt
    simpa only [map_mul, map_natCast] using hproj
  have hC2_lt : C2 < 2 ^ a * w := by
    have h2a1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide); nlinarith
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
    dsimp only [n]; rw [Nat.mul_div_cancel' h5d_dvd]; omega
  have hn_reach : affReachesOne 5 n := by
    rcases hw_reach with ⟨sw, hsw⟩
    exact ⟨sw + a, by rw [Function.iterate_add_apply, hn_iter, hsw]⟩
  set Kn : ℤ := 31 * (M2 : ℤ) + (2 : ℤ) ^ a * Kw
  set qrat : ℚ := (Kn : ℚ) / 31
  have hq_Q2 : (qrat : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hu := affPhi_nat_unroll_b11 ha5 a n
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
    lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b11 (p := 2) hn_mod2) h2a_lt
  have hn_modM : (n : ZMod M) = xM := by
    have hc := congrArg (Nat.cast : ℕ → ZMod M) h5d_n
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hw_modM, h2a_YM] at hc
    have hEq : ((5 ^ d : ℕ) : ZMod M) * (n : ZMod M) = ((5 ^ d : ℕ) : ZMod M) * xM := by
      linear_combination hc
    exact ((ZMod.isUnit_iff_coprime (5 ^ d) M).mpr (hcop5M.pow_left d)).mul_left_cancel hEq
  have hnorm5 : ‖(n : ℤ_[5]) - z5‖ < ε := by
    have hmod_kd : 5 ^ d * n + C2 ≡ 5 ^ d * X5 + C2 [MOD 5 ^ (k + d)] := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2aw_mod_kd
      rw [← h5d_n, add_comm C2] at h1; exact h1
    have hmod_5d : 5 ^ d * n ≡ 5 ^ d * X5 [MOD 5 ^ (k + d)] :=
      Nat.ModEq.add_right_cancel' C2 hmod_kd
    have hmod_5k : n ≡ X5 [MOD 5 ^ k] := by
      rw [add_comm k d, pow_add] at hmod_5d
      exact nat_modEq_cancel_mul_left_b11 (Nat.pow_pos (by decide : 0 < 5)) hmod_5d
    exact lt_of_le_of_lt (padicInt_norm_natCast_sub_le_of_mod_b11 (p := 5) hmod_5k) h5k_lt
  have hnorm_w5 : ‖(qrat : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
    have hdvd_L : (5 : ℤ) ^ L ∣ (Kn - 31 * (W5 : ℤ)) := by
      have hz0 : ((Kn - 31 * (W5 : ℤ) : ℤ) : ZMod (5 ^ L)) = 0 := by
        dsimp only [Kn, Kw]
        push_cast
        rw [hKy_modL]
        have h1 : (2 : ZMod (5 ^ L)) ^ NM * Zt = zWM_t - 31 * (PhiM : ZMod (5 ^ L)) := by
          simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h2NM_Zt
        have h2 : (2 : ZMod (5 ^ L)) ^ a * zWM_t = 31 * (W5 : ZMod (5 ^ L)) - 31 * (M2 : ZMod (5 ^ L)) := by
          simpa only [Nat.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
            Nat.cast_ofNat] using h2a_zWMt
        linear_combination (2 : ZMod (5 ^ L)) ^ a * h1 + h2
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Kn - 31 * (W5 : ℤ)) (5 ^ L)).mp hz0
    have hdvd_k : (5 : ℤ) ^ k ∣ (Kn - 31 * (W5 : ℤ)) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : k ≤ L)) hdvd_L
    have h5k_appr : ((5 : ℤ_[5]) ^ k) ∣ (w5 - (W5 : ℤ_[5])) := by
      have hmem := PadicInt.appr_spec k w5
      rw [Ideal.mem_span_singleton] at hmem; simpa [W5] using hmem
    have h5k_K : ((5 : ℤ_[5]) ^ k) ∣ ((Kn : ℤ_[5]) - 31 * (W5 : ℤ_[5])) := by
      rcases hdvd_k with ⟨q1, hq1⟩
      refine ⟨(q1 : ℤ_[5]), ?_⟩
      have hc := congrArg (Int.cast : ℤ → ℤ_[5]) hq1
      push_cast at hc; exact hc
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
      have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[5])‖ < 1 := by
        rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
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
  exact ⟨n, qrat, hn_pos, hn_reach, hq_Q2, hnorm2, hn_modM, hnorm5, hnorm_w5⟩

/-- **`5x + 1` Arbitrary-Modulus `N ≥ 1` Complete Profinite `ℤ̂ × ℤ_[5]` Graph Density (`[JG3C]`++)**:
For EVERY positive modulus `N ≥ 1`, EVERY `a0 : ℕ`, EVERY `w5 : ℤ_[5]`, and EVERY `ε > 0`:
there exist `n > 0` (`affReachesOne 5 n`) and `q : ℚ` matching `Φ_5(n)` with
**`n ≡ a0 [MOD N]` AND `‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε`**! -/
theorem five_x_plus_one_all_modulus_profinite_graph_density :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha5 : Odd (5 : ℤ) := by decide
    ∀ (N a0 : ℕ), 1 ≤ N →
      ∀ (w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne 5 n ∧
          (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          n ≡ a0 [MOD N] ∧
          ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro N a0 hN w5 ε hε
  obtain ⟨a, b, M, hM1, hcopM, hN_eq⟩ := factor_two_prime_coprime_b11 Nat.prime_five (by decide) hN
  set ε' : ℝ := min ε (min ((1 / 2 : ℝ) ^ a) ((1 / 5 : ℝ) ^ b))
  have hε' : 0 < ε' := lt_min hε (lt_min (by positivity) (by positivity))
  obtain ⟨n, q, hn_pos, hn_reach, hq_Q2, h2, hM, h5_norm, hw5_norm⟩ :=
    five_x_plus_one_profinite_joint_graph_density hM1 hcopM
      (a0 : ℤ_[2]) (a0 : ZMod M) (a0 : ℤ_[5]) w5 hε'
  have hmod2 : n ≡ a0 [MOD 2 ^ a] :=
    nat_modEq_of_padicInt_norm_lt_b11 (p := 2) (lt_of_lt_of_le h2 (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hmod5 : n ≡ a0 [MOD 5 ^ b] :=
    nat_modEq_of_padicInt_norm_lt_b11 (p := 5) (lt_of_lt_of_le h5_norm (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hmodM : n ≡ a0 [MOD M] := (ZMod.natCast_eq_natCast_iff n a0 M).mp hM
  have hcop25 : Nat.Coprime (2 ^ a) (5 ^ b) := ((by decide : Nat.Coprime 2 5).pow_left a).pow_right b
  have hmod25 : n ≡ a0 [MOD 2 ^ a * 5 ^ b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop25).mp ⟨hmod2, hmod5⟩
  have hcop25M : Nat.Coprime (2 ^ a * 5 ^ b) M :=
    ((hcopM.coprime_dvd_right (by decide : 2 ∣ 10)).symm.pow_left a).mul_left
      ((hcopM.coprime_dvd_right (by decide : 5 ∣ 10)).symm.pow_left b)
  have hmodN : n ≡ a0 [MOD N] := by
    rw [← hN_eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop25M).mp ⟨hmod25, hmodM⟩
  exact ⟨n, q, hn_pos, hn_reach, hq_Q2, hmodN, lt_of_lt_of_le hw5_norm (min_le_left _ _)⟩

end FiveXPlusOneProfiniteDensity

/-!
## §4. Master Capstone
-/

/-- **Phase 25 Pillar 3 Batch 11 Master Capstone**:
Unifies:
1. Universal All-Odd-Prime Pure Translation Commutator `(T_p ∘ D ∘ T_p⁻¹ ∘ D⁻¹)(u) = u + (2 p)⁻¹`
   and complete reverse-word transitivity on `ZMod M` (`∀ gcd(M, 2p) = 1`), PLUS `5x + 1` joint
   `(ZMod M) × (ZMod 5)` commutator transitivity,
2. Universal All-Mersenne-Prime (`∀ r ≥ 2`, prime `p = 2^r - 1`) Complete Profinite `ℤ̂ × H_p` Graph Density
   for ALL moduli `N ≥ 1` (`n ≡ a0 [MOD N] ∧ ‖-p · Φ_p(n) - w_p‖ < ε`),
3. Collatz `3x + 1` Complete Profinite `ℤ̂ × ℤ_[3]^×` Full-Sphere Graph Density (`100%` of `ℤ̂ × ℤ_[3]^×`),
4. `5x + 1` Complete Profinite `ℤ̂ × ℤ_[5]` Graph Density (`100%` of `ℤ̂ × ℤ_[5]`, ALL `N ≥ 1`, ZERO branch split)! -/
theorem universal_profinite_mersenne_and_five_x_plus_one_graph_density_master :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha3 : Odd (3 : ℤ) := by decide
    let ha5 : Odd (5 : ℤ) := by decide
    (∀ (p M : ℕ), p % 2 = 1 → 1 ≤ M → Nat.Coprime M (2 * p) →
      ∀ u0 u1 : ZMod M, ∃ w : List Bool,
        ((p ^ revWordRCount w : ℕ) : ZMod M) * u1 =
          ((2 ^ w.length : ℕ) : ZMod M) * u0 - (revWordConst p w : ZMod M)) ∧
    (∀ (r : ℕ) (hr : 2 ≤ r) (hp : Nat.Prime (2 ^ r - 1)),
      let p : ℕ := 2 ^ r - 1
      let _ : Fact (Nat.Prime p) := ⟨hp⟩
      have ha : Odd (p : ℤ) := by
        have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
        refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
        dsimp only [p]; omega
      ∀ (N a0 : ℕ), 1 ≤ N →
        ∀ (wp : ℤ_[p]), (∃ j < r, ‖wp - ((2 ^ j : ℕ) : ℤ_[p])‖ < 1) →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ (n : ℕ) (q : ℚ),
              0 < n ∧
              affReachesOne p n ∧
              (q : ℚ_[2]) = (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
              n ≡ a0 [MOD N] ∧
              ‖(-(p : ℚ_[p]) * (q : ℚ_[p])) - (wp : ℚ_[p])‖ < ε) ∧
    (∀ (N a0 : ℕ), 1 ≤ N →
      ∀ (w3 : ℤ_[3]), ‖w3‖ = 1 →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (n : ℕ) (q : ℚ),
            0 < n ∧
            affReachesOne 3 n ∧
            (q : ℚ_[2]) = (affPhi 3 1 ha3 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
            n ≡ a0 [MOD N] ∧
            ‖(-3 * (q : ℚ_[3])) - (w3 : ℚ_[3])‖ < ε) ∧
    (∀ (N a0 : ℕ), 1 ≤ N →
      ∀ (w5 : ℤ_[5]) {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          0 < n ∧
          affReachesOne 5 n ∧
          (q : ℚ_[2]) = (affPhi 5 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          n ≡ a0 [MOD N] ∧
          ‖(q : ℚ_[5]) - (w5 : ℚ_[5])‖ < ε) := by
  refine ⟨?_, ?_,
    collatz_complete_profinite_zhat_times_z3_units_graph_density.2,
    five_x_plus_one_all_modulus_profinite_graph_density⟩
  · intro p M _hp_odd hM hcop
    exact (all_odd_prime_commutator_and_word_transitivity hM hcop).2
  · intro r hr hp
    exact mersenne_prime_all_modulus_profinite_graph_density hr hp

end UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity

end
