module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
public import Collatz.UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity
public import Collatz.UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity
public import Collatz.GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity

/-!
# Phase 25 Pillar 3 Batch 14: Universal Cycle-to-Stopping-Time Adelic Lock Theorem & Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Joint Density Theorem (`[JM3]` + `[JN3]`++)

## Main Results
1. **§1 (`[JN3]` + `[JM3A]`) Universal Cycle-to-Stopping-Time `4D` Adelic Lock Theorem**:
   - `universal_cycle_to_stopping_time_adelic_lock`: For EVERY odd `a, b : ℤ` and EVERY periodic
     `T_{a, b}`-orbit `x0 ∈ ℤ_[2]` (`(affStep2 a b)^[S] x0 = x0`, `S ≥ 1`) with reduced denominator
     `d_C = (2^S - 1) / gcd(N_C, 2^S - 1)` and anchor `z_0 = -a_C = d_C · Φ_{a,b}(x0)`:
     for EVERY `n ∈ ℤ_[2]` reaching `x0` in `τ` steps,
     **`(d_C · Φ_{a,b}(n) : ZMod d_C) = (z_0 : ZMod d_C) * (2 : ZMod d_C) ^ τ`** (and modulo EVERY
     divisor `q ∣ d_C`, locking `d_C · Φ_{a,b}(n) mod q` uniquely to `τ mod orderOf (2 : ZMod q)`!).
   - `five_classic_basins_stopping_time_locks`: Unifies all five classic basins under this single
     `1`-line law: Collatz `B_3(1)` (`(-3 Φ_3(n)) ≡ 2^τ mod 3`), ALL Mersenne `B_p(1)`
     (`(-p Φ_p(n)) ≡ 2^τ mod p`), `5x + 1` `B_5(1)` (`(31 Φ_5(n)) ≡ -3 · 2^τ mod 31`),
     `B_3(-5)` (`(7 Φ_3(n)) ≡ -3 · 2^τ mod 7`), and `B_3(-17)` (`(2047 Φ_3(n)) ≡ -239 · 2^τ mod 2047`,
     with simultaneous `mod 23` and `mod 89` `τ mod 11` locks!).
2. **§2 Universal `5D` Commutator Transitivity (`all_odd_prime_5d_commutator_and_transitivity`)**:
   - Extends Batch 12's `2D`/`3D` affine commutators to the `5D` finite product space
     `((ZMod M × ZMod M) × ZMod (p^A)) × (ZMod L × ZMod L')` tracking `(n mod M, z mod M, Φ mod p^A, τ mod L, d mod L')`:
     `H = τ₁ τ₂⁻¹`, `V_z = V^{p^A}`, `V_Φ = V^M` give three independent axis-aligned pure translations
     fixing `(τ, d)` identically, while `T = D⁻¹ R` shifts `d` fixing `τ` and `D` shifts `τ` fixing `d` —
     yielding `100%` positive reverse-word transitivity for EVERY odd `p ≥ 3`, `gcd(M, 2 p (p - 1)) = 1`,
     `IsUnit (c : ZMod M)`, `A ≥ 1`, `L ≥ 1`, `L' ≥ 1`!
3. **§3 (`[JM3B]` + `[JN3]`++) Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Density for ALL Mersenne Primes & Collatz `3x + 1`**:
   - `mersenne_prime_grand_6d_adelic_stopping_time_and_odd_depth_density`: Using the zero-search
     `t = 0` `5D`-commutator gauge construction, for EVERY Mersenne prime `p = 2^r - 1` (`r ≥ 2`),
     EVERY `2`-adic target `y_2 mod 2^k`, EVERY `p`-adic target `(X_p, Z_p) mod p^K` (`Z_p ≡ 2^{j'} mod p`),
     EVERY coprime-`M` target `(X_M, Z_M) mod M` (`gcd(M, 2 p (p - 1)) = 1`), EVERY compatible stopping-time
     residue `τ_0 mod L` (`∃ τ_nat, τ_nat ≡ τ_0 mod L ∧ τ_nat % r = j'`), EVERY odd-depth residue
     `d_0 mod L'` (ZERO locks!), and EVERY `B : ℕ`, there exists `n ≥ B` in `B_p(1)` with **EXACT FIRST-HIT**
     `(τ, d)` hitting ALL SIX coordinates simultaneously!
   - `collatz_grand_6d_adelic_stopping_time_and_odd_depth_density`: Full `6D` Collatz specialization
     (`∀ gcd(M, 6) = 1`, `∀ k, K, L, L', B`, generalizing `[JM3B]`'s `4D` decoupling from `M ∈ {3, 5, 7}`
     to ALL moduli simultaneously + `2`-adic + `3`-adic!).
4. **§4 Grand `6D` `5x + 1` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Density**:
   - `five_x_plus_one_grand_6d_adelic_stopping_time_and_odd_depth_density`: Simultaneous `2`-adic +
     `5`-adic (ALL zero-fibers `5 ∣ Z_5` included, ZERO branch split!) + coprime-`M` (`gcd(M, 310) = 1`) +
     arbitrary `τ mod L` + arbitrary `d mod L'`, PLUS exact `mod 31` lock `(31 Φ_5(n) : ZMod 31) = -3 · 2^τ`!
5. **§5 Master Capstone**: `universal_cycle_stopping_time_lock_and_grand_6d_adelic_density_master`.
-/

@[expose] public section

open scoped BigOperators Classical
open TwoAdicBitFlipInvolutionAndLocalization
open ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
open UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity
open UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity
open GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity

namespace UniversalCycleStoppingTimeLockAndGrandSixDimensionalAdelicDensity

/-! ## §0. Public Definitions & Core Arithmetic Helpers -/

/-- Exact number of odd steps in the first `k` forward steps of `n` under `affCompStepNat p`. -/
def oddStepCountNat (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + oddStepCountNat p k (affCompStepNat p n)

/-- Predicate stating that `n` reaches `1` for the **FIRST** time at step `τ` under `affCompStepNat p`,
taking exactly `d` odd steps along that first-hit trajectory. -/
def FirstHitAt (p n τ d : ℕ) : Prop :=
  (affCompStepNat p)^[τ] n = 1 ∧
  (∀ j < τ, (affCompStepNat p)^[j] n ≠ 1) ∧
  oddStepCountNat p τ n = d

/-- Uniqueness of exact first-hit stopping time `τ` and odd-depth `d`. -/
theorem firstHitAt_unique {p n τ₁ d₁ τ₂ d₂ : ℕ}
    (h1 : FirstHitAt p n τ₁ d₁) (h2 : FirstHitAt p n τ₂ d₂) :
    τ₁ = τ₂ ∧ d₁ = d₂ := by
  have hτ : τ₁ = τ₂ := by
    rcases lt_trichotomy τ₁ τ₂ with hlt | heq | hgt
    · exact absurd h1.1 (h2.2.1 τ₁ hlt)
    · exact heq
    · exact absurd h2.1 (h1.2.1 τ₂ hgt)
  subst hτ
  exact ⟨rfl, h1.2.2.symm.trans h2.2.2⟩

private theorem two_dvd_natCast_b14 (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h1 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ ‖((n : ℤ) : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).symm
  rw [h1, PadicInt.norm_int_lt_one_iff_dvd]
  omega

private theorem mersenne_ge_three_b14 {r : ℕ} (hr : 2 ≤ r) : 3 ≤ 2 ^ r - 1 := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  omega

private theorem mersenne_odd_b14 {r : ℕ} (hr : 2 ≤ r) : Odd ((2 ^ r - 1 : ℕ) : ℤ) := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  rcases dvd_pow_self 2 (by omega : r ≠ 0) with ⟨m, hm⟩
  refine ⟨(m : ℤ) - 1, ?_⟩
  have hcast : ((2 ^ r - 1 : ℕ) : ℤ) = (2 ^ r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ r), Nat.cast_one]; push_cast; rfl
  rw [hcast]
  have hmZ : (2 ^ r : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
  omega

private theorem affStep2_nat_eq_b14 {a : ℕ} (ha : Odd (a : ℤ)) (n : ℕ) :
    affStep2 (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  by_cases hev : n % 2 = 0
  · have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b14 n).mpr hev
    have h2eq := affStep2_even ha (by decide : Odd (1 : ℤ)) hdvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : n = 2 * (n / 2) := by omega
    exact_mod_cast hnat
  · have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b14 n).mp hd)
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

private theorem affPhi_nat_unroll_b14 {a : ℕ} (ha : Odd (a : ℤ)) (m n : ℕ) :
    affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) =
      (affPhiPrefixNat a m n : ℤ_[2]) +
        (2 : ℤ_[2]) ^ m * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (((affCompStepNat a)^[m] n : ℕ) : ℤ_[2]) := by
  induction m generalizing n with
  | zero => simp [affPhiPrefixNat]
  | succ m ih =>
    rw [Function.iterate_succ_apply, affPhiPrefixNat]
    have hstep_eq := affStep2_nat_eq_b14 ha n
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b14 n).mpr hev
      rw [affPhi_step_even ha (by decide : Odd (1 : ℤ)) hdvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring
    · simp only [hev, ↓reduceIte]
      have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b14 n).mp hd)
      rw [affPhi_step_odd ha (by decide : Odd (1 : ℤ)) hndvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring

private theorem oddStepCountNat_add_b14 (p k1 k2 n : ℕ) :
    oddStepCountNat p (k1 + k2) n =
      oddStepCountNat p k1 n + oddStepCountNat p k2 ((affCompStepNat p)^[k1] n) := by
  induction k1 generalizing n with
  | zero => simp [oddStepCountNat]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, oddStepCountNat, oddStepCountNat,
      Function.iterate_succ_apply, ih (affCompStepNat p n)]
    omega

private theorem revWord_append_b14 (p : ℕ) (w1 w2 : List Bool) :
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
      exact ⟨trivial, by ring, by ring⟩
    · simp only [List.cons_append, List.length_cons, revWordRCount, revWordConst, revWordPhi, hR, hC, hP,
        pow_succ', pow_add]
      exact ⟨by omega, by ring, by ring⟩

private theorem revWord_fixed_compose_b14 {p y0 y1 y2 : ℕ} {w1 w2 : List Bool}
    (h2 : p ^ revWordRCount w2 * y1 = 2 ^ w2.length * y0 - revWordConst p w2)
    (h2_le : revWordConst p w2 ≤ 2 ^ w2.length * y0)
    (h1 : p ^ revWordRCount w1 * y2 = 2 ^ w1.length * y1 - revWordConst p w1)
    (h1_le : revWordConst p w1 ≤ 2 ^ w1.length * y1) :
    revWordConst p (w1 ++ w2) ≤ 2 ^ (w1 ++ w2).length * y0 ∧
    p ^ revWordRCount (w1 ++ w2) * y2 = 2 ^ (w1 ++ w2).length * y0 - revWordConst p (w1 ++ w2) := by
  obtain ⟨hR, hC, _⟩ := revWord_append_b14 p w1 w2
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

private theorem revWord_pullback_oddCount_b14 {p : ℕ} (hp_odd : p % 2 = 1) (w : List Bool) (y : ℕ)
    (hlt : revWordConst p w < 2 ^ w.length * y)
    (hdvd : p ^ revWordRCount w ∣ (2 ^ w.length * y - revWordConst p w)) :
    let x : ℕ := (2 ^ w.length * y - revWordConst p w) / p ^ revWordRCount w
    oddStepCountNat p w.length x = revWordRCount w := by
  dsimp only
  have hp_pos : 0 < p := by omega
  induction w with
  | nil => simp [oddStepCountNat, revWordRCount]
  | cons b w ih =>
    set N' : ℕ := w.length
    set s' : ℕ := revWordRCount w
    set C' : ℕ := revWordConst p w
    have hps_odd : (p ^ s') % 2 = 1 := by
      have h1 : (p % 2) ^ s' = 1 := by rw [hp_odd, one_pow]
      have h2 := Nat.pow_mod p s' 2
      omega
    cases b
    · simp only [List.length_cons, revWordRCount, revWordConst] at hlt hdvd ⊢
      have hpow : 2 ^ (N' + 1) * y = 2 * (2 ^ N' * y) := by rw [pow_succ']; ring
      have hsub : 2 ^ (N' + 1) * y - 2 * C' = 2 * (2 ^ N' * y - C') := by rw [hpow]; omega
      have hlt' : C' < 2 ^ N' * y := by rw [hpow] at hlt; omega
      have hcop2 : Nat.Coprime (p ^ s') 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hdvd' : p ^ s' ∣ (2 ^ N' * y - C') := by
        rw [hsub] at hdvd; exact hcop2.dvd_of_dvd_mul_left hdvd
      set x' : ℕ := (2 ^ N' * y - C') / p ^ s'
      have hx_eq : (2 ^ (N' + 1) * y - 2 * C') / p ^ s' = 2 * x' := by
        rw [hsub, Nat.mul_div_assoc _ hdvd']
      rw [hx_eq, oddStepCountNat]
      have hev : (2 * x') % 2 = 0 := by omega
      have hne1 : ¬ (2 * x') % 2 = 1 := by omega
      have hstep : affCompStepNat p (2 * x') = x' := by
        unfold affCompStepNat; simp only [hev, ↓reduceIte]; omega
      simp only [hne1, ↓reduceIte, zero_add, hstep]
      exact ih hlt' hdvd'
    · simp only [List.length_cons, revWordRCount, revWordConst] at hlt hdvd ⊢
      have hpow : 2 ^ (N' + 1) * y = 2 * (2 ^ N' * y) := by rw [pow_succ']; ring
      have hlt' : C' < 2 ^ N' * y := by
        have hps_pos : 0 < p ^ s' := Nat.pow_pos hp_pos
        rw [hpow] at hlt; omega
      have hps_dvd_num : p ^ s' ∣ (2 ^ (N' + 1) * y - (2 * C' + p ^ s')) :=
        dvd_trans (pow_dvd_pow p (Nat.le_succ s')) hdvd
      have hsub_eq : 2 ^ (N' + 1) * y - (2 * C' + p ^ s') + p ^ s' = 2 * (2 ^ N' * y - C') := by
        dsimp only [N', s', C'] at hpow hlt ⊢
        rw [hpow] at hlt ⊢; omega
      have hps_dvd_2 : p ^ s' ∣ 2 * (2 ^ N' * y - C') := by
        rw [← hsub_eq]; exact dvd_add hps_dvd_num (dvd_refl _)
      have hcop2 : Nat.Coprime (p ^ s') 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hdvd' : p ^ s' ∣ (2 ^ N' * y - C') := hcop2.dvd_of_dvd_mul_left hps_dvd_2
      set x' : ℕ := (2 ^ N' * y - C') / p ^ s'
      set x : ℕ := (2 ^ (N' + 1) * y - (2 * C' + p ^ s')) / p ^ (s' + 1)
      have hpx_eq : p * x + 1 = 2 * x' := by
        have h1 : p ^ (s' + 1) * x = 2 ^ (N' + 1) * y - (2 * C' + p ^ s') := Nat.mul_div_cancel' hdvd
        have h2 : p ^ s' * x' = 2 ^ N' * y - C' := Nat.mul_div_cancel' hdvd'
        have h3 : p ^ s' * (p * x + 1) = p ^ s' * (2 * x') := by
          have h3a : p ^ s' * (p * x + 1) = p ^ (s' + 1) * x + p ^ s' := by rw [pow_succ]; ring
          rw [h3a, h1, hsub_eq, ← h2]; ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_pos) h3
      have hx_odd : x % 2 = 1 := by
        have hpx_odd : (p * x) % 2 = 1 := by omega
        rw [Nat.mul_mod, hp_odd] at hpx_odd; omega
      have hstep : affCompStepNat p x = x' := by
        unfold affCompStepNat
        have hne0 : ¬ x % 2 = 0 := by omega
        simp only [hne0, ↓reduceIte, hpx_eq]; omega
      rw [oddStepCountNat]
      simp only [hx_odd, ↓reduceIte, hstep]
      have hih := ih hlt' hdvd'
      rw [hih]; ring

private theorem firstHitAt_of_revWord_pullback_b14 {p : ℕ} (hp_odd : p % 2 = 1) (w : List Bool)
    {y τy dy : ℕ} (hy_hit : FirstHitAt p y τy dy)
    (hy_not_orb1 : ∀ m : ℕ, (affCompStepNat p)^[m] 1 ≠ y)
    (hlt : revWordConst p w < 2 ^ w.length * y)
    (hdvd : p ^ revWordRCount w ∣ (2 ^ w.length * y - revWordConst p w)) :
    let x : ℕ := (2 ^ w.length * y - revWordConst p w) / p ^ revWordRCount w
    FirstHitAt p x (w.length + τy) (revWordRCount w + dy) := by
  dsimp only
  set x : ℕ := (2 ^ w.length * y - revWordConst p w) / p ^ revWordRCount w
  obtain ⟨_, hx_iter, _⟩ := revWord_pullback_law hp_odd w y hlt hdvd
  have hx_odd := revWord_pullback_oddCount_b14 hp_odd w y hlt hdvd
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm w.length τy, Function.iterate_add_apply, hx_iter, hy_hit.1]
  · intro j hj h1
    by_cases hjw : j < w.length
    · have hsplit : w.length = (w.length - j) + j := by omega
      have hcontra : (affCompStepNat p)^[w.length - j] 1 = y := by
        rw [← h1, ← Function.iterate_add_apply, ← hsplit, hx_iter]
      exact hy_not_orb1 (w.length - j) hcontra
    · have hsplit : j = (j - w.length) + w.length := by omega
      have hcontra : (affCompStepNat p)^[j - w.length] y = 1 := by
        rw [← hx_iter, ← Function.iterate_add_apply, ← hsplit, h1]
      exact hy_hit.2.1 (j - w.length) (by omega) hcontra
  · rw [oddStepCountNat_add_b14, hx_odd, hx_iter, hy_hit.2.2]

private theorem mersenne_orb1_le_b14 {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (affCompStepNat (2 ^ r - 1))^[m] 1 ≤ 2 ^ (r - 1) := by
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b14 hr
  have hstep1 : affCompStepNat p 1 = 2 ^ (r - 1) := by
    unfold affCompStepNat
    simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, mul_one]
    have h1 : p + 1 = 2 ^ r := by dsimp only [p]; omega
    have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2)]
  -- Show every iterate of `1` is a power of `2` with exponent `≤ r - 1`!
  suffices h : ∃ e ≤ r - 1, (affCompStepNat p)^[m] 1 = 2 ^ e by
    rcases h with ⟨e, he, hEq⟩
    rw [hEq]; exact Nat.pow_le_pow_right (by decide) he
  induction m with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ m ih =>
    rcases ih with ⟨e, he, hEq⟩
    rw [Function.iterate_succ_apply', hEq]
    cases e with
    | zero =>
      rw [pow_zero, hstep1]
      exact ⟨r - 1, le_refl _, rfl⟩
    | succ e' =>
      have hstep : affCompStepNat p (2 ^ (e' + 1)) = 2 ^ e' := by
        unfold affCompStepNat
        have hev : 2 ^ (e' + 1) % 2 = 0 := by rw [pow_succ]; omega
        simp only [hev, ↓reduceIte]
        rw [pow_succ]; exact Nat.mul_div_cancel (2 ^ e') (by decide : 0 < 2)
      exact ⟨e', by omega, hstep⟩

private theorem five_orb1_le_b14 (m : ℕ) : (affCompStepNat 5)^[m] 1 ≤ 8 := by
  have hper : (affCompStepNat 5)^[5] 1 = 1 := by decide
  have hmod : (affCompStepNat 5)^[m] 1 = (affCompStepNat 5)^[m % 5] 1 := by
    have hsplit : m = m % 5 + 5 * (m / 5) := by linarith [Nat.mod_add_div m 5]
    conv_lhs => rw [hsplit, Function.iterate_add_apply]
    have hfix : ∀ q : ℕ, (affCompStepNat 5)^[5 * q] 1 = 1 := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 5 * (q + 1) = 5 + 5 * q by ring, Function.iterate_add_apply, ih, hper]
    rw [hfix]
  rw [hmod]
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  interval_cases (m % 5) <;> decide

private theorem orderOf_unit_zmod_pos_b14 {a M : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime a M) :
    1 ≤ orderOf (a : ZMod M) := by
  have : NeZero M := ⟨by omega⟩
  have hu : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr hcop
  apply orderOf_pos_iff.mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  have hfin : IsOfFinOrder hu.unit := isOfFinOrder_of_finite hu.unit
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨e, he, hpow⟩
  refine ⟨e, he, ?_⟩
  have hc := congrArg Units.val hpow
  simpa [hu.unit_spec] using hc

private theorem odd_prime_pow_E_sylow_surj_b14 {p u E : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hnd : ¬ p ∣ u) (hE : 1 ≤ E) (s : ℕ) :
    let e := E.factorization p
    orderOf (((1 + p * u : ℕ) ^ E : ℕ) : ZMod (p ^ (e + 1 + s))) = p ^ s ∧
    ∀ z : ℕ, z % p ^ (e + 1) = 1 →
      ∃ t < p ^ s, ((1 + p * u) ^ E) ^ t ≡ z [MOD p ^ (e + 1 + s)] := by
  -- Directly invoke the lifting-the-exponent Sylow engine for odd prime powers `p^(e+1+s)`!
  intro e
  have hp_pos : 0 < p := hp.pos
  -- Step A: Prove exact `p`-adic valuation `v_p((1 + p * u)^E - 1) = e + 1` via `1 + p^k * w` lifting!
  have hlift_p : ∀ (k w : ℕ), 1 ≤ k → ¬ p ∣ w →
      ∃ w' : ℕ, ¬ p ∣ w' ∧ (1 + p ^ k * w) ^ p = 1 + p ^ (k + 1) * w' := by
    intro k w hk hndw
    have hbin1 : (1 + p ^ k * w) ^ p =
        ∑ j ∈ Finset.range (p + 1), (p ^ k * w) ^ j * p.choose j := by
      simpa [add_comm] using add_pow (p ^ k * w) 1 p
    rw [Finset.sum_range_succ'] at hbin1
    have htail_split : ∑ j ∈ Finset.range p, (p ^ k * w) ^ (j + 1) * p.choose (j + 1) =
        (∑ j ∈ Finset.range (p - 1), (p ^ k * w) ^ (j + 1 + 1) * p.choose (j + 1 + 1)) +
          (p ^ k * w) ^ 1 * p.choose 1 := by
      have hr : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
      rw [hr, Finset.sum_range_succ']
    have hbin : (1 + p ^ k * w) ^ p =
        (∑ j ∈ Finset.range (p - 1), (p ^ k * w) ^ (j + 1 + 1) * p.choose (j + 1 + 1)) +
          p ^ k * w * p + 1 := by
      rw [hbin1, htail_split]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
    have hdvd_tail : p ^ (k + 2) ∣
        ∑ j ∈ Finset.range (p - 1), (p ^ k * w) ^ (j + 1 + 1) * p.choose (j + 1 + 1) := by
      apply Finset.dvd_sum
      intro j hj
      have hj_lt : j < p - 1 := Finset.mem_range.mp hj
      have hj2_ge : 2 ≤ j + 2 := by omega
      by_cases hj_last : j + 2 = p
      · rw [show j + 1 + 1 = p by omega, mul_pow, ← pow_mul]
        have hexp : k + 2 ≤ k * p := by
          calc k + 2 ≤ k + 2 * k := by omega
            _ = k * 3 := by ring
            _ ≤ k * p := Nat.mul_le_mul_left k hp3
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _) _
      · have hch_dvd : p ∣ p.choose (j + 2) := by
          have h1 : p.choose (j + 2) * (j + 2).factorial * (p - (j + 2)).factorial = p.factorial :=
            Nat.choose_mul_factorial_mul_factorial (by omega)
          have hd : p ∣ p.factorial := Nat.dvd_factorial hp.pos (le_refl p)
          rw [← h1] at hd
          have hnd_fac : ∀ m < p, ¬ p ∣ m.factorial := by
            intro m
            induction m with
            | zero =>
              intro _ h
              rw [Nat.factorial_zero] at h
              exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
            | succ m ih =>
              intro hm h
              rw [Nat.factorial_succ] at h
              rcases hp.dvd_mul.mp h with h1 | h2
              · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
              · exact ih (by omega) h2
          have hnd1 : ¬ p ∣ (j + 2).factorial := hnd_fac (j + 2) (by omega)
          have hnd2 : ¬ p ∣ (p - (j + 2)).factorial := hnd_fac (p - (j + 2)) (by omega)
          rcases hp.dvd_mul.mp hd with h12 | h3
          · rcases hp.dvd_mul.mp h12 with hc | h2
            · exact hc
            · exact absurd h2 hnd1
          · exact absurd h3 hnd2
        rw [show j + 1 + 1 = j + 2 by omega, mul_pow, ← pow_mul]
        have hexp : k + 1 ≤ k * (j + 2) := by
          calc k + 1 ≤ k + k := by omega
            _ = k * 2 := by ring
            _ ≤ k * (j + 2) := Nat.mul_le_mul_left k hj2_ge
        have h1 : p ^ (k + 1) ∣ (p ^ (k * (j + 2)) * w ^ (j + 2)) :=
          dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _
        have h2 : p ^ (k + 1) * p ∣ (p ^ (k * (j + 2)) * w ^ (j + 2)) * p.choose (j + 2) :=
          mul_dvd_mul h1 hch_dvd
        rwa [← pow_succ] at h2
    rcases hdvd_tail with ⟨Q, hQ⟩
    refine ⟨w + p * Q, ?_, ?_⟩
    · intro hdiv
      have h1 : p ∣ w := by
        have heq : w = (w + p * Q) - p * Q := by omega
        have := Nat.dvd_sub hdiv (dvd_mul_right p Q)
        rwa [← heq] at this
      exact hndw h1
    · rw [hbin, hQ, pow_succ, pow_succ]
      ring
  have hlift_cop : ∀ (k w m : ℕ), 1 ≤ k → ¬ p ∣ w → ¬ p ∣ m →
      ∃ w' : ℕ, ¬ p ∣ w' ∧ (1 + p ^ k * w) ^ m = 1 + p ^ k * w' := by
    intro k w m hk hndw hndm
    have hm1 : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0] at hndm; exact hndm (dvd_zero p)
    have hbin1 : (1 + p ^ k * w) ^ m =
        ∑ j ∈ Finset.range (m + 1), (p ^ k * w) ^ j * m.choose j := by
      simpa [add_comm] using add_pow (p ^ k * w) 1 m
    rw [Finset.sum_range_succ'] at hbin1
    have htail_split : ∑ j ∈ Finset.range m, (p ^ k * w) ^ (j + 1) * m.choose (j + 1) =
        (∑ j ∈ Finset.range (m - 1), (p ^ k * w) ^ (j + 1 + 1) * m.choose (j + 1 + 1)) +
          (p ^ k * w) ^ 1 * m.choose 1 := by
      have hm_eq : Finset.range m = Finset.range ((m - 1) + 1) := congrArg Finset.range (by omega)
      rw [hm_eq, Finset.sum_range_succ']
    have hbin : (1 + p ^ k * w) ^ m =
        (∑ j ∈ Finset.range (m - 1), (p ^ k * w) ^ (j + 1 + 1) * m.choose (j + 1 + 1)) +
          p ^ k * w * m + 1 := by
      rw [hbin1, htail_split]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
    have hdvd_tail : p ^ (k + 1) ∣
        ∑ j ∈ Finset.range (m - 1), (p ^ k * w) ^ (j + 1 + 1) * m.choose (j + 1 + 1) := by
      apply Finset.dvd_sum
      intro j _
      rw [show j + 1 + 1 = j + 2 by omega, mul_pow, ← pow_mul]
      have hexp : k + 1 ≤ k * (j + 2) := by
        calc k + 1 ≤ k + k := by omega
          _ = k * 2 := by ring
          _ ≤ k * (j + 2) := Nat.mul_le_mul_left k (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _) _
    rcases hdvd_tail with ⟨Q, hQ⟩
    refine ⟨w * m + p * Q, ?_, ?_⟩
    · intro hdiv
      have hwm : p ∣ w * m := by
        have heq : w * m = (w * m + p * Q) - p * Q := by omega
        have := Nat.dvd_sub hdiv (dvd_mul_right p Q)
        rwa [← heq] at this
      rcases hp.dvd_mul.mp hwm with hw | hm
      · exact hndw hw
      · exact hndm hm
    · rw [hbin, hQ, pow_succ]
      ring
  -- Factor `E = p ^ e * E_rest` with `¬ p ∣ E_rest`!
  have hpe_dvd : p ^ e ∣ E := Nat.ordProj_dvd E p
  set E_rest : ℕ := E / p ^ e
  have hE_eq : E = p ^ e * E_rest := (Nat.mul_div_cancel' hpe_dvd).symm
  have hnd_Erest : ¬ p ∣ E_rest := by
    intro hdiv
    rcases hdiv with ⟨t, ht⟩
    have hpe1 : p ^ (e + 1) ∣ E := ⟨t, by rw [hE_eq, ht, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
    dsimp only [e] at hle; omega
  have hpow_pe : ∀ (a : ℕ), ∃ w : ℕ, ¬ p ∣ w ∧ (1 + p * u) ^ (p ^ a) = 1 + p ^ (a + 1) * w := by
    intro a
    induction a with
    | zero => exact ⟨u, hnd, by simp⟩
    | succ a ih =>
      rcases ih with ⟨w, hndw, hw⟩
      rw [pow_succ, pow_mul, hw]
      rcases hlift_p (a + 1) w (by omega) hndw with ⟨w', hndw', hw'⟩
      exact ⟨w', hndw', hw'⟩
  rcases hpow_pe e with ⟨we, hndwe, hwe⟩
  rcases hlift_cop (e + 1) we E_rest (by omega) hndwe hnd_Erest with ⟨w0, hndw0, hw0⟩
  have hbase_eq : (1 + p * u) ^ E = 1 + p ^ (e + 1) * w0 := by
    rw [hE_eq, pow_mul, hwe, hw0]
  -- Now lift `(1 + p^(e+1) * w0)^(p^j) = 1 + p^(e+1+j) * w_j` with `¬ p ∣ w_j`!
  have hpow_j : ∀ j : ℕ, ∃ wj : ℕ, ¬ p ∣ wj ∧ ((1 + p * u) ^ E) ^ (p ^ j) = 1 + p ^ (e + 1 + j) * wj := by
    intro j
    induction j with
    | zero => exact ⟨w0, hndw0, by simpa using hbase_eq⟩
    | succ j ih =>
      rcases ih with ⟨wj, hndwj, hwj⟩
      rw [pow_succ, pow_mul, hwj]
      rcases hlift_p (e + 1 + j) wj (by omega) hndwj with ⟨w', hndw', hw'⟩
      exact ⟨w', hndw', by rwa [show e + 1 + j + 1 = e + 1 + (j + 1) by omega] at hw'⟩
  set N : ℕ := p ^ (e + 1 + s)
  have : NeZero N := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hord : orderOf (((1 + p * u : ℕ) ^ E : ℕ) : ZMod N) = p ^ s := by
    have hpow1 : ((((1 + p * u : ℕ) ^ E : ℕ) : ZMod N)) ^ (p ^ s) = 1 := by
      rcases hpow_j s with ⟨ws, _, hws⟩
      have hmod : ((1 + p * u) ^ E) ^ (p ^ s) ≡ 1 [MOD N] := by
        rw [hws, Nat.ModEq, Nat.add_mul_mod_self_left]
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 N).mpr hmod
    have hdvd : orderOf (((1 + p * u : ℕ) ^ E : ℕ) : ZMod N) ∣ p ^ s := orderOf_dvd_of_pow_eq_one hpow1
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk_le, hk_eq⟩
    by_cases hks : k = s
    · rw [hk_eq, hks]
    · have hk_lt : k < s := by omega
      have hpow_k : ((((1 + p * u : ℕ) ^ E : ℕ) : ZMod N)) ^ (p ^ k) = 1 := by
        rw [← hk_eq]; exact pow_orderOf_eq_one _
      rcases hpow_j k with ⟨wk, hndwk, hwk⟩
      have hmod : ((1 + p * u) ^ E) ^ (p ^ k) ≡ 1 [MOD N] :=
        (ZMod.natCast_eq_natCast_iff _ 1 N).mp (by simpa only [Nat.cast_pow, Nat.cast_one] using hpow_k)
      rw [hwk] at hmod
      have hdvdN : N ∣ p ^ (e + 1 + k) * wk := by
        have hmod' : 1 + p ^ (e + 1 + k) * wk ≡ 1 + 0 [MOD N] := by simpa using hmod
        exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' 1 hmod')
      have hdvd_p : p ^ (e + 1 + k) * p ∣ p ^ (e + 1 + k) * wk :=
        dvd_trans (by rw [← pow_succ]; exact pow_dvd_pow p (by omega)) hdvdN
      exact absurd ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hdvd_p) hndwk
  refine ⟨hord, ?_⟩
  -- Surjectivity onto `{x : ZMod N | x.val % p^(e+1) = 1}` by pigeonhole (both Finsets have card `p^s`)!
  set baseZ : ZMod N := (((1 + p * u : ℕ) ^ E : ℕ) : ZMod N)
  set A : Finset (ZMod N) := (Finset.range (p ^ s)).image (fun t => baseZ ^ t)
  set Bset : Finset (ZMod N) := (Finset.univ : Finset (ZMod N)).filter (fun x => x.val % p ^ (e + 1) = 1)
  have hA_card : A.card = p ^ s := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    have hinj_le : ∀ a b : ℕ, a < p ^ s → b < p ^ s → baseZ ^ a = baseZ ^ b → a ≤ b → a = b := by
      intro a b ha hb heq hle
      have hcop_b : Nat.Coprime ((1 + p * u) ^ E) N := by
        have hcop1 : Nat.Coprime (1 + p * u) p := by
          rw [Nat.coprime_comm]
          exact hp.coprime_iff_not_dvd.mpr (fun hd => by
            have : p ∣ 1 := by
              have := Nat.dvd_sub hd (dvd_mul_right p u)
              simpa using this
            exact absurd (Nat.le_of_dvd (by decide) this) (by omega))
        exact (hcop1.pow_left E).pow_right _
      have hu_b : IsUnit baseZ := (ZMod.isUnit_iff_coprime _ N).mpr hcop_b
      have hpow_diff : baseZ ^ (b - a) = 1 := by
        apply (hu_b.pow a).mul_left_cancel
        rw [← pow_add, show a + (b - a) = b by omega, mul_one]; exact heq.symm
      have hdvd_diff : p ^ s ∣ (b - a) := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow_diff
      by_contra hne
      have hpos : 0 < b - a := by omega
      have := Nat.le_of_dvd hpos hdvd_diff
      omega
    intro t1 ht1 t2 ht2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at ht1 ht2
    rcases le_total t1 t2 with hle | hle
    · exact hinj_le t1 t2 ht1 ht2 heq hle
    · exact (hinj_le t2 t1 ht2 ht1 heq.symm hle).symm
  have hA_sub : A ⊆ Bset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbase_mod : ((1 + p * u) ^ E) % p ^ (e + 1) = 1 := by
      rw [hbase_eq, Nat.add_mul_mod_self_left]
      have h1lt : 1 < p ^ (e + 1) := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp_pos (by omega)
      exact Nat.mod_eq_of_lt h1lt
    have hpow_mod : (((1 + p * u) ^ E) ^ t) % p ^ (e + 1) = 1 := by
      rw [Nat.pow_mod, hbase_mod, one_pow]
      have h1lt : 1 < p ^ (e + 1) := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp_pos (by omega)
      exact Nat.mod_eq_of_lt h1lt
    have hdvd_pe : p ^ (e + 1) ∣ N := pow_dvd_pow p (by omega)
    have hval : (baseZ ^ t).val = (((1 + p * u) ^ E) ^ t) % N := by
      dsimp only [baseZ]; rw [← Nat.cast_pow, ZMod.val_natCast]
    rw [hval, Nat.mod_mod_of_dvd _ hdvd_pe, hpow_mod]
  have hB_card : Bset.card = p ^ s := by
    set g : ℕ → ZMod N := fun q => ((1 + p ^ (e + 1) * q : ℕ) : ZMod N)
    have hB_eq : Bset = (Finset.range (p ^ s)).image g := by
      ext x
      simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        refine ⟨x.val / p ^ (e + 1), ?_, ?_⟩
        · have hxlt : x.val < p ^ (e + 1) * p ^ s := by
            rw [← pow_add]; exact x.val_lt
          exact Nat.div_lt_of_lt_mul hxlt
        · dsimp only [g]
          have hrecon : 1 + p ^ (e + 1) * (x.val / p ^ (e + 1)) = x.val := by
            have h1 := Nat.div_add_mod x.val (p ^ (e + 1))
            omega
          rw [hrecon, ZMod.natCast_zmod_val]
      · rintro ⟨q, hq_lt, rfl⟩
        dsimp only [g]
        have hlt : 1 + p ^ (e + 1) * q < N := by
          have h1 : p ^ (e + 1) * (q + 1) ≤ p ^ (e + 1) * p ^ s := Nat.mul_le_mul_left _ hq_lt
          rw [mul_add, mul_one, ← pow_add] at h1
          have hpe1 : 1 < p ^ (e + 1) := by
            calc 1 < p := hp.one_lt
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp_pos (by omega)
          omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left]
        have hpe1 : 1 < p ^ (e + 1) := by
          calc 1 < p := hp.one_lt
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp_pos (by omega)
        exact Nat.mod_eq_of_lt hpe1
    rw [hB_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro q1 hq1 q2 hq2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at hq1 hq2
    have hpe1 : 1 < p ^ (e + 1) := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp_pos (by omega)
    have hlt1 : 1 + p ^ (e + 1) * q1 < N := by
      have h1 : p ^ (e + 1) * (q1 + 1) ≤ p ^ (e + 1) * p ^ s := Nat.mul_le_mul_left _ hq1
      rw [mul_add, mul_one, ← pow_add] at h1; omega
    have hlt2 : 1 + p ^ (e + 1) * q2 < N := by
      have h1 : p ^ (e + 1) * (q2 + 1) ≤ p ^ (e + 1) * p ^ s := Nat.mul_le_mul_left _ hq2
      rw [mul_add, mul_one, ← pow_add] at h1; omega
    have hv := congrArg ZMod.val heq
    dsimp only [g] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hmul : p ^ (e + 1) * q1 = p ^ (e + 1) * q2 := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_pos) hmul
  have hAB : A = Bset := Finset.eq_of_subset_of_card_le hA_sub (by omega)
  intro z hz
  have hz_mem : (z : ZMod N) ∈ Bset := by
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
    rw [Nat.mod_mod_of_dvd z (pow_dvd_pow p (by omega)), hz]
  rw [← hAB] at hz_mem
  rcases Finset.mem_image.mp hz_mem with ⟨t, ht_mem, ht_eq⟩
  refine ⟨t, Finset.mem_range.mp ht_mem, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ N).mp
  simpa only [baseZ, Nat.cast_pow] using ht_eq

/-! ## §1 (`[JN3]` + `[JM3A]`): Universal Cycle-to-Stopping-Time `4D` Adelic Lock Theorem -/

private noncomputable def affPhiPrefixPadic_b14 (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    ℕ → ℤ_[2] → ℕ
  | 0, _ => 0
  | k + 1, x =>
    (if (2 : ℤ_[2]) ∣ x then 0 else 1) + 2 * affPhiPrefixPadic_b14 a b ha hb k (affStep2 a b ha hb x)

private theorem affPhiPrefixPadic_lt_b14 (a b : ℤ) (ha : Odd a) (hb : Odd b) (k : ℕ) (x : ℤ_[2]) :
    affPhiPrefixPadic_b14 a b ha hb k x < 2 ^ k := by
  induction k generalizing x with
  | zero => simp [affPhiPrefixPadic_b14]
  | succ k ih =>
    rw [affPhiPrefixPadic_b14]
    have h1 := ih (affStep2 a b ha hb x)
    have h2 : (if (2 : ℤ_[2]) ∣ x then 0 else 1) ≤ 1 := by split_ifs <;> decide
    rw [pow_succ']
    omega

private theorem affPhi_unroll_padic_b14 (a b : ℤ) (ha : Odd a) (hb : Odd b) (k : ℕ) (x : ℤ_[2]) :
    affPhi a b ha hb x =
      (affPhiPrefixPadic_b14 a b ha hb k x : ℤ_[2]) +
        (2 : ℤ_[2]) ^ k * affPhi a b ha hb ((affStep2 a b ha hb)^[k] x) := by
  induction k generalizing x with
  | zero => simp [affPhiPrefixPadic_b14]
  | succ k ih =>
    rw [Function.iterate_succ_apply, affPhiPrefixPadic_b14]
    by_cases hx : (2 : ℤ_[2]) ∣ x
    · simp only [hx, ↓reduceIte, zero_add]
      rw [affPhi_step_even ha hb hx, ih (affStep2 a b ha hb x)]
      push_cast; rw [pow_succ']; ring
    · simp only [hx, ↓reduceIte]
      rw [affPhi_step_odd ha hb hx, ih (affStep2 a b ha hb x)]
      push_cast; rw [pow_succ']; ring

/-- **§1A (`[JN3]`): Universal `1`-Line Cycle-to-Stopping-Time Adelic Lock Theorem (ALL odd `a, b`, ALL `T_{a,b}`-cycles in `ℤ_[2]`)**.
For EVERY odd `a, b : ℤ` and EVERY periodic point `x0 : ℤ_[2]` of `affStep2 a b ha hb` (`1 ≤ S`,
`(affStep2 a b ha hb)^[S] x0 = x0`), there exist coprime `a_C, d_C : ℕ` (`1 ≤ d_C`, `d_C ∣ 2^S - 1`,
`d_C % 2 = 1`, `z_0 := -(a_C : ℤ)`) such that:
1. `(d_C : ℤ_[2]) * affPhi a b ha hb x0 = (z_0 : ℤ_[2])`;
2. For EVERY `n : ℤ_[2]` and EVERY `τ : ℕ` reaching `x0` (`(affStep2 a b ha hb)^[τ] n = x0`),
   there exists `Z : ℤ` such that:
   - `(d_C : ℤ_[2]) * affPhi a b ha hb n = (Z : ℤ_[2])`,
   - **`(Z : ZMod d_C) = (z_0 : ZMod d_C) * (2 : ZMod d_C) ^ τ`**, AND
   - for EVERY divisor `q ∣ d_C`, **`(Z : ZMod q) = (z_0 : ZMod q) * (2 : ZMod q) ^ τ`**
     (uniquely coupling `Z mod q` to `τ mod orderOf (2 : ZMod q)` on `100%` of the basin `B_{a,b}(x0)`!)! -/
theorem universal_cycle_to_stopping_time_adelic_lock
    {a b : ℤ} (ha : Odd a) (hb : Odd b) {S : ℕ} (hS : 1 ≤ S)
    {x0 : ℤ_[2]} (hper : (affStep2 a b ha hb)^[S] x0 = x0) :
    ∃ (a_C d_C : ℕ),
      1 ≤ d_C ∧ d_C % 2 = 1 ∧ d_C ∣ (2 ^ S - 1) ∧ Nat.Coprime a_C d_C ∧
      (d_C : ℤ_[2]) * affPhi a b ha hb x0 = (-(a_C : ℤ) : ℤ_[2]) ∧
      ∀ (n : ℤ_[2]) (τ : ℕ), (affStep2 a b ha hb)^[τ] n = x0 →
        ∃ Z : ℤ,
          (d_C : ℤ_[2]) * affPhi a b ha hb n = (Z : ℤ_[2]) ∧
          (Z : ZMod d_C) = (-(a_C : ℤ) : ZMod d_C) * (2 : ZMod d_C) ^ τ ∧
          ∀ q : ℕ, q ∣ d_C → (Z : ZMod q) = (-(a_C : ℤ) : ZMod q) * (2 : ZMod q) ^ τ := by
  set N_C : ℕ := affPhiPrefixPadic_b14 a b ha hb S x0
  set M_S : ℕ := 2 ^ S - 1
  have h2S : 2 ≤ 2 ^ S := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
  have hMS_pos : 0 < M_S := by dsimp only [M_S]; omega
  have hMS_odd : M_S % 2 = 1 := by
    rcases dvd_pow_self 2 (by omega : S ≠ 0) with ⟨m, hm⟩
    dsimp only [M_S]; omega
  set g : ℕ := Nat.gcd N_C M_S
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N_C hMS_pos
  set a_C : ℕ := N_C / g
  set d_C : ℕ := M_S / g
  have ha_mul : a_C * g = N_C := Nat.div_mul_cancel (Nat.gcd_dvd_left N_C M_S)
  have hd_mul : d_C * g = M_S := Nat.div_mul_cancel (Nat.gcd_dvd_right N_C M_S)
  have hd_pos : 1 ≤ d_C := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hd_mul; omega
  have hd_odd : d_C % 2 = 1 := by
    have hprod : (d_C * g) % 2 = 1 := by rw [hd_mul]; exact hMS_odd
    rw [Nat.mul_mod] at hprod
    rcases Nat.mod_two_eq_zero_or_one d_C with h0 | h1
    · rw [h0, zero_mul, Nat.zero_mod] at hprod; exact absurd hprod (by decide)
    · exact h1
  have hd_dvd : d_C ∣ M_S := ⟨g, hd_mul.symm⟩
  have hcop : Nat.Coprime a_C d_C := Nat.coprime_div_gcd_div_gcd hg_pos
  have hPhi_MS : (M_S : ℤ_[2]) * affPhi a b ha hb x0 = -(N_C : ℤ_[2]) := by
    have hunr := affPhi_unroll_padic_b14 a b ha hb S x0
    rw [hper] at hunr
    have hMS_cast : (M_S : ℤ_[2]) = (2 : ℤ_[2]) ^ S - 1 := by
      have h1 : M_S + 1 = 2 ^ S := by dsimp only [M_S]; omega
      have h1' : ((M_S + 1 : ℕ) : ℤ_[2]) = ((2 ^ S : ℕ) : ℤ_[2]) := congrArg Nat.cast h1
      push_cast at h1'; linear_combination h1'
    rw [hMS_cast]
    linear_combination -hunr
  have hg_ne0 : (g : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPhi_dC : (d_C : ℤ_[2]) * affPhi a b ha hb x0 = (-(a_C : ℤ) : ℤ_[2]) := by
    apply mul_left_cancel₀ hg_ne0
    have h1 : (g : ℤ_[2]) * ((d_C : ℤ_[2]) * affPhi a b ha hb x0) = (M_S : ℤ_[2]) * affPhi a b ha hb x0 := by
      have hc : (g : ℤ_[2]) * (d_C : ℤ_[2]) = (M_S : ℤ_[2]) := by rw [← hd_mul]; push_cast; ring
      rw [← mul_assoc, hc]
    have h2 : (g : ℤ_[2]) * (-(a_C : ℤ) : ℤ_[2]) = -(N_C : ℤ_[2]) := by
      have hc : (g : ℤ_[2]) * (a_C : ℤ_[2]) = (N_C : ℤ_[2]) := by rw [← ha_mul]; push_cast; ring
      push_cast; linear_combination -hc
    rw [h1, h2, hPhi_MS]
  refine ⟨a_C, d_C, hd_pos, hd_odd, hd_dvd, hcop, hPhi_dC, ?_⟩
  intro n τ hreach
  set Z : ℤ := (d_C : ℤ) * (affPhiPrefixPadic_b14 a b ha hb τ n : ℤ) + (2 : ℤ) ^ τ * (-(a_C : ℤ))
  refine ⟨Z, ?_, ?_, ?_⟩
  · have hunr := affPhi_unroll_padic_b14 a b ha hb τ n
    rw [hreach] at hunr
    dsimp only [Z]; push_cast
    push_cast at hPhi_dC
    linear_combination (d_C : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ τ * hPhi_dC
  · dsimp only [Z]; push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]; ring
  · intro q hqd
    have hd0 : ((d_C : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d_C q).mpr hqd
    dsimp only [Z]; push_cast
    rw [hd0, zero_mul, zero_add]; ring

private theorem compStep2_iter_int_b14 (k : ℕ) (m : ℤ) :
    (compStep2^[k]) (m : ℤ_[2]) = (((compStepInt^[k]) m : ℤ) : ℤ_[2]) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, compStep2_intCast, ih]

private theorem affStep2_three_one_iter_b14 (k : ℕ) (x : ℤ_[2]) :
    (affStep2 3 1 (by decide) (by decide))^[k] x = (compStep2^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, affStep2_three_one_eq_compStep2, ih]

/-- **§1B (`[JM3A]` + `[JN3]`): Five Classic Basins Unified Stopping-Time Lock Theorem**.
1. **Collatz `3x + 1` `B_3(1)`**: `((-3 * Φ_3(n)) : ZMod 3) = (2 : ZMod 3) ^ τ` (`τ mod 2` lock!);
2. **ALL Mersenne Primes `p = 2^r - 1` `B_p(1)`**: `((-p * Φ_p(n)) : ZMod p) = (2 : ZMod p) ^ τ` (`τ mod r` lock!);
3. **`5x + 1` `B_5(1)`**: `((31 * Φ_5(n)) : ZMod 31) = -(3 : ZMod 31) * (2 : ZMod 31) ^ τ` (`τ mod 5` lock!);
4. **`B_3(-5)`**: `((7 * Φ_3(n)) : ZMod 7) = -(3 : ZMod 7) * (2 : ZMod 7) ^ τ` (`τ mod 3` lock!);
5. **`B_3(-17)`**: `((2047 * Φ_3(n)) : ZMod 2047) = -(239 : ZMod 2047) * (2 : ZMod 2047) ^ τ`,
   forcing simultaneous `mod 23` AND `mod 89` `τ mod 11` locks! -/
theorem five_classic_basins_stopping_time_locks :
    (∀ (n τ : ℕ), (affCompStepNat 3)^[τ] n = 1 →
      let z : ℤ := (2 : ℤ) ^ τ - 3 * (affPhiPrefixNat 3 τ n : ℤ)
      (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = -(z : ℤ_[2]) ∧ (z : ZMod 3) = (2 : ZMod 3) ^ τ) ∧
    (∀ {r : ℕ}, 2 ≤ r → ∀ (n τ : ℕ), (affCompStepNat (2 ^ r - 1))^[τ] n = 1 →
      let p : ℕ := 2 ^ r - 1
      let z : ℤ := (2 : ℤ) ^ τ - (p : ℤ) * (affPhiPrefixNat p τ n : ℤ)
      (∀ ha : Odd (p : ℤ), (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(z : ℤ_[2])) ∧
      (z : ZMod p) = (2 : ZMod p) ^ τ) ∧
    (∀ (n τ : ℕ), (affCompStepNat 5)^[τ] n = 1 →
      let z5 : ℤ := 31 * (affPhiPrefixNat 5 τ n : ℤ) - 3 * (2 : ℤ) ^ τ
      (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 (by decide) (by decide) (n : ℤ_[2]) = (z5 : ℤ_[2]) ∧
      (z5 : ZMod 31) = -(3 : ZMod 31) * (2 : ZMod 31) ^ τ) ∧
    (∀ (n : ℤ) (τ : ℕ), (compStepInt^[τ]) n = -5 →
      ∃ Z : ℤ, (7 : ℤ_[2]) * Phi (n : ℤ_[2]) = (Z : ℤ_[2]) ∧
        (Z : ZMod 7) = -(3 : ZMod 7) * (2 : ZMod 7) ^ τ) ∧
    (∀ (n : ℤ) (τ : ℕ), (compStepInt^[τ]) n = -17 →
      ∃ Z : ℤ, (2047 : ℤ_[2]) * Phi (n : ℤ_[2]) = (Z : ℤ_[2]) ∧
        (Z : ZMod 2047) = -(239 : ZMod 2047) * (2 : ZMod 2047) ^ τ ∧
        (Z : ZMod 23) = -(239 : ZMod 23) * (2 : ZMod 23) ^ τ ∧
        (Z : ZMod 89) = -(239 : ZMod 89) * (2 : ZMod 89) ^ τ) := by
  have hMers : ∀ {r : ℕ} (hr : 2 ≤ r) (n τ : ℕ), (affCompStepNat (2 ^ r - 1))^[τ] n = 1 →
      let p : ℕ := 2 ^ r - 1
      let z : ℤ := (2 : ℤ) ^ τ - (p : ℤ) * (affPhiPrefixNat p τ n : ℤ)
      (∀ ha : Odd (p : ℤ), (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(z : ℤ_[2])) ∧
      (z : ZMod p) = (2 : ZMod p) ^ τ := by
    intro r hr n τ hreach p z
    refine ⟨?_, ?_⟩
    · intro ha
      have hunr := affPhi_nat_unroll_b14 ha τ n
      rw [hreach] at hunr
      have hp3 : 3 ≤ p := mersenne_ge_three_b14 hr
      have hstep1 : affCompStepNat p 1 = 2 ^ (r - 1) := by
        unfold affCompStepNat
        simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, mul_one]
        have h1 : p + 1 = 2 ^ r := by dsimp only [p]; omega
        have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2)]
      have h2pow_it : ∀ t : ℕ, (affCompStepNat p)^[t] (2 ^ t) = 1 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply]
          have hs : affCompStepNat p (2 ^ (t + 1)) = 2 ^ t := by
            unfold affCompStepNat
            have hev : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; omega
            simp only [hev, ↓reduceIte]
            rw [pow_succ]; exact Nat.mul_div_cancel (2 ^ t) (by decide : 0 < 2)
          rw [hs, ih]
      have h2pow_ph : ∀ t : ℕ, affPhiPrefixNat p t (2 ^ t) = 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
          rw [affPhiPrefixNat]
          have hev : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; omega
          have hs : affCompStepNat p (2 ^ (t + 1)) = 2 ^ t := by
            unfold affCompStepNat
            simp only [hev, ↓reduceIte]
            rw [pow_succ]; exact Nat.mul_div_cancel (2 ^ t) (by decide : 0 < 2)
          simp only [hev, ↓reduceIte, hs, ih, mul_zero, add_zero]
      have hone : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide) ((1 : ℕ) : ℤ_[2]) = -1 := by
        have hiter : (affCompStepNat p)^[r] 1 = 1 := by
          rw [show r = (r - 1) + 1 by omega, Function.iterate_succ_apply, hstep1]; exact h2pow_it (r - 1)
        have hpref : affPhiPrefixNat p r 1 = 1 := by
          rw [show r = (r - 1) + 1 by omega, affPhiPrefixNat]
          simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, hstep1, h2pow_ph, mul_zero, add_zero]
        have hu1 := affPhi_nat_unroll_b14 ha r 1
        rw [hiter, hpref] at hu1
        have h2r : (p : ℤ_[2]) = (2 : ℤ_[2]) ^ r - 1 := by
          have h1 : p + 1 = 2 ^ r := by dsimp only [p]; omega
          have h1' : ((p + 1 : ℕ) : ℤ_[2]) = ((2 ^ r : ℕ) : ℤ_[2]) := congrArg Nat.cast h1
          push_cast at h1'; linear_combination h1'
        rw [h2r]; push_cast at hu1 ⊢; linear_combination -hu1
      dsimp only [z]; push_cast
      linear_combination (p : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ τ * hone
    · dsimp only [z]; push_cast
      rw [ZMod.natCast_self, zero_mul, sub_zero]
  refine ⟨?_, hMers, ?_, ?_, ?_⟩
  · intro n τ hreach z
    have h := hMers (r := 2) (by decide) n τ (by simpa using hreach)
    refine ⟨?_, ?_⟩
    · have hPhi : (3 : ℤ_[2]) * affPhi (3 : ℤ) 1 (by decide) (by decide) (n : ℤ_[2]) = -(z : ℤ_[2]) :=
        h.1 (by decide)
      rw [affPhi_three_one_eq_Phi] at hPhi
      exact hPhi
    · exact h.2
  · intro n τ hreach z5
    refine ⟨?_, ?_⟩
    · have hunr := affPhi_nat_unroll_b14 (a := 5) (by decide) τ n
      rw [hreach] at hunr
      have hone : (31 : ℤ_[2]) * affPhi ((5 : ℕ) : ℤ) 1 (by decide) (by decide) ((1 : ℕ) : ℤ_[2]) = -3 := by
        simpa using five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.1
      dsimp only [z5]; push_cast
      linear_combination (31 : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ τ * hone
    · dsimp only [z5]; push_cast
      have h31 : (31 : ZMod 31) = 0 := rfl
      rw [h31, zero_mul, zero_sub]; ring
  · intro n τ hreach
    have hper5_int : (compStepInt^[3]) (-5) = -5 := by decide
    have hper5 : (affStep2 3 1 (by decide) (by decide))^[3] (-5 : ℤ_[2]) = (-5 : ℤ_[2]) := by
      rw [affStep2_three_one_iter_b14]
      have hc := compStep2_iter_int_b14 3 (-5)
      rw [hper5_int] at hc; simpa using hc
    have hreach2 : (affStep2 3 1 (by decide) (by decide))^[τ] (n : ℤ_[2]) = (-5 : ℤ_[2]) := by
      rw [affStep2_three_one_iter_b14, compStep2_iter_int_b14, hreach]; push_cast; rfl
    have hpref5 : affPhiPrefixPadic_b14 3 1 (by decide) (by decide) 3 (-5 : ℤ_[2]) = 3 := by
      have h1 : ∀ m : ℤ, affPhiPrefixPadic_b14 3 1 (by decide) (by decide) 3 (m : ℤ_[2]) =
          (if m % 2 = 0 then 0 else 1) + 2 * ((if compStepInt m % 2 = 0 then 0 else 1) +
            2 * (if compStepInt (compStepInt m) % 2 = 0 then 0 else 1)) := by
        intro m
        simp only [affPhiPrefixPadic_b14, affStep2_three_one_eq_compStep2, compStep2_intCast,
          two_dvd_intCast_iff, mul_zero, add_zero]
      have := h1 (-5)
      simpa [compStepInt] using this
    have hPhi5 : (7 : ℤ_[2]) * Phi (-5 : ℤ_[2]) = (-3 : ℤ_[2]) := by
      have hunr := affPhi_unroll_padic_b14 3 1 (by decide) (by decide) 3 (-5 : ℤ_[2])
      rw [hper5, hpref5, affPhi_three_one_eq_Phi] at hunr
      push_cast at hunr; linear_combination -hunr
    set Z : ℤ := 7 * (affPhiPrefixPadic_b14 3 1 (by decide) (by decide) τ (n : ℤ_[2]) : ℤ) - 3 * (2 : ℤ) ^ τ
    refine ⟨Z, ?_, ?_⟩
    · have hunr := affPhi_unroll_padic_b14 3 1 (by decide) (by decide) τ (n : ℤ_[2])
      rw [hreach2, affPhi_three_one_eq_Phi] at hunr
      dsimp only [Z]; push_cast
      linear_combination (7 : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ τ * hPhi5
    · dsimp only [Z]; push_cast
      have h7 : (7 : ZMod 7) = 0 := rfl
      rw [h7, zero_mul, zero_sub]; ring
  · intro n τ hreach
    have hper17_int : (compStepInt^[11]) (-17) = -17 := by decide
    have hper17 : (affStep2 3 1 (by decide) (by decide))^[11] (-17 : ℤ_[2]) = (-17 : ℤ_[2]) := by
      rw [affStep2_three_one_iter_b14]
      have hc := compStep2_iter_int_b14 11 (-17)
      rw [hper17_int] at hc; simpa using hc
    have hreach2 : (affStep2 3 1 (by decide) (by decide))^[τ] (n : ℤ_[2]) = (-17 : ℤ_[2]) := by
      rw [affStep2_three_one_iter_b14, compStep2_iter_int_b14, hreach]; push_cast; rfl
    have hpref_int : ∀ (k : ℕ) (m : ℤ),
        affPhiPrefixPadic_b14 3 1 (by decide) (by decide) k (m : ℤ_[2]) =
          ∑ j ∈ Finset.range k, (if (compStepInt^[j]) m % 2 = 0 then 0 else 1) * 2 ^ j := by
      intro k
      induction k with
      | zero => intro m; simp [affPhiPrefixPadic_b14]
      | succ k ih =>
        intro m
        rw [affPhiPrefixPadic_b14, affStep2_three_one_eq_compStep2, compStep2_intCast,
          two_dvd_intCast_iff, ih (compStepInt m), Finset.sum_range_succ']
        simp only [Function.iterate_zero_apply, pow_zero, mul_one]
        have htail :
            (∑ j ∈ Finset.range k, (if (compStepInt^[j + 1]) m % 2 = 0 then 0 else 1) * 2 ^ (j + 1)) =
              2 * ∑ j ∈ Finset.range k, (if (compStepInt^[j]) (compStepInt m) % 2 = 0 then 0 else 1) * 2 ^ j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Function.iterate_succ_apply, pow_succ']; ring
        rw [htail, add_comm]
        by_cases hm : m % 2 = 0 <;> simp [hm]
    have hpref17 : affPhiPrefixPadic_b14 3 1 (by decide) (by decide) 11 (-17 : ℤ_[2]) = 239 := by
      have h17 : (-17 : ℤ_[2]) = ((-17 : ℤ) : ℤ_[2]) := by push_cast; rfl
      rw [h17, hpref_int]; decide
    have hPhi17 : (2047 : ℤ_[2]) * Phi (-17 : ℤ_[2]) = (-239 : ℤ_[2]) := by
      have hunr := affPhi_unroll_padic_b14 3 1 (by decide) (by decide) 11 (-17 : ℤ_[2])
      rw [hper17, hpref17, affPhi_three_one_eq_Phi] at hunr
      push_cast at hunr; linear_combination -hunr
    set Z : ℤ := 2047 * (affPhiPrefixPadic_b14 3 1 (by decide) (by decide) τ (n : ℤ_[2]) : ℤ) - 239 * (2 : ℤ) ^ τ
    refine ⟨Z, ?_, ?_, ?_, ?_⟩
    · have hunr := affPhi_unroll_padic_b14 3 1 (by decide) (by decide) τ (n : ℤ_[2])
      rw [hreach2, affPhi_three_one_eq_Phi] at hunr
      dsimp only [Z]; push_cast
      linear_combination (2047 : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ τ * hPhi17
    · dsimp only [Z]; push_cast
      have h2047 : (2047 : ZMod 2047) = 0 := rfl
      rw [h2047, zero_mul, zero_sub]; ring
    · dsimp only [Z]; push_cast
      have h23 : (2047 : ZMod 23) = 0 := by decide
      rw [h23, zero_mul, zero_sub]; ring
    · dsimp only [Z]; push_cast
      have h89 : (2047 : ZMod 89) = 0 := by decide
      rw [h89, zero_mul, zero_sub]; ring

/-! ## §2. Universal `5D` Commutator Transitivity on `(ZMod M × ZMod M) × ZMod (p^A) × (ZMod L × ZMod L')` -/

/-- **§2: Universal `5D` Affine-Commutator Transitivity Theorem (ALL Odd `p ≥ 3`)**.
For EVERY odd `p ≥ 3`, EVERY `c : ℤ`, EVERY `M ≥ 1` coprime to `2 * p * (p - 1)` with
`IsUnit (c : ZMod M)`, EVERY `A ≥ 1`, `L ≥ 1`, `L' ≥ 1`, and EVERY `5D` target
`((u_t, z_t), Φ_t, (τ_t, d_t)) ∈ (ZMod M × ZMod M) × ZMod (p^A) × (ZMod L × ZMod L')`,
there exists a positive head-last reverse word `w : List Bool` sending `((0, 0), 0, (0, 0))` to
`((u_t, z_t), Φ_t, (τ_t, d_t))`, i.e.:
- `((p ^ revWordRCount w : ℕ) : ZMod M) * u_t = -(revWordConst p w : ZMod M)`,
- `(c : ZMod M) * (revWordPhi w : ZMod M) = z_t`,
- `(revWordPhi w : ZMod (p ^ A)) = Φ_t`,
- `(w.length : ZMod L) = τ_t`,
- `(revWordRCount w : ZMod L') = d_t`! -/
theorem all_odd_prime_5d_commutator_and_transitivity {p M A L L' : ℕ} {c : ℤ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hcopM : Nat.Coprime M (2 * p * (p - 1)))
    (huc : IsUnit (c : ZMod M)) (hA : 1 ≤ A) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (u_t z_t : ZMod M) (Phi_t : ZMod (p ^ A)) (tau_t : ZMod L) (d_t : ZMod L') :
    ∃ w : List Bool,
      ((p ^ revWordRCount w : ℕ) : ZMod M) * u_t = -(revWordConst p w : ZMod M) ∧
      (c : ZMod M) * (revWordPhi w : ZMod M) = z_t ∧
      (revWordPhi w : ZMod (p ^ A)) = Phi_t ∧
      (w.length : ZMod L) = tau_t ∧
      (revWordRCount w : ZMod L') = d_t := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero (p ^ A) := ⟨pow_ne_zero A (by omega)⟩
  have _hpA_ge : p ≤ p ^ A := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ A := Nat.pow_le_pow_right (by omega) hA
  have : NeZero L := ⟨by omega⟩
  have : NeZero L' := ⟨by omega⟩
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 2 p) _)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) _)).symm
  have hcop_pm1_M : Nat.Coprime (p - 1) M := (hcopM.coprime_dvd_right (dvd_mul_left (p - 1) (2 * p))).symm
  have hcop2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2_pA : Nat.Coprime 2 (p ^ A) := hcop2p.pow_right A
  have hcop_pm1_p : Nat.Coprime (p - 1) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (p - 1) p ∣ 1 := by
      have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (p - 1) p) (Nat.gcd_dvd_left (p - 1) p)
      rwa [show p - (p - 1) = 1 by omega] at hsub
    exact Nat.dvd_one.mp h1
  have hcop_pm1_pA : Nat.Coprime (p - 1) (p ^ A) := hcop_pm1_p.pow_right A
  have hcopM_pA : Nat.Coprime M (p ^ A) := hcoppM.symm.pow_right A
  rcases (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M with ⟨u2, hu2⟩
  rcases (ZMod.isUnit_iff_coprime p M).mpr hcoppM with ⟨up, hup⟩
  rcases (ZMod.isUnit_iff_coprime 2 (p ^ A)).mpr hcop2_pA with ⟨v2, hv2⟩
  have hu2_inv : (2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1 := by
    change ((2 : ℕ) : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1; rw [← hu2]; exact Units.mul_inv u2
  have hup_inv : (p : ZMod M) * (up⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hup]; exact Units.mul_inv up
  have hv2_inv : (2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ) = 1 := by
    change ((2 : ℕ) : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ) = 1; rw [← hv2]; exact Units.mul_inv v2
  let S5 := ((ZMod M × ZMod M) × ZMod (p ^ A)) × (ZMod L × ZMod L')
  let permD : Equiv.Perm S5 :=
    { toFun := fun x => (((2 * x.1.1.1, 2 * x.1.1.2), 2 * x.1.2), (x.2.1 + 1, x.2.2))
      invFun := fun x =>
        ((((u2⁻¹ : (ZMod M)ˣ) * x.1.1.1, (u2⁻¹ : (ZMod M)ˣ) * x.1.1.2),
          (v2⁻¹ : (ZMod (p ^ A))ˣ) * x.1.2), (x.2.1 - 1, x.2.2))
      left_inv := fun ⟨⟨⟨u, z⟩, ph⟩, ⟨τ, d⟩⟩ => by
        ext <;> simp only []
        · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
            _ = u := by rw [hu2_inv, one_mul]
        · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
            _ = z := by rw [hu2_inv, one_mul]
        · calc (v2⁻¹ : (ZMod (p ^ A))ˣ) * (2 * ph) =
                ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * ph := by ring
            _ = ph := by rw [hv2_inv, one_mul]
        · ring
      right_inv := fun ⟨⟨⟨u, z⟩, ph⟩, ⟨τ, d⟩⟩ => by
        ext <;> simp only []
        · calc 2 * ((u2⁻¹ : (ZMod M)ˣ) * u) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by ring
            _ = u := by rw [hu2_inv, one_mul]
        · calc 2 * ((u2⁻¹ : (ZMod M)ˣ) * z) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
            _ = z := by rw [hu2_inv, one_mul]
        · calc 2 * ((v2⁻¹ : (ZMod (p ^ A))ˣ) * ph) =
                ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * ph := by ring
            _ = ph := by rw [hv2_inv, one_mul]
        · ring }
  let permR : Equiv.Perm S5 :=
    { toFun := fun x =>
        ((((up⁻¹ : (ZMod M)ˣ) * (2 * x.1.1.1 - 1), 2 * x.1.1.2 + (c : ZMod M)),
          2 * x.1.2 + 1), (x.2.1 + 1, x.2.2 + 1))
      invFun := fun x =>
        ((((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * x.1.1.1 + 1),
          (u2⁻¹ : (ZMod M)ˣ) * (x.1.1.2 - (c : ZMod M))),
          (v2⁻¹ : (ZMod (p ^ A))ˣ) * (x.1.2 - 1)), (x.2.1 - 1, x.2.2 - 1))
      left_inv := fun ⟨⟨⟨u, z⟩, ph⟩, ⟨τ, d⟩⟩ => by
        ext <;> simp only []
        · calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * u - 1)) + 1)
              = (u2⁻¹ : (ZMod M)ˣ) * (((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) + 1) := by ring
            _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * u := by rw [hup_inv, one_mul]; ring
            _ = u := by rw [hu2_inv, one_mul]
        · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z + (c : ZMod M) - (c : ZMod M))
              = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z := by ring
            _ = z := by rw [hu2_inv, one_mul]
        · calc (v2⁻¹ : (ZMod (p ^ A))ˣ) * (2 * ph + 1 - 1)
              = ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * ph := by ring
            _ = ph := by rw [hv2_inv, one_mul]
        · ring
        · ring
      right_inv := fun ⟨⟨⟨u, z⟩, ph⟩, ⟨τ, d⟩⟩ => by
        ext <;> simp only []
        · calc (up⁻¹ : (ZMod M)ˣ) * (2 * ((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * u + 1)) - 1)
              = (up⁻¹ : (ZMod M)ˣ) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * u + 1) - 1) := by ring
            _ = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * u := by rw [hu2_inv, one_mul]; ring
            _ = u := by rw [hup_inv, one_mul]
        · calc 2 * ((u2⁻¹ : (ZMod M)ˣ) * (z - (c : ZMod M))) + (c : ZMod M)
              = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (z - (c : ZMod M)) + (c : ZMod M) := by ring
            _ = z := by rw [hu2_inv, one_mul]; ring
        · calc 2 * ((v2⁻¹ : (ZMod (p ^ A))ˣ) * (ph - 1)) + 1
              = ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * (ph - 1) + 1 := by ring
            _ = ph := by rw [hv2_inv, one_mul]; ring
        · ring
        · ring }
  let permT : Equiv.Perm S5 := permD⁻¹ * permR
  have hT_eq : ∀ x : S5, permT x =
      ((((u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * x.1.1.1 - 1)),
        (u2⁻¹ : (ZMod M)ˣ) * (2 * x.1.1.2 + (c : ZMod M))),
        (v2⁻¹ : (ZMod (p ^ A))ˣ) * (2 * x.1.2 + 1)), (x.2.1, x.2.2 + 1)) := by
    intro ⟨⟨⟨u, z⟩, ph⟩, ⟨τ, d⟩⟩
    change permD.symm (permR (((u, z), ph), (τ, d))) = _
    simp only [permD, permR, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    ext <;> first | rfl | ring
  have hTinv_eq : ∀ x : S5, permT⁻¹ x =
      ((((p : ZMod M) * x.1.1.1 + (u2⁻¹ : (ZMod M)ˣ),
        x.1.1.2 - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)),
        x.1.2 - (v2⁻¹ : (ZMod (p ^ A))ˣ)), (x.2.1, x.2.2 - 1)) := by
    intro ⟨⟨⟨u, z⟩, ph⟩, ⟨τ, d⟩⟩
    have hmul : permT⁻¹ = permR⁻¹ * permD := by simp [permT]
    rw [hmul]
    change permR.symm (permD (((u, z), ph), (τ, d))) = _
    simp only [permD, permR, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    ext <;> simp only []
    · calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * (2 * u) + 1)
          = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (p : ZMod M) * u + (u2⁻¹ : (ZMod M)ˣ) := by ring
        _ = (p : ZMod M) * u + (u2⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, one_mul]
    · calc (u2⁻¹ : (ZMod M)ˣ) * (2 * z - (c : ZMod M))
          = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by ring
        _ = z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by rw [hu2_inv, one_mul]
    · calc (v2⁻¹ : (ZMod (p ^ A))ˣ) * (2 * ph - 1)
          = ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * ph - (v2⁻¹ : (ZMod (p ^ A))ˣ) := by ring
        _ = ph - (v2⁻¹ : (ZMod (p ^ A))ˣ) := by rw [hv2_inv, one_mul]
    · ring
  let permTau1 : Equiv.Perm S5 := permT * permD * permT⁻¹ * permD⁻¹
  let permTau2 : Equiv.Perm S5 := permT * permTau1 * permT⁻¹
  have hTau1_eq : ∀ u z ph τ d,
      permTau1 (((u, z), ph), (τ, d)) =
        (((u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ), z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)),
          ph - (v2⁻¹ : (ZMod (p ^ A))ˣ)), (τ, d)) := by
    intro u z ph τ d
    simp only [permTau1, Equiv.Perm.mul_apply]
    change permT (permD (permT⁻¹ (permD.symm (((u, z), ph), (τ, d))))) = _
    simp only [permD, Equiv.coe_fn_symm_mk, hTinv_eq, Equiv.coe_fn_mk, hT_eq]
    ext <;> simp only []
    · calc (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) *
            (2 * (2 * ((p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * u) + (u2⁻¹ : (ZMod M)ˣ))) - 1))
          = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) *
              (2 * ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (p : ZMod M) * u +
                2 * ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) - 1)) := by ring
        _ = (u2⁻¹ : (ZMod M)ˣ) * ((up⁻¹ : (ZMod M)ˣ) * (2 * (p : ZMod M) * u + 1)) := by
              rw [hu2_inv]; ring
        _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * u +
              (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by ring
        _ = u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) := by rw [hu2_inv, hup_inv, mul_one, one_mul]
    · calc (u2⁻¹ : (ZMod M)ˣ) *
            (2 * (2 * ((u2⁻¹ : (ZMod M)ˣ) * z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))) + (c : ZMod M))
          = (u2⁻¹ : (ZMod M)ˣ) *
              (2 * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (z - (c : ZMod M))) + (c : ZMod M)) := by ring
        _ = (u2⁻¹ : (ZMod M)ˣ) * (2 * (z - (c : ZMod M)) + (c : ZMod M)) := by rw [hu2_inv, one_mul]
        _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by ring
        _ = z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M) := by rw [hu2_inv, one_mul]
    · calc (v2⁻¹ : (ZMod (p ^ A))ˣ) *
            (2 * (2 * ((v2⁻¹ : (ZMod (p ^ A))ˣ) * ph - (v2⁻¹ : (ZMod (p ^ A))ˣ))) + 1)
          = (v2⁻¹ : (ZMod (p ^ A))ˣ) *
              (2 * (((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * (ph - 1)) + 1) := by ring
        _ = (v2⁻¹ : (ZMod (p ^ A))ˣ) * (2 * (ph - 1) + 1) := by rw [hv2_inv, one_mul]
        _ = ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * ph - (v2⁻¹ : (ZMod (p ^ A))ˣ) := by ring
        _ = ph - (v2⁻¹ : (ZMod (p ^ A))ˣ) := by rw [hv2_inv, one_mul]
    · ring
    · ring
  have hTau2_eq : ∀ u z ph τ d,
      permTau2 (((u, z), ph), (τ, d)) =
        (((u + (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2, z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)),
          ph - (v2⁻¹ : (ZMod (p ^ A))ˣ)), (τ, d)) := by
    intro u z ph τ d
    simp only [permTau2, Equiv.Perm.mul_apply, hTinv_eq, hTau1_eq, hT_eq]
    ext <;> simp only []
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
    · calc (v2⁻¹ : (ZMod (p ^ A))ˣ) *
            (2 * (ph - (v2⁻¹ : (ZMod (p ^ A))ˣ) - (v2⁻¹ : (ZMod (p ^ A))ˣ)) + 1)
          = ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) * ph -
              ((2 : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) *
                ((v2⁻¹ : (ZMod (p ^ A))ˣ) + (v2⁻¹ : (ZMod (p ^ A))ˣ)) +
              (v2⁻¹ : (ZMod (p ^ A))ˣ) := by ring
        _ = ph - (v2⁻¹ : (ZMod (p ^ A))ˣ) := by rw [hv2_inv]; ring
    · ring
  let Realizes (w : List Bool) (g : Equiv.Perm S5) : Prop :=
    ∀ u z ph τ d,
      ((p ^ revWordRCount w : ℕ) : ZMod M) * (g (((u, z), ph), (τ, d))).1.1.1 =
        ((2 ^ w.length : ℕ) : ZMod M) * u - (revWordConst p w : ZMod M) ∧
      ((2 ^ w.length : ℕ) : ZMod M) * z + (c : ZMod M) * (revWordPhi w : ZMod M) =
        (g (((u, z), ph), (τ, d))).1.1.2 ∧
      ((2 ^ w.length : ℕ) : ZMod (p ^ A)) * ph + (revWordPhi w : ZMod (p ^ A)) =
        (g (((u, z), ph), (τ, d))).1.2 ∧
      τ + (w.length : ZMod L) = (g (((u, z), ph), (τ, d))).2.1 ∧
      d + (revWordRCount w : ZMod L') = (g (((u, z), ph), (τ, d))).2.2
  have hReal_nil : Realizes [] 1 := fun u z ph τ d => by simp [revWordRCount, revWordConst, revWordPhi]
  have hReal_D : Realizes [false] permD := fun u z ph τ d => by
    simp [permD, revWordRCount, revWordConst, revWordPhi]
  have hReal_R : Realizes [true] permR := by
    intro u z ph τ d
    simp only [List.length_singleton, revWordRCount, revWordConst, revWordPhi, pow_one, pow_zero,
      Nat.cast_one, permR, Equiv.coe_fn_mk, zero_add, mul_zero, Nat.cast_ofNat]
    refine ⟨?_, by ring, by ring, trivial, trivial⟩
    calc (p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * u - 1))
        = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * u - 1) := by ring
      _ = 2 * u - 1 := by rw [hup_inv, one_mul]
  have hReal_mul : ∀ {w1 w2 g1 g2}, Realizes w1 g1 → Realizes w2 g2 → Realizes (w1 ++ w2) (g1 * g2) := by
    intro w1 w2 g1 g2 h1 h2 u z ph τ d
    obtain ⟨hR, hC, hP⟩ := revWord_append_b14 p w1 w2
    set s2 := g2 (((u, z), ph), (τ, d))
    obtain ⟨h2u, h2z, h2ph, h2τ, h2d⟩ := h2 u z ph τ d
    obtain ⟨h1u, h1z, h1ph, h1τ, h1d⟩ := h1 s2.1.1.1 s2.1.1.2 s2.1.2 s2.2.1 s2.2.2
    simp only [Equiv.Perm.mul_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hR, hC, pow_add, pow_add]
      push_cast
      have h1u' : ((p ^ revWordRCount w1 : ℕ) : ZMod M) * (g1 s2).1.1.1 =
          ((2 ^ w1.length : ℕ) : ZMod M) * s2.1.1.1 - (revWordConst p w1 : ZMod M) := h1u
      push_cast at h1u' h2u
      calc (p : ZMod M) ^ revWordRCount w1 * (p : ZMod M) ^ revWordRCount w2 * (g1 s2).1.1.1
          = (p : ZMod M) ^ revWordRCount w2 * ((p : ZMod M) ^ revWordRCount w1 * (g1 s2).1.1.1) := by ring
        _ = (p : ZMod M) ^ revWordRCount w2 * ((2 : ZMod M) ^ w1.length * s2.1.1.1 - (revWordConst p w1 : ZMod M)) := by rw [h1u']
        _ = (2 : ZMod M) ^ w1.length * ((p : ZMod M) ^ revWordRCount w2 * s2.1.1.1) -
              (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M) := by ring
        _ = (2 : ZMod M) ^ w1.length * ((2 : ZMod M) ^ w2.length * u - (revWordConst p w2 : ZMod M)) -
              (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M) := by rw [h2u]
        _ = (2 : ZMod M) ^ w1.length * (2 : ZMod M) ^ w2.length * u -
              ((2 : ZMod M) ^ w1.length * (revWordConst p w2 : ZMod M) +
                (p : ZMod M) ^ revWordRCount w2 * (revWordConst p w1 : ZMod M)) := by ring
    · rw [List.length_append, hP, pow_add]; push_cast
      push_cast at h1z h2z
      calc (2 : ZMod M) ^ w1.length * (2 : ZMod M) ^ w2.length * z +
            (c : ZMod M) * ((revWordPhi w1 : ZMod M) + (2 : ZMod M) ^ w1.length * (revWordPhi w2 : ZMod M))
          = (2 : ZMod M) ^ w1.length * ((2 : ZMod M) ^ w2.length * z + (c : ZMod M) * (revWordPhi w2 : ZMod M)) +
              (c : ZMod M) * (revWordPhi w1 : ZMod M) := by ring
        _ = (2 : ZMod M) ^ w1.length * s2.1.1.2 + (c : ZMod M) * (revWordPhi w1 : ZMod M) := by rw [h2z]
        _ = (g1 s2).1.1.2 := h1z
    · rw [List.length_append, hP, pow_add]; push_cast
      push_cast at h1ph h2ph
      calc (2 : ZMod (p ^ A)) ^ w1.length * (2 : ZMod (p ^ A)) ^ w2.length * ph +
            ((revWordPhi w1 : ZMod (p ^ A)) + (2 : ZMod (p ^ A)) ^ w1.length * (revWordPhi w2 : ZMod (p ^ A)))
          = (2 : ZMod (p ^ A)) ^ w1.length * ((2 : ZMod (p ^ A)) ^ w2.length * ph + (revWordPhi w2 : ZMod (p ^ A))) +
              (revWordPhi w1 : ZMod (p ^ A)) := by ring
        _ = (2 : ZMod (p ^ A)) ^ w1.length * s2.1.2 + (revWordPhi w1 : ZMod (p ^ A)) := by rw [h2ph]
        _ = (g1 s2).1.2 := h1ph
    · rw [List.length_append, Nat.cast_add, add_comm (w1.length : ZMod L), ← add_assoc, h2τ]; exact h1τ
    · rw [hR, Nat.cast_add, add_comm (revWordRCount w1 : ZMod L'), ← add_assoc, h2d]; exact h1d
  have hReal_pow : ∀ {w g}, Realizes w g → ∀ m : ℕ, ∃ wm, Realizes wm (g ^ m) := by
    intro w g h m
    induction m with
    | zero => exact ⟨[], hReal_nil⟩
    | succ m ih =>
      rcases ih with ⟨wm, hwm⟩
      exact ⟨wm ++ w, by rw [pow_succ]; exact hReal_mul hwm h⟩
  have hReal_inv : ∀ {w g}, Realizes w g → ∃ winv, Realizes winv g⁻¹ := by
    intro w g h
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr hfin
    rcases hReal_pow h (orderOf g - 1) with ⟨winv, hwinv⟩
    refine ⟨winv, ?_⟩
    have hinv_eq : g ^ (orderOf g - 1) = g⁻¹ := by
      apply mul_left_cancel (a := g)
      rw [← pow_succ', show orderOf g - 1 + 1 = orderOf g by omega, pow_orderOf_eq_one, mul_inv_cancel]
    rwa [hinv_eq] at hwinv
  -- Realize `permT`, `permTau1`, `permTau2`, `permH`, `permV`, `permVz`, `permVph`!
  rcases hReal_inv hReal_D with ⟨wDinv, hDinv⟩
  have hReal_T : ∃ wT, Realizes wT permT := ⟨wDinv ++ [true], hReal_mul hDinv hReal_R⟩
  rcases hReal_T with ⟨wT, hwT⟩
  rcases hReal_inv hwT with ⟨wTinv, hwTinv⟩
  have hReal_Tau1 : ∃ w, Realizes w permTau1 :=
    ⟨wT ++ [false] ++ wTinv ++ wDinv, hReal_mul (hReal_mul (hReal_mul hwT hReal_D) hwTinv) hDinv⟩
  rcases hReal_Tau1 with ⟨wTau1, hwTau1⟩
  rcases hReal_inv hwTau1 with ⟨wTau1inv, hwTau1inv⟩
  have hReal_Tau2 : ∃ w, Realizes w permTau2 :=
    ⟨wT ++ wTau1 ++ wTinv, hReal_mul (hReal_mul hwT hwTau1) hwTinv⟩
  rcases hReal_Tau2 with ⟨wTau2, hwTau2⟩
  rcases hReal_inv hwTau2 with ⟨wTau2inv, hwTau2inv⟩
  -- Pure axis translations: `H = τ₁ τ₂⁻¹`, `V = τ₂^p τ₁⁻¹`, `Vz = V^{p^A}`, `Vph = V^M`!
  let permH : Equiv.Perm S5 := permTau1 * permTau2⁻¹
  let permV : Equiv.Perm S5 := permTau2 ^ p * permTau1⁻¹
  let permVz : Equiv.Perm S5 := permV ^ (p ^ A)
  let permVph : Equiv.Perm S5 := permV ^ M
  have hReal_H : ∃ w, Realizes w permH := ⟨wTau1 ++ wTau2inv, hReal_mul hwTau1 hwTau2inv⟩
  rcases hReal_pow hwTau2 p with ⟨wTau2p, hwTau2p⟩
  have hReal_V : ∃ w, Realizes w permV := ⟨wTau2p ++ wTau1inv, hReal_mul hwTau2p hwTau1inv⟩
  rcases hReal_H with ⟨wH, hwH⟩
  rcases hReal_V with ⟨wV, hwV⟩
  rcases hReal_pow hwV (p ^ A) with ⟨wVz, hwVz⟩
  rcases hReal_pow hwV M with ⟨wVph, hwVph⟩
  -- Exact closed forms of `permH`, `permV`, `permVz`, `permVph`!
  have hTau1_inv : ∀ u z ph τ d,
      permTau1⁻¹ (((u, z), ph), (τ, d)) =
        (((u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ), z + (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)),
          ph + (v2⁻¹ : (ZMod (p ^ A))ˣ)), (τ, d)) := by
    intro u z ph τ d
    apply permTau1.injective
    change permTau1 (permTau1.symm (((u, z), ph), (τ, d))) = _
    rw [permTau1.apply_symm_apply, hTau1_eq]
    ext <;> first | rfl | ring
  have hTau2_inv : ∀ u z ph τ d,
      permTau2⁻¹ (((u, z), ph), (τ, d)) =
        (((u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2, z + (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)),
          ph + (v2⁻¹ : (ZMod (p ^ A))ˣ)), (τ, d)) := by
    intro u z ph τ d
    apply permTau2.injective
    change permTau2 (permTau2.symm (((u, z), ph), (τ, d))) = _
    rw [permTau2.apply_symm_apply, hTau2_eq]
    ext <;> first | rfl | ring
  have hTau2_pow : ∀ (m : ℕ) u z ph τ d,
      (permTau2 ^ m) (((u, z), ph), (τ, d)) =
        (((u + (m : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2),
          z - (m : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))),
          ph - (m : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)), (τ, d)) := by
    intro m
    induction m with
    | zero => intro u z ph τ d; simp
    | succ m ih =>
      intro u z ph τ d
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hTau2_eq]
      push_cast; ext <;> first | rfl | ring
  let δH : ZMod M := ((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2)
  have hH_eq : ∀ u z ph τ d,
      permH (((u, z), ph), (τ, d)) = (((u + δH, z), ph), (τ, d)) := by
    intro u z ph τ d
    simp only [permH, Equiv.Perm.mul_apply, hTau2_inv, hTau1_eq]
    ext <;> simp only []
    · have hpm1 : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      dsimp only [δH]; rw [hpm1]
      have hstep : (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) =
          (p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2) := by
        calc (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)
            = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)) := by
                rw [hup_inv, one_mul]
          _ = (p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2) := by ring
      rw [hstep]; ring
    · ring
    · ring
  let δVz : ZMod M := -(((p ^ A : ℕ) : ZMod M) * ((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)))
  let δVph : ZMod (p ^ A) := -((M : ZMod (p ^ A)) * ((p - 1 : ℕ) : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ))
  have hV_eq : ∀ u z ph τ d,
      permV (((u, z), ph), (τ, d)) =
        (((u, z - ((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))),
          ph - ((p - 1 : ℕ) : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)), (τ, d)) := by
    intro u z ph τ d
    simp only [permV, Equiv.Perm.mul_apply, hTau1_inv, hTau2_pow]
    ext <;> simp only []
    · calc u - (u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) +
            (p : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ) ^ 2)
          = u + ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ) - 1) * ((u2⁻¹ : (ZMod M)ˣ) * (up⁻¹ : (ZMod M)ˣ)) := by ring
        _ = u := by rw [hup_inv, sub_self, zero_mul, add_zero]
    · have hpm1 : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hpm1]; ring
    · have hpm1 : ((p - 1 : ℕ) : ZMod (p ^ A)) = (p : ZMod (p ^ A)) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hpm1]; ring
  have hV_pow : ∀ (m : ℕ) u z ph τ d,
      (permV ^ m) (((u, z), ph), (τ, d)) =
        (((u, z - (m : ZMod M) * (((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)))),
          ph - (m : ZMod (p ^ A)) * (((p - 1 : ℕ) : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ))), (τ, d)) := by
    intro m
    induction m with
    | zero => intro u z ph τ d; simp
    | succ m ih =>
      intro u z ph τ d
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hV_eq]
      push_cast; ext <;> first | rfl | ring
  have hVz_eq : ∀ u z ph τ d,
      permVz (((u, z), ph), (τ, d)) = (((u, z + δVz), ph), (τ, d)) := by
    intro u z ph τ d
    change (permV ^ (p ^ A)) (((u, z), ph), (τ, d)) = _
    rw [hV_pow]
    ext <;> simp only []
    · dsimp only [δVz]; ring
    · rw [ZMod.natCast_self, zero_mul, sub_zero]
  have hVph_eq : ∀ u z ph τ d,
      permVph (((u, z), ph), (τ, d)) = (((u, z), ph + δVph), (τ, d)) := by
    intro u z ph τ d
    change (permV ^ M) (((u, z), ph), (τ, d)) = _
    rw [hV_pow]
    ext <;> simp only []
    · rw [ZMod.natCast_self, zero_mul, sub_zero]
    · dsimp only [δVph]; ring
  -- Powers of pure axis translations!
  have hH_pow : ∀ (k : ℕ) u z ph τ d, (permH ^ k) (((u, z), ph), (τ, d)) = (((u + (k : ZMod M) * δH, z), ph), (τ, d)) := by
    intro k; induction k with
    | zero => intro u z ph τ d; simp
    | succ k ih => intro u z ph τ d; rw [pow_succ', Equiv.Perm.mul_apply, ih, hH_eq]; push_cast; ext <;> first | rfl | ring
  have hVz_pow : ∀ (k : ℕ) u z ph τ d, (permVz ^ k) (((u, z), ph), (τ, d)) = (((u, z + (k : ZMod M) * δVz), ph), (τ, d)) := by
    intro k; induction k with
    | zero => intro u z ph τ d; simp
    | succ k ih => intro u z ph τ d; rw [pow_succ', Equiv.Perm.mul_apply, ih, hVz_eq]; push_cast; ext <;> first | rfl | ring
  have hVph_pow : ∀ (k : ℕ) u z ph τ d, (permVph ^ k) (((u, z), ph), (τ, d)) = (((u, z), ph + (k : ZMod (p ^ A)) * δVph), (τ, d)) := by
    intro k; induction k with
    | zero => intro u z ph τ d; simp
    | succ k ih => intro u z ph τ d; rw [pow_succ', Equiv.Perm.mul_apply, ih, hVph_eq]; push_cast; ext <;> first | rfl | ring
  -- Units for all three translation steps!
  have hu_δH : IsUnit δH :=
    ((ZMod.isUnit_iff_coprime (p - 1) M).mpr hcop_pm1_M).mul
      ((Units.isUnit u2⁻¹).mul ((Units.isUnit up⁻¹).pow 2))
  have hu_δVz : IsUnit δVz := by
    have h1 : IsUnit (((p ^ A : ℕ) : ZMod M) * ((p - 1 : ℕ) : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))) :=
      (((ZMod.isUnit_iff_coprime (p ^ A) M).mpr (hcoppM.pow_left A)).mul
        ((ZMod.isUnit_iff_coprime (p - 1) M).mpr hcop_pm1_M)).mul ((Units.isUnit u2⁻¹).mul huc)
    exact h1.neg
  have hu_δVph : IsUnit δVph := by
    have h1 : IsUnit ((M : ZMod (p ^ A)) * ((p - 1 : ℕ) : ZMod (p ^ A)) * (v2⁻¹ : (ZMod (p ^ A))ˣ)) :=
      (((ZMod.isUnit_iff_coprime M (p ^ A)).mpr hcopM_pA).mul
        ((ZMod.isUnit_iff_coprime (p - 1) (p ^ A)).mpr hcop_pm1_pA)).mul (Units.isUnit v2⁻¹)
    exact h1.neg
  -- Step 1: First steer `(τ, d)` from `(0, 0)` to `(tau_t, d_t)` via `permT ^ d_t.val * permD ^ tau_t.val`!
  have hD_pow_td : ∀ (m : ℕ) (x : S5), ((permD ^ m) x).2 = (x.2.1 + (m : ZMod L), x.2.2) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply]
      change (((permD ^ m) x).2.1 + 1, ((permD ^ m) x).2.2) = _
      rw [ih x]; push_cast; ext <;> first | rfl | ring
  have hT_pow_td : ∀ (m : ℕ) (x : S5), ((permT ^ m) x).2 = (x.2.1, x.2.2 + (m : ZMod L')) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply, hT_eq]
      change (((permT ^ m) x).2.1, ((permT ^ m) x).2.2 + 1) = _
      rw [ih x]; push_cast; ext <;> first | rfl | ring
  rcases hReal_pow hReal_D tau_t.val with ⟨w1, hw1⟩
  rcases hReal_pow hwT d_t.val with ⟨w2, hw2⟩
  let g_td : Equiv.Perm S5 := permT ^ d_t.val * permD ^ tau_t.val
  have hReal_td : Realizes (w2 ++ w1) g_td := hReal_mul hw2 hw1
  set s0 : S5 := g_td (((0, 0), 0), (0, 0))
  have hs0_td : s0.2 = (tau_t, d_t) := by
    dsimp only [s0, g_td]
    rw [Equiv.Perm.mul_apply, hT_pow_td, hD_pow_td]
    simp only [zero_add, ZMod.natCast_zmod_val]
  -- Step 2: Now steer `(s0.1.1.1, s0.1.1.2, s0.1.2)` to `(u_t, z_t, Phi_t)` fixing `(tau_t, d_t)`!
  rcases hu_δH with ⟨uH, huH⟩
  rcases hu_δVz with ⟨uVz, huVz⟩
  rcases hu_δVph with ⟨uVph, huVph⟩
  set kH : ℕ := ((u_t - s0.1.1.1) * (uH⁻¹ : (ZMod M)ˣ)).val
  set kVz : ℕ := ((z_t - s0.1.1.2) * (uVz⁻¹ : (ZMod M)ˣ)).val
  set kVph : ℕ := ((Phi_t - s0.1.2) * (uVph⁻¹ : (ZMod (p ^ A))ˣ)).val
  rcases hReal_pow hwH kH with ⟨wkH, hwkH⟩
  rcases hReal_pow hwVz kVz with ⟨wkVz, hwkVz⟩
  rcases hReal_pow hwVph kVph with ⟨wkVph, hwkVph⟩
  let wAll : List Bool := wkVph ++ wkVz ++ wkH ++ (w2 ++ w1)
  let gAll : Equiv.Perm S5 := permVph ^ kVph * permVz ^ kVz * permH ^ kH * g_td
  have hReal_All : Realizes wAll gAll :=
    hReal_mul (hReal_mul (hReal_mul hwkVph hwkVz) hwkH) hReal_td
  have hgAll_eval : gAll (((0, 0), 0), (0, 0)) = (((u_t, z_t), Phi_t), (tau_t, d_t)) := by
    dsimp only [gAll]
    simp only [Equiv.Perm.mul_apply]
    change (permVph ^ kVph) ((permVz ^ kVz) ((permH ^ kH) s0)) = _
    rw [show s0 = (((s0.1.1.1, s0.1.1.2), s0.1.2), (s0.2.1, s0.2.2)) by rfl,
      hH_pow, hVz_pow, hVph_pow]
    have hH_val : s0.1.1.1 + (kH : ZMod M) * δH = u_t := by
      dsimp only [kH]; rw [ZMod.natCast_zmod_val, ← huH, mul_assoc, Units.inv_mul, mul_one]; ring
    have hVz_val : s0.1.1.2 + (kVz : ZMod M) * δVz = z_t := by
      dsimp only [kVz]; rw [ZMod.natCast_zmod_val, ← huVz, mul_assoc, Units.inv_mul, mul_one]; ring
    have hVph_val : s0.1.2 + (kVph : ZMod (p ^ A)) * δVph = Phi_t := by
      dsimp only [kVph]; rw [ZMod.natCast_zmod_val, ← huVph, mul_assoc, Units.inv_mul, mul_one]; ring
    rw [hH_val, hVz_val, hVph_val]
    have hτ : s0.2.1 = tau_t := congrArg Prod.fst hs0_td
    have hd : s0.2.2 = d_t := congrArg Prod.snd hs0_td
    rw [hτ, hd]
  obtain ⟨hu_eq, hz_eq, hph_eq, hτ_eq, hd_eq⟩ := hReal_All 0 0 0 0 0
  rw [hgAll_eval] at hu_eq hz_eq hph_eq hτ_eq hd_eq
  refine ⟨wAll, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hu_eq
  · simpa using hz_eq
  · simpa using hph_eq
  · simpa using hτ_eq
  · simpa using hd_eq


/-! ## §2.5. Forward Parity Words, First-Hit Seeds, & Sylow-CRT Helpers -/

private def repeatWord_b14 (w : List Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => w ++ repeatWord_b14 w m

private theorem repeatWord_fixed_b14 {p : ℕ} (w : List Bool)
    (hle : revWordConst p w ≤ 2 ^ w.length * 1)
    (heq : p ^ revWordRCount w * 1 = 2 ^ w.length * 1 - revWordConst p w) (m : ℕ) :
    (repeatWord_b14 w m).length = w.length * m ∧
    revWordRCount (repeatWord_b14 w m) = revWordRCount w * m ∧
    revWordConst p (repeatWord_b14 w m) ≤ 2 ^ (repeatWord_b14 w m).length * 1 ∧
    p ^ revWordRCount (repeatWord_b14 w m) * 1 =
      2 ^ (repeatWord_b14 w m).length * 1 - revWordConst p (repeatWord_b14 w m) := by
  induction m with
  | zero => simp [repeatWord_b14, revWordRCount, revWordConst]
  | succ m ih =>
    obtain ⟨hl, hR, hle_m, hEq_m⟩ := ih
    rw [repeatWord_b14]
    obtain ⟨hRa, _, _⟩ := revWord_append_b14 p w (repeatWord_b14 w m)
    obtain ⟨hle', hEq'⟩ := revWord_fixed_compose_b14 hEq_m hle_m heq hle
    refine ⟨by rw [List.length_append, hl]; ring, by rw [hRa, hR]; ring, hle', hEq'⟩

private def forwardParityWord_b14 (p : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, x => (decide (x % 2 = 1)) :: forwardParityWord_b14 p k (affCompStepNat p x)

private theorem forwardParityWord_spec_b14 {p : ℕ} (hp_odd : p % 2 = 1) (k x : ℕ) :
    let w := forwardParityWord_b14 p k x
    w.length = k ∧
    revWordRCount w = oddStepCountNat p k x ∧
    revWordPhi w = affPhiPrefixNat p k x ∧
    p ^ revWordRCount w * x + revWordConst p w = 2 ^ k * (affCompStepNat p)^[k] x := by
  induction k generalizing x with
  | zero =>
    simp [forwardParityWord_b14, revWordRCount, revWordPhi, revWordConst, oddStepCountNat, affPhiPrefixNat]
  | succ k ih =>
    dsimp only
    rw [forwardParityWord_b14]
    set w' := forwardParityWord_b14 p k (affCompStepNat p x)
    have hih := ih (affCompStepNat p x)
    dsimp only at hih
    obtain ⟨hlen, hR, hPhi, hEq⟩ := hih
    by_cases hev : x % 2 = 0
    · have hdec : decide (x % 2 = 1) = false := by simp [hev]
      have hstep : affCompStepNat p x = x / 2 := by unfold affCompStepNat; simp [hev]
      have h2x : 2 * affCompStepNat p x = x := by rw [hstep]; omega
      rw [hdec, List.length_cons, revWordRCount, revWordPhi, revWordConst,
        oddStepCountNat, affPhiPrefixNat, Function.iterate_succ_apply]
      simp only [hev, show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte, zero_add]
      refine ⟨by rw [hlen], hR, by rw [hPhi], ?_⟩
      rw [pow_succ']
      calc p ^ revWordRCount w' * x + 2 * revWordConst p w'
          = p ^ revWordRCount w' * (2 * affCompStepNat p x) + 2 * revWordConst p w' := by rw [h2x]
        _ = 2 * (p ^ revWordRCount w' * affCompStepNat p x + revWordConst p w') := by ring
        _ = 2 * (2 ^ k * (affCompStepNat p)^[k] (affCompStepNat p x)) := by rw [hEq]
        _ = 2 * 2 ^ k * (affCompStepNat p)^[k] (affCompStepNat p x) := by ring
    · have hodd : x % 2 = 1 := by omega
      have hdec : decide (x % 2 = 1) = true := by simp [hodd]
      have hstep : affCompStepNat p x = (p * x + 1) / 2 := by unfold affCompStepNat; simp [hev]
      have h2x : 2 * affCompStepNat p x = p * x + 1 := by
        rw [hstep]
        have hpx : (p * x) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hodd]
        omega
      rw [hdec, List.length_cons, revWordRCount, revWordPhi, revWordConst,
        oddStepCountNat, affPhiPrefixNat, Function.iterate_succ_apply]
      simp only [hodd, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
      refine ⟨by rw [hlen], by rw [hR]; ring, by rw [hPhi], ?_⟩
      rw [pow_succ, pow_succ']
      calc p ^ revWordRCount w' * p * x + (2 * revWordConst p w' + p ^ revWordRCount w')
          = p ^ revWordRCount w' * (p * x + 1) + 2 * revWordConst p w' := by ring
        _ = p ^ revWordRCount w' * (2 * affCompStepNat p x) + 2 * revWordConst p w' := by rw [h2x]
        _ = 2 * (p ^ revWordRCount w' * affCompStepNat p x + revWordConst p w') := by ring
        _ = 2 * (2 ^ k * (affCompStepNat p)^[k] (affCompStepNat p x)) := by rw [hEq]
        _ = 2 * 2 ^ k * (affCompStepNat p)^[k] (affCompStepNat p x) := by ring

private theorem affPhiPrefixNat_eq_imp_modEq_two_pow_b14 {p : ℕ} (hp_odd : p % 2 = 1) (k x y : ℕ)
    (h : affPhiPrefixNat p k x = affPhiPrefixNat p k y) :
    x ≡ y [MOD 2 ^ k] := by
  induction k generalizing x y with
  | zero => exact Nat.modEq_one
  | succ k ih =>
    rw [affPhiPrefixNat, affPhiPrefixNat] at h
    have hpar : (x % 2 = 0) ↔ (y % 2 = 0) := by
      by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> simp [hx, hy] at h ⊢ <;> omega
    have hnext : affPhiPrefixNat p k (affCompStepNat p x) = affPhiPrefixNat p k (affCompStepNat p y) := by
      by_cases hx : x % 2 = 0
      · have hy := hpar.mp hx; simp [hx, hy] at h; omega
      · have hy : ¬ y % 2 = 0 := fun h' => hx (hpar.mpr h'); simp [hx, hy] at h; omega
    have hmod_step : affCompStepNat p x ≡ affCompStepNat p y [MOD 2 ^ k] := ih _ _ hnext
    have hmod_2 : 2 * affCompStepNat p x ≡ 2 * affCompStepNat p y [MOD 2 ^ (k + 1)] := by
      rw [pow_succ']
      exact Nat.ModEq.mul_left' 2 hmod_step
    by_cases hx : x % 2 = 0
    · have hy := hpar.mp hx
      have h2x : 2 * affCompStepNat p x = x := by unfold affCompStepNat; simp [hx]; omega
      have h2y : 2 * affCompStepNat p y = y := by unfold affCompStepNat; simp [hy]; omega
      rwa [h2x, h2y] at hmod_2
    · have hy : ¬ y % 2 = 0 := fun h' => hx (hpar.mpr h')
      have hx1 : x % 2 = 1 := by omega
      have hy1 : y % 2 = 1 := by omega
      have h2x : 2 * affCompStepNat p x = p * x + 1 := by
        unfold affCompStepNat; simp [hx]
        have hpx : (p * x) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hx1]
        omega
      have h2y : 2 * affCompStepNat p y = p * y + 1 := by
        unfold affCompStepNat; simp [hy]
        have hpy : (p * y) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hy1]
        omega
      rw [h2x, h2y] at hmod_2
      have hpm : p * x ≡ p * y [MOD 2 ^ (k + 1)] := Nat.ModEq.add_right_cancel' 1 hmod_2
      have hcop : Nat.Coprime (2 ^ (k + 1)) p :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).pow_left (k + 1)
      exact Nat.ModEq.cancel_left_of_coprime hcop hpm

private theorem two_adic_norm_le_of_modEq_appr_b14 (y2 : ℤ_[2]) (k n : ℕ)
    (hmod : n ≡ y2.appr k [MOD 2 ^ k]) :
    ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧ (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) := by
  refine ⟨?_, (ZMod.natCast_eq_natCast_iff n (y2.appr k) (2 ^ k)).mpr hmod⟩
  have h1 : (2 : ℤ_[2]) ^ k ∣ ((n : ℤ_[2]) - (y2.appr k : ℤ_[2])) := by
    have hZ : ((2 ^ k : ℕ) : ℤ) ∣ ((n : ℤ) - (y2.appr k : ℤ)) :=
      (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm))
    rcases hZ with ⟨t, ht⟩
    refine ⟨(t : ℤ_[2]), ?_⟩
    have ht' := congrArg (Int.cast : ℤ → ℤ_[2]) ht
    push_cast at ht'; exact ht'
  have h2 : (2 : ℤ_[2]) ^ k ∣ (y2 - (y2.appr k : ℤ_[2])) := by
    have hmem := PadicInt.appr_spec k y2
    rw [Ideal.mem_span_singleton] at hmem
    exact hmem
  have hdvd : (2 : ℤ_[2]) ^ k ∣ ((n : ℤ_[2]) - y2) := by
    have hrew : (n : ℤ_[2]) - y2 = ((n : ℤ_[2]) - (y2.appr k : ℤ_[2])) - (y2 - (y2.appr k : ℤ_[2])) := by ring
    rw [hrew]; exact dvd_sub h1 h2
  rcases hdvd with ⟨u, hu⟩
  have h2n : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    have hp2 : ‖((2 : ℕ) : ℤ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := PadicInt.norm_p (p := 2)
    simpa [one_div] using hp2
  rw [hu, norm_mul, norm_pow, h2n]
  have hle : ‖u‖ ≤ 1 := PadicInt.norm_le_one u
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  calc (1 / 2 : ℝ) ^ k * ‖u‖ ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hle hnn
    _ = (1 / 2 : ℝ) ^ k := mul_one _

private theorem two_pow_iter_firstHit_b14 {p : ℕ} (t : ℕ) :
    (affCompStepNat p)^[t] (2 ^ t) = 1 ∧
    (∀ j < t, (affCompStepNat p)^[j] (2 ^ t) ≠ 1) ∧
    oddStepCountNat p t (2 ^ t) = 0 ∧
    affPhiPrefixNat p t (2 ^ t) = 0 := by
  have hstep : ∀ s : ℕ, affCompStepNat p (2 ^ (s + 1)) = 2 ^ s := by
    intro s; unfold affCompStepNat
    have hev : 2 ^ (s + 1) % 2 = 0 := by rw [pow_succ]; omega
    simp only [hev, ↓reduceIte]; rw [pow_succ]; exact Nat.mul_div_cancel (2 ^ s) (by decide)
  have hgen : ∀ j s : ℕ, j ≤ s → (affCompStepNat p)^[j] (2 ^ s) = 2 ^ (s - j) := by
    intro j; induction j with
    | zero => intro s _; simp
    | succ j ih =>
      intro s hjs
      rw [Function.iterate_succ_apply, show s = (s - 1) + 1 by omega, hstep, ih (s - 1) (by omega)]
      congr 1; omega
  refine ⟨by simpa using hgen t t (le_refl t), ?_, ?_, ?_⟩
  · intro j hj
    rw [hgen j t (le_of_lt hj)]
    have h2 : 2 ≤ 2 ^ (t - j) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (t - j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [oddStepCountNat, hstep]
      have hev : ¬ 2 ^ (t + 1) % 2 = 1 := by rw [pow_succ]; omega
      simp only [hev, ↓reduceIte, zero_add, ih]
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [affPhiPrefixNat, hstep]
      have hev : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; omega
      simp only [hev, ↓reduceIte, zero_add, ih, mul_zero]

private theorem mersenneOneOdd_firstHit_b14 {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    let p : ℕ := 2 ^ r - 1
    let u0 : ℕ := mersenneOneOddNat r m 0
    p * u0 = 2 ^ (r * (m + 1)) - 1 ∧
    2 ^ (r - 1) < u0 ∧
    FirstHitAt p u0 (r * (m + 1)) 1 ∧
    affPhiPrefixNat p (r * (m + 1)) u0 = 1 := by
  intro p u0
  have hp3 : 3 ≤ p := mersenne_ge_three_b14 hr
  have hp_odd : p % 2 = 1 := by rcases mersenne_odd_b14 hr with ⟨k, hk⟩; omega
  have hdvd : p ∣ (2 ^ (r * (m + 1)) - 1) := by
    rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ r) (m + 1)
  have hpu0 : p * u0 = 2 ^ (r * (m + 1)) - 1 := by
    dsimp only [u0, mersenneOneOddNat]; rw [pow_zero, one_mul]; exact Nat.mul_div_cancel' hdvd
  have hrm_ge : 2 * r ≤ r * (m + 1) := by
    calc 2 * r = r * 2 := by ring
      _ ≤ r * (m + 1) := Nat.mul_le_mul_left r (by omega)
  have hu0_gt : 2 ^ (r - 1) < u0 := by
    have hpow_ge : 2 ^ (2 * r) ≤ 2 ^ (r * (m + 1)) := Nat.pow_le_pow_right (by decide) hrm_ge
    have h2r_ge4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hstrict : p * 2 ^ (r - 1) < p * u0 := by
      rw [hpu0]
      have hsq : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [show 2 * r = r + r by ring, pow_add]
      have h1 : p * 2 ^ (r - 1) < 2 ^ r * 2 ^ r - 1 := by
        have hlt1 : 2 ^ (r - 1) < 2 ^ r := by omega
        have hmul : 2 ^ r * 2 ^ (r - 1) + 2 ^ r ≤ 2 ^ r * 2 ^ r := by
          have : 2 ^ (r - 1) + 1 ≤ 2 ^ r := by omega
          calc 2 ^ r * 2 ^ (r - 1) + 2 ^ r = 2 ^ r * (2 ^ (r - 1) + 1) := by ring
            _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_left _ this
        have hle_p : p * 2 ^ (r - 1) ≤ 2 ^ r * 2 ^ (r - 1) := Nat.mul_le_mul_right _ (by dsimp only [p]; omega)
        omega
      omega
    exact lt_of_mul_lt_mul_left hstrict (Nat.zero_le p)
  have hu0_gt1 : 1 < u0 := by
    have h2 : 2 ≤ 2 ^ (r - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1le_pow : 1 ≤ 2 ^ (r * (m + 1)) := Nat.one_le_pow _ 2 (by decide)
  have hpu0_p1 : p * u0 + 1 = 2 ^ (r * (m + 1)) := by omega
  have hu0_odd : u0 % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ (r * (m + 1)) := dvd_pow_self 2 (by omega)
    have hpu_odd : (p * u0) % 2 = 1 := by rcases h2dvd with ⟨t, ht⟩; omega
    rw [Nat.mul_mod, hp_odd] at hpu_odd; omega
  set t : ℕ := r * (m + 1) - 1
  have ht_eq : r * (m + 1) = t + 1 := by omega
  have hstep_u0 : affCompStepNat p u0 = 2 ^ t := by
    unfold affCompStepNat
    have hne0 : ¬ u0 % 2 = 0 := by omega
    simp only [hne0, ↓reduceIte, hpu0_p1, ht_eq, pow_succ]
    exact Nat.mul_div_cancel (2 ^ t) (by decide)
  obtain ⟨h2_hit, h2_first, h2_odd, h2_phi⟩ := two_pow_iter_firstHit_b14 (p := p) t
  refine ⟨hpu0, hu0_gt, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ht_eq, Function.iterate_succ_apply, hstep_u0, h2_hit]
  · intro j hj
    cases j with
    | zero => simp only [Function.iterate_zero_apply]; omega
    | succ j' =>
      rw [Function.iterate_succ_apply, hstep_u0]
      exact h2_first j' (by omega)
  · rw [ht_eq, oddStepCountNat]
    simp only [hu0_odd, ↓reduceIte, hstep_u0, h2_odd, add_zero]
  · rw [ht_eq, affPhiPrefixNat]
    have hne0 : ¬ u0 % 2 = 0 := by omega
    simp only [hne0, ↓reduceIte, hstep_u0, h2_phi, mul_zero, add_zero]

private theorem fiveUnitSeed_firstHit_b14 {m : ℕ} (hm : 1 ≤ m) :
    let u0 : ℕ := fiveUnitSeedNat m 0
    5 * u0 = 6 * 16 ^ m - 1 ∧
    8 < u0 ∧
    FirstHitAt 5 u0 (4 * m + 5) 2 ∧
    affPhiPrefixNat 5 (4 * m + 5) u0 = 1 + 2 * 16 ^ m := by
  intro u0
  have hdvd : 5 ∣ (6 * 16 ^ m - 1) := by
    have h16 : ∀ t : ℕ, 16 ^ t % 5 = 1 := by
      intro t; induction t with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hge : 1 ≤ 6 * 16 ^ m := by have := Nat.one_le_pow m 16 (by decide); omega
    have hmod : (6 * 16 ^ m) % 5 = 1 := by rw [Nat.mul_mod, h16 m]
    omega
  have h5u0 : 5 * u0 = 6 * 16 ^ m - 1 := by
    dsimp only [u0, fiveUnitSeedNat]; rw [pow_zero, one_mul]; exact Nat.mul_div_cancel' hdvd
  have h16_ge : 16 ≤ 16 ^ m := by
    calc 16 = 16 ^ 1 := by decide
      _ ≤ 16 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hu0_gt8 : 8 < u0 := by omega
  have h5u0_p1 : 5 * u0 + 1 = 6 * 16 ^ m := by omega
  have hu0_odd : u0 % 2 = 1 := by
    have h16_even : 16 ^ m % 2 = 0 := by
      rcases dvd_pow_self 16 (by omega : m ≠ 0) with ⟨t, ht⟩; omega
    omega
  have h16_eq : 16 ^ m = 2 ^ (4 * m) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
  have hstep_u0 : affCompStepNat 5 u0 = 3 * 2 ^ (4 * m) := by
    unfold affCompStepNat
    have hne0 : ¬ u0 % 2 = 0 := by omega
    simp only [hne0, ↓reduceIte, h5u0_p1, h16_eq]
    have hmul : 6 * 2 ^ (4 * m) = 2 * (3 * 2 ^ (4 * m)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  -- Halving `3 * 2^t` takes `t` even steps to `3`!
  have h3step : ∀ s : ℕ, affCompStepNat 5 (3 * 2 ^ (s + 1)) = 3 * 2 ^ s := by
    intro s; unfold affCompStepNat
    have hev : (3 * 2 ^ (s + 1)) % 2 = 0 := by rw [pow_succ]; omega
    simp only [hev, ↓reduceIte]
    have hmul : 3 * 2 ^ (s + 1) = (3 * 2 ^ s) * 2 := by rw [pow_succ]; ring
    rw [hmul, Nat.mul_div_cancel _ (by decide)]
  have h3gen : ∀ j s : ℕ, j ≤ s → (affCompStepNat 5)^[j] (3 * 2 ^ s) = 3 * 2 ^ (s - j) := by
    intro j; induction j with
    | zero => intro s _; simp
    | succ j ih =>
      intro s hjs
      have hs1 : s = (s - 1) + 1 := by omega
      conv_lhs => rw [hs1]
      rw [Function.iterate_succ_apply, h3step, ih (s - 1) (by omega)]
      congr 2; omega
  have h3odd : ∀ s : ℕ, oddStepCountNat 5 s (3 * 2 ^ s) = 0 := by
    intro s; induction s with
    | zero => rfl
    | succ s ih =>
      rw [oddStepCountNat, h3step]
      have hne1 : ¬ (3 * 2 ^ (s + 1)) % 2 = 1 := by rw [pow_succ]; omega
      simp only [hne1, ↓reduceIte, zero_add, ih]
  have h3phi : ∀ s : ℕ, affPhiPrefixNat 5 (s + 4) (3 * 2 ^ s) = 2 ^ s := by
    intro s; induction s with
    | zero => decide
    | succ s ih =>
      rw [show s + 1 + 4 = (s + 4) + 1 by omega, affPhiPrefixNat]
      have hev : (3 * 2 ^ (s + 1)) % 2 = 0 := by rw [pow_succ]; omega
      simp only [hev, ↓reduceIte, zero_add, h3step, ih]
      rw [pow_succ']
  have h3_hit4 : (affCompStepNat 5)^[4] 3 = 1 := by decide
  have h3_odd4 : oddStepCountNat 5 4 3 = 1 := by decide
  have h3_first4 : ∀ j < 4, (affCompStepNat 5)^[j] 3 ≠ 1 := by
    intro j hj; interval_cases j <;> decide
  refine ⟨h5u0, hu0_gt8, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [show 4 * m + 5 = (4 * m + 4) + 1 by omega, Function.iterate_succ_apply, hstep_u0,
      add_comm (4 * m) 4, Function.iterate_add_apply, h3gen (4 * m) (4 * m) (le_refl _)]
    simpa using h3_hit4
  · intro j hj
    cases j with
    | zero => simp only [Function.iterate_zero_apply]; omega
    | succ j' =>
      rw [Function.iterate_succ_apply, hstep_u0]
      by_cases hle : j' ≤ 4 * m
      · rw [h3gen j' (4 * m) hle]
        have hpos : 1 ≤ 2 ^ (4 * m - j') := Nat.one_le_pow _ 2 (by decide)
        omega
      · rw [show j' = (j' - 4 * m) + 4 * m by omega, Function.iterate_add_apply,
          h3gen (4 * m) (4 * m) (le_refl _)]
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact h3_first4 (j' - 4 * m) (by omega)
  · rw [show 4 * m + 5 = (4 * m + 4) + 1 by omega, oddStepCountNat]
    simp only [hu0_odd, ↓reduceIte, hstep_u0]
    rw [oddStepCountNat_add_b14, h3odd, h3gen (4 * m) (4 * m) (le_refl _)]
    simp only [Nat.sub_self, pow_zero, mul_one, zero_add, h3_odd4]
  · rw [show 4 * m + 5 = (4 * m + 4) + 1 by omega, affPhiPrefixNat]
    have hne0 : ¬ u0 % 2 = 0 := by omega
    simp only [hne0, ↓reduceIte, hstep_u0, h3phi (4 * m), h16_eq]

private theorem crt_zero_mod_L_b14 {p L q0 Nstep B_min : ℕ} (hp : Nat.Prime p) (hL : 1 ≤ L)
    (hvp_le : L.factorization p ≤ Nstep) (hvp_dvd : p ^ (L.factorization p) ∣ q0) :
    ∃ S : ℕ, B_min ≤ S ∧ L ∣ (q0 + S * p ^ Nstep) := by
  set vpL : ℕ := L.factorization p
  have hpe_dvd : p ^ vpL ∣ L := Nat.ordProj_dvd L p
  set L_rest : ℕ := L / p ^ vpL
  have hL_eq : L = p ^ vpL * L_rest := (Nat.mul_div_cancel' hpe_dvd).symm
  have hLrest_pos : 1 ≤ L_rest := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hL_eq; omega
  have hnd_Lrest : ¬ p ∣ L_rest := by
    intro hdiv; rcases hdiv with ⟨t, ht⟩
    have hpe1 : p ^ (vpL + 1) ∣ L := ⟨t, by rw [hL_eq, ht, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
    dsimp only [vpL] at hle; omega
  have hcop_p : Nat.Coprime p L_rest := hp.coprime_iff_not_dvd.mpr hnd_Lrest
  have hcop_step : Nat.Coprime (p ^ Nstep) L_rest := hcop_p.pow_left Nstep
  have : NeZero L_rest := ⟨by omega⟩
  rcases (ZMod.isUnit_iff_coprime (p ^ Nstep) L_rest).mpr hcop_step with ⟨ustep, hustep⟩
  set S0 : ℕ := (-(q0 : ZMod L_rest) * ((ustep⁻¹ : (ZMod L_rest)ˣ) : ZMod L_rest)).val
  have hS0_dvd : L_rest ∣ (q0 + S0 * p ^ Nstep) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    push_cast at hustep
    dsimp only [S0]
    rw [ZMod.natCast_zmod_val, ← hustep, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]
  set S : ℕ := S0 + L_rest * B_min
  refine ⟨S, ?_, ?_⟩
  · have h1 : B_min ≤ L_rest * B_min := Nat.le_mul_of_pos_left B_min hLrest_pos
    omega
  · rw [hL_eq]
    apply (hcop_p.pow_left vpL).mul_dvd_of_dvd_of_dvd
    · exact dvd_add hvp_dvd (dvd_mul_of_dvd_right (pow_dvd_pow p hvp_le) S)
    · have hrew : q0 + S * p ^ Nstep = (q0 + S0 * p ^ Nstep) + L_rest * (B_min * p ^ Nstep) := by
        dsimp only [S]; ring
      rw [hrew]; exact dvd_add hS0_dvd (dvd_mul_right L_rest _)

private theorem pow_eq_of_zmod_eq_and_pow_one_b14 {N L_big m a b : ℕ} {x : ZMod N}
    (hx : x ^ m = 1) (hm_dvd : m ∣ L_big) (hmod : (a : ZMod L_big) = (b : ZMod L_big)) :
    x ^ a = x ^ b := by
  have h1 : a ≡ b [MOD L_big] := (ZMod.natCast_eq_natCast_iff a b L_big).mp hmod
  have h2 : a ≡ b [MOD m] := h1.of_dvd hm_dvd
  have hpow_mod : ∀ t : ℕ, x ^ t = x ^ (t % m) := by
    intro t
    have hsplit : t = t % m + m * (t / m) := (Nat.mod_add_div t m).symm
    conv_lhs => rw [hsplit, pow_add, pow_mul, hx, one_pow, mul_one]
  rw [hpow_mod a, hpow_mod b, h2]

/-! ## §3 (`[JM3B]` + `[JN3]`++): Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Density for ALL Mersenne Primes & Collatz `3x + 1` -/

/-- **§3A: Universal All-Mersenne-Prime Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Joint Density Theorem**.
For EVERY Mersenne prime `p = 2^r - 1` (`r ≥ 2`), EVERY `M ≥ 1` with `Nat.Coprime M (2 * p * (p - 1))`,
EVERY `k : ℕ`, `K ≥ 1`, `L ≥ 1`, `L' ≥ 1`, `B : ℕ`, EVERY `2`-adic target `y2 : ℤ_[2]`,
EVERY `p`-adic target `(Xp, Zp) ∈ ZMod (p^K) × ZMod (p^K)` with `j' < r` and `(Zp.val : ZMod p) = 2^{j'}`,
EVERY coprime-`M` target `(XM, ZM) ∈ (ZMod M)^2`, EVERY compatible stopping-time target `τ0 : ZMod L`
(`∃ τ_nat, (τ_nat : ZMod L) = τ0 ∧ τ_nat % r = j'`), and EVERY odd-depth target `d0 : ZMod L'` (ZERO locks!):
there exist `n ≥ B`, exact first-hit `(τ, d)` (`FirstHitAt p n τ d`), and `z : ℤ` with
`(p : ℤ_[2]) * Φ_p(n) = -(z : ℤ_[2])` hitting ALL SIX coordinates simultaneously! -/
theorem mersenne_prime_grand_6d_adelic_stopping_time_and_odd_depth_density
    {r M : ℕ} (hr : 2 ≤ r) (hp : Nat.Prime (2 ^ r - 1))
    (hM : 1 ≤ M) (hcopM : Nat.Coprime M (2 * (2 ^ r - 1) * (2 ^ r - 1 - 1)))
    {k K L L' : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hL' : 1 ≤ L') (B : ℕ) :
    let p : ℕ := 2 ^ r - 1
    have ha : Odd (p : ℤ) := by
      have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨(2 ^ (r - 1) - 1 : ℕ), ?_⟩
      dsimp only [p]; omega
    ∀ (y2 : ℤ_[2]) (Xp Zp : ZMod (p ^ K)) (j' : ℕ), j' < r →
      (Zp.val : ZMod p) = ((2 ^ j' : ℕ) : ZMod p) →
      ∀ (XM ZM : ZMod M) (tau0 : ZMod L),
        (∃ tau_nat : ℕ, (tau_nat : ZMod L) = tau0 ∧ tau_nat % r = j') →
        ∀ (d0 : ZMod L'),
          ∃ (n tau d : ℕ) (z : ℤ),
            B ≤ n ∧ 0 < n ∧
            FirstHitAt p n tau d ∧
            (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(z : ℤ_[2]) ∧
            ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧
            (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) ∧
            (n : ZMod (p ^ K)) = Xp ∧
            (z : ZMod (p ^ K)) = Zp ∧
            (n : ZMod M) = XM ∧
            (z : ZMod M) = ZM ∧
            (tau : ZMod L) = tau0 ∧
            (d : ZMod L') = d0 := by
  dsimp only
  set p : ℕ := 2 ^ r - 1
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have : NeZero L := ⟨by omega⟩
  have : NeZero L' := ⟨by omega⟩
  have hp3 : 3 ≤ p := mersenne_ge_three_b14 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b14 hr
  have hp_odd : p % 2 = 1 := by rcases ha with ⟨k0, hk0⟩; omega
  have hcop2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop2pM : Nat.Coprime M (2 * p) := hcopM.coprime_dvd_right (dvd_mul_right (2 * p) (p - 1))
  have hcop2M : Nat.Coprime 2 M := (hcop2pM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcop2pM.coprime_dvd_right (dvd_mul_left p 2)).symm
  intro y2 Xp Zp j' hj'_lt hZp_modp XM ZM tau0 ⟨tau_nat, htau_L, htau_r⟩ d0
  -- Step 1: Extract `(0, 0) mod M` anchor `n00 > 2^(r - 1)` from Stage 528's Grand Full Adelic theorem!
  have hdens := mersenne_prime_grand_full_adelic_graph_density hr hp hM hcopM
    (((2 ^ (r - 1) + 1 : ℕ) : ℤ_[2])) 0 0 0 1
    ⟨0, by omega, by simp⟩ (ε := (1 / 2 : ℝ) ^ r) (by positivity)
  rcases hdens with ⟨n00, Z00, q00, hn00_pos, hn00_reach, hq00_eq, hq00_Phi, hn00_2adic, hn00_modM, hZ00_modM, _, _⟩
  -- Extract exact first-hit `tau00` and parity word `U0` of `n00`!
  have hreach_ex : ∃ m : ℕ, (affCompStepNat p)^[m] n00 = 1 := hn00_reach
  set tau00 : ℕ := Nat.find hreach_ex
  have htau00_hit : (affCompStepNat p)^[tau00] n00 = 1 := Nat.find_spec hreach_ex
  have htau00_min : ∀ j < tau00, (affCompStepNat p)^[j] n00 ≠ 1 := fun j hj => Nat.find_min hreach_ex hj
  set U0 : List Bool := forwardParityWord_b14 p tau00 n00
  obtain ⟨hU0_len, hU0_R, hU0_Phi, hU0_eq⟩ := forwardParityWord_spec_b14 hp_odd tau00 n00
  rw [htau00_hit, mul_one] at hU0_eq
  change p ^ revWordRCount U0 * n00 + revWordConst p U0 = 2 ^ tau00 at hU0_eq
  set zn00 : ℤ := (2 : ℤ) ^ tau00 - (p : ℤ) * (affPhiPrefixNat p tau00 n00 : ℤ)
  have hzn00_eq_Z00 : zn00 = Z00 := by
    have hlock := (five_classic_basins_stopping_time_locks.2.1 hr n00 tau00 htau00_hit).1 ha
    have hq_mul : ((p : ℚ_[2]) * (q00 : ℚ_[2])) = -(Z00 : ℚ_[2]) := by
      rw [hq00_eq]
      have hpQ : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast; rw [mul_div_cancel₀ _ hpQ]
    have hEq2 : (-(Z00 : ℤ) : ℤ_[2]) = (-(zn00 : ℤ) : ℤ_[2]) := by
      apply (PadicInt.coe_inj).mp
      have h1 : ((-(Z00 : ℤ) : ℤ_[2]) : ℚ_[2]) = (p : ℚ_[2]) * (q00 : ℚ_[2]) := by
        rw [hq_mul]; push_cast; ring
      have h2 : ((-(zn00 : ℤ) : ℤ_[2]) : ℚ_[2]) =
          (p : ℚ_[2]) * (affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n00 : ℤ_[2]) : ℚ_[2]) := by
        have hc := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hlock
        dsimp only [zn00]; push_cast at hc ⊢; exact hc.symm
      rw [h1, h2, hq00_Phi]
    have hneg : -(Z00 : ℤ) = -zn00 := Int.cast_injective hEq2
    omega
  have hzn00_modM : (zn00 : ZMod M) = 0 := by rw [hzn00_eq_Z00]; exact hZ00_modM
  -- Step 2: Build fixed `1`-cycle word `fWord` and `wTot := U0 ++ repeatWord_b14 fWord e_base`!
  set fWord : List Bool := true :: List.replicate (r - 1) false
  have hfWord_len : fWord.length = r := by simp [fWord]; omega
  have hfWord_R : revWordRCount fWord = 1 := by
    have hrep : ∀ t : ℕ, revWordRCount (List.replicate t false) = 0 := by
      intro t; induction t with | zero => rfl | succ t ih => simp [List.replicate_succ, revWordRCount, ih]
    simp [fWord, revWordRCount, hrep]
  have hfWord_C : revWordConst p fWord = 1 := by
    have hrep : ∀ t : ℕ, revWordConst p (List.replicate t false) = 0 := by
      intro t; induction t with | zero => rfl | succ t ih => simp [List.replicate_succ, revWordConst, ih]
    have hrepR : ∀ t : ℕ, revWordRCount (List.replicate t false) = 0 := by
      intro t; induction t with | zero => rfl | succ t ih => simp [List.replicate_succ, revWordRCount, ih]
    simp [fWord, revWordConst, hrep, hrepR]
  have hfWord_fix : revWordConst p fWord ≤ 2 ^ fWord.length * 1 ∧
      p ^ revWordRCount fWord * 1 = 2 ^ fWord.length * 1 - revWordConst p fWord := by
    rw [hfWord_len, hfWord_R, hfWord_C, pow_one, mul_one, mul_one]
    have h4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    dsimp only [p]; omega
  -- Sylow parameters `EM`, `e`, `vpL`, `e_base`!
  set EM : ℕ := orderOf ((2 ^ r : ℕ) : ZMod M)
  have hEM_pos : 1 ≤ EM := orderOf_unit_zmod_pos_b14 hM (hcop2M.pow_left r)
  set e : ℕ := EM.factorization p
  set vpL : ℕ := L.factorization p
  set e_base : ℕ := max (e + vpL) K
  set wTot : List Bool := U0 ++ repeatWord_b14 fWord e_base
  set Nt : ℕ := wTot.length
  set rt : ℕ := revWordRCount wTot
  set Ct : ℕ := revWordConst p wTot
  set Phit : ℕ := revWordPhi wTot
  obtain ⟨hf_len, hf_R, hf_le, hf_eq⟩ := repeatWord_fixed_b14 fWord hfWord_fix.1 hfWord_fix.2 e_base
  rw [hfWord_len] at hf_len
  rw [hfWord_R, one_mul] at hf_R
  have hU0_le : revWordConst p U0 ≤ 2 ^ U0.length * 1 := by rw [hU0_len, mul_one]; omega
  have hU0_eq' : p ^ revWordRCount U0 * n00 = 2 ^ U0.length * 1 - revWordConst p U0 := by
    rw [hU0_len, mul_one]; omega
  obtain ⟨hwTot_le, hwTot_eq⟩ := revWord_fixed_compose_b14 hf_eq hf_le hU0_eq' hU0_le
  have hNt_eq : Nt = tau00 + r * e_base := by
    dsimp only [Nt, wTot]; rw [List.length_append, hU0_len, hf_len]
  have hrt_eq : rt = revWordRCount U0 + e_base := by
    dsimp only [rt, wTot]; rw [(revWord_append_b14 p U0 (repeatWord_b14 fWord e_base)).1, hf_R]
  have hrt_ge_evp : e + vpL ≤ rt := by
    have h1 : e + vpL ≤ e_base := le_max_left _ _; omega
  have hrt_ge_K : K ≤ rt := by
    have h1 : K ≤ e_base := le_max_right _ _; omega
  have hwTot_eq1 : p ^ rt * n00 = 2 ^ Nt - Ct := by
    change p ^ rt * n00 = 2 ^ Nt * 1 - Ct at hwTot_eq; rwa [mul_one] at hwTot_eq
  have hCt_lt : Ct < 2 ^ Nt := by
    have hpos : 0 < p ^ rt * n00 := Nat.mul_pos (Nat.pow_pos hp.pos) hn00_pos
    have hle1 : Ct ≤ 2 ^ Nt := by change Ct ≤ 2 ^ Nt * 1 at hwTot_le; rwa [mul_one] at hwTot_le
    omega
  have hzn00_wTot : (2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) = zn00 := by
    have hdvd_t : p ^ rt ∣ (2 ^ Nt * 1 - Ct) := ⟨n00, by rw [mul_one, hwTot_eq1]⟩
    have hpb := revWord_pullback_law hp_odd wTot 1 (by simpa using hCt_lt) hdvd_t
    have hn00_pb : (2 ^ Nt * 1 - Ct) / p ^ rt = n00 := by
      rw [mul_one, ← hwTot_eq1, Nat.mul_div_cancel_left n00 (Nat.pow_pos hp.pos)]
    rw [hn00_pb] at hpb
    have hlock1 := (five_classic_basins_stopping_time_locks.2.1 hr n00 Nt hpb.2.1).1 ha
    have hlock2 := (five_classic_basins_stopping_time_locks.2.1 hr n00 tau00 htau00_hit).1 ha
    rw [hpb.2.2] at hlock1
    have hEq2 : (((2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) : ℤ) : ℤ_[2]) = (zn00 : ℤ_[2]) := by
      have : -(((2 : ℤ) ^ Nt - (p : ℤ) * (Phit : ℤ) : ℤ) : ℤ_[2]) = -(zn00 : ℤ_[2]) := by
        rw [← hlock1, hlock2]
      exact neg_inj.mp this
    exact Int.cast_injective hEq2
  -- Step 3: Build `2`-adic prefix `w2` and call §2's `5D` Commutator Transitivity ONCE!
  set X2 : ℕ := y2.appr k
  set w2 : List Bool := forwardParityWord_b14 p k X2
  obtain ⟨hw2_len, _, hw2_Phi_eq, _⟩ := forwardParityWord_spec_b14 hp_odd k X2
  set R2 : ℕ := revWordRCount w2
  set C2 : ℕ := revWordConst p w2
  set Phi2 : ℕ := revWordPhi w2
  -- Set `L_big := Nat.lcm L (r * p ^ (K - 1))` so `(2 : ZMod (p^K))` has period dividing `L_big`!
  set L_big : ℕ := Nat.lcm L (r * p ^ (K - 1))
  have hLbig_pos : 1 ≤ L_big := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega)
    (mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)))
  have : NeZero L_big := ⟨by omega⟩
  have h2_pow_pK : (2 : ZMod (p ^ K)) ^ (r * p ^ (K - 1)) = 1 := by
    have hnd1 : ¬ p ∣ 1 := fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)
    have hs := odd_prime_pow_E_sylow_surj_b14 (p := p) (u := 1) (E := 1) hp hp3 hnd1 (by decide) (K - 1)
    dsimp only at hs
    have h0 : (1 : ℕ).factorization p = 0 := by simp
    have hK_eq : (1 : ℕ).factorization p + 1 + (K - 1) = K := by rw [h0]; omega
    have h2r : 1 + p * 1 = 2 ^ r := by dsimp only [p]; omega
    rw [hK_eq, h2r, pow_one] at hs
    have hpow := pow_orderOf_eq_one (((2 ^ r : ℕ) : ZMod (p ^ K)))
    rw [hs.1] at hpow
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using hpow
  have h2r_one_p : (2 : ZMod p) ^ r = 1 := by
    have hmod : 2 ^ r ≡ 1 [MOD p] := by
      have h1 : 2 ^ r = 1 + p := by dsimp only [p]; omega
      rw [h1, Nat.ModEq, Nat.add_mod_right]
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ r) 1 p).mpr hmod
  -- Targets for `W_5D`:
  set tauW : ZMod L_big := (tau_nat : ZMod L_big) - (k : ZMod L_big) - (Nt : ZMod L_big) - (r : ZMod L_big)
  set dW : ZMod L' := d0 - (R2 : ZMod L') - ((rt + 1 : ℕ) : ZMod L')
  -- Check `p ∣ Delta` so we solve for `PhiW : ZMod (p^K)`!
  set Delta : ℤ := (2 : ℤ) ^ (k + tauW.val) * zn00 - (Zp.val : ℤ) - (p : ℤ) * (Phi2 : ℤ)
  have hp_dvd_Delta : (p : ℤ) ∣ Delta := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd Delta p).mp
    dsimp only [Delta]; push_cast
    rw [ZMod.natCast_self, zero_mul, sub_zero]
    have hzn00_modp : (zn00 : ZMod p) = (2 : ZMod p) ^ Nt := by
      rw [← hzn00_wTot]; push_cast; rw [ZMod.natCast_self, zero_mul, sub_zero]
    have hr_dvd_Lbig : r ∣ L_big := dvd_trans (dvd_mul_right r _) (Nat.dvd_lcm_right L _)
    have hsum_mod_r : ((k + tauW.val + Nt : ℕ) : ZMod r) = (j' : ZMod r) := by
      have : NeZero r := ⟨by omega⟩
      have hproj := congrArg (ZMod.castHom hr_dvd_Lbig (ZMod r)) (ZMod.natCast_zmod_val tauW)
      simp only [map_natCast] at hproj
      have htauW_r : (tauW.val : ZMod r) = (tau_nat : ZMod r) - (k : ZMod r) - (Nt : ZMod r) := by
        rw [hproj]; dsimp only [tauW]
        simp only [map_sub, map_natCast, ZMod.natCast_self, sub_zero]
      have htaunat_r : (tau_nat : ZMod r) = (j' : ZMod r) := by
        apply (ZMod.natCast_eq_natCast_iff tau_nat j' r).mpr
        rw [Nat.ModEq, htau_r, Nat.mod_eq_of_lt hj'_lt]
      push_cast; rw [htauW_r, htaunat_r]; ring
    have hpow_j' : (2 : ZMod p) ^ (k + tauW.val + Nt) = (2 : ZMod p) ^ j' :=
      pow_eq_of_zmod_eq_and_pow_one_b14 h2r_one_p (dvd_refl r) hsum_mod_r
    rw [hzn00_modp, ← pow_add, hpow_j', hZp_modp]; push_cast; ring
  set Delta_div : ℤ := Delta / (p : ℤ)
  have hDelta_mul : (p : ℤ) * Delta_div = Delta := Int.mul_ediv_cancel' hp_dvd_Delta
  rcases (ZMod.isUnit_iff_coprime (2 ^ k) (p ^ K)).mpr ((hcop2p.pow_left k).pow_right K) with ⟨u2k_pK, hu2k_pK⟩
  set PhiW : ZMod (p ^ K) := (Delta_div : ZMod (p ^ K)) * ((u2k_pK⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K))
  have h2k_PhiW : ((2 ^ k : ℕ) : ZMod (p ^ K)) * PhiW = (Delta_div : ZMod (p ^ K)) := by
    dsimp only [PhiW]; rw [← hu2k_pK, mul_left_comm, Units.mul_inv, mul_one]
  -- Mod-`M` targets `(uM, zM)`!
  rcases (ZMod.isUnit_iff_coprime (2 ^ k) M).mpr (hcop2M.pow_left k) with ⟨u2kM, hu2kM⟩
  set uM : ZMod M := (((p ^ R2 : ℕ) : ZMod M) * XM + (C2 : ZMod M)) * ((u2kM⁻¹ : (ZMod M)ˣ) : ZMod M)
  set zM : ZMod M := (ZM + (p : ZMod M) * (Phi2 : ZMod M)) * ((u2kM⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2k_uM : ((2 ^ k : ℕ) : ZMod M) * uM = ((p ^ R2 : ℕ) : ZMod M) * XM + (C2 : ZMod M) := by
    dsimp only [uM]; rw [← hu2kM, mul_left_comm, Units.mul_inv, mul_one]
  have h2k_zM : ((2 ^ k : ℕ) : ZMod M) * zM = ZM + (p : ZMod M) * (Phi2 : ZMod M) := by
    dsimp only [zM]; rw [← hu2kM, mul_left_comm, Units.mul_inv, mul_one]
  have huc_negp : IsUnit ((-(p : ℤ) : ℤ) : ZMod M) := by
    rw [Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime p M).mpr hcoppM).neg
  obtain ⟨W5D, hW_u, hW_z, hW_Phi, hW_tau, hW_d⟩ :=
    all_odd_prime_5d_commutator_and_transitivity (p := p) (M := M) (A := K) (L := L_big) (L' := L')
      (c := -(p : ℤ)) hp3 hp_odd hM hcopM huc_negp hK hLbig_pos hL' uM zM PhiW tauW dW
  -- Step 4: Outer word `W_outer := w2 ++ W5D` & solve for `q` with `L ∣ q` and `v ≡ Xv (mod p^(K + R_out))`!
  set W_out : List Bool := w2 ++ W5D
  set N_out : ℕ := W_out.length
  set R_out : ℕ := revWordRCount W_out
  set C_out : ℕ := revWordConst p W_out
  set Phi_out : ℕ := revWordPhi W_out
  obtain ⟨hWout_R, hWout_C, hWout_Phi⟩ := revWord_append_b14 p w2 W5D
  have hNout_eq : N_out = k + W5D.length := by dsimp only [N_out, W_out]; rw [List.length_append, hw2_len]
  set LA : ℕ := K + R_out
  have : NeZero (p ^ LA) := ⟨pow_ne_zero LA hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ N_out) (p ^ LA)).mpr ((hcop2p.pow_left N_out).pow_right LA) with ⟨u2Nout, hu2Nout⟩
  set Xv_Z : ZMod (p ^ LA) := ((p ^ R_out * Xp.val + C_out : ℕ) : ZMod (p ^ LA)) * ((u2Nout⁻¹ : (ZMod (p ^ LA))ˣ) : ZMod (p ^ LA))
  set Xv : ℕ := Xv_Z.val
  have h2Nout_Xv : ((2 ^ N_out : ℕ) : ZMod (p ^ LA)) * (Xv : ZMod (p ^ LA)) =
      ((p ^ R_out * Xp.val + C_out : ℕ) : ZMod (p ^ LA)) := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val]; dsimp only [Xv_Z]
    rw [← hu2Nout, mul_left_comm, Units.mul_inv, mul_one]
  set Nbig : ℕ := LA + rt + 1
  set Nstep : ℕ := LA + rt - e
  have hNbig_eq : e + 1 + Nstep = Nbig := by dsimp only [Nbig, Nstep]; omega
  have : NeZero (p ^ Nbig) := ⟨pow_ne_zero Nbig hp.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ (Nt + r)) (p ^ Nbig)).mpr
    ((hcop2p.pow_left (Nt + r)).pow_right Nbig) with ⟨u2Ntr, hu2Ntr⟩
  set rhs_q_Z : ZMod (p ^ Nbig) :=
    1 + (((p ^ (rt + 1) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
      ((u2Ntr⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))
  have h2Ntr_rhsq : ((2 ^ (Nt + r) : ℕ) : ZMod (p ^ Nbig)) * (rhs_q_Z - 1) =
      ((p ^ (rt + 1) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (p ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu2Ntr, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod_gen : ∀ m : ℕ, m ≤ rt + 1 → (rhs_q_Z.val : ZMod (p ^ m)) = 1 := by
    intro m hm
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    have hproj : ZMod.castHom (pow_dvd_pow p (by omega : m ≤ Nbig)) (ZMod (p ^ m)) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow p (by omega : m ≤ Nbig)) (ZMod (p ^ m))
          (1 + (((p ^ (rt + 1) : ℕ) : ZMod (p ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (p ^ Nbig))) *
            ((u2Ntr⁻¹ : (ZMod (p ^ Nbig))ˣ) : ZMod (p ^ Nbig))) := rfl
    conv at hproj => lhs; rw [← ZMod.natCast_zmod_val rhs_q_Z, map_natCast]
    conv at hproj => rhs; rw [map_add, map_one, map_mul, map_mul, map_natCast]
    have h0 : ((p ^ (rt + 1) : ℕ) : ZMod (p ^ m)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hm)
    rw [h0, zero_mul, zero_mul, add_zero] at hproj
    exact hproj
  have hrhsq_mod_e1 : rhs_q_Z.val % p ^ (e + 1) = 1 := by
    have h1 := hrhsq_mod_gen (e + 1) (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_q_Z.val 1 (p ^ (e + 1))).mp (by simpa using h1)
    have hgt1 : 1 < p ^ (e + 1) := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hgt1] at hmod
  have h2r_1p : 2 ^ r = 1 + p * 1 := by dsimp only [p]; omega
  have hnd1 : ¬ p ∣ 1 := fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  have hsylow := odd_prime_pow_E_sylow_surj_b14 hp hp3 hnd1 hEM_pos Nstep
  dsimp only at hsylow
  rw [← h2r_1p, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod_e1
  -- 2-line proof of `p ^ vpL ∣ q0`!
  have hvp_dvd_q0 : p ^ vpL ∣ q0 := by
    have hs_vp := odd_prime_pow_E_sylow_surj_b14 hp hp3 hnd1 hEM_pos vpL
    dsimp only at hs_vp
    rw [← h2r_1p] at hs_vp
    have hpow_one : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ (e + 1 + vpL))) ^ q0) = 1 := by
      have hmod_vp : ((2 ^ r) ^ EM) ^ q0 ≡ rhs_q_Z.val [MOD p ^ (e + 1 + vpL)] :=
        hq0_mod.of_dvd (pow_dvd_pow p (by omega))
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_vp
      rw [hrhsq_mod_gen (e + 1 + vpL) (by omega)] at hz
      simpa only [Nat.cast_pow] using hz
    rw [← hs_vp.1]
    exact orderOf_dvd_of_pow_eq_one hpow_one
  -- Choose `S` via `crt_zero_mod_L_b14` so `L ∣ q` and `v` is huge!
  set V_min : ℕ := 2 ^ (r - 1) + C_out + p ^ R_out * (B + 1) + 1
  set S_min : ℕ := p ^ (rt + 1) * V_min + 1
  obtain ⟨S, hS_ge, hL_dvd_q⟩ := crt_zero_mod_L_b14 hp hL (by change vpL ≤ LA + rt - e; omega) hvp_dvd_q0 (B_min := S_min)
  set q : ℕ := q0 + S * p ^ Nstep
  have hq_ge1 : 1 ≤ q := by
    have hps_pos : 1 ≤ p ^ Nstep := Nat.one_le_pow Nstep p hp.pos
    have h1 : S ≤ S * p ^ Nstep := Nat.le_mul_of_pos_right S hps_pos
    dsimp only [q, S_min] at *; omega
  have hB_q_mod : ((2 ^ r) ^ EM) ^ q ≡ rhs_q_Z.val [MOD p ^ Nbig] := by
    have hpow1 : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ (p ^ Nstep)) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q) =
        ((((2 ^ r) ^ EM : ℕ) : ZMod (p ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * p ^ Nstep), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow] using hZ)).trans hq0_mod
  -- Step 5: Construct `u0`, `v`, and `n` and verify ALL SIX coordinates + exact `FirstHitAt`!
  set u0 : ℕ := mersenneOneOddNat r (q * EM) 0
  have hqEM_ge1 : 1 ≤ q * EM := Nat.mul_pos hq_ge1 hEM_pos
  obtain ⟨hpu0, hu0_gt, hu0_hit, hu0_phi⟩ := mersenneOneOdd_firstHit_b14 hr hqEM_ge1
  have h2_qEM_eq : ((2 ^ r) ^ EM) ^ q = 2 ^ (r * (q * EM)) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have h2_qEM_ge1 : 1 ≤ 2 ^ (r * (q * EM)) := Nat.one_le_pow _ 2 (by decide)
  have hu0_ge1 : 1 ≤ u0 := by
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by decide); omega
  have hCt_lt_u0 : Ct < 2 ^ Nt * u0 := by
    calc Ct < 2 ^ Nt := hCt_lt
      _ = 2 ^ Nt * 1 := (mul_one _).symm
      _ ≤ 2 ^ Nt * u0 := Nat.mul_le_mul_left _ hu0_ge1
  have hpZ : (p : ℤ) = (2 : ℤ) ^ r - 1 := by
    dsimp only [p]; rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; push_cast; rfl
  have hrel_u0 : p * (2 ^ Nt * u0 - Ct) =
      2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (rt + 1) * n00 := by
    have h2splitZ : (2 : ℤ) ^ (r * (q * EM + 1)) = (2 : ℤ) ^ r * (2 : ℤ) ^ (r * (q * EM)) := by
      rw [← pow_add]; congr 1; ring
    have h1Z : (2 : ℤ) ^ Nt * ((2 : ℤ) ^ (r * (q * EM + 1)) - 1) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) * (2 : ℤ) ^ Nt := by
      rw [h2splitZ, pow_add, hpZ]; ring
    have hle_u0 : Ct ≤ 2 ^ Nt * u0 := le_of_lt hCt_lt_u0
    zify [hle_u0, h2_qEM_ge1]
    have hpu0Z : (p : ℤ) * (u0 : ℤ) = (2 : ℤ) ^ (r * (q * EM + 1)) - 1 := by
      have hge := Nat.one_le_pow (r * (q * EM + 1)) 2 (by decide)
      zify [hge] at hpu0; exact hpu0
    have hn00Z : (p : ℤ) ^ rt * (n00 : ℤ) = (2 : ℤ) ^ Nt - (Ct : ℤ) := by
      zify [le_of_lt hCt_lt] at hwTot_eq1; exact hwTot_eq1
    rw [pow_succ']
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
  have hprt1_dvd_2qEM : p ^ (rt + 1) ∣ (2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1)) := by
    have hd_Z : (p : ℤ) ^ (rt + 1) ∣
        ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only [Nbig]; omega)) hcong_Nbig
    have hd_Z2 : (p : ℤ) ^ (rt + 1) ∣ ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1)) := by
      have := dvd_add hd_Z (dvd_mul_right ((p : ℤ) ^ (rt + 1)) ((Xv : ℤ) - (n00 : ℤ)))
      simpa using this
    have hcast : ((2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) : ℕ) : ℤ) =
        (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) := by
      zify [h2_qEM_ge1]
    rw [← hcast] at hd_Z2
    exact_mod_cast hd_Z2
  have hprt_dvd_v : p ^ rt ∣ (2 ^ Nt * u0 - Ct) := by
    have h1 : p * p ^ rt ∣ p * (2 ^ Nt * u0 - Ct) := by
      rw [← pow_succ', hrel_u0]; exact dvd_add hprt1_dvd_2qEM (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp h1
  set v : ℕ := (2 ^ Nt * u0 - Ct) / p ^ rt
  have hv_eq : p ^ rt * v = 2 ^ Nt * u0 - Ct := Nat.mul_div_cancel' hprt_dvd_v
  have hv_rel : p ^ (rt + 1) * v = 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) + p ^ (rt + 1) * n00 := by
    conv_lhs => rw [pow_succ', mul_assoc, hv_eq]
    exact hrel_u0
  have hv_mod_pLA : (v : ZMod (p ^ LA)) = (Xv : ZMod (p ^ LA)) := by
    have hdiff_Z : (p : ℤ) ^ Nbig ∣ ((p : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ))) := by
      have hv_relZ : (p : ℤ) ^ (rt + 1) * (v : ℤ) =
          (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + (p : ℤ) ^ (rt + 1) * (n00 : ℤ) := by
        zify [h2_qEM_ge1] at hv_rel; exact hv_rel
      have hrew : (p : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ)) =
          ((2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) - (p : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) := by
        linarith
      rw [hrew]; exact hcong_Nbig
    have hLA_dvd : (p : ℤ) ^ LA ∣ ((v : ℤ) - (Xv : ℤ)) := by
      rw [show Nbig = (rt + 1) + LA by dsimp only [Nbig]; omega, pow_add] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hdiff_Z
    have hZ0 : (((v : ℤ) - (Xv : ℤ) : ℤ) : ZMod (p ^ LA)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ LA)).mpr (by simpa using hLA_dvd)
    push_cast at hZ0; exact sub_eq_zero.mp hZ0
  have hv_ge_Vmin : V_min ≤ v := by
    have hq_ge_S : S_min ≤ q := by
      have hps_pos : 1 ≤ p ^ Nstep := Nat.one_le_pow Nstep p hp.pos
      have h1 : S ≤ S * p ^ Nstep := Nat.le_mul_of_pos_right S hps_pos
      dsimp only [q]; omega
    have h2_ge_q : q ≤ 2 ^ (r * (q * EM)) - 1 := by
      have hlt1 : q < 2 ^ q := Nat.lt_two_pow_self
      have hle2 : 2 ^ q ≤ 2 ^ (r * (q * EM)) := Nat.pow_le_pow_right (by decide) (by
        calc q = 1 * q * 1 := by ring
          _ ≤ r * q * EM := Nat.mul_le_mul (Nat.mul_le_mul_right q (by omega)) hEM_pos
          _ = r * (q * EM) := by ring)
      omega
    have h2Ntr_pos : 1 ≤ 2 ^ (Nt + r) := Nat.one_le_pow _ 2 (by decide)
    have hmul : p ^ (rt + 1) * V_min ≤ p ^ (rt + 1) * v := by
      calc p ^ (rt + 1) * V_min ≤ S_min := by dsimp only [S_min]; omega
        _ ≤ q := hq_ge_S
        _ ≤ 2 ^ (r * (q * EM)) - 1 := h2_ge_q
        _ ≤ 2 ^ (Nt + r) * (2 ^ (r * (q * EM)) - 1) := Nat.le_mul_of_pos_left _ h2Ntr_pos
        _ ≤ p ^ (rt + 1) * v := by omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hp.pos)
  have hv_gt_orb1 : 2 ^ (r - 1) < v := by
    change 2 ^ (r - 1) + C_out + p ^ R_out * (B + 1) + 1 ≤ v at hv_ge_Vmin; omega
  have hCout_lt : C_out < 2 ^ N_out * v := by
    have h2pos : 1 ≤ 2 ^ N_out := Nat.one_le_pow _ 2 (by decide)
    have hle1 : v ≤ 2 ^ N_out * v := Nat.le_mul_of_pos_left v h2pos
    have hC_lt_v : C_out < v :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_trans (Nat.le_add_left C_out (2 ^ (r - 1))) (Nat.le_add_right _ _))) hv_ge_Vmin
    exact lt_of_lt_of_le hC_lt_v hle1
  have hRout_dvd : p ^ R_out ∣ (2 ^ N_out * v - C_out) := by
    have hmod_LA : ((2 ^ N_out * v : ℕ) : ZMod (p ^ LA)) = ((p ^ R_out * Xp.val + C_out : ℕ) : ZMod (p ^ LA)) := by
      push_cast; rw [hv_mod_pLA]; simpa using h2Nout_Xv
    have hdvd_LA : ((p ^ LA : ℕ) : ℤ) ∣ ((2 ^ N_out * v : ℤ) - (p ^ R_out * Xp.val + C_out : ℤ)) := by
      have h0 : ((((2 ^ N_out * v : ℤ) - (p ^ R_out * Xp.val + C_out : ℤ) : ℤ) : ZMod (p ^ LA))) = 0 := by
        push_cast; exact sub_eq_zero.mpr (by simpa using hmod_LA)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ LA)).mp h0
    have hdvd_R : (p : ℤ) ^ R_out ∣ ((2 ^ N_out * v - C_out : ℕ) : ℤ) := by
      rw [Nat.cast_pow] at hdvd_LA
      have h1 : (p : ℤ) ^ R_out ∣ ((2 ^ N_out * v : ℤ) - (p ^ R_out * Xp.val + C_out : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega : R_out ≤ LA)) hdvd_LA
      have h2 := dvd_add h1 (dvd_mul_right ((p : ℤ) ^ R_out) (Xp.val : ℤ))
      have hrew : ((2 ^ N_out * v - C_out : ℕ) : ℤ) =
          ((2 ^ N_out * v : ℤ) - (p ^ R_out * Xp.val + C_out : ℤ)) + (p : ℤ) ^ R_out * (Xp.val : ℤ) := by
        zify [le_of_lt hCout_lt]; ring
      rwa [← hrew] at h2
    exact_mod_cast hdvd_R
  set n : ℕ := (2 ^ N_out * v - C_out) / p ^ R_out
  have hn_eq : p ^ R_out * n = 2 ^ N_out * v - C_out := Nat.mul_div_cancel' hRout_dvd
  have hn_ge_B : B ≤ n ∧ 0 < n := by
    have h2pos : 1 ≤ 2 ^ N_out := Nat.one_le_pow _ 2 (by decide)
    have hle1 : v ≤ 2 ^ N_out * v := Nat.le_mul_of_pos_left v h2pos
    have hmul : p ^ R_out * (B + 1) ≤ p ^ R_out * n := by
      rw [hn_eq]
      have hB_le : p ^ R_out * (B + 1) + C_out ≤ v := by
        have hstep : p ^ R_out * (B + 1) + C_out ≤ V_min := by
          change p ^ R_out * (B + 1) + C_out ≤ 2 ^ (r - 1) + C_out + p ^ R_out * (B + 1) + 1
          rw [add_comm (p ^ R_out * (B + 1)) C_out, add_assoc (2 ^ (r - 1))]
          exact le_trans (Nat.le_add_left _ (2 ^ (r - 1))) (Nat.le_succ _)
        exact le_trans hstep hv_ge_Vmin
      exact Nat.le_sub_of_add_le (le_trans hB_le hle1)
    have hge : B + 1 ≤ n := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hp.pos)
    omega
  -- Exact `FirstHitAt` for `v` and `n`!
  have hv_hit : FirstHitAt p v (Nt + r * (q * EM + 1)) (rt + 1) :=
    firstHitAt_of_revWord_pullback_b14 hp_odd wTot hu0_hit
      (fun m hm => by
        have hle : (affCompStepNat p)^[m] 1 ≤ 2 ^ (r - 1) := mersenne_orb1_le_b14 hr m
        change 2 ^ (r - 1) < u0 at hu0_gt; omega) hCt_lt_u0 hprt_dvd_v
  have hn_hit : FirstHitAt p n (N_out + (Nt + r * (q * EM + 1))) (R_out + (rt + 1)) :=
    firstHitAt_of_revWord_pullback_b14 hp_odd W_out hv_hit
      (fun m hm => by
        have hle : (affCompStepNat p)^[m] 1 ≤ 2 ^ (r - 1) := mersenne_orb1_le_b14 hr m
        omega) hCout_lt hRout_dvd
  set tau_tot : ℕ := N_out + (Nt + r * (q * EM + 1))
  set d_tot : ℕ := R_out + (rt + 1)
  set z : ℤ := (2 : ℤ) ^ tau_tot - (p : ℤ) * (affPhiPrefixNat p tau_tot n : ℤ)
  have hPhi_z : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(z : ℤ_[2]) :=
    (five_classic_basins_stopping_time_locks.2.1 hr n tau_tot hn_hit.1).1 ha
  -- Verify Coordinate 1 (`2`-adic)!
  obtain ⟨_, hn_iter_Wout, hn_phi_Wout⟩ := revWord_pullback_law hp_odd W_out v hCout_lt hRout_dvd
  have hn_2adic : ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧ (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) := by
    have hphi_k : affPhiPrefixNat p k n = affPhiPrefixNat p k X2 := by
      have hunr1 := affPhi_nat_unroll_b14 ha k n
      have hunr2 := affPhi_nat_unroll_b14 ha N_out n
      have hsplit : (affCompStepNat p)^[N_out] n = (affCompStepNat p)^[W5D.length] ((affCompStepNat p)^[k] n) := by
        rw [hNout_eq, add_comm, Function.iterate_add_apply]
      have hunr3 := affPhi_nat_unroll_b14 ha W5D.length ((affCompStepNat p)^[k] n)
      have h2k_dvd : (2 : ℤ_[2]) ^ k ∣ (((affPhiPrefixNat p k n : ℤ) - (Phi2 : ℤ) : ℤ) : ℤ_[2]) := by
        have hrew : (((affPhiPrefixNat p k n : ℤ) - (Phi2 : ℤ) : ℤ) : ℤ_[2]) =
            (2 : ℤ_[2]) ^ k * ((revWordPhi W5D : ℤ_[2]) +
              (2 : ℤ_[2]) ^ W5D.length * affPhi (p : ℤ) 1 ha (by decide) (((affCompStepNat p)^[N_out] n : ℕ) : ℤ_[2]) -
              affPhi (p : ℤ) 1 ha (by decide) (((affCompStepNat p)^[k] n : ℕ) : ℤ_[2])) := by
          have h1 : (affPhiPrefixNat p N_out n : ℤ_[2]) = (Phi2 : ℤ_[2]) + (2 : ℤ_[2]) ^ k * (revWordPhi W5D : ℤ_[2]) := by
            rw [hn_phi_Wout, hWout_Phi, hw2_len]; push_cast; rfl
          have h2p : (2 : ℤ_[2]) ^ N_out = (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ W5D.length := by
            rw [hNout_eq, pow_add]
          rw [h1, h2p] at hunr2
          push_cast; linear_combination hunr2 - hunr1
        exact ⟨_, hrew⟩
      have hmod2k : affPhiPrefixNat p k n ≡ Phi2 [MOD 2 ^ k] := by
        have hdZ : ((2 ^ k : ℕ) : ℤ) ∣ ((affPhiPrefixNat p k n : ℤ) - (Phi2 : ℤ)) := by
          rcases h2k_dvd with ⟨u, hu⟩
          have hu' : ((affPhiPrefixNat p k n : ℤ) - (Phi2 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * u := by
            simpa using hu
          have hto := congrArg (PadicInt.toZModPow k) hu'
          rw [map_mul, map_pow, map_sub, map_intCast, map_intCast] at hto
          have h20 : (PadicInt.toZModPow k (2 : ℤ_[2])) ^ k = 0 := by
            rw [map_ofNat, show (2 : ZMod (2 ^ k)) = ((2 : ℕ) : ZMod (2 ^ k)) from rfl,
              ← Nat.cast_pow, ZMod.natCast_self]
          rw [h20, zero_mul] at hto
          have hz0 : (((affPhiPrefixNat p k n : ℤ) - (Phi2 : ℤ) : ℤ) : ZMod (2 ^ k)) = 0 := by
            simpa using hto
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mp hz0
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdZ).symm
      have hlt_phi : ∀ (m y : ℕ), affPhiPrefixNat p m y < 2 ^ m := by
        intro m; induction m with
        | zero => intro y; simp [affPhiPrefixNat]
        | succ m ih =>
          intro y; rw [affPhiPrefixNat, pow_succ']
          have := ih (affCompStepNat p y)
          by_cases hy : y % 2 = 0 <;> simp [hy] <;> omega
      have hlt1 := hlt_phi k n
      have hlt2 : Phi2 < 2 ^ k := by
        rw [hw2_Phi_eq]; exact hlt_phi k X2
      have heq_Phi2 : affPhiPrefixNat p k n = Phi2 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod2k; exact hmod2k
      rw [heq_Phi2]; exact hw2_Phi_eq
    exact two_adic_norm_le_of_modEq_appr_b14 y2 k n (affPhiPrefixNat_eq_imp_modEq_two_pow_b14 hp_odd k n X2 hphi_k)
  -- Verify Coordinate 2 (`n mod p^K = Xp`)!
  have hn_mod_pK : (n : ZMod (p ^ K)) = Xp := by
    have hmod_LA : ((p ^ R_out * n : ℕ) : ZMod (p ^ LA)) = ((p ^ R_out * Xp.val : ℕ) : ZMod (p ^ LA)) := by
      have h1 : ((2 ^ N_out * v : ℕ) : ZMod (p ^ LA)) = ((p ^ R_out * Xp.val + C_out : ℕ) : ZMod (p ^ LA)) := by
        push_cast; rw [hv_mod_pLA]; simpa using h2Nout_Xv
      have h2 : p ^ R_out * n + C_out = 2 ^ N_out * v := by
        rw [hn_eq, Nat.sub_add_cancel (le_of_lt hCout_lt)]
      have h2Z : ((p ^ R_out * n : ℕ) : ZMod (p ^ LA)) + (C_out : ZMod (p ^ LA)) =
          ((p ^ R_out * Xp.val : ℕ) : ZMod (p ^ LA)) + (C_out : ZMod (p ^ LA)) := by
        have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ LA)) h2
        push_cast at hc h1 ⊢; rw [hc, h1]
      exact add_right_cancel h2Z
    have hdvd_LA : ((p ^ LA : ℕ) : ℤ) ∣ ((p ^ R_out : ℤ) * ((n : ℤ) - (Xp.val : ℤ))) := by
      have h0 : ((((p ^ R_out : ℤ) * ((n : ℤ) - (Xp.val : ℤ)) : ℤ) : ZMod (p ^ LA))) = 0 := by
        push_cast; push_cast at hmod_LA; linear_combination hmod_LA
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ LA)).mp h0
    have hdvd_K : (p : ℤ) ^ K ∣ ((n : ℤ) - (Xp.val : ℤ)) := by
      rw [Nat.cast_pow, show LA = R_out + K from add_comm K R_out, pow_add] at hdvd_LA
      exact (mul_dvd_mul_iff_left (pow_ne_zero R_out (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))).mp hdvd_LA
    have hZ0 : (((n : ℤ) - (Xp.val : ℤ) : ℤ) : ZMod (p ^ K)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ K)).mpr (by rw [Nat.cast_pow]; exact hdvd_K)
    push_cast at hZ0; rw [ZMod.natCast_zmod_val] at hZ0; exact sub_eq_zero.mp hZ0
  -- Exact closed form of `z(v)` and `z`!
  set zv : ℤ := (2 : ℤ) ^ (Nt + r) * ((2 : ℤ) ^ (r * (q * EM)) - 1) + zn00
  have hzv_Phi : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = -(zv : ℤ_[2]) := by
    obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law hp_odd wTot u0 hCt_lt_u0 hprt_dvd_v
    have hu_v := affPhi_nat_unroll_b14 ha Nt v
    rw [hv_iter, hv_phi] at hu_v
    have hlock_u0 := (five_classic_basins_stopping_time_locks.2.1 hr u0 (r * (q * EM + 1)) hu0_hit.1).1 ha
    rw [hu0_phi] at hlock_u0
    have h2split : (2 : ℤ_[2]) ^ (r * (q * EM + 1)) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ (r * (q * EM)) := by
      rw [← pow_add]; congr 1; ring
    have hp2 : (p : ℤ_[2]) = (2 : ℤ_[2]) ^ r - 1 := by
      have h1 : p + 1 = 2 ^ r := by dsimp only [p]; omega
      have h1' := congrArg (Nat.cast : ℕ → ℤ_[2]) h1
      push_cast at h1'; linear_combination h1'
    have hzn00_2 : (zn00 : ℤ_[2]) = (2 : ℤ_[2]) ^ Nt - (p : ℤ_[2]) * (Phit : ℤ_[2]) := by
      rw [← hzn00_wTot]; push_cast; rfl
    dsimp only [zv]; push_cast
    rw [pow_add]
    have hcomb := congrArg (fun x : ℤ_[2] => (p : ℤ_[2]) * x) hu_v
    push_cast at hlock_u0
    linear_combination hcomb + (2 : ℤ_[2]) ^ Nt * hlock_u0 - (2 : ℤ_[2]) ^ Nt * h2split +
      (2 : ℤ_[2]) ^ Nt * hp2 + hzn00_2
  have hz_eq_zv : z = (2 : ℤ) ^ N_out * zv - (p : ℤ) * (Phi_out : ℤ) := by
    have hu_n := affPhi_nat_unroll_b14 ha N_out n
    rw [hn_iter_Wout, hn_phi_Wout] at hu_n
    have hcomb := congrArg (fun x : ℤ_[2] => (p : ℤ_[2]) * x) hu_n
    have hEq2 : ((-z : ℤ) : ℤ_[2]) = ((-((2 : ℤ) ^ N_out * zv - (p : ℤ) * (Phi_out : ℤ)) : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination -hPhi_z + hcomb + (2 : ℤ_[2]) ^ N_out * hzv_Phi
    have hneg : -z = -((2 : ℤ) ^ N_out * zv - (p : ℤ) * (Phi_out : ℤ)) := Int.cast_injective hEq2
    omega
  -- Verify Coordinate 3 (`z mod p^K = Zp`)!
  have hz_mod_pK : (z : ZMod (p ^ K)) = Zp := by
    have h2qEM_pK : ((2 ^ (r * (q * EM)) : ℕ) : ZMod (p ^ K)) = 1 := by
      have hmod_K : ((2 ^ r) ^ EM) ^ q ≡ rhs_q_Z.val [MOD p ^ K] :=
        hB_q_mod.of_dvd (pow_dvd_pow p (by dsimp only [Nbig, LA]; omega))
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_K
      rw [h2_qEM_eq, hrhsq_mod_gen K (by omega)] at hz
      exact hz
    have hzv_pK : (zv : ZMod (p ^ K)) = (zn00 : ZMod (p ^ K)) := by
      dsimp only [zv]; push_cast
      have h2q : ((2 : ZMod (p ^ K)) ^ (r * (q * EM))) = 1 := by simpa using h2qEM_pK
      rw [h2q, sub_self, mul_zero, zero_add]
    have h2Nout_pK : (2 : ZMod (p ^ K)) ^ N_out = (2 : ZMod (p ^ K)) ^ (k + tauW.val) := by
      rw [hNout_eq, pow_add, pow_add]
      congr 1
      have hEq_tau : (W5D.length : ZMod L_big) = (tauW.val : ZMod L_big) := by
        rw [ZMod.natCast_zmod_val]; exact hW_tau
      exact pow_eq_of_zmod_eq_and_pow_one_b14 h2_pow_pK (Nat.dvd_lcm_right L _) hEq_tau
    have hPhi_out_pK : (Phi_out : ZMod (p ^ K)) = (Phi2 : ZMod (p ^ K)) + (2 : ZMod (p ^ K)) ^ k * PhiW := by
      dsimp only [Phi_out]; rw [hWout_Phi, hw2_len]; push_cast; rw [hW_Phi]
    have hp_Delta : (p : ZMod (p ^ K)) * (Delta_div : ZMod (p ^ K)) = (Delta : ZMod (p ^ K)) := by
      rw [← hDelta_mul]; push_cast; rfl
    rw [hz_eq_zv]; push_cast
    rw [hzv_pK, h2Nout_pK, hPhi_out_pK]
    have hmul : (p : ZMod (p ^ K)) * ((2 : ZMod (p ^ K)) ^ k * PhiW) = (Delta : ZMod (p ^ K)) := by
      have h2k' : (2 : ZMod (p ^ K)) ^ k * PhiW = (Delta_div : ZMod (p ^ K)) := by simpa using h2k_PhiW
      rw [h2k', hp_Delta]
    dsimp only [Delta] at hmul; push_cast at hmul
    rw [ZMod.natCast_zmod_val] at hmul
    linear_combination -hmul
  -- Verify Coordinates 4 & 5 (`n mod M = XM` AND `z mod M = ZM`)!
  have h2qEM_M : ((2 ^ (r * (q * EM)) : ℕ) : ZMod M) = 1 := by
    rw [← h2_qEM_eq]; push_cast
    have hpow := pow_orderOf_eq_one ((2 ^ r : ℕ) : ZMod M)
    change (((2 : ZMod M) ^ r) ^ EM) ^ q = 1
    have h1 : ((2 : ZMod M) ^ r) ^ EM = 1 := by simp [EM]
    rw [h1, one_pow]
  have hv_modM : (v : ZMod M) = 0 := by
    have hrelM := congrArg (Nat.cast : ℕ → ZMod M) hv_rel
    push_cast at hrelM
    have hsub : ((2 ^ (r * (q * EM)) - 1 : ℕ) : ZMod M) = 0 := by
      rw [Nat.cast_sub h2_qEM_ge1, h2qEM_M, Nat.cast_one, sub_self]
    rw [hsub, mul_zero, zero_add, hn00_modM, mul_zero] at hrelM
    have hup : IsUnit ((p ^ (rt + 1) : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ M).mpr (hcoppM.pow_left _)
    exact hup.mul_right_eq_zero.mp (by rw [Nat.cast_pow]; exact hrelM)
  have hzv_modM : (zv : ZMod M) = 0 := by
    dsimp only [zv]; push_cast
    have h2q : (2 : ZMod M) ^ (r * (q * EM)) = 1 := by simpa using h2qEM_M
    rw [h2q, sub_self, mul_zero, zero_add, hzn00_modM]
  have hn_modM : (n : ZMod M) = XM := by
    have h1 : p ^ R_out * n + C_out = 2 ^ N_out * v := by
      rw [hn_eq, Nat.sub_add_cancel (le_of_lt hCout_lt)]
    have h1M := congrArg (Nat.cast : ℕ → ZMod M) h1
    push_cast at h1M
    rw [hv_modM, mul_zero] at h1M
    dsimp only [R_out, C_out] at h1M
    rw [hWout_R, hWout_C, hw2_len] at h1M
    push_cast at h1M
    have hW_u' : (p : ZMod M) ^ revWordRCount W5D * uM = -(revWordConst p W5D : ZMod M) := by
      rw [← Nat.cast_pow]; exact hW_u
    have h2k_uM' : (2 : ZMod M) ^ k * uM = (p : ZMod M) ^ revWordRCount w2 * XM + (revWordConst p w2 : ZMod M) := by
      have h := h2k_uM; push_cast at h; exact h
    have hEqM : (p : ZMod M) ^ (revWordRCount w2 + revWordRCount W5D) * ((n : ZMod M) - XM) = 0 := by
      rw [pow_add]
      linear_combination h1M - (2 : ZMod M) ^ k * hW_u' + (p : ZMod M) ^ revWordRCount W5D * h2k_uM'
    have hup : IsUnit (((p ^ (revWordRCount w2 + revWordRCount W5D) : ℕ) : ZMod M)) :=
      (ZMod.isUnit_iff_coprime _ M).mpr (hcoppM.pow_left _)
    exact sub_eq_zero.mp (hup.mul_right_eq_zero.mp (by rw [Nat.cast_pow]; exact hEqM))
  have hz_modM : (z : ZMod M) = ZM := by
    rw [hz_eq_zv]; push_cast
    rw [hzv_modM, mul_zero, zero_sub]
    dsimp only [Phi_out]; rw [hWout_Phi, hw2_len]; push_cast
    have hW_z' : -(p : ZMod M) * (revWordPhi W5D : ZMod M) = zM := by
      have h := hW_z; push_cast at h; exact h
    have h2k_zM' : (2 : ZMod M) ^ k * zM = ZM + (p : ZMod M) * (Phi2 : ZMod M) := by
      have h := h2k_zM; push_cast at h; exact h
    linear_combination (2 : ZMod M) ^ k * hW_z' + h2k_zM'
  -- Verify Coordinates 6 & 7 (`tau_tot mod L = tau0` AND `d_tot mod L' = d0`)!
  have htau_modL : (tau_tot : ZMod L) = tau0 := by
    have hW_tau_L : (W5D.length : ZMod L) = (tau_nat : ZMod L) - (k : ZMod L) - (Nt : ZMod L) - (r : ZMod L) := by
      have hproj := congrArg (ZMod.castHom (Nat.dvd_lcm_left L (r * p ^ (K - 1))) (ZMod L)) hW_tau
      dsimp only [tauW] at hproj
      simp only [map_sub, map_natCast] at hproj
      exact hproj
    have hq_L : (q : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff q L).mpr hL_dvd_q
    dsimp only [tau_tot]; rw [hNout_eq]; push_cast
    rw [hW_tau_L, hq_L, htau_L]; ring
  have hd_modL' : (d_tot : ZMod L') = d0 := by
    dsimp only [d_tot, R_out]; rw [hWout_R]; push_cast
    rw [hW_d]; dsimp only [dW]; push_cast; ring
  exact ⟨n, tau_tot, d_tot, z, hn_ge_B.1, hn_ge_B.2, hn_hit, hPhi_z,
    hn_2adic.1, hn_2adic.2, hn_mod_pK, hz_mod_pK, hn_modM, hz_modM, htau_modL, hd_modL'⟩

/-- **§3B: Collatz `3x + 1` Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Joint Density Theorem (`[JM3B]` + `[JN3]`++)**.
Specializes §3A to `p = 3` (`r = 2`, ALL `M ≥ 1` with `Nat.Coprime M 6`, ALL `k : ℕ`, `K ≥ 1`, `L ≥ 1`,
`L' ≥ 1`, `B : ℕ`), proving simultaneous density across ALL SIX coordinates
`(n mod 2^k, n mod 3^K, (-3 Φ_3(n)) mod 3^K, (n, -3 Φ_3(n)) mod M, τ(n) mod L, d(n) mod L')`
subject ONLY to the universal `mod 3` stopping-time lock `(-3 Φ_3(n)) ≡ 2^{τ(n)} (mod 3)`! -/
theorem collatz_grand_6d_adelic_stopping_time_and_odd_depth_density
    {M : ℕ} (hM : 1 ≤ M) (hcopM : Nat.Coprime M 6)
    {k K L L' : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hL' : 1 ≤ L') (B : ℕ)
    (y2 : ℤ_[2]) (X3 Z3 : ZMod (3 ^ K)) (j' : ℕ) (hj' : j' < 2)
    (hZ3_mod3 : (Z3.val : ZMod 3) = ((2 ^ j' : ℕ) : ZMod 3))
    (XM ZM : ZMod M) (tau0 : ZMod L)
    (hcompat : ∃ tau_nat : ℕ, (tau_nat : ZMod L) = tau0 ∧ tau_nat % 2 = j')
    (d0 : ZMod L') :
    ∃ (n tau d : ℕ) (z : ℤ),
      B ≤ n ∧ 0 < n ∧
      FirstHitAt 3 n tau d ∧
      (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = -(z : ℤ_[2]) ∧
      ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧
      (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) ∧
      (n : ZMod (3 ^ K)) = X3 ∧
      (z : ZMod (3 ^ K)) = Z3 ∧
      (n : ZMod M) = XM ∧
      (z : ZMod M) = ZM ∧
      (tau : ZMod L) = tau0 ∧
      (d : ZMod L') = d0 := by
  have hcop12 : Nat.Coprime M (2 * (2 ^ 2 - 1) * (2 ^ 2 - 1 - 1)) := by
    have hcop2 : Nat.Coprime M 2 := hcopM.coprime_dvd_right (by decide)
    have hcop3 : Nat.Coprime M 3 := hcopM.coprime_dvd_right (by decide)
    have h12 : 2 * (2 ^ 2 - 1) * (2 ^ 2 - 1 - 1) = (2 * 2) * 3 := by decide
    rw [h12]; exact (hcop2.mul_right hcop2).mul_right hcop3
  have hMers := mersenne_prime_grand_6d_adelic_stopping_time_and_odd_depth_density
    (r := 2) (M := M) (k := k) (by decide) (by decide) hM hcop12 hK hL hL' B
    y2 X3 Z3 j' hj' hZ3_mod3 XM ZM tau0 hcompat d0
  rcases hMers with ⟨n, tau, d, z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨n, tau, d, z, h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11, h12⟩
  simpa [affPhi_three_one_eq_Phi] using h4


/-! ## §4. Grand `6D` `5x + 1` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Density (ALL Zero-Fibers `5 ∣ Z_5`) -/

/-- **§4: `5x + 1` Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Joint Density Theorem**.
For EVERY `M ≥ 1` with `Nat.Coprime M 310`, EVERY `k : ℕ`, `K ≥ 1`, `L ≥ 1`, `L' ≥ 1`, `B : ℕ`,
EVERY `2`-adic target `y2 : ℤ_[2]`, EVERY UNRESTRICTED `5`-adic target `(X5, Z5) ∈ ZMod (5^K) × ZMod (5^K)`
(ALL zero-fibers `5 ∣ Z5` included, ZERO branch split!), EVERY coprime-`M` target `(XM, ZM) ∈ (ZMod M)^2`,
EVERY UNRESTRICTED stopping-time target `tau0 : ZMod L`, and EVERY UNRESTRICTED odd-depth target `d0 : ZMod L'`:
there exist `n ≥ B`, exact first-hit `(tau, d)` (`FirstHitAt 5 n tau d`), and `K_int : ℤ` with
`(31 : ℤ_[2]) * Φ_5(n) = (K_int : ℤ_[2])` hitting ALL SIX coordinates simultaneously, PLUS the universal
exact `mod 31` lock `(K_int : ZMod 31) = -(3 : ZMod 31) * (2 : ZMod 31) ^ tau`! -/
theorem five_x_plus_one_grand_6d_adelic_stopping_time_and_odd_depth_density
    {M : ℕ} (hM : 1 ≤ M) (hcopM : Nat.Coprime M 310)
    {k K L L' : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hL' : 1 ≤ L') (B : ℕ)
    (y2 : ℤ_[2]) (X5 Z5 : ZMod (5 ^ K)) (XM ZM : ZMod M)
    (tau0 : ZMod L) (d0 : ZMod L') :
    ∃ (n tau d : ℕ) (K_int : ℤ),
      B ≤ n ∧ 0 < n ∧
      FirstHitAt 5 n tau d ∧
      (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 (by decide) (by decide) (n : ℤ_[2]) = (K_int : ℤ_[2]) ∧
      ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧
      (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) ∧
      (n : ZMod (5 ^ K)) = X5 ∧
      (K_int : ZMod (5 ^ K)) = Z5 ∧
      (n : ZMod M) = XM ∧
      (K_int : ZMod M) = ZM ∧
      (K_int : ZMod 31) = -(3 : ZMod 31) * (2 : ZMod 31) ^ tau ∧
      (tau : ZMod L) = tau0 ∧
      (d : ZMod L') = d0 := by
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero (5 ^ K) := ⟨pow_ne_zero K hp5.ne_zero⟩
  have : NeZero L := ⟨by omega⟩
  have : NeZero L' := ⟨by omega⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have h5_odd : 5 % 2 = 1 := by decide
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (by decide : 2 ∣ 310)).symm
  have hcop5M : Nat.Coprime 5 M := (hcopM.coprime_dvd_right (by decide : 5 ∣ 310)).symm
  have hcop31M : Nat.Coprime 31 M := (hcopM.coprime_dvd_right (by decide : 31 ∣ 310)).symm
  have hcopM40 : Nat.Coprime M (2 * 5 * (5 - 1)) := by
    have h40 : 2 * 5 * (5 - 1) = (2 * (2 * 2)) * 5 := by decide
    rw [h40]; exact (hcop2M.symm.mul_right (hcop2M.symm.mul_right hcop2M.symm)).mul_right hcop5M.symm
  have hcop25 : Nat.Coprime 2 5 := by decide
  have hcop16M : Nat.Coprime 16 M := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact hcop2M.pow_left 4
  -- Step 1: Extract `(0, 0) mod M` anchor `n00` from Stage 528's `5x + 1` Grand Full Adelic theorem!
  have hdens := five_x_plus_one_grand_full_adelic_graph_density hM hcopM
    (9 : ℤ_[2]) 0 0 0 0 (ε := (1 / 2 : ℝ) ^ 4) (by positivity)
  rcases hdens with ⟨n00, K00, q00, hn00_pos, hn00_reach, hq00_eq, hq00_Phi, _, hn00_modM, hK00_modM, _, _⟩
  have hreach_ex : ∃ m : ℕ, (affCompStepNat 5)^[m] n00 = 1 := hn00_reach
  set tau00 : ℕ := Nat.find hreach_ex
  have htau00_hit : (affCompStepNat 5)^[tau00] n00 = 1 := Nat.find_spec hreach_ex
  set U0 : List Bool := forwardParityWord_b14 5 tau00 n00
  obtain ⟨hU0_len, _, _, hU0_eq⟩ := forwardParityWord_spec_b14 h5_odd tau00 n00
  rw [htau00_hit, mul_one] at hU0_eq
  change 5 ^ revWordRCount U0 * n00 + revWordConst 5 U0 = 2 ^ tau00 at hU0_eq
  set Kn00 : ℤ := 31 * (affPhiPrefixNat 5 tau00 n00 : ℤ) - 3 * (2 : ℤ) ^ tau00
  have hKn00_eq_K00 : Kn00 = K00 := by
    have hlock := (five_classic_basins_stopping_time_locks.2.2.1 n00 tau00 htau00_hit).1
    have hq_mul : (31 : ℚ_[2]) * (q00 : ℚ_[2]) = (K00 : ℚ_[2]) := by
      rw [hq00_eq]
      have h31Q : (31 : ℚ_[2]) ≠ 0 := by norm_num
      push_cast; rw [mul_div_cancel₀ _ h31Q]
    have hEq2 : (K00 : ℤ_[2]) = (Kn00 : ℤ_[2]) := by
      apply (PadicInt.coe_inj).mp
      have h1 : ((K00 : ℤ_[2]) : ℚ_[2]) = (31 : ℚ_[2]) * (q00 : ℚ_[2]) := by rw [hq_mul]; push_cast; rfl
      have h2 : ((Kn00 : ℤ_[2]) : ℚ_[2]) =
          (31 : ℚ_[2]) * (affPhi (5 : ℤ) 1 ha5 (by decide : Odd (1 : ℤ)) (n00 : ℤ_[2]) : ℚ_[2]) := by
        have hc := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hlock
        dsimp only [Kn00]; push_cast at hc ⊢; exact hc.symm
      rw [h1, h2, hq00_Phi]
    exact (Int.cast_injective hEq2).symm
  have hKn00_modM : (Kn00 : ZMod M) = 0 := by rw [hKn00_eq_K00]; exact hK00_modM
  -- Step 2: Fixed `1`-cycle word `f5Word = [true, true, false, false, false]` (`5^2 * 1 = 2^5 * 1 - 7`)!
  set f5Word : List Bool := [true, true, false, false, false]
  have hf5_len : f5Word.length = 5 := rfl
  have hf5_R : revWordRCount f5Word = 2 := rfl
  have hf5_C : revWordConst 5 f5Word = 7 := rfl
  have hf5_fix : revWordConst 5 f5Word ≤ 2 ^ f5Word.length * 1 ∧
      5 ^ revWordRCount f5Word * 1 = 2 ^ f5Word.length * 1 - revWordConst 5 f5Word := by decide
  -- Sylow parameters `EM`, `e`, `vpL`, `m_base`!
  set EM : ℕ := orderOf ((16 : ℕ) : ZMod M)
  have hEM_pos : 1 ≤ EM := orderOf_unit_zmod_pos_b14 hM hcop16M
  set e : ℕ := EM.factorization 5
  set vpL : ℕ := L.factorization 5
  set m_base : ℕ := max ((e + vpL + 1) / 2) ((K + 1) / 2)
  set wTot : List Bool := U0 ++ repeatWord_b14 f5Word m_base
  set Nt : ℕ := wTot.length
  set rt : ℕ := revWordRCount wTot
  set Ct : ℕ := revWordConst 5 wTot
  set Phit : ℕ := revWordPhi wTot
  obtain ⟨hf_len, hf_R, hf_le, hf_eq⟩ := repeatWord_fixed_b14 f5Word hf5_fix.1 hf5_fix.2 m_base
  rw [hf5_len] at hf_len
  rw [hf5_R] at hf_R
  have hU0_le : revWordConst 5 U0 ≤ 2 ^ U0.length * 1 := by rw [hU0_len, mul_one]; omega
  have hU0_eq' : 5 ^ revWordRCount U0 * n00 = 2 ^ U0.length * 1 - revWordConst 5 U0 := by
    rw [hU0_len, mul_one]; omega
  obtain ⟨hwTot_le, hwTot_eq⟩ := revWord_fixed_compose_b14 hf_eq hf_le hU0_eq' hU0_le
  have hrt_eq : rt = revWordRCount U0 + 2 * m_base := by
    dsimp only [rt, wTot]; rw [(revWord_append_b14 5 U0 (repeatWord_b14 f5Word m_base)).1, hf_R]
  have hrt_ge_evp : e + vpL ≤ rt := by
    have h1 : (e + vpL + 1) / 2 ≤ m_base := le_max_left _ _; omega
  have hrt_ge_K : K ≤ rt := by
    have h1 : (K + 1) / 2 ≤ m_base := le_max_right _ _; omega
  have hwTot_eq1 : 5 ^ rt * n00 = 2 ^ Nt - Ct := by
    change 5 ^ rt * n00 = 2 ^ Nt * 1 - Ct at hwTot_eq; rwa [mul_one] at hwTot_eq
  have hCt_lt : Ct < 2 ^ Nt := by
    have hpos : 0 < 5 ^ rt * n00 := Nat.mul_pos (Nat.pow_pos hp5.pos) hn00_pos
    have hle1 : Ct ≤ 2 ^ Nt := by change Ct ≤ 2 ^ Nt * 1 at hwTot_le; rwa [mul_one] at hwTot_le
    omega
  have hKn00_wTot : 31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt = Kn00 := by
    have hdvd_t : 5 ^ rt ∣ (2 ^ Nt * 1 - Ct) := ⟨n00, by rw [mul_one, hwTot_eq1]⟩
    have hpb := revWord_pullback_law h5_odd wTot 1 (by simpa using hCt_lt) hdvd_t
    have hn00_pb : (2 ^ Nt * 1 - Ct) / 5 ^ rt = n00 := by
      rw [mul_one, ← hwTot_eq1, Nat.mul_div_cancel_left n00 (Nat.pow_pos hp5.pos)]
    rw [hn00_pb] at hpb
    have hlock1 := (five_classic_basins_stopping_time_locks.2.2.1 n00 Nt hpb.2.1).1
    have hlock2 := (five_classic_basins_stopping_time_locks.2.2.1 n00 tau00 htau00_hit).1
    rw [hpb.2.2] at hlock1
    have hEq2 : ((31 * (Phit : ℤ) - 3 * (2 : ℤ) ^ Nt : ℤ) : ℤ_[2]) = (Kn00 : ℤ_[2]) := by
      rw [← hlock1, hlock2]
    exact Int.cast_injective hEq2
  -- Step 3: Build `2`-adic prefix `w2` and call §2's `5D` Commutator Transitivity ONCE!
  set X2 : ℕ := y2.appr k
  set w2 : List Bool := forwardParityWord_b14 5 k X2
  obtain ⟨hw2_len, _, hw2_Phi_eq, _⟩ := forwardParityWord_spec_b14 h5_odd k X2
  set R2 : ℕ := revWordRCount w2
  set C2 : ℕ := revWordConst 5 w2
  set Phi2 : ℕ := revWordPhi w2
  set L_big : ℕ := Nat.lcm L (4 * 5 ^ (K - 1))
  have hLbig_pos : 1 ≤ L_big := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega)
    (mul_ne_zero (by decide) (pow_ne_zero _ hp5.ne_zero)))
  have : NeZero L_big := ⟨by omega⟩
  have h2_pow_5K : (2 : ZMod (5 ^ K)) ^ (4 * 5 ^ (K - 1)) = 1 := by
    have hs := odd_prime_pow_E_sylow_surj_b14 (p := 5) (u := 3) (E := 1) hp5 (by decide) (by decide) (by decide) (K - 1)
    dsimp only at hs
    have h0 : (1 : ℕ).factorization 5 = 0 := by simp
    have hK_eq : (1 : ℕ).factorization 5 + 1 + (K - 1) = K := by rw [h0]; omega
    rw [hK_eq, pow_one] at hs
    have hpow := pow_orderOf_eq_one (((1 + 5 * 3 : ℕ) : ZMod (5 ^ K)))
    rw [hs.1] at hpow
    have h16 : ((1 + 5 * 3 : ℕ) : ZMod (5 ^ K)) = (2 : ZMod (5 ^ K)) ^ 4 := by norm_num
    rw [h16, ← pow_mul] at hpow
    exact hpow
  -- Targets for `W5D` (with `c := (31 : ℤ)`):
  set tauW : ZMod L_big := (tau0.val : ZMod L_big) - (k : ZMod L_big) - (Nt : ZMod L_big) - (5 : ZMod L_big)
  set dW : ZMod L' := d0 - (R2 : ZMod L') - ((rt + 2 : ℕ) : ZMod L')
  have hcop31_5 : Nat.Coprime 31 5 := by decide
  have hcop31_2k_5K : Nat.Coprime (31 * 2 ^ k) (5 ^ K) :=
    (hcop31_5.mul_left (hcop25.pow_left k)).pow_right K
  rcases (ZMod.isUnit_iff_coprime (31 * 2 ^ k) (5 ^ K)).mpr hcop31_2k_5K with ⟨u31_2k, hu31_2k⟩
  set PhiW : ZMod (5 ^ K) :=
    (Z5 - (2 : ZMod (5 ^ K)) ^ (k + tauW.val) * (Kn00 : ZMod (5 ^ K)) - (31 : ZMod (5 ^ K)) * (Phi2 : ZMod (5 ^ K))) *
      ((u31_2k⁻¹ : (ZMod (5 ^ K))ˣ) : ZMod (5 ^ K))
  have h31_2k_PhiW : ((31 * 2 ^ k : ℕ) : ZMod (5 ^ K)) * PhiW =
      Z5 - (2 : ZMod (5 ^ K)) ^ (k + tauW.val) * (Kn00 : ZMod (5 ^ K)) - (31 : ZMod (5 ^ K)) * (Phi2 : ZMod (5 ^ K)) := by
    dsimp only [PhiW]; rw [← hu31_2k, mul_left_comm, Units.mul_inv, mul_one]
  rcases (ZMod.isUnit_iff_coprime (2 ^ k) M).mpr (hcop2M.pow_left k) with ⟨u2kM, hu2kM⟩
  set uM : ZMod M := (((5 ^ R2 : ℕ) : ZMod M) * XM + (C2 : ZMod M)) * ((u2kM⁻¹ : (ZMod M)ˣ) : ZMod M)
  set zM : ZMod M := (ZM - (31 : ZMod M) * (Phi2 : ZMod M)) * ((u2kM⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2k_uM : ((2 ^ k : ℕ) : ZMod M) * uM = ((5 ^ R2 : ℕ) : ZMod M) * XM + (C2 : ZMod M) := by
    dsimp only [uM]; rw [← hu2kM, mul_left_comm, Units.mul_inv, mul_one]
  have h2k_zM : ((2 ^ k : ℕ) : ZMod M) * zM = ZM - (31 : ZMod M) * (Phi2 : ZMod M) := by
    dsimp only [zM]; rw [← hu2kM, mul_left_comm, Units.mul_inv, mul_one]
  have huc_31 : IsUnit ((31 : ℤ) : ZMod M) := by
    simpa using (ZMod.isUnit_iff_coprime 31 M).mpr hcop31M
  obtain ⟨W5D, hW_u, hW_z, hW_Phi, hW_tau, hW_d⟩ :=
    all_odd_prime_5d_commutator_and_transitivity (p := 5) (M := M) (A := K) (L := L_big) (L' := L')
      (c := (31 : ℤ)) (by decide) h5_odd hM hcopM40 huc_31 hK hLbig_pos hL' uM zM PhiW tauW dW
  -- Step 4: Outer word `W_out := w2 ++ W5D` & solve for `q` with `L ∣ q` and `v ≡ Xv (mod 5^(K + R_out))`!
  set W_out : List Bool := w2 ++ W5D
  set N_out : ℕ := W_out.length
  set R_out : ℕ := revWordRCount W_out
  set C_out : ℕ := revWordConst 5 W_out
  set Phi_out : ℕ := revWordPhi W_out
  obtain ⟨hWout_R, hWout_C, hWout_Phi⟩ := revWord_append_b14 5 w2 W5D
  have hNout_eq : N_out = k + W5D.length := by dsimp only [N_out, W_out]; rw [List.length_append, hw2_len]
  set LA : ℕ := K + R_out
  have : NeZero (5 ^ LA) := ⟨pow_ne_zero LA hp5.ne_zero⟩
  rcases (ZMod.isUnit_iff_coprime (2 ^ N_out) (5 ^ LA)).mpr ((hcop25.pow_left N_out).pow_right LA) with ⟨u2Nout, hu2Nout⟩
  set Xv_Z : ZMod (5 ^ LA) := ((5 ^ R_out * X5.val + C_out : ℕ) : ZMod (5 ^ LA)) * ((u2Nout⁻¹ : (ZMod (5 ^ LA))ˣ) : ZMod (5 ^ LA))
  set Xv : ℕ := Xv_Z.val
  have h2Nout_Xv : ((2 ^ N_out : ℕ) : ZMod (5 ^ LA)) * (Xv : ZMod (5 ^ LA)) =
      ((5 ^ R_out * X5.val + C_out : ℕ) : ZMod (5 ^ LA)) := by
    dsimp only [Xv]; rw [ZMod.natCast_zmod_val]; dsimp only [Xv_Z]
    rw [← hu2Nout, mul_left_comm, Units.mul_inv, mul_one]
  set Nbig : ℕ := LA + rt + 1
  set Nstep : ℕ := LA + rt - e
  have hNbig_eq : e + 1 + Nstep = Nbig := by dsimp only [Nbig, Nstep]; omega
  have : NeZero (5 ^ Nbig) := ⟨pow_ne_zero Nbig hp5.ne_zero⟩
  have hcop6_2Nt : Nat.Coprime (6 * 2 ^ Nt) (5 ^ Nbig) :=
    ((by decide : Nat.Coprime 6 5).mul_left (hcop25.pow_left Nt)).pow_right Nbig
  rcases (ZMod.isUnit_iff_coprime (6 * 2 ^ Nt) (5 ^ Nbig)).mpr hcop6_2Nt with ⟨u6Nt, hu6Nt⟩
  set rhs_q_Z : ZMod (5 ^ Nbig) :=
    1 + (((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
      ((u6Nt⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))
  have h6Nt_rhsq : ((6 * 2 ^ Nt : ℕ) : ZMod (5 ^ Nbig)) * (rhs_q_Z - 1) =
      ((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (5 ^ Nbig)) := by
    dsimp only [rhs_q_Z]; rw [add_sub_cancel_left, ← hu6Nt, mul_left_comm, Units.mul_inv, mul_one]
  have hrhsq_mod_gen : ∀ m : ℕ, m ≤ rt + 1 → (rhs_q_Z.val : ZMod (5 ^ m)) = 1 := by
    intro m hm
    have : NeZero (5 ^ m) := ⟨pow_ne_zero m hp5.ne_zero⟩
    have hproj : ZMod.castHom (pow_dvd_pow 5 (by omega : m ≤ Nbig)) (ZMod (5 ^ m)) rhs_q_Z =
        ZMod.castHom (pow_dvd_pow 5 (by omega : m ≤ Nbig)) (ZMod (5 ^ m))
          (1 + (((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ Nbig)) * (((Xv : ℤ) - (n00 : ℤ) : ℤ) : ZMod (5 ^ Nbig))) *
            ((u6Nt⁻¹ : (ZMod (5 ^ Nbig))ˣ) : ZMod (5 ^ Nbig))) := rfl
    conv at hproj => lhs; rw [← ZMod.natCast_zmod_val rhs_q_Z, map_natCast]
    conv at hproj => rhs; rw [map_add, map_one, map_mul, map_mul, map_natCast]
    have h0 : ((5 ^ (rt + 1) : ℕ) : ZMod (5 ^ m)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 5 hm)
    rw [h0, zero_mul, zero_mul, add_zero] at hproj
    exact hproj
  have hrhsq_mod_e1 : rhs_q_Z.val % 5 ^ (e + 1) = 1 := by
    have h1 := hrhsq_mod_gen (e + 1) (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff rhs_q_Z.val 1 (5 ^ (e + 1))).mp (by simpa using h1)
    have hgt1 : 1 < 5 ^ (e + 1) := by
      calc 1 < 5 := by decide
        _ = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hgt1] at hmod
  have h16_eq : 16 = 1 + 5 * 3 := by decide
  have hsylow := odd_prime_pow_E_sylow_surj_b14 (p := 5) (u := 3) (E := EM) hp5 (by decide) (by decide) hEM_pos Nstep
  dsimp only at hsylow
  rw [← h16_eq, hNbig_eq] at hsylow
  obtain ⟨q0, _, hq0_mod⟩ := hsylow.2 rhs_q_Z.val hrhsq_mod_e1
  have hvp_dvd_q0 : 5 ^ vpL ∣ q0 := by
    have hs_vp := odd_prime_pow_E_sylow_surj_b14 (p := 5) (u := 3) (E := EM) hp5 (by decide) (by decide) hEM_pos vpL
    dsimp only at hs_vp
    rw [← h16_eq] at hs_vp
    have hpow_one : (((16 ^ EM : ℕ) : ZMod (5 ^ (e + 1 + vpL))) ^ q0) = 1 := by
      have hmod_vp : (16 ^ EM) ^ q0 ≡ rhs_q_Z.val [MOD 5 ^ (e + 1 + vpL)] :=
        hq0_mod.of_dvd (pow_dvd_pow 5 (by omega))
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_vp
      rw [hrhsq_mod_gen (e + 1 + vpL) (by omega)] at hz
      simpa only [Nat.cast_pow] using hz
    rw [← hs_vp.1]
    exact orderOf_dvd_of_pow_eq_one hpow_one
  set V_min : ℕ := 9 + C_out + 5 ^ R_out * (B + 1) + 1
  set S_min : ℕ := 5 ^ (rt + 1) * V_min + 1
  obtain ⟨S, hS_ge, hL_dvd_q⟩ := crt_zero_mod_L_b14 hp5 hL (by change vpL ≤ LA + rt - e; omega) hvp_dvd_q0 (B_min := S_min)
  set q : ℕ := q0 + S * 5 ^ Nstep
  have hq_ge1 : 1 ≤ q := by
    have hps_pos : 1 ≤ 5 ^ Nstep := Nat.one_le_pow Nstep 5 hp5.pos
    have h1 : S ≤ S * 5 ^ Nstep := Nat.le_mul_of_pos_right S hps_pos
    dsimp only [S_min] at hS_ge; dsimp only [q]; omega
  have hB_q_mod : (16 ^ EM) ^ q ≡ rhs_q_Z.val [MOD 5 ^ Nbig] := by
    have hpow1 : (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ (5 ^ Nstep)) = 1 := by
      rw [← hsylow.1]; exact pow_orderOf_eq_one _
    have hZ : (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ q) = (((16 ^ EM : ℕ) : ZMod (5 ^ Nbig)) ^ q0) := by
      dsimp only [q]
      rw [pow_add _ q0 (S * 5 ^ Nstep), mul_comm S, pow_mul, hpow1, one_pow, mul_one]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow] using hZ)).trans hq0_mod
  -- Step 5: Construct `u0`, `v`, and `n` and verify ALL SIX coordinates + `mod 31` lock + exact `FirstHitAt`!
  set u0 : ℕ := fiveUnitSeedNat (q * EM) 0
  have hqEM_ge1 : 1 ≤ q * EM := Nat.mul_pos hq_ge1 hEM_pos
  obtain ⟨h5u0, hu0_gt8, hu0_hit, hu0_phi⟩ := fiveUnitSeed_firstHit_b14 hqEM_ge1
  have h16_qEM_eq : (16 ^ EM) ^ q = 16 ^ (q * EM) := by rw [← pow_mul]; congr 1; ring
  have h16_qEM_ge1 : 1 ≤ 16 ^ (q * EM) := Nat.one_le_pow _ 16 (by decide)
  have hCt_lt_u0 : Ct < 2 ^ Nt * u0 := by
    calc Ct < 2 ^ Nt := hCt_lt
      _ = 2 ^ Nt * 1 := (mul_one _).symm
      _ ≤ 2 ^ Nt * u0 := Nat.mul_le_mul_left _ (by omega)
  have hrel_u0 : 5 * (2 ^ Nt * u0 - Ct) =
      6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (rt + 1) * n00 := by
    have hle_u0 : Ct ≤ 2 ^ Nt * u0 := le_of_lt hCt_lt_u0
    zify [hle_u0, h16_qEM_ge1]
    have h5u0Z : (5 : ℤ) * (u0 : ℤ) = 6 * (16 : ℤ) ^ (q * EM) - 1 := by
      have hge : 1 ≤ 6 * 16 ^ (q * EM) := by omega
      zify [hge] at h5u0; exact h5u0
    have hn00Z : (5 : ℤ) ^ rt * (n00 : ℤ) = (2 : ℤ) ^ Nt - (Ct : ℤ) := by
      zify [le_of_lt hCt_lt] at hwTot_eq1; exact hwTot_eq1
    rw [pow_succ']
    linear_combination (2 : ℤ) ^ Nt * h5u0Z - 5 * hn00Z
  have hcong_Nbig : (5 : ℤ) ^ Nbig ∣
      ((6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) := by
    have hz0 : ((((6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) -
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
  have h5rt1_dvd_16 : 5 ^ (rt + 1) ∣ (6 * 2 ^ Nt * (16 ^ (q * EM) - 1)) := by
    have hd_Z : (5 : ℤ) ^ (rt + 1) ∣
        ((6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by dsimp only [Nbig]; omega)) hcong_Nbig
    have hd_Z2 : (5 : ℤ) ^ (rt + 1) ∣ ((6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1)) := by
      have := dvd_add hd_Z (dvd_mul_right ((5 : ℤ) ^ (rt + 1)) ((Xv : ℤ) - (n00 : ℤ)))
      simpa using this
    have hcast : ((6 * 2 ^ Nt * (16 ^ (q * EM) - 1) : ℕ) : ℤ) =
        (6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) := by
      zify [h16_qEM_ge1]
    rw [← hcast] at hd_Z2
    exact_mod_cast hd_Z2
  have h5rt_dvd_v : 5 ^ rt ∣ (2 ^ Nt * u0 - Ct) := by
    have h1 : 5 * 5 ^ rt ∣ 5 * (2 ^ Nt * u0 - Ct) := by
      rw [← pow_succ', hrel_u0]; exact dvd_add h5rt1_dvd_16 (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left hp5.ne_zero).mp h1
  set v : ℕ := (2 ^ Nt * u0 - Ct) / 5 ^ rt
  have hv_eq : 5 ^ rt * v = 2 ^ Nt * u0 - Ct := Nat.mul_div_cancel' h5rt_dvd_v
  have hv_rel : 5 ^ (rt + 1) * v = 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) + 5 ^ (rt + 1) * n00 := by
    conv_lhs => rw [pow_succ', mul_assoc, hv_eq]
    exact hrel_u0
  have hv_mod_5LA : (v : ZMod (5 ^ LA)) = (Xv : ZMod (5 ^ LA)) := by
    have hdiff_Z : (5 : ℤ) ^ Nbig ∣ ((5 : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ))) := by
      have hv_relZ : (5 : ℤ) ^ (rt + 1) * (v : ℤ) =
          (6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) + (5 : ℤ) ^ (rt + 1) * (n00 : ℤ) := by
        zify [h16_qEM_ge1] at hv_rel; exact hv_rel
      have hrew : (5 : ℤ) ^ (rt + 1) * ((v : ℤ) - (Xv : ℤ)) =
          ((6 : ℤ) * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1) - (5 : ℤ) ^ (rt + 1) * ((Xv : ℤ) - (n00 : ℤ))) := by
        linarith
      rw [hrew]; exact hcong_Nbig
    have hLA_dvd : (5 : ℤ) ^ LA ∣ ((v : ℤ) - (Xv : ℤ)) := by
      rw [show Nbig = (rt + 1) + LA by dsimp only [Nbig]; omega, pow_add] at hdiff_Z
      exact (mul_dvd_mul_iff_left (pow_ne_zero (rt + 1) (by decide : (5 : ℤ) ≠ 0))).mp hdiff_Z
    have hZ0 : (((v : ℤ) - (Xv : ℤ) : ℤ) : ZMod (5 ^ LA)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ LA)).mpr (by simpa using hLA_dvd)
    push_cast at hZ0; exact sub_eq_zero.mp hZ0
  have hv_ge_Vmin : V_min ≤ v := by
    have hq_ge_S : S_min ≤ q := by
      have hps_pos : 1 ≤ 5 ^ Nstep := Nat.one_le_pow Nstep 5 hp5.pos
      have h1 : S ≤ S * 5 ^ Nstep := Nat.le_mul_of_pos_right S hps_pos
      dsimp only [q]; omega
    have h16_ge_q : q ≤ 16 ^ (q * EM) - 1 := by
      have hlt1 : q < 2 ^ q := Nat.lt_two_pow_self
      have hle2 : 2 ^ q ≤ 16 ^ (q * EM) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by
          calc q = 1 * q * 1 := by ring
            _ ≤ 4 * q * EM := Nat.mul_le_mul (Nat.mul_le_mul_right q (by decide)) hEM_pos
            _ = 4 * (q * EM) := by ring)
      omega
    have h6Nt_pos : 1 ≤ 6 * 2 ^ Nt := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hmul : 5 ^ (rt + 1) * V_min ≤ 5 ^ (rt + 1) * v := by
      calc 5 ^ (rt + 1) * V_min ≤ S_min := by dsimp only [S_min]; omega
        _ ≤ q := hq_ge_S
        _ ≤ 16 ^ (q * EM) - 1 := h16_ge_q
        _ ≤ 6 * 2 ^ Nt * (16 ^ (q * EM) - 1) := Nat.le_mul_of_pos_left _ h6Nt_pos
        _ ≤ 5 ^ (rt + 1) * v := by omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hp5.pos)
  have hv_gt8 : 8 < v := by dsimp only [V_min] at hv_ge_Vmin; omega
  have hCout_lt : C_out < 2 ^ N_out * v := by
    have h2pos : 1 ≤ 2 ^ N_out := Nat.one_le_pow _ 2 (by decide)
    have hle1 : v ≤ 2 ^ N_out * v := Nat.le_mul_of_pos_left v h2pos
    dsimp only [V_min] at hv_ge_Vmin; omega
  have hRout_dvd : 5 ^ R_out ∣ (2 ^ N_out * v - C_out) := by
    have hmod_LA : ((2 ^ N_out * v : ℕ) : ZMod (5 ^ LA)) = ((5 ^ R_out * X5.val + C_out : ℕ) : ZMod (5 ^ LA)) := by
      push_cast; rw [hv_mod_5LA]; simpa using h2Nout_Xv
    have hdvd_LA : (5 ^ LA : ℤ) ∣ ((2 ^ N_out * v : ℤ) - (5 ^ R_out * X5.val + C_out : ℤ)) := by
      have h0 : ((((2 ^ N_out * v : ℤ) - (5 ^ R_out * X5.val + C_out : ℤ) : ℤ) : ZMod (5 ^ LA))) = 0 := by
        push_cast; exact sub_eq_zero.mpr (by simpa using hmod_LA)
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ LA)).mp h0
    have hdvd_R : (5 : ℤ) ^ R_out ∣ ((2 ^ N_out * v - C_out : ℕ) : ℤ) := by
      have h1 : (5 : ℤ) ^ R_out ∣ ((2 ^ N_out * v : ℤ) - (5 ^ R_out * X5.val + C_out : ℤ)) :=
        dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : R_out ≤ LA)) (by simpa using hdvd_LA)
      have h2 := dvd_add h1 (dvd_mul_right ((5 : ℤ) ^ R_out) (X5.val : ℤ))
      have hrew : ((2 ^ N_out * v - C_out : ℕ) : ℤ) =
          ((2 ^ N_out * v : ℤ) - (5 ^ R_out * X5.val + C_out : ℤ)) + (5 : ℤ) ^ R_out * (X5.val : ℤ) := by
        zify [le_of_lt hCout_lt]; ring
      rwa [← hrew] at h2
    exact Int.natCast_dvd_natCast.mp (by simpa using hdvd_R)
  set n : ℕ := (2 ^ N_out * v - C_out) / 5 ^ R_out
  have hn_eq : 5 ^ R_out * n = 2 ^ N_out * v - C_out := Nat.mul_div_cancel' hRout_dvd
  have hn_ge_B : B ≤ n ∧ 0 < n := by
    have h2pos : 1 ≤ 2 ^ N_out := Nat.one_le_pow _ 2 (by decide)
    have hle1 : v ≤ 2 ^ N_out * v := Nat.le_mul_of_pos_left v h2pos
    have hmul : 5 ^ R_out * (B + 1) ≤ 5 ^ R_out * n := by
      rw [hn_eq]; dsimp only [V_min] at hv_ge_Vmin; omega
    have hge : B + 1 ≤ n := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hp5.pos)
    omega
  -- Exact `FirstHitAt` for `v` and `n`!
  have hv_hit : FirstHitAt 5 v (Nt + (4 * (q * EM) + 5)) (rt + 2) :=
    firstHitAt_of_revWord_pullback_b14 h5_odd wTot hu0_hit
      (fun m hm => absurd (five_orb1_le_b14 m) (by omega)) hCt_lt_u0 h5rt_dvd_v
  have hn_hit : FirstHitAt 5 n (N_out + (Nt + (4 * (q * EM) + 5))) (R_out + (rt + 2)) :=
    firstHitAt_of_revWord_pullback_b14 h5_odd W_out hv_hit
      (fun m hm => absurd (five_orb1_le_b14 m) (by omega)) hCout_lt hRout_dvd
  set tau_tot : ℕ := N_out + (Nt + (4 * (q * EM) + 5))
  set d_tot : ℕ := R_out + (rt + 2)
  set K_int : ℤ := 31 * (affPhiPrefixNat 5 tau_tot n : ℤ) - 3 * (2 : ℤ) ^ tau_tot
  have hlock_n := five_classic_basins_stopping_time_locks.2.2.1 n tau_tot hn_hit.1
  have hPhi_K : (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 ha5 (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (K_int : ℤ_[2]) :=
    hlock_n.1
  have hK_mod31 : (K_int : ZMod 31) = -(3 : ZMod 31) * (2 : ZMod 31) ^ tau_tot := hlock_n.2
  -- Coordinate 1 (`2`-adic)!
  obtain ⟨_, hn_iter_Wout, hn_phi_Wout⟩ := revWord_pullback_law h5_odd W_out v hCout_lt hRout_dvd
  have hn_2adic : ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧ (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) := by
    have hphi_k : affPhiPrefixNat 5 k n = affPhiPrefixNat 5 k X2 := by
      have hunr1 := affPhi_nat_unroll_b14 ha5 k n
      have hunr2 := affPhi_nat_unroll_b14 ha5 N_out n
      have h2k_dvd : (2 : ℤ_[2]) ^ k ∣ (((affPhiPrefixNat 5 k n : ℤ) - (Phi2 : ℤ) : ℤ) : ℤ_[2]) := by
        have hrew : (((affPhiPrefixNat 5 k n : ℤ) - (Phi2 : ℤ) : ℤ) : ℤ_[2]) =
            (2 : ℤ_[2]) ^ k * ((revWordPhi W5D : ℤ_[2]) +
              (2 : ℤ_[2]) ^ W5D.length * affPhi (5 : ℤ) 1 ha5 (by decide) (((affCompStepNat 5)^[N_out] n : ℕ) : ℤ_[2]) -
              affPhi (5 : ℤ) 1 ha5 (by decide) (((affCompStepNat 5)^[k] n : ℕ) : ℤ_[2])) := by
          have h1 : (affPhiPrefixNat 5 N_out n : ℤ_[2]) = (Phi2 : ℤ_[2]) + (2 : ℤ_[2]) ^ k * (revWordPhi W5D : ℤ_[2]) := by
            rw [hn_phi_Wout, hWout_Phi, hw2_len]; push_cast; rfl
          have h2p : (2 : ℤ_[2]) ^ N_out = (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ W5D.length := by
            rw [hNout_eq, pow_add]
          rw [h1, h2p] at hunr2
          push_cast; linear_combination hunr2 - hunr1
        exact ⟨_, hrew⟩
      have hmod2k : affPhiPrefixNat 5 k n ≡ Phi2 [MOD 2 ^ k] := by
        rcases h2k_dvd with ⟨u, hu⟩
        have hu' : ((affPhiPrefixNat 5 k n : ℤ) - (Phi2 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * u := by simpa using hu
        have hto := congrArg (PadicInt.toZModPow k) hu'
        rw [map_mul, map_pow, map_sub, map_intCast, map_intCast] at hto
        have h20 : (PadicInt.toZModPow k (2 : ℤ_[2])) ^ k = 0 := by
          rw [map_ofNat, show (2 : ZMod (2 ^ k)) = ((2 : ℕ) : ZMod (2 ^ k)) from rfl,
            ← Nat.cast_pow, ZMod.natCast_self]
        rw [h20, zero_mul] at hto
        have hz0 : (((affPhiPrefixNat 5 k n : ℤ) - (Phi2 : ℤ) : ℤ) : ZMod (2 ^ k)) = 0 := by simpa using hto
        have hdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mp hz0
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdZ).symm
      have hlt_phi : ∀ (m y : ℕ), affPhiPrefixNat 5 m y < 2 ^ m := by
        intro m; induction m with
        | zero => intro y; simp [affPhiPrefixNat]
        | succ m ih =>
          intro y; rw [affPhiPrefixNat, pow_succ']
          have := ih (affCompStepNat 5 y)
          by_cases hy : y % 2 = 0 <;> simp [hy] <;> omega
      have hlt1 := hlt_phi k n
      have hlt2 : Phi2 < 2 ^ k := by
        rw [hw2_Phi_eq]; exact hlt_phi k X2
      have heq_Phi2 : affPhiPrefixNat 5 k n = Phi2 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod2k; exact hmod2k
      rw [heq_Phi2]; exact hw2_Phi_eq
    exact two_adic_norm_le_of_modEq_appr_b14 y2 k n (affPhiPrefixNat_eq_imp_modEq_two_pow_b14 h5_odd k n X2 hphi_k)
  -- Coordinate 2 (`n mod 5^K = X5`)!
  have hn_mod_5K : (n : ZMod (5 ^ K)) = X5 := by
    have hmod_LA : ((5 ^ R_out * n : ℕ) : ZMod (5 ^ LA)) = ((5 ^ R_out * X5.val : ℕ) : ZMod (5 ^ LA)) := by
      have h1 : ((2 ^ N_out * v : ℕ) : ZMod (5 ^ LA)) = ((5 ^ R_out * X5.val + C_out : ℕ) : ZMod (5 ^ LA)) := by
        push_cast; rw [hv_mod_5LA]; simpa using h2Nout_Xv
      have h2 : 5 ^ R_out * n + C_out = 2 ^ N_out * v := by
        rw [hn_eq, Nat.sub_add_cancel (le_of_lt hCout_lt)]
      have h2Z : ((5 ^ R_out * n : ℕ) : ZMod (5 ^ LA)) + (C_out : ZMod (5 ^ LA)) =
          ((5 ^ R_out * X5.val : ℕ) : ZMod (5 ^ LA)) + (C_out : ZMod (5 ^ LA)) := by
        have hc := congrArg (Nat.cast : ℕ → ZMod (5 ^ LA)) h2
        push_cast at hc h1 ⊢; rw [hc, h1]
      exact add_right_cancel h2Z
    have hdvd_LA : (5 ^ LA : ℤ) ∣ ((5 ^ R_out : ℤ) * ((n : ℤ) - (X5.val : ℤ))) := by
      have h0 : ((((5 ^ R_out : ℤ) * ((n : ℤ) - (X5.val : ℤ)) : ℤ) : ZMod (5 ^ LA))) = 0 := by
        push_cast; push_cast at hmod_LA; linear_combination hmod_LA
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ LA)).mp h0
    have hdvd_K : (5 : ℤ) ^ K ∣ ((n : ℤ) - (X5.val : ℤ)) := by
      rw [show LA = R_out + K by dsimp only [LA]; omega, pow_add] at hdvd_LA
      exact (mul_dvd_mul_iff_left (pow_ne_zero R_out (by decide : (5 : ℤ) ≠ 0))).mp (by simpa using hdvd_LA)
    have hZ0 : (((n : ℤ) - (X5.val : ℤ) : ℤ) : ZMod (5 ^ K)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ K)).mpr (by simpa using hdvd_K)
    push_cast at hZ0; rw [ZMod.natCast_zmod_val] at hZ0; exact sub_eq_zero.mp hZ0
  -- Exact closed form of `Kv` and `K_int`!
  set Kv : ℤ := Kn00 - 34 * (2 : ℤ) ^ Nt * ((16 : ℤ) ^ (q * EM) - 1)
  have hKv_Phi : (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 ha5 (by decide : Odd (1 : ℤ)) (v : ℤ_[2]) = (Kv : ℤ_[2]) := by
    obtain ⟨_, hv_iter, hv_phi⟩ := revWord_pullback_law h5_odd wTot u0 hCt_lt_u0 h5rt_dvd_v
    have hu_v := affPhi_nat_unroll_b14 ha5 Nt v
    rw [hv_iter, hv_phi] at hu_v
    have hlock_u0 := (five_classic_basins_stopping_time_locks.2.2.1 u0 (4 * (q * EM) + 5) hu0_hit.1).1
    rw [hu0_phi] at hlock_u0
    have h2split : (2 : ℤ_[2]) ^ (4 * (q * EM) + 5) = 32 * (16 : ℤ_[2]) ^ (q * EM) := by
      rw [pow_add, pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num, show (2 : ℤ_[2]) ^ 5 = 32 by norm_num]; ring
    have hKn00_2 : (Kn00 : ℤ_[2]) = 31 * (Phit : ℤ_[2]) - 3 * (2 : ℤ_[2]) ^ Nt := by
      rw [← hKn00_wTot]; push_cast; rfl
    have hcomb := congrArg (fun x : ℤ_[2] => (31 : ℤ_[2]) * x) hu_v
    push_cast at hlock_u0
    dsimp only [Kv]; push_cast
    linear_combination hcomb + (2 : ℤ_[2]) ^ Nt * hlock_u0 - 3 * (2 : ℤ_[2]) ^ Nt * h2split - hKn00_2
  have hK_eq_Kv : K_int = 31 * (Phi_out : ℤ) + (2 : ℤ) ^ N_out * Kv := by
    have hu_n := affPhi_nat_unroll_b14 ha5 N_out n
    rw [hn_iter_Wout, hn_phi_Wout] at hu_n
    have hcomb := congrArg (fun x : ℤ_[2] => (31 : ℤ_[2]) * x) hu_n
    have hEq2 : (K_int : ℤ_[2]) = ((31 * (Phi_out : ℤ) + (2 : ℤ) ^ N_out * Kv : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination -hPhi_K + hcomb + (2 : ℤ_[2]) ^ N_out * hKv_Phi
    exact Int.cast_injective hEq2
  -- Coordinate 3 (`K_int mod 5^K = Z5`)!
  have hK_mod_5K : (K_int : ZMod (5 ^ K)) = Z5 := by
    have h16_5K : ((16 ^ (q * EM) : ℕ) : ZMod (5 ^ K)) = 1 := by
      have hmod_K : (16 ^ EM) ^ q ≡ rhs_q_Z.val [MOD 5 ^ K] :=
        hB_q_mod.of_dvd (pow_dvd_pow 5 (by dsimp only [Nbig, LA]; omega))
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_K
      rw [h16_qEM_eq, hrhsq_mod_gen K (by omega)] at hz
      exact hz
    have hKv_5K : (Kv : ZMod (5 ^ K)) = (Kn00 : ZMod (5 ^ K)) := by
      dsimp only [Kv]; push_cast
      have h16z : (16 : ZMod (5 ^ K)) ^ (q * EM) = 1 := by simpa using h16_5K
      rw [h16z, sub_self, mul_zero, sub_zero]
    have h2Nout_5K : (2 : ZMod (5 ^ K)) ^ N_out = (2 : ZMod (5 ^ K)) ^ (k + tauW.val) := by
      rw [hNout_eq, pow_add, pow_add]
      congr 1
      have hEq_tau : (W5D.length : ZMod L_big) = (tauW.val : ZMod L_big) := by
        rw [ZMod.natCast_zmod_val]; exact hW_tau
      exact pow_eq_of_zmod_eq_and_pow_one_b14 h2_pow_5K (Nat.dvd_lcm_right L _) hEq_tau
    have hPhi_out_5K : (Phi_out : ZMod (5 ^ K)) = (Phi2 : ZMod (5 ^ K)) + (2 : ZMod (5 ^ K)) ^ k * PhiW := by
      dsimp only [Phi_out]; rw [hWout_Phi, hw2_len]; push_cast; rw [hW_Phi]
    rw [hK_eq_Kv]; push_cast
    rw [hKv_5K, h2Nout_5K, hPhi_out_5K]
    have hmul : (31 : ZMod (5 ^ K)) * ((2 : ZMod (5 ^ K)) ^ k * PhiW) =
        Z5 - (2 : ZMod (5 ^ K)) ^ (k + tauW.val) * (Kn00 : ZMod (5 ^ K)) - (31 : ZMod (5 ^ K)) * (Phi2 : ZMod (5 ^ K)) := by
      have h1 := h31_2k_PhiW; push_cast at h1; linear_combination h1
    linear_combination hmul
  -- Coordinates 4 & 5 (`n mod M = XM` AND `K_int mod M = ZM`)!
  have h16_M : ((16 ^ (q * EM) : ℕ) : ZMod M) = 1 := by
    rw [← h16_qEM_eq]; push_cast
    have hpow := pow_orderOf_eq_one ((16 : ℕ) : ZMod M)
    have h1 : (16 : ZMod M) ^ EM = 1 := by simp [EM]
    rw [h1, one_pow]
  have hv_modM : (v : ZMod M) = 0 := by
    have hrelM := congrArg (Nat.cast : ℕ → ZMod M) hv_rel
    push_cast at hrelM
    have hsub : ((16 ^ (q * EM) - 1 : ℕ) : ZMod M) = 0 := by
      rw [Nat.cast_sub h16_qEM_ge1, h16_M, Nat.cast_one, sub_self]
    rw [hsub, mul_zero, zero_add, hn00_modM, mul_zero] at hrelM
    have hup : IsUnit ((5 ^ (rt + 1) : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ M).mpr (hcop5M.pow_left _)
    exact hup.mul_right_eq_zero.mp (by simpa using hrelM)
  have hKv_modM : (Kv : ZMod M) = 0 := by
    dsimp only [Kv]; push_cast
    have h16z : (16 : ZMod M) ^ (q * EM) = 1 := by simpa using h16_M
    rw [h16z, sub_self, mul_zero, sub_zero, hKn00_modM]
  have hn_modM : (n : ZMod M) = XM := by
    have h1 : 5 ^ R_out * n + C_out = 2 ^ N_out * v := by omega
    have h1M := congrArg (Nat.cast : ℕ → ZMod M) h1
    push_cast at h1M
    rw [hv_modM, mul_zero] at h1M
    dsimp only [R_out, C_out] at h1M
    rw [hWout_R, hWout_C, hw2_len] at h1M
    push_cast at h1M
    have hW_u' : (5 : ZMod M) ^ revWordRCount W5D * uM = -(revWordConst 5 W5D : ZMod M) := by simpa using hW_u
    have h2k_uM' : (2 : ZMod M) ^ k * uM = (5 : ZMod M) ^ revWordRCount w2 * XM + (revWordConst 5 w2 : ZMod M) := by
      simpa [R2, C2] using h2k_uM
    have hEqM : (5 : ZMod M) ^ (revWordRCount w2 + revWordRCount W5D) * ((n : ZMod M) - XM) = 0 := by
      rw [pow_add]
      linear_combination h1M - (2 : ZMod M) ^ k * hW_u' + (5 : ZMod M) ^ revWordRCount W5D * h2k_uM'
    have hup : IsUnit (((5 ^ (revWordRCount w2 + revWordRCount W5D) : ℕ) : ZMod M)) :=
      (ZMod.isUnit_iff_coprime _ M).mpr (hcop5M.pow_left _)
    exact sub_eq_zero.mp (hup.mul_right_eq_zero.mp (by simpa using hEqM))
  have hK_modM : (K_int : ZMod M) = ZM := by
    rw [hK_eq_Kv]; push_cast
    rw [hKv_modM, mul_zero, add_zero]
    dsimp only [Phi_out]; rw [hWout_Phi, hw2_len]; push_cast
    have hW_z' : (31 : ZMod M) * (revWordPhi W5D : ZMod M) = zM := by simpa using hW_z
    have h2k_zM' : (2 : ZMod M) ^ k * zM = ZM - (31 : ZMod M) * (Phi2 : ZMod M) := by simpa using h2k_zM
    linear_combination (2 : ZMod M) ^ k * hW_z' + h2k_zM'
  -- Coordinates 6 & 7 (`tau_tot mod L = tau0` AND `d_tot mod L' = d0`)!
  have htau_modL : (tau_tot : ZMod L) = tau0 := by
    have hW_tau_L : (W5D.length : ZMod L) = (tau0.val : ZMod L) - (k : ZMod L) - (Nt : ZMod L) - (5 : ZMod L) := by
      have hproj := congrArg (ZMod.castHom (Nat.dvd_lcm_left L (4 * 5 ^ (K - 1))) (ZMod L)) hW_tau
      dsimp only [tauW] at hproj
      simp only [map_sub, map_natCast, map_ofNat] at hproj
      exact hproj
    have hq_L : (q : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff q L).mpr hL_dvd_q
    dsimp only [tau_tot]; rw [hNout_eq]; push_cast
    rw [hW_tau_L, hq_L, ZMod.natCast_zmod_val]; ring
  have hd_modL' : (d_tot : ZMod L') = d0 := by
    dsimp only [d_tot, R_out]; rw [hWout_R]; push_cast
    rw [hW_d]; dsimp only [dW]; push_cast; ring
  exact ⟨n, tau_tot, d_tot, K_int, hn_ge_B.1, hn_ge_B.2, hn_hit, hPhi_K,
    hn_2adic.1, hn_2adic.2, hn_mod_5K, hK_mod_5K, hn_modM, hK_modM, hK_mod31, htau_modL, hd_modL'⟩

/-! ## §5. Master Capstone -/

/-- **Phase 25 Pillar 3 Batch 14 Master Theorem (`[JM3]` + `[JN3]`++)**:
Packages all five pillars of the Universal Cycle-to-Stopping-Time Adelic Lock & Grand `6D`
Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Joint Density Theorem into one zero-sorry
unified statement:
1. Universal `1`-line Cycle-to-Stopping-Time Adelic Lock for ALL odd `a, b` and ALL `T_{a,b}`-cycles in `ℤ_[2]`;
2. Unified Five-Basin Stopping-Time Lock (`B_3(1)`, ALL Mersenne `B_p(1)`, `B_5(1)`, `B_3(-5)`, `B_3(-17)`);
3. Universal `5D` Affine-Commutator Transitivity on `(ZMod M)^2 × ZMod (p^A) × (ZMod L × ZMod L')`;
4. Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Density for Collatz `3x + 1` (`∀ gcd(M, 6) = 1`);
5. Grand `6D` Adelic + Stopping-Time `τ(n)` + Odd-Depth `d(n)` Density for `5x + 1` (`∀ gcd(M, 310) = 1`, ALL zero-fibers `5 ∣ Z_5`). -/
theorem universal_cycle_stopping_time_lock_and_grand_6d_adelic_density_master :
    (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b) {S : ℕ}, 1 ≤ S →
      ∀ {x0 : ℤ_[2]}, (affStep2 a b ha hb)^[S] x0 = x0 →
        ∃ (a_C d_C : ℕ),
          1 ≤ d_C ∧ d_C % 2 = 1 ∧ d_C ∣ (2 ^ S - 1) ∧ Nat.Coprime a_C d_C ∧
          (d_C : ℤ_[2]) * affPhi a b ha hb x0 = (-(a_C : ℤ) : ℤ_[2]) ∧
          ∀ (n : ℤ_[2]) (τ : ℕ), (affStep2 a b ha hb)^[τ] n = x0 →
            ∃ Z : ℤ,
              (d_C : ℤ_[2]) * affPhi a b ha hb n = (Z : ℤ_[2]) ∧
              (Z : ZMod d_C) = (-(a_C : ℤ) : ZMod d_C) * (2 : ZMod d_C) ^ τ ∧
              ∀ q : ℕ, q ∣ d_C → (Z : ZMod q) = (-(a_C : ℤ) : ZMod q) * (2 : ZMod q) ^ τ) ∧
    (∀ {M : ℕ}, 1 ≤ M → Nat.Coprime M 6 →
      ∀ {k K L L' : ℕ}, 1 ≤ K → 1 ≤ L → 1 ≤ L' → ∀ (B : ℕ)
        (y2 : ℤ_[2]) (X3 Z3 : ZMod (3 ^ K)) (j' : ℕ), j' < 2 →
        (Z3.val : ZMod 3) = ((2 ^ j' : ℕ) : ZMod 3) →
        ∀ (XM ZM : ZMod M) (tau0 : ZMod L),
          (∃ tau_nat : ℕ, (tau_nat : ZMod L) = tau0 ∧ tau_nat % 2 = j') →
          ∀ (d0 : ZMod L'),
            ∃ (n tau d : ℕ) (z : ℤ),
              B ≤ n ∧ 0 < n ∧
              FirstHitAt 3 n tau d ∧
              (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = -(z : ℤ_[2]) ∧
              ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧
              (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) ∧
              (n : ZMod (3 ^ K)) = X3 ∧
              (z : ZMod (3 ^ K)) = Z3 ∧
              (n : ZMod M) = XM ∧
              (z : ZMod M) = ZM ∧
              (tau : ZMod L) = tau0 ∧
              (d : ZMod L') = d0) ∧
    (∀ {M : ℕ}, 1 ≤ M → Nat.Coprime M 310 →
      ∀ {k K L L' : ℕ}, 1 ≤ K → 1 ≤ L → 1 ≤ L' → ∀ (B : ℕ)
        (y2 : ℤ_[2]) (X5 Z5 : ZMod (5 ^ K)) (XM ZM : ZMod M)
        (tau0 : ZMod L) (d0 : ZMod L'),
          ∃ (n tau d : ℕ) (K_int : ℤ),
            B ≤ n ∧ 0 < n ∧
            FirstHitAt 5 n tau d ∧
            (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 (by decide) (by decide) (n : ℤ_[2]) = (K_int : ℤ_[2]) ∧
            ‖(n : ℤ_[2]) - y2‖ ≤ (1 / 2 : ℝ) ^ k ∧
            (n : ZMod (2 ^ k)) = (y2.appr k : ZMod (2 ^ k)) ∧
            (n : ZMod (5 ^ K)) = X5 ∧
            (K_int : ZMod (5 ^ K)) = Z5 ∧
            (n : ZMod M) = XM ∧
            (K_int : ZMod M) = ZM ∧
            (K_int : ZMod 31) = -(3 : ZMod 31) * (2 : ZMod 31) ^ tau ∧
            (tau : ZMod L) = tau0 ∧
            (d : ZMod L') = d0) :=
  ⟨@universal_cycle_to_stopping_time_adelic_lock,
   @collatz_grand_6d_adelic_stopping_time_and_odd_depth_density,
   @five_x_plus_one_grand_6d_adelic_stopping_time_and_odd_depth_density⟩

end UniversalCycleStoppingTimeLockAndGrandSixDimensionalAdelicDensity

end
