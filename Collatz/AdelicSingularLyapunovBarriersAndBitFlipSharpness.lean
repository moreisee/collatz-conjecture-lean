module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
public import Collatz.TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 Batch 3: Grand Adelic `(2, 3)`-Adic & Singular-Valuation Bounded-Variable-Horizon Lyapunov Obstructions, Complete `{3, 5, 8}` Equality Classification for `A(n) = -num(J(n))`, and Exact All-`b` Mod-`8` Sharpness of `J(z + 2^b) - J(z)`

This pure-theory module pushes our Pillar 3 global descent obstruction theory far beyond continuous
`2`-adic weights (Batch 1), destroying even **singular `(v_2, v_3)`-valuation + periodic mod-`M`
weights under arbitrary bounded variable horizons**, **singular adelic `ℤ_[2] × ℤ_[3]` weights
allowed arbitrary poles at `{-1, 0}`**, and establishing the sharp `{3, 5, 8}` equality law (`[IT3A]`)
and exact all-`b` mod-`8` sharpness (`[IT3B]`):

1. **§1 Exact Adelic Orbit `y_K = 3 · 2^{K - 1} - 2 ↦ z_{K, s}` & Pure-`ℕ` `p = 2, 3` LTE Toolkit**:
   - `multiplicity_two_three_pow_even_sub_one`: exact LTE `v_2(3^{2^e m} - 1) = e + 2` (`e ≥ 1`, odd `m`).
   - `three_pow_dvd_two_pow_sub_one`: elementary induction `3 ^ r ∣ (2 ^ (2 * 3 ^ r) - 1)`.
   - `adelic_orbit_exact_trajectory`: exact trajectory of `y_K := 3 * 2 ^ (K - 1) - 2` through
     `K` steps (`z_0 = (3^{K-1} - 1)/2`) and `K + s` steps (`z_s = (3^K - 1) / 2^{s+1}`, `1 ≤ s ≤ D`)
     when `2 ^ (D + 2) ∣ K`, with exact uniform orbit lower bound and frozen `(v_2, v_2(·+1), v_3, v_3(·+1))`.
2. **§2 Grand Singular `(v_2, v_3)`-Valuation + Arbitrary Mod-`M` Bounded-Variable-Horizon Obstruction**:
   - `no_singular_v2_v3_periodic_lyapunov_bounded_horizon`: for EVERY modulus `M ≥ 1` (including `6 ∣ M`),
     EVERY uniform horizon bound `D ≥ 1`, EVERY `α > 0`, EVERY threshold `N₀`, and **EVERY arbitrary
     positive weight `g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ`** (ZERO continuity/monotonicity/boundedness, arbitrary
     singularities at `v_2 = ∞` or `v_3 = ∞`!), `L(n) := g (v_2 n) (v_2 (n+1)) (v_3 n) (v_3 (n+1)) (n % M) * n^α`
     CANNOT satisfy `∀ n ≥ N₀, ∃ j, 1 ≤ j ∧ j ≤ D ∧ L (compIter j n) ≤ L n`!
3. **§3 Grand Adelic `ℤ_[2] × ℤ_[3]` Singular Global Lyapunov Obstruction**:
   - `adelic_orbit_tendsto_23`: for `K_r := 2 * 6 ^ r * d`, `y_r → (-2, -1/2) ∈ ℤ_[2] × ℤ_[3]` AND
     `compIter K_r y_r → (-1/3, -1/2) ∈ ℤ_[2] × ℤ_[3]` simultaneously while growing by `Ω((3/2)^{K_r})`!
   - `no_singular_adelic_23_lyapunov_any_horizon`: NO weight `c : ℤ_[2] × ℤ_[3] → ℝ` continuous and
     strictly positive ONLY at the two non-singular points `(-2, -1/2)` and `(-1/3, -1/2)` (allowing
     ARBITRARY poles/discontinuities/zeros at `{-1, 0}` in BOTH `ℤ_[2]` AND `ℤ_[3]`!) can give
     `d`-step power-law descent for ANY fixed `d ≥ 1` and `α > 0`!
4. **§4 Complete `{3, 5, 8}` Equality Classification (`[IT3A]`) & Exact All-`b` Mod-`8` Sharpness (`[IT3B]`)**:
   - `bitFlip_num_sharp_equality_iff_three_five_eight`: on `B(1) \ {1, 2, 4}`, `-q.num = 2 ^ (t - 3) ↔ n ∈ {3, 5, 8}`!
   - `bitFlip_two_pow_closed_form`: exact closed form `3 ^ (b - 1) * (J(2 ^ b) + 1) = 2 ^ b` (`∀ b ≥ 1`).
   - `bitFlip_add_two_pow_exact_mod_eight_sharpness`: exact mod-`2^{b+3}` values at `z = 0` (`{1, 3}`)
     and `z = 2^b` (`{5, 7}`), proving Stage 320's `mod 2^{b+2}` congruence is `100%` sharp for EVERY `b ≥ 1`!
5. **§5 Master Capstone**: `adelic_singular_lyapunov_barriers_and_bitFlip_sharpness_master`.
-/

@[expose] public section

namespace AdelicSingularLyapunovBarriersAndBitFlipSharpness

open scoped Classical
open Filter Topology
open TwoAdicBitFlipInvolutionAndLocalization
open TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
open TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy

private instance instFactPrimeTwoP3B3 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFactPrimeThreeP3B3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-!
## §1. Pure-`ℕ` `p = 2, 3` LTE Toolkit & Exact Adelic Orbit `y_K = 3 · 2^{K - 1} - 2`
-/

section AdelicOrbitEngine

private theorem multiplicity_two_eq_of_dvd_not_dvd {n k : ℕ} (hn : n ≠ 0)
    (hdvd : 2 ^ k ∣ n) (hndvd : ¬ 2 ^ (k + 1) ∣ n) : multiplicity 2 n = k := by
  have hge : k ≤ multiplicity 2 n := (multiplicity_dvd_iff_le hn).mp hdvd
  have hlt : multiplicity 2 n < k + 1 := by
    by_contra h
    exact hndvd ((multiplicity_dvd_iff_le hn).mpr (by omega))
  omega

private theorem multiplicity_three_eq_of_dvd_not_dvd {n k : ℕ} (hn : n ≠ 0)
    (hdvd : 3 ^ k ∣ n) (hndvd : ¬ 3 ^ (k + 1) ∣ n) : multiplicity 3 n = k := by
  have hge : k ≤ multiplicity 3 n := (multiplicity_dvd_iff_le hn).mp hdvd
  have hlt : multiplicity 3 n < k + 1 := by
    by_contra h
    exact hndvd ((multiplicity_dvd_iff_le hn).mpr (by omega))
  omega

private theorem three_pow_odd_mod_eight (k : ℕ) : 3 ^ (2 * k + 1) % 8 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    rw [hpow]; omega

private theorem three_pow_even_mod_eight (k : ℕ) : 3 ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    rw [hpow]; omega

/-- **Exact `p = 2` Lifting-the-Exponent (`LTE`) for `3 ^ (2 ^ e * m) - 1`**:
for EVERY `e ≥ 1` and EVERY odd `m ≥ 1`, `multiplicity 2 (3 ^ (2 ^ e * m) - 1) = e + 2`! -/
theorem multiplicity_two_three_pow_even_sub_one {e m : ℕ} (he : 1 ≤ e) (hm : Odd m) :
    multiplicity 2 (3 ^ (2 ^ e * m) - 1) = e + 2 := by
  have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
  -- Prove by induction on `e ≥ 1`
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  induction e' with
  | zero =>
    -- `3^(2*m) - 1 = (3^m - 1)(3^m + 1)`: `m` odd ⟹ `3^m ≡ 3 (mod 8)`, so `3^m - 1 ≡ 2 (mod 8)` and `3^m + 1 ≡ 4 (mod 8)`!
    rcases hm with ⟨t, rfl⟩
    have hmod8 : 3 ^ (2 * t + 1) % 8 = 3 := three_pow_odd_mod_eight t
    have hge3 : 3 ≤ 3 ^ (2 * t + 1) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ (2 ^ (0 + 1) * (2 * t + 1)) - 1 =
        (3 ^ (2 * t + 1) - 1) * (3 ^ (2 * t + 1) + 1) := by
      have hsq : 3 ^ (2 ^ (0 + 1) * (2 * t + 1)) = 3 ^ (2 * t + 1) * 3 ^ (2 * t + 1) := by
        rw [show 2 ^ (0 + 1) * (2 * t + 1) = (2 * t + 1) + (2 * t + 1) by omega, pow_add]
      rw [hsq]
      zify [hge3, Nat.one_le_pow (2 * t + 1) 3 (by decide),
        show 1 ≤ 3 ^ (2 * t + 1) * 3 ^ (2 * t + 1) by nlinarith]
      ring
    have hne : 3 ^ (2 ^ (0 + 1) * (2 * t + 1)) - 1 ≠ 0 := by
      rw [hmul]; exact Nat.mul_ne_zero (by omega) (by omega)
    apply multiplicity_two_eq_of_dvd_not_dvd hne
    · rw [hmul, show 2 ^ (0 + 1 + 2) = 2 * 4 by decide]
      have h1 : 2 ∣ 3 ^ (2 * t + 1) - 1 := by omega
      have h2 : 4 ∣ 3 ^ (2 * t + 1) + 1 := by omega
      exact mul_dvd_mul h1 h2
    · rw [hmul]
      have ha : (3 ^ (2 * t + 1) - 1) = 2 * ((3 ^ (2 * t + 1) - 1) / 2) := by omega
      have hb : (3 ^ (2 * t + 1) + 1) = 4 * ((3 ^ (2 * t + 1) + 1) / 4) := by omega
      have ha_odd : ((3 ^ (2 * t + 1) - 1) / 2) % 2 = 1 := by omega
      have hb_odd : ((3 ^ (2 * t + 1) + 1) / 4) % 2 = 1 := by omega
      intro hd16
      have hprod : (3 ^ (2 * t + 1) - 1) * (3 ^ (2 * t + 1) + 1) =
          8 * (((3 ^ (2 * t + 1) - 1) / 2) * ((3 ^ (2 * t + 1) + 1) / 4)) := by
        conv_lhs => rw [ha, hb]
        ring
      rw [hprod] at hd16
      have h8_16 : 2 ^ (0 + 1 + 2 + 1) = 8 * 2 := by decide
      rw [h8_16] at hd16
      have h2dvd : 2 ∣ ((3 ^ (2 * t + 1) - 1) / 2) * ((3 ^ (2 * t + 1) + 1) / 4) :=
        (mul_dvd_mul_iff_left (by decide : (8 : ℕ) ≠ 0)).mp hd16
      have hmod2 : (((3 ^ (2 * t + 1) - 1) / 2) * ((3 ^ (2 * t + 1) + 1) / 4)) % 2 = 1 := by
        rw [Nat.mul_mod, ha_odd, hb_odd]
      omega
  | succ e' ih =>
    set A := 3 ^ (2 ^ (e' + 1) * m)
    have hA_ge3 : 3 ≤ A := by
      dsimp only [A]
      have h1 : 1 ≤ 2 ^ (e' + 1) * m := Nat.mul_pos (by positivity) hm_pos
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (2 ^ (e' + 1) * m) := Nat.pow_le_pow_right (by decide) h1
    have hsplit : 3 ^ (2 ^ (e' + 1 + 1) * m) - 1 = (A - 1) * (A + 1) := by
      have hsq : 3 ^ (2 ^ (e' + 1 + 1) * m) = A * A := by
        dsimp only [A]
        rw [show 2 ^ (e' + 1 + 1) * m = 2 ^ (e' + 1) * m + 2 ^ (e' + 1) * m by
          rw [pow_succ']; ring, pow_add]
      rw [hsq]
      zify [hA_ge3, show 1 ≤ A by omega, show 1 ≤ A * A by nlinarith]
      ring
    have hA_mod8 : A % 8 = 1 := by
      dsimp only [A]
      have hev : 2 ^ (e' + 1) * m = 2 * (2 ^ e' * m) := by rw [pow_succ']; ring
      rw [hev]; exact three_pow_even_mod_eight _
    have hAp1_v2 : multiplicity 2 (A + 1) = 1 := by
      apply multiplicity_two_eq_of_dvd_not_dvd (by omega)
      · omega
      · omega
    have hAm1_ne : A - 1 ≠ 0 := by omega
    have hAp1_ne : A + 1 ≠ 0 := by omega
    rw [hsplit, Nat.multiplicity_mul hAm1_ne hAp1_ne, ih, hAp1_v2]
    omega

/-- Elementary induction `3 ^ r ∣ (2 ^ (2 * 3 ^ r) - 1)` for EVERY `r : ℕ`. -/
theorem three_pow_dvd_two_pow_sub_one (r : ℕ) : 3 ^ r ∣ 2 ^ (2 * 3 ^ r) - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    set A := 2 ^ (2 * 3 ^ r)
    have hA_ge1 : 1 ≤ A := Nat.one_le_pow _ 2 (by decide)
    have hcube : 2 ^ (2 * 3 ^ (r + 1)) - 1 = (A - 1) * (A ^ 2 + A + 1) := by
      have h3 : 2 ^ (2 * 3 ^ (r + 1)) = A ^ 3 := by
        dsimp only [A]; rw [← pow_mul]; congr 1; rw [pow_succ]; ring
      rw [h3]
      zify [hA_ge1, Nat.one_le_pow (2 * 3 ^ (r + 1)) 2 (by decide),
        show 1 ≤ A ^ 3 by exact one_le_pow₀ hA_ge1]
      ring
    have hA_mod3 : A % 3 = 1 := by
      dsimp only [A]
      have h4 : 2 ^ (2 * 3 ^ r) = 4 ^ (3 ^ r) := by rw [pow_mul]; norm_num
      rw [h4]
      have h4m : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
        intro k; induction k with
        | zero => decide
        | succ k ihk => rw [pow_succ]; omega
      exact h4m _
    have h3_dvd : 3 ∣ A ^ 2 + A + 1 := by
      have hA2 : A ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hA_mod3]
      have : (A ^ 2 + A + 1) % 3 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    rw [hcube, pow_succ]
    exact mul_dvd_mul ih h3_dvd

private theorem compIter_mersenne_climb_b3 {k m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ k) :
    compIter j (2 ^ k * m - 1) = 3 ^ j * 2 ^ (k - j) * m - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [compIter_succ', ih (by omega)]
    have hkj : 1 ≤ k - j := by omega
    have h2pos : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    rcases h2pos with ⟨q, hq⟩
    have hq_eq : q = 2 ^ (k - (j + 1)) := by
      have : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
      rw [hq] at this; omega
    have hge1 : 1 ≤ 3 ^ j * 2 ^ (k - j) * m :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by positivity)) hm
    have hodd : (3 ^ j * 2 ^ (k - j) * m - 1) % 2 = 1 := by
      have hev : 3 ^ j * 2 ^ (k - j) * m = 2 * (3 ^ j * q * m) := by rw [hq]; ring
      rw [hev]; omega
    rw [compStep_odd hodd]
    have hmul : 3 * (3 ^ j * 2 ^ (k - j) * m - 1) + 1 = 2 * (3 ^ (j + 1) * 2 ^ (k - (j + 1)) * m - 1) := by
      have h1 : 1 ≤ 3 ^ (j + 1) * 2 ^ (k - (j + 1)) * m :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by positivity)) hm
      have h2 : 3 ^ j * 2 ^ (k - j) * m = 2 * (3 ^ j * 2 ^ (k - (j + 1)) * m) := by
        rw [hq, hq_eq]; ring
      have h3 : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) * m = 3 * (3 ^ j * 2 ^ (k - (j + 1)) * m) := by
        rw [pow_succ']; ring
      omega
    rw [hmul, Nat.mul_div_right _ (by decide)]

/-- **Exact Adelic Orbit Trajectory & Uniform Orbit Floor**:
for EVERY `K ≥ 2` and `y := 3 * 2 ^ (K - 1) - 2`:
1. for `1 ≤ j ≤ K - 1`: `compIter j y = 3 ^ j * 2 ^ (K - 1 - j) - 1`,
2. at `j = K`: `compIter K y = (3 ^ (K - 1) - 1) / 2` (with `2 ∣ 3 ^ (K - 1) - 1`),
3. if `2 ^ (D + 2) ∣ K` (`D ≥ 1`, `K > 0`), then for EVERY `1 ≤ s ≤ D`:
   `2 ^ (s + 1) ∣ 3 ^ K - 1` AND `compIter (K + s) y = (3 ^ K - 1) / 2 ^ (s + 1)`! -/
theorem adelic_orbit_exact_trajectory {K : ℕ} (hK2 : 2 ≤ K) :
    let y := 3 * 2 ^ (K - 1) - 2
    (∀ j : ℕ, 1 ≤ j → j ≤ K - 1 → compIter j y = 3 ^ j * 2 ^ (K - 1 - j) - 1) ∧
    (2 ∣ 3 ^ (K - 1) - 1 ∧ compIter K y = (3 ^ (K - 1) - 1) / 2) ∧
    (∀ D : ℕ, 2 ^ (D + 2) ∣ K → ∀ s : ℕ, 1 ≤ s → s ≤ D →
      2 ^ (s + 1) ∣ 3 ^ K - 1 ∧ compIter (K + s) y = (3 ^ K - 1) / 2 ^ (s + 1)) := by
  dsimp only
  set y := 3 * 2 ^ (K - 1) - 2
  have h1 : compIter 1 y = 3 * 2 ^ (K - 2) - 1 := by
    have h2pow : 2 ^ (K - 1) = 2 * 2 ^ (K - 2) := by
      rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
    have hge1 : 1 ≤ 3 * 2 ^ (K - 2) := Nat.mul_pos (by decide) (by positivity)
    have hy_eq : y = 2 * (3 * 2 ^ (K - 2) - 1) := by dsimp only [y]; rw [h2pow]; omega
    change compStep y = 3 * 2 ^ (K - 2) - 1
    rw [hy_eq, compStep_even (by omega), Nat.mul_div_right _ (by decide)]
  have hclimb : ∀ j : ℕ, 1 ≤ j → j ≤ K - 1 → compIter j y = 3 ^ j * 2 ^ (K - 1 - j) - 1 := by
    intro j hj1 hjK
    have hj_split : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_split, compIter_add, h1]
    have hrew : 3 * 2 ^ (K - 2) - 1 = 2 ^ (K - 2) * 3 - 1 := by rw [mul_comm]
    rw [hrew, compIter_mersenne_climb_b3 (k := K - 2) (m := 3) (j := j - 1) (by decide) (by omega)]
    have hpow3 : 3 ^ (j - 1) * 2 ^ (K - 2 - (j - 1)) * 3 = 3 ^ j * 2 ^ (K - 1 - j) := by
      have he1 : K - 2 - (j - 1) = K - 1 - j := by omega
      have he2 : 3 ^ (j - 1) * 3 = 3 ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj1]
      rw [he1]; calc 3 ^ (j - 1) * 2 ^ (K - 1 - j) * 3
          = (3 ^ (j - 1) * 3) * 2 ^ (K - 1 - j) := by ring
        _ = 3 ^ j * 2 ^ (K - 1 - j) := by rw [he2]
    rw [hpow3]
  have hKm1 : compIter (K - 1) y = 3 ^ (K - 1) - 1 := by
    have h := hclimb (K - 1) (by omega) le_rfl
    simpa [Nat.sub_self] using h
  have h3_odd : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m => by
    have : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
    rcases this with ⟨t, ht⟩; omega
  have h2dvd_Km1 : 2 ∣ 3 ^ (K - 1) - 1 := by
    have h1' := h3_odd (K - 1)
    have hge := Nat.one_le_pow (K - 1) 3 (by decide)
    omega
  have hK_eq : compIter K y = (3 ^ (K - 1) - 1) / 2 := by
    have hKsplit : K = (K - 1) + 1 := by omega
    rw [hKsplit, compIter_succ', hKm1]
    have hev : (3 ^ (K - 1) - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd_Km1
    exact compStep_even hev
  refine ⟨hclimb, ⟨h2dvd_Km1, hK_eq⟩, ?_⟩
  intro D hDK
  -- Since `2^(D+2) ∣ K` and `K ≥ 2`, `K` is even, so `K - 1` is odd, hence `z0` is odd and `compStep z0 = (3^K - 1)/4`!
  have h2K : 2 ∣ K := dvd_trans (dvd_pow_self 2 (by omega : D + 2 ≠ 0)) hDK
  have hKm1_odd : Odd (K - 1) := by rcases h2K with ⟨q, hq⟩; refine ⟨q - 1, ?_⟩; omega
  have hz0_odd : compIter K y % 2 = 1 := by
    rw [hK_eq]
    rcases hKm1_odd with ⟨t, ht⟩
    have hmod8 : 3 ^ (K - 1) % 8 = 3 := by rw [ht]; exact three_pow_odd_mod_eight t
    have hge3 : 3 ≤ 3 ^ (K - 1) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Also `2^(D+4) ∣ 3^K - 1` via LTE!
  have hD4_dvd : 2 ^ (D + 4) ∣ 3 ^ K - 1 := by
    have hK_ne : K ≠ 0 := by omega
    set e := multiplicity 2 K
    have he_ge : D + 2 ≤ e := (multiplicity_dvd_iff_le hK_ne).mp hDK
    have h2e_dvd : 2 ^ e ∣ K := pow_multiplicity_dvd 2 K
    rcases h2e_dvd with ⟨m, hm⟩
    have hm_odd : Odd m := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2m
      have h2e1 : 2 ^ (e + 1) ∣ K := by
        rcases h2m with ⟨q, rfl⟩
        exact ⟨q, by rw [hm, pow_succ]; ring⟩
      have := (multiplicity_dvd_iff_le hK_ne).mp h2e1
      omega
    have hv := multiplicity_two_three_pow_even_sub_one (e := e) (m := m) (by omega) hm_odd
    rw [← hm] at hv
    have h3K_ne : 3 ^ K - 1 ≠ 0 := by
      have : 3 ^ 1 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact (multiplicity_dvd_iff_le h3K_ne).mpr (by omega)
  have hstep1 : compIter (K + 1) y = (3 ^ K - 1) / 4 := by
    rw [compIter_succ', compStep_odd hz0_odd, hK_eq]
    have h3K : 3 ^ K = 3 * 3 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    have h2div : 2 * ((3 ^ (K - 1) - 1) / 2) = 3 ^ (K - 1) - 1 := Nat.mul_div_cancel' h2dvd_Km1
    have hge1 : 1 ≤ 3 ^ (K - 1) := Nat.one_le_pow _ 3 (by decide)
    have h4dvd : 4 ∣ 3 ^ K - 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ D + 4)) hD4_dvd
    have h4div : 4 * ((3 ^ K - 1) / 4) = 3 ^ K - 1 := Nat.mul_div_cancel' h4dvd
    have hnum : 3 * ((3 ^ (K - 1) - 1) / 2) + 1 = 2 * ((3 ^ K - 1) / 4) := by omega
    rw [hnum, Nat.mul_div_right _ (by decide)]
  intro s hs1 hsD
  have hs_dvd : 2 ^ (s + 1) ∣ 3 ^ K - 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : s + 1 ≤ D + 4)) hD4_dvd
  refine ⟨hs_dvd, ?_⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  induction s' with
  | zero => simpa using hstep1
  | succ s' ih =>
    have ih' := ih (by omega) (by omega) (dvd_trans (Nat.pow_dvd_pow 2 (by omega : s' + 1 + 1 ≤ D + 4)) hD4_dvd)
    rw [show K + (s' + 1 + 1) = (K + (s' + 1)) + 1 by omega, compIter_succ', ih']
    have hdvd_next : 2 ^ (s' + 1 + 2) ∣ 3 ^ K - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : s' + 1 + 2 ≤ D + 4)) hD4_dvd
    have hev : ((3 ^ K - 1) / 2 ^ (s' + 1 + 1)) % 2 = 0 := by
      rcases hdvd_next with ⟨q, hq⟩
      have hrew : 3 ^ K - 1 = 2 ^ (s' + 1 + 1) * (2 * q) := by rw [hq, pow_succ]; ring
      rw [hrew, Nat.mul_div_right _ (by positivity)]; omega
    rw [compStep_even hev, Nat.div_div_eq_div_mul, ← pow_succ]

end AdelicOrbitEngine

/-!
## §2. Grand Singular `(v_2, v_3)`-Valuation + Arbitrary Mod-`M` Bounded-Variable-Horizon Obstruction
-/

section SingularValuationBoundedHorizonObstruction

/-- **Grand Singular `(v_2, v_3)`-Valuation + Arbitrary Mod-`M` Bounded-Variable-Horizon Obstruction**:
for EVERY modulus `M ≥ 1` (including `6 ∣ M`!), EVERY uniform horizon bound `D ≥ 1`, EVERY exponent
`α > 0`, EVERY threshold `N₀ : ℕ`, and **EVERY completely arbitrary positive weight**
`g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ` (ZERO continuity, ZERO monotonicity, ZERO boundedness, allowing arbitrary
poles/singularities at `v_2 = ∞` or `v_3 = ∞`!), defining
`L n := g (padicValNat 2 n) (padicValNat 2 (n + 1)) (padicValNat 3 n) (padicValNat 3 (n + 1)) (n % M) * (n : ℝ) ^ α`,
it is **IMPOSSIBLE** that `∀ n ≥ N₀, ∃ j, 1 ≤ j ∧ j ≤ D ∧ L (compIter j n) ≤ L n`! -/
theorem no_singular_v2_v3_periodic_lyapunov_bounded_horizon
    {M D : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (hg_pos : ∀ a b c e u, 0 < g a b c e u)
    {α : ℝ} (hα : 0 < α) (N₀ : ℕ) :
    let L : ℕ → ℝ := fun n =>
      g (multiplicity 2 n) (multiplicity 2 (n + 1))
        (multiplicity 3 n) (multiplicity 3 (n + 1)) (n % M) * (n : ℝ) ^ α
    ¬ (∀ n : ℕ, N₀ ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ L (compIter j n) ≤ L n) := by
  dsimp only
  set L : ℕ → ℝ := fun n =>
    g (multiplicity 2 n) (multiplicity 2 (n + 1))
      (multiplicity 3 n) (multiplicity 3 (n + 1)) (n % M) * (n : ℝ) ^ α
  intro hdesc
  -- Fixed upper bound `Gmax` over `y % M < M` at valuations `(1, 0, 0, 0)`
  let Gmax : ℝ := ((Finset.range M).image (fun u => g 1 0 0 0 u)).max'
    (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (by omega)))
  have hGmax_ge : ∀ u < M, g 1 0 0 0 u ≤ Gmax := fun u hu =>
    Finset.le_max' ((Finset.range M).image (fun u => g 1 0 0 0 u)) _
      (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩)
  -- Fixed positive lower bound `Gmin > 0` over the `D * M` landing states `(s < D, u < M)`
  let v3const : ℕ → ℕ := fun s => if s = 0 then 0 else multiplicity 3 (2 ^ (s + 1) - 1)
  let landingVal : ℕ × ℕ → ℝ := fun su =>
    if su.1 = 0 then g 0 1 0 0 su.2 else g (D + 3 - su.1) 0 0 (v3const su.1) su.2
  let Sland : Finset (ℕ × ℕ) := Finset.range D ×ˢ Finset.range M
  have hSland_ne : Sland.Nonempty :=
    Finset.Nonempty.product (Finset.nonempty_range_iff.mpr (by omega))
      (Finset.nonempty_range_iff.mpr (by omega))
  let Gmin : ℝ := (Sland.image landingVal).min' (Finset.image_nonempty.mpr hSland_ne)
  have hGmin_pos : 0 < Gmin := by
    obtain ⟨su, _, heq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Sland.image landingVal) (Finset.image_nonempty.mpr hSland_ne))
    dsimp only [Gmin]; rw [← heq]; dsimp only [landingVal]; split_ifs <;> exact hg_pos _ _ _ _ _
  have hGmin_le : ∀ s < D, ∀ u < M, Gmin ≤ landingVal (s, u) := fun s hs u hu =>
    Finset.min'_le (Sland.image landingVal) _ (Finset.mem_image.mpr ⟨(s, u), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hs, Finset.mem_range.mpr hu⟩, rfl⟩)
  -- Maximum `v_3(2^{s+1} - 1)` for `s < D`
  let Vmax : ℕ := (Finset.range D).sup v3const
  have hVmax_ge : ∀ s < D, v3const s ≤ Vmax := fun s hs =>
    Finset.le_sup (f := v3const) (Finset.mem_range.mpr hs)
  -- Choose `r` large enough so `K := 2^(D+2) * 3^r` makes orbit floor ≥ `N₀`, `K > Vmax`, and ratio beats `Gmax / Gmin`!
  have h32_gt1 : (1 : ℝ) < (3 : ℝ) / 2 := by norm_num
  have hpow_gt : ∃ R : ℕ, (Gmax / Gmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α) < (((3 : ℝ) / 2) ^ α) ^ R := by
    have hbase : (1 : ℝ) < ((3 : ℝ) / 2) ^ α := Real.one_lt_rpow h32_gt1 hα
    exact pow_unbounded_of_one_lt _ hbase
  obtain ⟨R, hR⟩ := hpow_gt
  let r : ℕ := max (max (Vmax + 2) (N₀ + D + 4)) (R + 2)
  let K : ℕ := 2 ^ (D + 2) * 3 ^ r
  have hK_ge_r : r ≤ K := by
    have h1 : 1 ≤ 2 ^ (D + 2) := Nat.one_le_pow _ 2 (by decide)
    have h2 : r < 3 ^ r := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) r)
    dsimp only [K]; nlinarith
  have hK2 : 2 ≤ K := by
    have : 2 ≤ r := le_trans (by omega : 2 ≤ Vmax + 2) (le_trans (le_max_left _ _) (le_max_left _ _))
    omega
  have hK_gt_V : Vmax < K := by
    have : Vmax + 2 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hK_ge_R : R ≤ K := by
    have : R + 2 ≤ r := le_max_right _ _
    omega
  have hDK : 2 ^ (D + 2) ∣ K := dvd_mul_right _ _
  let y : ℕ := 3 * 2 ^ (K - 1) - 2
  obtain ⟨hclimb, ⟨h2dvd_Km1, hK_eq⟩, hpost⟩ := adelic_orbit_exact_trajectory (K := K) hK2
  -- Show EVERY point `compIter j y` for `0 ≤ j < K + D` satisfies `N₀ ≤ compIter j y`!
  have horbit_ge : ∀ j < K + D, N₀ ≤ compIter j y := by
    have hK_ge_ND : N₀ + D + 4 ≤ K := by
      have : N₀ + D + 4 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have h2Km2 : N₀ + 1 ≤ 2 ^ (K - 2) := by
      have hlt : K - 2 < 2 ^ (K - 2) := Nat.lt_two_pow_self
      omega
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [compIter_zero]; dsimp only [y]
      have : 2 ^ (K - 2) ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · by_cases hjK : j ≤ K - 1
      · rw [hclimb j (by omega) hjK]
        have h3ge2 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
        have hmul : 2 ^ (K - 1) ≤ 3 ^ j * 2 ^ (K - 1 - j) := by
          have : 2 ^ (K - 1) = 2 ^ j * 2 ^ (K - 1 - j) := by rw [← pow_add, Nat.add_sub_cancel' hjK]
          rw [this]; exact Nat.mul_le_mul_right _ h3ge2
        have : 2 ^ (K - 2) ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · by_cases hjEq : j = K
        · subst hjEq; rw [hK_eq]
          have h2le3 : 2 ^ (K - 1) ≤ 3 ^ (K - 1) := Nat.pow_le_pow_left (by decide) (K - 1)
          have h2pow : 2 ^ (K - 1) = 2 * 2 ^ (K - 2) := by rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
          omega
        · have hs1 : 1 ≤ j - K := by omega
          have hsD : j - K ≤ D := by omega
          have hj_rew : j = K + (j - K) := by omega
          rw [hj_rew, (hpost D hDK (j - K) hs1 hsD).2]
          have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
          have hdiv_pow : 2 ^ (j - K + 1) * 2 ^ (K - (j - K + 1)) = 2 ^ K := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hrem : N₀ + 1 ≤ 2 ^ (K - (j - K + 1)) := by
            have hlt : K - (j - K + 1) < 2 ^ (K - (j - K + 1)) := Nat.lt_two_pow_self
            omega
          have h1 : 2 ^ (j - K + 1) * N₀ ≤ 3 ^ K - 1 := by
            have h2p : 1 ≤ 2 ^ (j - K + 1) := Nat.one_le_pow _ 2 (by decide)
            have : 2 ^ (j - K + 1) * (N₀ + 1) ≤ 2 ^ K := by
              rw [← hdiv_pow]; exact Nat.mul_le_mul_left _ hrem
            have hmul_expand : 2 ^ (j - K + 1) * (N₀ + 1) = 2 ^ (j - K + 1) * N₀ + 2 ^ (j - K + 1) := by ring
            omega
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact h1)
  -- Greedy bounded-horizon descent starting at `0` MUST enter `[K, K + D - 1]` with `L (compIter m y) ≤ L y`!
  have hland : ∃ m : ℕ, K ≤ m ∧ m < K + D ∧ L (compIter m y) ≤ L y := by
    suffices hstep : ∀ gap : ℕ, ∀ m : ℕ, m < K + D → K - m ≤ gap → L (compIter m y) ≤ L y →
        ∃ m' : ℕ, K ≤ m' ∧ m' < K + D ∧ L (compIter m' y) ≤ L y by
      exact hstep K 0 (by omega) (by omega) le_rfl
    intro gap
    induction gap with
    | zero =>
      intro m hm hle hL
      exact ⟨m, by omega, hm, hL⟩
    | succ gap ih =>
      intro m hm hle hL
      by_cases hmK : K ≤ m
      · exact ⟨m, hmK, hm, hL⟩
      · obtain ⟨j, hj1, hjD, hjL⟩ := hdesc (compIter m y) (horbit_ge m hm)
        rw [← compIter_add, add_comm j m] at hjL
        exact ih (m + j) (by omega) (by omega) (le_trans hjL hL)
  obtain ⟨m, hmK, hmKD, hLm_le_Ly⟩ := hland
  let s : ℕ := m - K
  have hsD : s < D := by omega
  have hm_eq : m = K + s := by omega
  -- Exact valuations of `y`: `(1, 0, 0, 0)`!
  have hy_pos : 0 < y := by
    have : 2 ≤ 2 ^ (K - 1) := by calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [y]; omega
  have hv2_y : multiplicity 2 y = 1 := by
    have hK3 : 3 ≤ K := by
      have : Vmax + 2 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
      have : 2 ≤ 2 ^ (D + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (D + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2pow : 2 ^ (K - 1) = 4 * 2 ^ (K - 3) := by
      rw [show K - 1 = (K - 3) + 2 by omega, pow_add]; ring
    have h1 : 1 ≤ 2 ^ (K - 3) := Nat.one_le_pow _ 2 (by decide)
    apply multiplicity_two_eq_of_dvd_not_dvd (by omega)
    · dsimp only [y]; rw [h2pow]; omega
    · dsimp only [y]; rw [h2pow]; omega
  have hv2_yp1 : multiplicity 2 (y + 1) = 0 := by
    have h2pow : 2 ^ (K - 1) = 2 * 2 ^ (K - 2) := by
      rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (K - 2) := Nat.one_le_pow _ 2 (by decide)
    apply multiplicity_two_eq_of_dvd_not_dvd (by omega) (one_dvd _)
    dsimp only [y]; rw [h2pow]; omega
  have hv3_y : multiplicity 3 y = 0 := by
    apply multiplicity_three_eq_of_dvd_not_dvd (by omega) (one_dvd _)
    dsimp only [y]; have : 1 ≤ 2 ^ (K - 1) := Nat.one_le_pow _ 2 (by decide); omega
  have hv3_yp1 : multiplicity 3 (y + 1) = 0 := by
    apply multiplicity_three_eq_of_dvd_not_dvd (by omega) (one_dvd _)
    dsimp only [y]; have : 1 ≤ 2 ^ (K - 1) := Nat.one_le_pow _ 2 (by decide); omega
  have hLy_le : L y ≤ Gmax * (y : ℝ) ^ α := by
    dsimp only [L]
    rw [hv2_y, hv2_yp1, hv3_y, hv3_yp1]
    exact mul_le_mul_of_nonneg_right (hGmax_ge (y % M) (Nat.mod_lt y hM))
      (Real.rpow_nonneg (Nat.cast_nonneg y) α)
  -- Exact valuations & lower bound of `z := compIter (K + s) y`: `Gmin * (z : ℝ)^α ≤ L z` AND `z` huge!
  set z := compIter m y
  have hz_pos : 0 < z := by
    have hN : N₀ ≤ z := horbit_ge m hmKD
    by_cases h0 : N₀ = 0
    · dsimp only [z]
      have hpos_step : ∀ k x : ℕ, 0 < x → 0 < compIter k x := by
        intro k; induction k with
        | zero => intro x hx; exact hx
        | succ k ih =>
          intro x hx
          have hih := ih x hx
          rw [compIter_succ']; unfold compStep; split_ifs <;> omega
      exact hpos_step m y hy_pos
    · omega
  have hLz_ge : Gmin * (z : ℝ) ^ α ≤ L z := by
    dsimp only [L]
    suffices hval : g (multiplicity 2 z) (multiplicity 2 (z + 1))
        (multiplicity 3 z) (multiplicity 3 (z + 1)) (z % M) = landingVal (s, z % M) by
      rw [hval]
      exact mul_le_mul_of_nonneg_right (hGmin_le s hsD (z % M) (Nat.mod_lt z hM))
        (Real.rpow_nonneg (Nat.cast_nonneg z) α)
    by_cases hs0 : s = 0
    · have hz_eq : z = (3 ^ (K - 1) - 1) / 2 := by dsimp only [z]; rw [hm_eq, hs0, add_zero, hK_eq]
      have h2K : 2 ∣ K := dvd_trans (dvd_pow_self 2 (by omega)) hDK
      obtain ⟨t, ht⟩ : ∃ t, K - 1 = 2 * t + 1 := by rcases h2K with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      have hmod8 : 3 ^ (K - 1) % 8 = 3 := by rw [ht]; exact three_pow_odd_mod_eight t
      have hge3 : 3 ≤ 3 ^ (K - 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3dvd : 3 ∣ 3 ^ (K - 1) := dvd_pow_self 3 (by omega)
      have hv2_z : multiplicity 2 z = 0 :=
        multiplicity_two_eq_of_dvd_not_dvd (by omega) (one_dvd _) (by rw [hz_eq]; omega)
      have hv2_zp1 : multiplicity 2 (z + 1) = 1 := by
        apply multiplicity_two_eq_of_dvd_not_dvd (by omega) <;> rw [hz_eq] <;> omega
      have hv3_z : multiplicity 3 z = 0 := by
        apply multiplicity_three_eq_of_dvd_not_dvd (by omega) (one_dvd _)
        rcases h3dvd with ⟨q, hq⟩; rw [hz_eq, hq]; omega
      have hv3_zp1 : multiplicity 3 (z + 1) = 0 := by
        apply multiplicity_three_eq_of_dvd_not_dvd (by omega) (one_dvd _)
        rcases h3dvd with ⟨q, hq⟩; rw [hz_eq, hq]; omega
      rw [hv2_z, hv2_zp1, hv3_z, hv3_zp1]
      dsimp only [landingVal]; simp only [hs0, ↓reduceIte]
    · have hs1 : 1 ≤ s := by omega
      have hz_eq : z = (3 ^ K - 1) / 2 ^ (s + 1) := by
        dsimp only [z]; rw [hm_eq]; exact (hpost D hDK s hs1 (le_of_lt hsD)).2
      have h2sdvd : 2 ^ (s + 1) ∣ 3 ^ K - 1 := (hpost D hDK s hs1 (le_of_lt hsD)).1
      have hmul_z : 2 ^ (s + 1) * z = 3 ^ K - 1 := by rw [hz_eq]; exact Nat.mul_div_cancel' h2sdvd
      have hv2_3K : multiplicity 2 (3 ^ K - 1) = D + 4 := by
        dsimp only [K]
        exact multiplicity_two_three_pow_even_sub_one (e := D + 2) (m := 3 ^ r) (by omega)
          (Odd.pow (by decide : Odd 3))
      have hv2_z : multiplicity 2 z = D + 3 - s := by
        have hval := congrArg (multiplicity 2) hmul_z
        rw [Nat.multiplicity_mul (by positivity) (by omega), Nat.multiplicity_prime_pow, hv2_3K] at hval
        omega
      have hv2_zp1 : multiplicity 2 (z + 1) = 0 := by
        have h2z : 2 ∣ z := by
          have : 1 ≤ multiplicity 2 z := by omega
          exact dvd_of_one_le_multiplicity this
        apply multiplicity_two_eq_of_dvd_not_dvd (by omega) (one_dvd _)
        rcases h2z with ⟨q, hq⟩; omega
      have hv3_z : multiplicity 3 z = 0 := by
        apply multiplicity_three_eq_of_dvd_not_dvd (by omega) (one_dvd _)
        intro h3z
        have h3_dvd_lhs : 3 ∣ 3 ^ K - 1 := by rw [← hmul_z]; exact dvd_mul_of_dvd_right h3z _
        have h3_dvd_3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
        have hge : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide)
        rcases h3_dvd_lhs with ⟨q1, hq1⟩; rcases h3_dvd_3K with ⟨q2, hq2⟩; omega
      have hv3_zp1 : multiplicity 3 (z + 1) = multiplicity 3 (2 ^ (s + 1) - 1) := by
        have hmul_zp1 : 2 ^ (s + 1) * (z + 1) = 3 ^ K + (2 ^ (s + 1) - 1) := by
          have h1 : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide)
          have h2 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ 2 (by decide)
          rw [mul_add, mul_one, hmul_z]; omega
        set v0 := multiplicity 3 (2 ^ (s + 1) - 1)
        have hv0_lt : v0 < K := by
          have hvle := hVmax_ge s hsD
          dsimp only [v3const] at hvle; simp only [hs0, ↓reduceIte] at hvle
          omega
        have h2s_ne : 2 ^ (s + 1) - 1 ≠ 0 := by
          have : 2 ^ 1 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        have h3v0_dvd : 3 ^ v0 ∣ 2 ^ (s + 1) - 1 := pow_multiplicity_dvd 3 (2 ^ (s + 1) - 1)
        have h3v01_ndvd : ¬ 3 ^ (v0 + 1) ∣ 2 ^ (s + 1) - 1 := fun h => by
          have := (multiplicity_dvd_iff_le h2s_ne).mp h; omega
        have hsum_ne : 3 ^ K + (2 ^ (s + 1) - 1) ≠ 0 := by
          have : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide); omega
        have hsum_v3 : multiplicity 3 (3 ^ K + (2 ^ (s + 1) - 1)) = v0 := by
          apply multiplicity_three_eq_of_dvd_not_dvd hsum_ne
          · exact dvd_add (Nat.pow_dvd_pow 3 (le_of_lt hv0_lt)) h3v0_dvd
          · intro h
            have h3K_dvd : 3 ^ (v0 + 1) ∣ 3 ^ K := Nat.pow_dvd_pow 3 hv0_lt
            exact h3v01_ndvd ((Nat.dvd_add_right h3K_dvd).mp h)
        have hval := congrArg (multiplicity 3) hmul_zp1
        rw [Nat.multiplicity_mul (by positivity) (by omega), hsum_v3] at hval
        have hv3_2s : multiplicity 3 (2 ^ (s + 1)) = 0 := by
          apply multiplicity_three_eq_of_dvd_not_dvd (by positivity) (one_dvd _)
          intro h3
          have hcop : Nat.Coprime 3 (2 ^ (s + 1)) := Nat.Coprime.pow_right _ (by decide)
          have := hcop.eq_one_of_dvd h3; omega
        rw [hv3_2s, zero_add] at hval; exact hval
      rw [hv2_z, hv2_zp1, hv3_z, hv3_zp1]
      dsimp only [landingVal, v3const]; simp only [hs0, ↓reduceIte]
  -- Now compare `z` vs `y`: `(3 * 2 ^ (D + 1)) * z ≥ (3 / 2)^K * y`!
  have hratio_nat : 3 ^ K * y ≤ (3 * 2 ^ (D + 1)) * 2 ^ K * z := by
    have hK_ge3 : 3 ≤ K := by
      have : Vmax + 2 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
      have : 2 ≤ 2 ^ (D + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (D + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hy_le : 2 * y ≤ 3 * 2 ^ K := by
      dsimp only [y]
      have : 2 * 2 ^ (K - 1) = 2 ^ K := by
        conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      omega
    by_cases hs0 : s = 0
    · have hz_eq : z = (3 ^ (K - 1) - 1) / 2 := by dsimp only [z]; rw [hm_eq, hs0, add_zero, hK_eq]
      have h2z : 2 * z = 3 ^ (K - 1) - 1 := by rw [hz_eq]; exact Nat.mul_div_cancel' h2dvd_Km1
      have h3K : 3 ^ K = 3 * 3 ^ (K - 1) := by conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      have h6z : 6 * z + 3 = 3 ^ K := by
        have : 1 ≤ 3 ^ (K - 1) := Nat.one_le_pow _ 3 (by decide); omega
      have h2D1 : 4 ≤ 2 ^ (D + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hz_ge4 : 4 ≤ z := by
        have h3Km1_ge9 : 9 ≤ 3 ^ (K - 1) := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h1 : 3 ^ K * (2 * y) ≤ (6 * z + 3) * (3 * 2 ^ K) := by
        rw [h6z]; exact Nat.mul_le_mul_left _ hy_le
      have h2 : (6 * z + 3) * (3 * 2 ^ K) ≤ 24 * 2 ^ K * z := by
        have : (6 * z + 3) * 3 ≤ 24 * z := by omega
        calc (6 * z + 3) * (3 * 2 ^ K) = ((6 * z + 3) * 3) * 2 ^ K := by ring
          _ ≤ (24 * z) * 2 ^ K := Nat.mul_le_mul_right _ this
          _ = 24 * 2 ^ K * z := by ring
      have h3 : 3 ^ K * y ≤ 12 * 2 ^ K * z := by
        have : 2 * (3 ^ K * y) ≤ 2 * (12 * 2 ^ K * z) := by
          calc 2 * (3 ^ K * y) = 3 ^ K * (2 * y) := by ring
            _ ≤ 24 * 2 ^ K * z := le_trans h1 h2
            _ = 2 * (12 * 2 ^ K * z) := by ring
        omega
      have h12 : 12 ≤ 3 * 2 ^ (D + 1) := by omega
      exact le_trans h3 (Nat.mul_le_mul_right z (Nat.mul_le_mul_right (2 ^ K) h12))
    · have hs1 : 1 ≤ s := by omega
      have hz_eq : z = (3 ^ K - 1) / 2 ^ (s + 1) := by
        dsimp only [z]; rw [hm_eq]; exact (hpost D hDK s hs1 (le_of_lt hsD)).2
      have h2sdvd : 2 ^ (s + 1) ∣ 3 ^ K - 1 := (hpost D hDK s hs1 (le_of_lt hsD)).1
      have hmul_z : 2 ^ (s + 1) * z = 3 ^ K - 1 := by rw [hz_eq]; exact Nat.mul_div_cancel' h2sdvd
      have h3K_eq : 3 ^ K = 2 ^ (s + 1) * z + 1 := by
        have : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide); omega
      have h2s_le : 2 ^ (s + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
      have hz_ge1 : 1 ≤ z := hz_pos
      have h3K_le : 3 ^ K ≤ 2 ^ (D + 1) * z := by
        have h1 : 2 ^ (s + 1) * z ≤ 2 ^ D * z := Nat.mul_le_mul_right z h2s_le
        have h2 : 1 ≤ 2 ^ D * z := Nat.mul_pos (by positivity) hz_ge1
        have h3 : 2 ^ (D + 1) * z = 2 ^ D * z + 2 ^ D * z := by rw [pow_succ']; ring
        omega
      have h1 : 2 * (3 ^ K * y) = 3 ^ K * (2 * y) := by ring
      have h2 : 3 ^ K * (2 * y) ≤ (2 ^ (D + 1) * z) * (3 * 2 ^ K) := Nat.mul_le_mul h3K_le hy_le
      have h3 : (2 ^ (D + 1) * z) * (3 * 2 ^ K) ≤ 2 * ((3 * 2 ^ (D + 1)) * 2 ^ K * z) := by
        have : (2 ^ (D + 1) * z) * (3 * 2 ^ K) = (3 * 2 ^ (D + 1)) * 2 ^ K * z := by ring
        omega
      omega
  -- Convert `hratio_nat` to `ℝ` and contradict `hLm_le_Ly`!
  have hratio_R : ((3 : ℝ) / 2) ^ K * (y : ℝ) ≤ (3 * (2 : ℝ) ^ (D + 1)) * (z : ℝ) := by
    have hRnat : (3 : ℝ) ^ K * (y : ℝ) ≤ (3 * (2 : ℝ) ^ (D + 1)) * (2 : ℝ) ^ K * (z : ℝ) := by
      exact_mod_cast hratio_nat
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ h2K_pos]
    linarith
  have hpow_R : (((3 : ℝ) / 2) ^ α) ^ K * (y : ℝ) ^ α ≤ ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (z : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (by positivity) hratio_R (le_of_lt hα)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg y),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg z)] at h1
    have hpow_comm : (((3 : ℝ) / 2) ^ K) ^ α = (((3 : ℝ) / 2) ^ α) ^ K := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rwa [hpow_comm] at h1
  have hy_posR : (0 : ℝ) < (y : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hy_pos) α
  have hchain : Gmin * (z : ℝ) ^ α ≤ Gmax * (y : ℝ) ^ α := le_trans (le_trans hLz_ge hLm_le_Ly) hLy_le
  have hz_le_ratio : (z : ℝ) ^ α ≤ (Gmax / Gmin) * (y : ℝ) ^ α := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hGmin_pos]; linarith
  have hbase_ge1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ α := le_of_lt (Real.one_lt_rpow h32_gt1 hα)
  have hpow_mono : (((3 : ℝ) / 2) ^ α) ^ R ≤ (((3 : ℝ) / 2) ^ α) ^ K :=
    pow_le_pow_right₀ hbase_ge1 hK_ge_R
  have hpos_C : (0 : ℝ) < (3 * (2 : ℝ) ^ (D + 1)) ^ α := by positivity
  have hcontra : (((3 : ℝ) / 2) ^ α) ^ K * (y : ℝ) ^ α ≤
      (((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (Gmax / Gmin)) * (y : ℝ) ^ α := by
    calc (((3 : ℝ) / 2) ^ α) ^ K * (y : ℝ) ^ α
        ≤ ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (z : ℝ) ^ α := hpow_R
      _ ≤ ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * ((Gmax / Gmin) * (y : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hz_le_ratio (le_of_lt hpos_C)
      _ = (((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (Gmax / Gmin)) * (y : ℝ) ^ α := by ring
  have hdiv_y : (((3 : ℝ) / 2) ^ α) ^ K ≤ ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (Gmax / Gmin) :=
    le_of_mul_le_mul_right hcontra hy_posR
  have hlt_final : ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (Gmax / Gmin) < (((3 : ℝ) / 2) ^ α) ^ K := by
    calc ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (Gmax / Gmin)
        < ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (Gmax / Gmin + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hpos_C
      _ = (Gmax / Gmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α) := by ring
      _ < (((3 : ℝ) / 2) ^ α) ^ R := hR
      _ ≤ (((3 : ℝ) / 2) ^ α) ^ K := hpow_mono
  exact not_lt_of_ge hdiv_y hlt_final

end SingularValuationBoundedHorizonObstruction

/-!
## §3. Grand Adelic `ℤ_[2] × ℤ_[3]` Singular Global Lyapunov Obstruction
-/

section Adelic23Obstruction

theorem isUnit_two_padic3 : IsUnit (2 : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff]
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide : Nat.Coprime 3 2)

/-- Exact element `-1 / 2` in `ℤ_[3]` (uniquely characterized by `2 * negHalfPadic3 = -1`). -/
noncomputable def negHalfPadic3 : ℤ_[3] :=
  -((isUnit_iff_exists_inv.mp isUnit_two_padic3).choose)

private theorem two_mul_negHalfPadic3 : (2 : ℤ_[3]) * negHalfPadic3 = -1 := by
  unfold negHalfPadic3
  rw [mul_neg, (isUnit_iff_exists_inv.mp isUnit_two_padic3).choose_spec]

private theorem sub_one_dvd_pow_sub_one {a : ℕ} (ha : 1 ≤ a) (q : ℕ) : a - 1 ∣ a ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hge1 : 1 ≤ a ^ q := Nat.one_le_pow q a ha
    have hsplit : a ^ (q + 1) - 1 = a * (a ^ q - 1) + (a - 1) := by
      rw [pow_succ']; zify [ha, hge1, show 1 ≤ a * a ^ q by nlinarith]; ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

/-- Exact element `-1 / 3` in `ℤ_[2]` (uniquely characterized by `3 * negThirdPadic2 = -1`). -/
noncomputable def negThirdPadic2 : ℤ_[2] :=
  ratToPadicInt (-(1 : ℚ) / 3)

private theorem three_mul_negThirdPadic2 : (3 : ℤ_[2]) * negThirdPadic2 = -1 := by
  unfold negThirdPadic2
  have hloc : IsTwoLocal (-(1 : ℚ) / 3) := by rw [isTwoLocal_iff_odd_den]; norm_num
  have hmul := den_mul_ratToPadicInt hloc
  have hnum : (-(1 : ℚ) / 3).num = -1 := by norm_num
  have hden : (-(1 : ℚ) / 3).den = 3 := by norm_num
  rw [hnum, hden] at hmul
  simpa using hmul

/-- **Simultaneous `(2, 3)`-Adic Convergence of the Adelic Orbit**:
for ANY `d ≥ 1`, letting `K r := 2 * 6 ^ r * d`, `y r := 3 * 2 ^ (K r - 1) - 2`, and
`z r := compIter (K r) (y r) = (3 ^ (K r - 1) - 1) / 2`:
- `((y r : ℤ_[2]), (y r : ℤ_[3])) → ((-2 : ℤ_[2]), negHalfPadic3)` in `ℤ_[2] × ℤ_[3]`, AND
- `((z r : ℤ_[2]), (z r : ℤ_[3])) → (negThirdPadic2, negHalfPadic3)` in `ℤ_[2] × ℤ_[3]`! -/
theorem adelic_orbit_tendsto_23 {d : ℕ} (hd : 1 ≤ d) :
    let K : ℕ → ℕ := fun r => 2 * 6 ^ r * d
    let y : ℕ → ℕ := fun r => 3 * 2 ^ (K r - 1) - 2
    Tendsto (fun r => (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3]))) atTop (nhds (-2, negHalfPadic3)) ∧
    Tendsto (fun r => (((compIter (K r) (y r) : ℕ) : ℤ_[2]), ((compIter (K r) (y r) : ℕ) : ℤ_[3])))
      atTop (nhds (negThirdPadic2, negHalfPadic3)) := by
  dsimp only
  let K : ℕ → ℕ := fun r => 2 * 6 ^ r * d
  let y : ℕ → ℕ := fun r => 3 * 2 ^ (K r - 1) - 2
  have hK_ge : ∀ r : ℕ, 2 ≤ K r := fun r => by
    have : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by decide)
    dsimp only [K]; nlinarith
  have hK_ge_r : ∀ r : ℕ, r + 1 ≤ K r := fun r => by
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have h26 : 2 ^ r ≤ 6 ^ r := Nat.pow_le_pow_left (by decide) r
    dsimp only [K]; nlinarith
  have hy2 : Tendsto (fun r => ((y r : ℕ) : ℤ_[2])) atTop (nhds (-2 : ℤ_[2])) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨R, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have h2ge : 2 ≤ 3 * 2 ^ (K r - 1) := by
      have : 1 ≤ 2 ^ (K r - 1) := Nat.one_le_pow _ 2 (by decide); omega
    have hdiff : ((y r : ℕ) : ℤ_[2]) - (-2 : ℤ_[2]) = (2 : ℤ_[2]) ^ (K r - 1) * 3 := by
      dsimp only [y]; rw [Nat.cast_sub h2ge]; push_cast; ring
    rw [hdiff, norm_mul]
    have hnorm : ‖(2 : ℤ_[2]) ^ (K r - 1)‖ * ‖(3 : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ (K r - 1) := by
      calc ‖(2 : ℤ_[2]) ^ (K r - 1)‖ * ‖(3 : ℤ_[2])‖
          ≤ ‖(2 : ℤ_[2]) ^ (K r - 1)‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
        _ = (1 / 2 : ℝ) ^ (K r - 1) := by
            rw [mul_one, norm_pow]
            have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
              change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
            rw [h2]
    have hle_exp : R ≤ K r - 1 := by have := hK_ge_r r; omega
    exact lt_of_le_of_lt (le_trans hnorm (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp)) hR
  have hy3 : Tendsto (fun r => ((y r : ℕ) : ℤ_[3])) atTop (nhds negHalfPadic3) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    refine ⟨R, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have h2norm3 : ‖(2 : ℤ_[3])‖ = 1 := by
      have hunit : IsUnit (2 : ℤ_[3]) :=
        isUnit_iff_exists_inv.mpr ⟨-negHalfPadic3, by rw [mul_neg, two_mul_negHalfPadic3, neg_neg]⟩
      exact PadicInt.isUnit_iff.mp hunit
    have hmul2 : ‖(2 : ℤ_[3]) * (((y r : ℕ) : ℤ_[3]) - negHalfPadic3)‖ =
        ‖((y r : ℕ) : ℤ_[3]) - negHalfPadic3‖ := by rw [norm_mul, h2norm3, one_mul]
    rw [← hmul2]
    have h2ge : 2 ≤ 3 * 2 ^ (K r - 1) := by
      have : 1 ≤ 2 ^ (K r - 1) := Nat.one_le_pow _ 2 (by decide); omega
    have h2pow : 2 * 2 ^ (K r - 1) = 2 ^ (K r) := by
      have := hK_ge r; conv_rhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
    have hdiff : (2 : ℤ_[3]) * (((y r : ℕ) : ℤ_[3]) - negHalfPadic3) =
        3 * (((2 ^ (K r) - 1 : ℕ) : ℤ_[3])) := by
      rw [mul_sub, two_mul_negHalfPadic3, sub_neg_eq_add]
      have h1 : 1 ≤ 2 ^ (K r) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [y]
      rw [Nat.cast_sub h2ge, Nat.cast_sub h1]; push_cast
      have h2p : (2 : ℤ_[3]) * (2 : ℤ_[3]) ^ (K r - 1) = (2 : ℤ_[3]) ^ (K r) := by
        exact_mod_cast h2pow
      linear_combination 3 * h2p
    rw [hdiff]
    -- `3 ^ r ∣ 2 ^ (2 * 3 ^ r) - 1 ∣ 2 ^ (K r) - 1` since `2 * 3 ^ r ∣ K r`!
    have hdiv_K : 2 * 3 ^ r ∣ K r := by
      dsimp only [K]
      refine ⟨2 ^ r * d, ?_⟩
      have h6 : 6 ^ r = 3 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
      rw [h6]; ring
    have hdvd3r : 3 ^ r ∣ 2 ^ (K r) - 1 := by
      rcases hdiv_K with ⟨q, hq⟩
      have hstep : 2 ^ (2 * 3 ^ r) - 1 ∣ 2 ^ (K r) - 1 := by
        rw [hq]
        conv_rhs => rw [pow_mul]
        exact sub_one_dvd_pow_sub_one (Nat.one_le_pow _ 2 (by decide)) q
      exact dvd_trans (three_pow_dvd_two_pow_sub_one r) hstep
    rcases hdvd3r with ⟨c, hc⟩
    rw [hc]; push_cast
    have hnorm : ‖(3 : ℤ_[3]) * ((3 : ℤ_[3]) ^ r * (c : ℤ_[3]))‖ ≤ (1 / 3 : ℝ) ^ r := by
      rw [norm_mul, norm_mul, norm_pow]
      have h3 : ‖(3 : ℤ_[3])‖ = 1 / 3 := by
        change ‖((3 : ℕ) : ℤ_[3])‖ = 1 / 3; simpa using PadicInt.norm_p (p := 3)
      rw [h3]
      have hc1 : ‖(c : ℤ_[3])‖ ≤ 1 := PadicInt.norm_le_one _
      have h3r : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ r := by positivity
      nlinarith
    exact lt_of_le_of_lt (le_trans hnorm (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)) hR
  have hz2 : Tendsto (fun r => ((compIter (K r) (y r) : ℕ) : ℤ_[2])) atTop (nhds negThirdPadic2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨R, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have h3norm2 : ‖(3 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp isUnit_three_padic
    have hmul3 : ‖(3 : ℤ_[2]) * (((compIter (K r) (y r) : ℕ) : ℤ_[2]) - negThirdPadic2)‖ =
        ‖((compIter (K r) (y r) : ℕ) : ℤ_[2]) - negThirdPadic2‖ := by rw [norm_mul, h3norm2, one_mul]
    rw [← hmul3]
    obtain ⟨_, ⟨h2dvd, hK_eq⟩, _⟩ := adelic_orbit_exact_trajectory (hK_ge r)
    have h2z : 2 * compIter (K r) (y r) = 3 ^ (K r - 1) - 1 := by
      rw [hK_eq]; exact Nat.mul_div_cancel' h2dvd
    have h6z : 2 * (3 * compIter (K r) (y r) + 1) = 3 ^ (K r) - 1 := by
      have h3K : 3 ^ (K r) = 3 * 3 ^ (K r - 1) := by
        have := hK_ge r; conv_lhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
      have h1 : 1 ≤ 3 ^ (K r - 1) := Nat.one_le_pow _ 3 (by decide)
      omega
    -- `2 ^ (r + 1) ∣ K r`, so `2 ^ (r + 3) ∣ 3 ^ (K r) - 1`, hence `2 ^ (r + 2) ∣ 3 * z + 1`!
    have h2r1_dvd : 2 ^ (r + 1) ∣ K r := by
      dsimp only [K]
      refine ⟨3 ^ r * d, ?_⟩
      have h6 : 6 ^ r = 2 ^ r * 3 ^ r := by rw [← mul_pow]; norm_num
      rw [h6, pow_succ']; ring
    have h2r2_dvd : 2 ^ (r + 1) ∣ 3 * compIter (K r) (y r) + 1 := by
      have hKne : K r ≠ 0 := by have := hK_ge r; omega
      set e := multiplicity 2 (K r)
      have he_ge : r + 1 ≤ e := (multiplicity_dvd_iff_le hKne).mp h2r1_dvd
      rcases (pow_multiplicity_dvd 2 (K r)) with ⟨m, hm⟩
      have hm_odd : Odd m := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro ⟨q, hq⟩
        have h2e1 : 2 ^ (e + 1) ∣ K r := ⟨q, by rw [hm, hq, pow_succ]; ring⟩
        have := (multiplicity_dvd_iff_le hKne).mp h2e1
        omega
      have hv := multiplicity_two_three_pow_even_sub_one (e := e) (m := m) (by omega) hm_odd
      rw [← hm] at hv
      have h3Kne : 3 ^ (K r) - 1 ≠ 0 := by
        have := hK_ge r
        have : 3 ^ 1 ≤ 3 ^ (K r) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hdvd_3K : 2 ^ (r + 2) ∣ 3 ^ (K r) - 1 :=
        (multiplicity_dvd_iff_le h3Kne).mpr (by omega)
      rw [← h6z, pow_succ'] at hdvd_3K
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hdvd_3K
    rcases h2r2_dvd with ⟨c, hc⟩
    have hdiff : (3 : ℤ_[2]) * (((compIter (K r) (y r) : ℕ) : ℤ_[2]) - negThirdPadic2) =
        (2 : ℤ_[2]) ^ (r + 1) * (c : ℤ_[2]) := by
      rw [mul_sub, three_mul_negThirdPadic2, sub_neg_eq_add]
      have hcast : (((3 * compIter (K r) (y r) + 1 : ℕ) : ℤ_[2])) =
          ((2 ^ (r + 1) * c : ℕ) : ℤ_[2]) := by exact_mod_cast hc
      push_cast at hcast; exact hcast
    rw [hdiff, norm_mul, norm_pow]
    have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
    rw [h2]
    have hnorm : (1 / 2 : ℝ) ^ (r + 1) * ‖(c : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ r := by
      have hc1 : ‖(c : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
      have hle : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (r + 1)]
    exact lt_of_le_of_lt (le_trans hnorm (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)) hR
  have hz3 : Tendsto (fun r => ((compIter (K r) (y r) : ℕ) : ℤ_[3])) atTop (nhds negHalfPadic3) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    refine ⟨R, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have h2norm3 : ‖(2 : ℤ_[3])‖ = 1 := by
      have hunit : IsUnit (2 : ℤ_[3]) :=
        isUnit_iff_exists_inv.mpr ⟨-negHalfPadic3, by rw [mul_neg, two_mul_negHalfPadic3, neg_neg]⟩
      exact PadicInt.isUnit_iff.mp hunit
    have hmul2 : ‖(2 : ℤ_[3]) * (((compIter (K r) (y r) : ℕ) : ℤ_[3]) - negHalfPadic3)‖ =
        ‖((compIter (K r) (y r) : ℕ) : ℤ_[3]) - negHalfPadic3‖ := by rw [norm_mul, h2norm3, one_mul]
    rw [← hmul2]
    obtain ⟨_, ⟨h2dvd, hK_eq⟩, _⟩ := adelic_orbit_exact_trajectory (hK_ge r)
    have h2z1 : 2 * compIter (K r) (y r) + 1 = 3 ^ (K r - 1) := by
      have h2z : 2 * compIter (K r) (y r) = 3 ^ (K r - 1) - 1 := by
        rw [hK_eq]; exact Nat.mul_div_cancel' h2dvd
      have h1 : 1 ≤ 3 ^ (K r - 1) := Nat.one_le_pow _ 3 (by decide)
      omega
    have hdiff : (2 : ℤ_[3]) * (((compIter (K r) (y r) : ℕ) : ℤ_[3]) - negHalfPadic3) =
        (3 : ℤ_[3]) ^ (K r - 1) := by
      rw [mul_sub, two_mul_negHalfPadic3, sub_neg_eq_add]
      have hcast : ((2 * compIter (K r) (y r) + 1 : ℕ) : ℤ_[3]) = ((3 ^ (K r - 1) : ℕ) : ℤ_[3]) := by
        exact_mod_cast h2z1
      push_cast at hcast; exact hcast
    rw [hdiff, norm_pow]
    have h3 : ‖(3 : ℤ_[3])‖ = 1 / 3 := by
      change ‖((3 : ℕ) : ℤ_[3])‖ = 1 / 3; simpa using PadicInt.norm_p (p := 3)
    rw [h3]
    have hle_exp : R ≤ K r - 1 := by have := hK_ge_r r; omega
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp) hR
  exact ⟨hy2.prodMk_nhds hy3, hz2.prodMk_nhds hz3⟩

/-- **Grand Adelic `ℤ_[2] × ℤ_[3]` Singular Global Lyapunov Obstruction**:
for EVERY weight `c : ℤ_[2] × ℤ_[3] → ℝ` that is merely continuous and strictly positive at the
TWO non-singular adelic points `(-2, negHalfPadic3)` and `(negThirdPadic2, negHalfPadic3)`
(**allowing ARBITRARY poles, discontinuities, or zeros at `-1`, `0`, `1`, etc. in BOTH `ℤ_[2]`
AND `ℤ_[3]`!**), EVERY fixed horizon `d ≥ 1`, EVERY `α > 0`, and EVERY `N₀ : ℕ`:
`c` CANNOT certify `d`-step power-law descent `c(T^d n) (T^d n)^α ≤ c(n) n^α` for all `n ≥ N₀`! -/
theorem no_singular_adelic_23_lyapunov_any_horizon {c : ℤ_[2] × ℤ_[3] → ℝ}
    (hc_start : ContinuousAt c (-2, negHalfPadic3)) (hpos_start : 0 < c (-2, negHalfPadic3))
    (hc_end : ContinuousAt c (negThirdPadic2, negHalfPadic3)) (hpos_end : 0 < c (negThirdPadic2, negHalfPadic3))
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (N₀ : ℕ) :
    ¬ (∀ n : ℕ, N₀ ≤ n →
        c (((compIter d n : ℕ) : ℤ_[2]), ((compIter d n : ℕ) : ℤ_[3])) * (compIter d n : ℝ) ^ α ≤
          c ((n : ℤ_[2]), (n : ℤ_[3])) * (n : ℝ) ^ α) := by
  intro hdesc
  let K : ℕ → ℕ := fun r => 2 * 6 ^ r * d
  let y : ℕ → ℕ := fun r => 3 * 2 ^ (K r - 1) - 2
  obtain ⟨ht_y, ht_z⟩ := adelic_orbit_tendsto_23 hd
  have hcy : Tendsto (fun r => c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3]))) atTop (nhds (c (-2, negHalfPadic3))) :=
    hc_start.tendsto.comp ht_y
  have hcz : Tendsto (fun r => c (((compIter (K r) (y r) : ℕ) : ℤ_[2]), ((compIter (K r) (y r) : ℕ) : ℤ_[3])))
      atTop (nhds (c (negThirdPadic2, negHalfPadic3))) :=
    hc_end.tendsto.comp ht_z
  rw [Metric.tendsto_atTop] at hcy hcz
  obtain ⟨R1, hR1⟩ := hcy (c (-2, negHalfPadic3)) hpos_start
  obtain ⟨R2, hR2⟩ := hcz (c (negThirdPadic2, negHalfPadic3) / 2) (by linarith)
  -- Choose `r` large enough that `c(y r) < 2 * c(start)`, `c(z r) > c(end) / 2`, orbit ≥ `N₀`, and `(3/2)^{K r}` dominates!
  have h32_gt1 : (1 : ℝ) < (3 : ℝ) / 2 := by norm_num
  have hpow_gt : ∃ R3 : ℕ, (4 * c (-2, negHalfPadic3) / c (negThirdPadic2, negHalfPadic3) + 1) * ((12 : ℝ) ^ α) <
      (((3 : ℝ) / 2) ^ α) ^ R3 :=
    pow_unbounded_of_one_lt _ (Real.one_lt_rpow h32_gt1 hα)
  obtain ⟨R3, hR3⟩ := hpow_gt
  let r := max (max R1 R2) (max (N₀ + 4) (R3 + 4))
  have hK_ge_r : r + 1 ≤ K r := by
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have h26 : 2 ^ r ≤ 6 ^ r := Nat.pow_le_pow_left (by decide) r
    dsimp only [K]; nlinarith
  have hK2 : 2 ≤ K r := by omega
  have hK_ge3 : 3 ≤ K r := by
    have : 4 ≤ r := le_trans (by omega : 4 ≤ N₀ + 4) (le_trans (le_max_left _ _) (le_max_right _ _))
    omega
  obtain ⟨hclimb, ⟨h2dvd, hK_eq⟩, _⟩ := adelic_orbit_exact_trajectory (K := K r) hK2
  -- Show `compIter (j * d) (y r) ≥ N₀` for all `j < 2 * 6 ^ r`, so iterating `hdesc` gives `L(z r) ≤ L(y r)`!
  have horb_ge : ∀ m < K r, N₀ ≤ compIter m (y r) := by
    have hK_ge_N : N₀ + 4 ≤ K r := by
      have : N₀ + 4 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have h2Km2 : N₀ + 1 ≤ 2 ^ (K r - 2) := by
      have hlt : K r - 2 < 2 ^ (K r - 2) := Nat.lt_two_pow_self; omega
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [compIter_zero]; dsimp only [y]
      have : 2 ^ (K r - 2) ≤ 2 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [hclimb m (by omega) (by omega)]
      have h3ge2 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
      have hmul : 2 ^ (K r - 1) ≤ 3 ^ m * 2 ^ (K r - 1 - m) := by
        have : 2 ^ (K r - 1) = 2 ^ m * 2 ^ (K r - 1 - m) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [this]; exact Nat.mul_le_mul_right _ h3ge2
      have : 2 ^ (K r - 2) ≤ 2 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have htele : ∀ j : ℕ, j ≤ 2 * 6 ^ r →
      c (((compIter (j * d) (y r) : ℕ) : ℤ_[2]), ((compIter (j * d) (y r) : ℕ) : ℤ_[3])) *
        (compIter (j * d) (y r) : ℝ) ^ α ≤
      c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjlt : j * d < K r := by
        dsimp only [K]; nlinarith
      have hstep := hdesc (compIter (j * d) (y r)) (horb_ge (j * d) hjlt)
      rw [← compIter_add, add_comm d (j * d), ← Nat.succ_mul] at hstep
      exact le_trans hstep (ih (by omega))
  have hLz_le_Ly :
      c (((compIter (K r) (y r) : ℕ) : ℤ_[2]), ((compIter (K r) (y r) : ℕ) : ℤ_[3])) *
        (compIter (K r) (y r) : ℝ) ^ α ≤
      c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α :=
    htele (2 * 6 ^ r) le_rfl
  -- Bound `c(y r) < 2 * c(-2, negHalfPadic3)` and `c(z r) > c(negThirdPadic2, negHalfPadic3) / 2`
  have hcy_lt : c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) < 2 * c (-2, negHalfPadic3) := by
    have h := hR1 r (le_trans (le_max_left R1 R2) (le_max_left _ _))
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hcz_gt : c (negThirdPadic2, negHalfPadic3) / 2 <
      c (((compIter (K r) (y r) : ℕ) : ℤ_[2]), ((compIter (K r) (y r) : ℕ) : ℤ_[3])) := by
    have h := hR2 r (le_trans (le_max_right R1 R2) (le_max_left _ _))
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  -- Exact size comparison `3 ^ (K r) * y r ≤ 12 * 2 ^ (K r) * z r`!
  set z := compIter (K r) (y r)
  have h2z : 2 * z = 3 ^ (K r - 1) - 1 := by
    rw [hK_eq]; exact Nat.mul_div_cancel' h2dvd
  have h3K : 3 ^ (K r) = 3 * 3 ^ (K r - 1) := by conv_lhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
  have h6z : 6 * z + 3 = 3 ^ (K r) := by
    have : 1 ≤ 3 ^ (K r - 1) := Nat.one_le_pow _ 3 (by decide); omega
  have hz_ge4 : 4 ≤ z := by
    have h9 : 9 ≤ 3 ^ (K r - 1) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hy_le : 2 * y r ≤ 3 * 2 ^ (K r) := by
    dsimp only [y]
    have : 2 * 2 ^ (K r - 1) = 2 ^ (K r) := by
      conv_rhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
    omega
  have hratio_nat : 3 ^ (K r) * y r ≤ 12 * 2 ^ (K r) * z := by
    have h1 : 3 ^ (K r) * (2 * y r) ≤ (6 * z + 3) * (3 * 2 ^ (K r)) := by
      rw [h6z]; exact Nat.mul_le_mul_left _ hy_le
    have h2 : (6 * z + 3) * (3 * 2 ^ (K r)) ≤ 24 * 2 ^ (K r) * z := by
      have : (6 * z + 3) * 3 ≤ 24 * z := by omega
      calc (6 * z + 3) * (3 * 2 ^ (K r)) = ((6 * z + 3) * 3) * 2 ^ (K r) := by ring
        _ ≤ (24 * z) * 2 ^ (K r) := Nat.mul_le_mul_right _ this
        _ = 24 * 2 ^ (K r) * z := by ring
    have : 2 * (3 ^ (K r) * y r) ≤ 2 * (12 * 2 ^ (K r) * z) := by
      calc 2 * (3 ^ (K r) * y r) = 3 ^ (K r) * (2 * y r) := by ring
        _ ≤ 24 * 2 ^ (K r) * z := le_trans h1 h2
        _ = 2 * (12 * 2 ^ (K r) * z) := by ring
    omega
  have hratio_R : ((3 : ℝ) / 2) ^ (K r) * (y r : ℝ) ≤ 12 * (z : ℝ) := by
    have hRn : (3 : ℝ) ^ (K r) * (y r : ℝ) ≤ 12 * (2 : ℝ) ^ (K r) * (z : ℝ) := by exact_mod_cast hratio_nat
    have h2p : (0 : ℝ) < (2 : ℝ) ^ (K r) := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ h2p]; linarith
  have hpow_R : (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α ≤ (12 : ℝ) ^ α * (z : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (by positivity) hratio_R (le_of_lt hα)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h1
    have hcomm : (((3 : ℝ) / 2) ^ (K r)) ^ α = (((3 : ℝ) / 2) ^ α) ^ (K r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rwa [hcomm] at h1
  have hy_pos : 0 < y r := by
    have : 2 ≤ 2 ^ (K r - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [y]; omega
  have hy_posR : (0 : ℝ) < (y r : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hy_pos) α
  have hz_posR : (0 : ℝ) < (z : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) α
  have hchain : (c (negThirdPadic2, negHalfPadic3) / 2) * (z : ℝ) ^ α <
      (2 * c (-2, negHalfPadic3)) * (y r : ℝ) ^ α := by
    have h1 : (c (negThirdPadic2, negHalfPadic3) / 2) * (z : ℝ) ^ α <
        c (((z : ℕ) : ℤ_[2]), ((z : ℕ) : ℤ_[3])) * (z : ℝ) ^ α := mul_lt_mul_of_pos_right hcz_gt hz_posR
    have h2 : c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α <
        (2 * c (-2, negHalfPadic3)) * (y r : ℝ) ^ α := mul_lt_mul_of_pos_right hcy_lt hy_posR
    linarith
  have hz_lt : (z : ℝ) ^ α < (4 * c (-2, negHalfPadic3) / c (negThirdPadic2, negHalfPadic3)) * (y r : ℝ) ^ α := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpos_end]; linarith
  have hK_ge_R3 : R3 ≤ K r := by
    have : R3 + 4 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have hpow_mono : (((3 : ℝ) / 2) ^ α) ^ R3 ≤ (((3 : ℝ) / 2) ^ α) ^ (K r) :=
    pow_le_pow_right₀ (le_of_lt (Real.one_lt_rpow h32_gt1 hα)) hK_ge_R3
  have h12_pos : (0 : ℝ) < (12 : ℝ) ^ α := by positivity
  have hcontra : (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α <
      (12 : ℝ) ^ α * ((4 * c (-2, negHalfPadic3) / c (negThirdPadic2, negHalfPadic3)) * (y r : ℝ) ^ α) :=
    lt_of_le_of_lt hpow_R (mul_lt_mul_of_pos_left hz_lt h12_pos)
  nlinarith

end Adelic23Obstruction

/-!
## §4. Complete `{3, 5, 8}` Equality Classification (`[IT3A]`) & Exact All-`b` Mod-`8` Sharpness (`[IT3B]`)
-/

section SuperHalvingEqualityAndModEightSharpness

/-- **Complete `{3, 5, 8}` Equality Classification for `A(n) = -num(J(n))` (`[IT3A]`)**:
for EVERY `n > 0` with minimal first hit `compIter t n = 1` (`∀ j < t, compIter j n ≠ 1`),
`n ∉ {1, 2, 4}`, and `q ∈ ℤ[1/3]` with `J(n) = ratToPadicInt q`:
**`-q.num = (2 : ℤ) ^ (t - 3) ↔ n = 3 ∨ n = 5 ∨ n = 8`**!
(Because every odd step halves `A` exactly while every even step strictly super-halves `A` by
`(A - 3^{e-1})/2 < A/2`, and `{3, 5, 8}` is the UNIQUE pure-odd backward chain from `8` since `3 ∤ 3m + 1`!) -/
theorem bitFlip_num_sharp_equality_iff_three_five_eight {n t : ℕ} (hn : 0 < n)
    (ht : compIter t n = 1) (hmin : ∀ j < t, compIter j n ≠ 1)
    (hn1 : n ≠ 1) (hn2 : n ≠ 2) (hn4 : n ≠ 4)
    {q : ℚ} (h3q : IsThreeLocalInt q) (hJq : bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q) :
    -q.num = (2 : ℤ) ^ (t - 3) ↔ n = 3 ∨ n = 5 ∨ n = 8 := by
  have hloc_q := isTwoLocal_of_isThreeLocalInt h3q
  -- Prove by induction on `t` generalizing `n, q`
  suffices hmain : ∀ (k m : ℕ), 0 < m → compIter k m = 1 → (∀ j < k, compIter j m ≠ 1) →
      m ≠ 1 → m ≠ 2 → m ≠ 4 →
      ∀ r : ℚ, IsThreeLocalInt r → bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt r →
      (-r.num = (2 : ℤ) ^ (k - 3) ↔ m = 3 ∨ m = 5 ∨ m = 8) by
    exact hmain t n hn ht hmin hn1 hn2 hn4 q h3q hJq
  intro k
  induction k with
  | zero =>
    intro m _ h1 _ hm1; rw [compIter_zero] at h1; exact absurd h1 hm1
  | succ k ih =>
    intro m hm hk hmin_k hm1 hm2 hm4 r h3r hJr
    obtain ⟨r0, h3r0, hJr0, _, hden_r, hk3, hA_ge, hnext_half⟩ :=
      bitFlip_num_exact_one_step_halving_lyapunov hm hk hmin_k hm1 hm2 hm4
    have hrr0 : r = r0 := ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3r)
      (isTwoLocal_of_isThreeLocalInt h3r0) (hJr.symm.trans hJr0)
    subst hrr0
    by_cases hm8 : m = 8
    · subst hm8
      have hk2 : k = 2 := by
        have h3 : compIter 3 8 = 1 := rfl
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp [compIter, compStep] at hk
        · exact hmin_k 3 (by omega) h3
      subst hk2
      have h8val : r = -(1 : ℚ) / 9 := by
        have hloc8 : IsTwoLocal (-(1 : ℚ) / 9) := by rw [isTwoLocal_iff_odd_den]; norm_num
        apply ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3r) hloc8
        rw [← hJr]
        have h1 : bitFlipInvolution (1 : ℤ_[2]) = 2 := bitFlipInvolution_small_values.2.2.1
        have h2 : bitFlipInvolution (2 : ℤ_[2]) = 1 := bitFlipInvolution_small_values.2.2.2.1
        have h4 : (3 : ℤ_[2]) * bitFlipInvolution (4 : ℤ_[2]) + 1 = 2 := by
          have := bitFlipInvolution_two_mul 2; rw [h2] at this; simpa [show (2 : ℤ_[2]) * 2 = 4 by norm_num] using this
        have h8 : (3 : ℤ_[2]) * bitFlipInvolution (8 : ℤ_[2]) + 1 = 2 * bitFlipInvolution (4 : ℤ_[2]) := by
          have := bitFlipInvolution_two_mul 4; simpa [show (2 : ℤ_[2]) * 4 = 8 by norm_num] using this
        have h9 : (9 : ℤ_[2]) * bitFlipInvolution (8 : ℤ_[2]) = -1 := by
          linear_combination 3 * h8 + 2 * h4
        have hmul := den_mul_ratToPadicInt hloc8
        have hnum8 : (-(1 : ℚ) / 9).num = -1 := by norm_num
        have hden8 : (-(1 : ℚ) / 9).den = 9 := by norm_num
        rw [hnum8, hden8] at hmul
        apply mul_left_cancel₀ (isUnit_three_padic.mul isUnit_three_padic).ne_zero
        have h33 : (3 : ℤ_[2]) * 3 = 9 := by norm_num
        rw [h33]
        simpa using h9.trans hmul.symm
      rw [h8val]; norm_num
    · -- `m ≠ 8`: relate `r` to `r'` of `compStep m`!
      have hnext_pos : 0 < compStep m := by unfold compStep; split_ifs <;> omega
      have hnext_hit : compIter k (compStep m) = 1 := by rwa [← compIter_succ]
      have hnext_min : ∀ j < k, compIter j (compStep m) ≠ 1 := fun j hj => by
        have := hmin_k (j + 1) (by omega); rwa [compIter_succ] at this
      have hnext_ne1 : compStep m ≠ 1 := fun h => hmin_k 1 (by omega) (by simpa [compIter] using h)
      have hnext_ne2 : compStep m ≠ 2 := by
        intro h2
        have hhit2 : compIter 2 m = 1 := by change compStep (compStep m) = 1; rw [h2]; rfl
        by_cases hlt : 2 < k + 1
        · exact hmin_k 2 hlt hhit2
        · omega
      have hnext_ne4 : compStep m ≠ 4 := by
        intro h4; unfold compStep at h4; split_ifs at h4 <;> omega
      obtain ⟨r', h3r', hJr', _, hden_r', hk'3, hA'_ge, _⟩ :=
        bitFlip_num_exact_one_step_halving_lyapunov hnext_pos hnext_hit hnext_min hnext_ne1 hnext_ne2 hnext_ne4
      have hloc_r := isTwoLocal_of_isThreeLocalInt h3r
      have hloc_r' := isTwoLocal_of_isThreeLocalInt h3r'
      have he_step : evenStepsCount m (k + 1) =
          (if m % 2 = 0 then 1 else 0) + evenStepsCount (compStep m) k := by
        unfold evenStepsCount
        have hsplit : Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hx; by_cases hx0 : x = 0
            · left; exact hx0
            · right; exact ⟨x - 1, by omega, by omega⟩
          · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
        rw [hsplit, Finset.filter_insert]
        have h0not : (0 : ℕ) ∉ ((Finset.range k).image (· + 1)).filter (fun j => compIter j m % 2 = 0) := by simp
        have himg : (((Finset.range k).image (· + 1)).filter (fun j => compIter j m % 2 = 0)).card =
            ((Finset.range k).filter (fun j => compIter j (compStep m) % 2 = 0)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => by omega)]
          congr 1
        simp only [compIter_zero]
        by_cases he0 : m % 2 = 0
        · simp only [he0, ↓reduceIte]; rw [Finset.card_insert_of_notMem h0not, himg]; omega
        · simp only [he0, ↓reduceIte]; rw [himg, zero_add]
      by_cases he : m % 2 = 0
      · -- Even step (`m ≠ 8`): `-r.num = 2 * (-r'.num) + r'.den > 2 * (-r'.num) ≥ 2 ^ (k + 1 - 3)`!
        have hm_eq : (m : ℤ_[2]) = 2 * ((compStep m : ℕ) : ℤ_[2]) := by
          have : m = 2 * compStep m := by rw [compStep_even he]; omega
          exact_mod_cast this
        have hrec := bitFlipInvolution_two_mul ((compStep m : ℕ) : ℤ_[2])
        rw [← hm_eq, hJr, hJr'] at hrec
        have h3r_eq : 3 * r + 1 = 2 * r' := by
          have h3loc : IsTwoLocal (3 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
          have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
          have h1loc : IsTwoLocal (1 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
          have hadd_loc : IsTwoLocal (3 * r + 1) := by
            rw [isTwoLocal_iff_odd_den] at h3loc hloc_r h1loc ⊢
            exact Odd.of_dvd_nat ((Odd.of_dvd_nat (h3loc.mul hloc_r) (Rat.mul_den_dvd _ _)).mul h1loc)
              (Rat.add_den_dvd _ _)
          have hmul2_loc : IsTwoLocal (2 * r') := by
            rw [isTwoLocal_iff_odd_den] at h2loc hloc_r' ⊢
            exact Odd.of_dvd_nat (h2loc.mul hloc_r') (Rat.mul_den_dvd _ _)
          apply ratToPadicInt_injective hadd_loc hmul2_loc
          apply PadicInt.coe_inj.mp
          rw [ratToPadicInt_coe_padic hadd_loc, ratToPadicInt_coe_padic hmul2_loc]
          have hcoe_r := ratToPadicInt_coe_padic hloc_r
          have hcoe_r' := ratToPadicInt_coe_padic hloc_r'
          have hrecQ := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hrec
          push_cast at hrecQ
          rw [hcoe_r, hcoe_r'] at hrecQ
          have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
          simpa [h2c, h3c] using hrecQ
        have hden_rel : r.den = 3 * r'.den := by
          simp only [he, ↓reduceIte] at he_step
          rw [hden_r, hden_r']
          have he'_ge1 : 1 ≤ evenStepsCount (compStep m) k := by
            obtain ⟨_, _, _, h1, _, _, _, _⟩ :=
              bitFlip_num_exact_one_step_halving_lyapunov hnext_pos hnext_hit hnext_min hnext_ne1 hnext_ne2 hnext_ne4
            exact h1
          have hsub : evenStepsCount m (k + 1) - 1 = (evenStepsCount (compStep m) k - 1) + 1 := by omega
          rw [hsub, pow_succ']
        have hnum_rel : r.num + (r'.den : ℤ) = 2 * r'.num := by
          have h1 := (Rat.num_div_den r).symm; have h2 := (Rat.num_div_den r').symm
          rw [h1, h2, hden_rel] at h3r_eq
          have hd_ne : (r'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r'.den_nz
          push_cast at h3r_eq; field_simp [hd_ne] at h3r_eq
          have : (r.num : ℚ) + (r'.den : ℚ) = 2 * (r'.num : ℚ) := by linarith
          exact_mod_cast this
        have hgt : (2 : ℤ) ^ (k + 1 - 3) < -r.num := by
          have hsub : k + 1 - 3 = (k - 3) + 1 := by omega
          have hden_pos : (0 : ℤ) < (r'.den : ℤ) := Int.natCast_pos.mpr r'.den_pos
          rw [hsub, pow_succ']; omega
        constructor
        · intro heq; omega
        · rintro (rfl | rfl | rfl) <;> omega
      · -- Odd step (`m` odd): `-r.num = 2 * (-r'.num)`, so equality iff `compStep m ∈ {3, 5, 8}` iff `m ∈ {3, 5}`!
        have ho : m % 2 = 1 := by omega
        have hm_eq : (m : ℤ_[2]) = 2 * (((m / 2 : ℕ) : ℤ_[2])) + 1 := by
          have hnat : m = 2 * (m / 2) + 1 := by omega
          have hcast := congrArg (Nat.cast : ℕ → ℤ_[2]) hnat
          push_cast at hcast; exact hcast
        have hst_eq : (compStep m : ℤ_[2]) = 3 * (((m / 2 : ℕ) : ℤ_[2])) + 2 := by
          have hnat : compStep m = 3 * (m / 2) + 2 := by rw [compStep_odd ho]; omega
          have hcast := congrArg (Nat.cast : ℕ → ℤ_[2]) hnat
          push_cast at hcast; exact hcast
        have hrec := bitFlipInvolution_two_mul_add_one ((m / 2 : ℕ) : ℤ_[2])
        rw [← hm_eq, ← hst_eq, hJr, hJr'] at hrec
        have hr_eq2 : r = 2 * r' := by
          have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
          have hmul2_loc : IsTwoLocal (2 * r') := by
            rw [isTwoLocal_iff_odd_den] at h2loc hloc_r' ⊢
            exact Odd.of_dvd_nat (h2loc.mul hloc_r') (Rat.mul_den_dvd _ _)
          apply ratToPadicInt_injective hloc_r hmul2_loc
          apply PadicInt.coe_inj.mp
          rw [ratToPadicInt_coe_padic hloc_r, ratToPadicInt_coe_padic hmul2_loc]
          have hcoe_r := ratToPadicInt_coe_padic hloc_r
          have hcoe_r' := ratToPadicInt_coe_padic hloc_r'
          have hrecQ := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hrec
          push_cast at hrecQ
          rw [hcoe_r, hcoe_r'] at hrecQ
          have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          simpa [h2c] using hrecQ
        have hden_rel : r.den = r'.den := by
          simp only [he, ↓reduceIte, zero_add] at he_step
          rw [hden_r, hden_r', he_step]
        have hnum_rel : r.num = 2 * r'.num := by
          have h1 := (Rat.num_div_den r).symm; have h2 := (Rat.num_div_den r').symm
          rw [h1, h2, hden_rel] at hr_eq2
          have hd_ne : (r'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r'.den_nz
          field_simp [hd_ne] at hr_eq2
          have : (r.num : ℚ) = 2 * (r'.num : ℚ) := by linarith
          exact_mod_cast this
        have hih := ih (compStep m) hnext_pos hnext_hit hnext_min hnext_ne1 hnext_ne2 hnext_ne4 r' h3r' hJr'
        have hsub : k + 1 - 3 = (k - 3) + 1 := by omega
        have heq_iff : -r.num = (2 : ℤ) ^ (k + 1 - 3) ↔ -r'.num = (2 : ℤ) ^ (k - 3) := by
          rw [hnum_rel, hsub, pow_succ']; omega
        rw [heq_iff, hih]
        have hst_val : compStep m = (3 * m + 1) / 2 := compStep_odd ho
        rw [hst_val]
        omega

/-- **Exact Closed Form of `J(2 ^ b)` in `ℤ_[2]`**:
for EVERY `b ≥ 1`, `(3 : ℤ_[2]) ^ (b - 1) * (bitFlipInvolution ((2 ^ b : ℕ) : ℤ_[2]) + 1) = (2 : ℤ_[2]) ^ b`! -/
theorem bitFlip_two_pow_closed_form {b : ℕ} (hb : 1 ≤ b) :
    (3 : ℤ_[2]) ^ (b - 1) * (bitFlipInvolution ((2 ^ b : ℕ) : ℤ_[2]) + 1) = (2 : ℤ_[2]) ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.add_sub_cancel, pow_zero, one_mul]
    have h2 : ((2 ^ (0 + 1) : ℕ) : ℤ_[2]) = 2 := by norm_num
    rw [h2, bitFlipInvolution_small_values.2.2.2.1]; norm_num
  | succ k ih =>
    have hrec := bitFlipInvolution_two_mul ((2 ^ (k + 1) : ℕ) : ℤ_[2])
    have hcast : (2 : ℤ_[2]) * ((2 ^ (k + 1) : ℕ) : ℤ_[2]) = ((2 ^ (k + 1 + 1) : ℕ) : ℤ_[2]) := by
      push_cast; rw [← pow_succ']
    rw [hcast] at hrec
    have hstep : (3 : ℤ_[2]) * (bitFlipInvolution ((2 ^ (k + 1 + 1) : ℕ) : ℤ_[2]) + 1) =
        2 * (bitFlipInvolution ((2 ^ (k + 1) : ℕ) : ℤ_[2]) + 1) := by
      linear_combination hrec
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc (3 : ℤ_[2]) ^ (k + 1) * (bitFlipInvolution ((2 ^ (k + 1 + 1) : ℕ) : ℤ_[2]) + 1)
        = (3 : ℤ_[2]) ^ k * ((3 : ℤ_[2]) * (bitFlipInvolution ((2 ^ (k + 1 + 1) : ℕ) : ℤ_[2]) + 1)) := by
          rw [pow_succ']; ring
      _ = (3 : ℤ_[2]) ^ k * (2 * (bitFlipInvolution ((2 ^ (k + 1) : ℕ) : ℤ_[2]) + 1)) := by rw [hstep]
      _ = 2 * ((3 : ℤ_[2]) ^ k * (bitFlipInvolution ((2 ^ (k + 1) : ℕ) : ℤ_[2]) + 1)) := by ring
      _ = 2 * (2 : ℤ_[2]) ^ (k + 1) := by rw [ih (by omega)]
      _ = (2 : ℤ_[2]) ^ (k + 1 + 1) := by rw [← pow_succ']

/-- **Exact All-`b` Mod-`8` Sharpness of `(J(z + 2^b) - J(z)) / 2^b` (`[IT3B]`)**:
for EVERY `b ≥ 1`:
1. at `z = 0`: `J(0 + 2^b) - J(0) ≡ (if Odd b then 1 else 3) * 2^b (mod 2^{b + 3})`,
2. at `z = 2^b`: `J(2^b + 2^b) - J(2^b) ≡ (if Odd b then 5 else 7) * 2^b (mod 2^{b + 3})`,
3. **Sharpness Obstruction**: NO constant `c : ℤ_[2]` satisfies
   `∀ z : ℤ_[2], 2^{b + 3} ∣ (J(z + 2^b) - J(z) - c * 2^b)` — proving Stage 320's `mod 2^{b + 2}`
   congruence is `100%` sharp for EVERY `b ≥ 1`! -/
theorem bitFlip_add_two_pow_exact_mod_eight_sharpness {b : ℕ} (hb : 1 ≤ b) :
    (2 : ℤ_[2]) ^ (b + 3) ∣
      (bitFlipInvolution (0 + (2 : ℤ_[2]) ^ b) - bitFlipInvolution 0 -
        (if Odd b then (1 : ℤ_[2]) else 3) * (2 : ℤ_[2]) ^ b) ∧
    (2 : ℤ_[2]) ^ (b + 3) ∣
      (bitFlipInvolution ((2 : ℤ_[2]) ^ b + (2 : ℤ_[2]) ^ b) - bitFlipInvolution ((2 : ℤ_[2]) ^ b) -
        (if Odd b then (5 : ℤ_[2]) else 7) * (2 : ℤ_[2]) ^ b) ∧
    ¬ (∃ c : ℤ_[2], ∀ z : ℤ_[2],
      (2 : ℤ_[2]) ^ (b + 3) ∣
        (bitFlipInvolution (z + (2 : ℤ_[2]) ^ b) - bitFlipInvolution z - c * (2 : ℤ_[2]) ^ b)) := by
  have h3pow_mod8 : ∀ k : ℕ, (8 : ℤ_[2]) ∣ ((3 : ℤ_[2]) ^ k - (if Even k then 1 else 3)) := by
    intro k
    by_cases he : Even k
    · rcases he with ⟨t, rfl⟩
      have h1 : 3 ^ (2 * t) % 8 = 1 := three_pow_even_mod_eight t
      have hge : 1 ≤ 3 ^ (2 * t) := Nat.one_le_pow _ 3 (by decide)
      have hd : (8 : ℕ) ∣ 3 ^ (2 * t) - 1 := by omega
      rcases hd with ⟨q, hq⟩
      refine ⟨(q : ℤ_[2]), ?_⟩
      simp only [show Even (t + t) from ⟨t, rfl⟩, ↓reduceIte]
      have hcast : ((3 ^ (2 * t) - 1 : ℕ) : ℤ_[2]) = ((8 * q : ℕ) : ℤ_[2]) := by exact_mod_cast hq
      rw [Nat.cast_sub hge] at hcast; push_cast at hcast
      rw [show t + t = 2 * t by omega]; exact hcast
    · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := by
        rcases Nat.not_even_iff_odd.mp he with ⟨t, ht⟩; exact ⟨t, ht⟩
      have h3 : 3 ^ (2 * t + 1) % 8 = 3 := three_pow_odd_mod_eight t
      have hge : 3 ≤ 3 ^ (2 * t + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hd : (8 : ℕ) ∣ 3 ^ (2 * t + 1) - 3 := by omega
      rcases hd with ⟨q, hq⟩
      refine ⟨(q : ℤ_[2]), ?_⟩
      simp only [show ¬ Even (2 * t + 1) by intro ⟨u, hu⟩; omega, ↓reduceIte]
      have hcast : ((3 ^ (2 * t + 1) - 3 : ℕ) : ℤ_[2]) = ((8 * q : ℕ) : ℤ_[2]) := by exact_mod_cast hq
      rw [Nat.cast_sub hge] at hcast; push_cast at hcast; exact hcast
  have h0 : bitFlipInvolution 0 = -1 := bitFlipInvolution_small_values.1
  have hcl_b := bitFlip_two_pow_closed_form hb
  have hcl_b1 := bitFlip_two_pow_closed_form (show 1 ≤ b + 1 by omega)
  have hunit_3pow : ∀ k : ℕ, IsUnit ((3 : ℤ_[2]) ^ k) := fun k => isUnit_three_padic.pow k
  have hpart1 : (2 : ℤ_[2]) ^ (b + 3) ∣
      (bitFlipInvolution (0 + (2 : ℤ_[2]) ^ b) - bitFlipInvolution 0 -
        (if Odd b then (1 : ℤ_[2]) else 3) * (2 : ℤ_[2]) ^ b) := by
    rw [zero_add, h0, sub_neg_eq_add]
    rw [← (hunit_3pow (b - 1)).dvd_mul_left]
    have h2b_cast : ((2 ^ b : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ b := by push_cast; rfl
    rw [h2b_cast] at hcl_b
    have hrew : (3 : ℤ_[2]) ^ (b - 1) * (bitFlipInvolution ((2 : ℤ_[2]) ^ b) + 1 -
          (if Odd b then (1 : ℤ_[2]) else 3) * (2 : ℤ_[2]) ^ b) =
        (2 : ℤ_[2]) ^ b * (1 - (if Odd b then (1 : ℤ_[2]) else 3) * (3 : ℤ_[2]) ^ (b - 1)) := by
      linear_combination hcl_b
    rw [hrew, pow_add]
    refine mul_dvd_mul_left ((2 : ℤ_[2]) ^ b) ?_
    have h8eq : (2 : ℤ_[2]) ^ 3 = 8 := by norm_num
    rw [h8eq]
    by_cases hob : Odd b
    · simp only [hob, ↓reduceIte, one_mul]
      have hev : Even (b - 1) := by rcases hob with ⟨t, rfl⟩; exact ⟨t, by omega⟩
      have hd := h3pow_mod8 (b - 1)
      simp only [hev, ↓reduceIte] at hd
      rcases hd with ⟨q, hq⟩
      exact ⟨-q, by linear_combination -hq⟩
    · simp only [hob, ↓reduceIte]
      have hnev : ¬ Even (b - 1) := by
        intro ⟨t, ht⟩; exact hob ⟨t, by omega⟩
      have hd := h3pow_mod8 (b - 1)
      simp only [hnev, ↓reduceIte] at hd
      rcases hd with ⟨q, hq⟩
      exact ⟨-3 * q - 1, by linear_combination -3 * hq⟩
  have hpart2 : (2 : ℤ_[2]) ^ (b + 3) ∣
      (bitFlipInvolution ((2 : ℤ_[2]) ^ b + (2 : ℤ_[2]) ^ b) - bitFlipInvolution ((2 : ℤ_[2]) ^ b) -
        (if Odd b then (5 : ℤ_[2]) else 7) * (2 : ℤ_[2]) ^ b) := by
    have hsum2 : (2 : ℤ_[2]) ^ b + (2 : ℤ_[2]) ^ b = (2 : ℤ_[2]) ^ (b + 1) := by rw [pow_succ']; ring
    rw [hsum2]
    rw [← (hunit_3pow b).dvd_mul_left]
    have h2b_cast : ((2 ^ b : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ b := by push_cast; rfl
    have h2b1_cast : ((2 ^ (b + 1) : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ (b + 1) := by push_cast; rfl
    rw [h2b_cast] at hcl_b
    rw [h2b1_cast, Nat.add_sub_cancel] at hcl_b1
    have h3pow_eq : (3 : ℤ_[2]) ^ b = 3 * (3 : ℤ_[2]) ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hdiff_id : (3 : ℤ_[2]) ^ b * (bitFlipInvolution ((2 : ℤ_[2]) ^ (b + 1)) - bitFlipInvolution ((2 : ℤ_[2]) ^ b)) =
        -(2 : ℤ_[2]) ^ b := by
      have h1 : (3 : ℤ_[2]) ^ b * (bitFlipInvolution ((2 : ℤ_[2]) ^ b) + 1) = 3 * (2 : ℤ_[2]) ^ b := by
        rw [h3pow_eq, mul_assoc, hcl_b]
      have h2 : (2 : ℤ_[2]) ^ (b + 1) = 2 * (2 : ℤ_[2]) ^ b := by rw [pow_succ']
      linear_combination hcl_b1 - h1 + h2
    have hrew : (3 : ℤ_[2]) ^ b * (bitFlipInvolution ((2 : ℤ_[2]) ^ (b + 1)) - bitFlipInvolution ((2 : ℤ_[2]) ^ b) -
          (if Odd b then (5 : ℤ_[2]) else 7) * (2 : ℤ_[2]) ^ b) =
        (2 : ℤ_[2]) ^ b * (-1 - (if Odd b then (5 : ℤ_[2]) else 7) * (3 : ℤ_[2]) ^ b) := by
      linear_combination hdiff_id
    rw [hrew, pow_add]
    refine mul_dvd_mul_left ((2 : ℤ_[2]) ^ b) ?_
    have h8eq : (2 : ℤ_[2]) ^ 3 = 8 := by norm_num
    rw [h8eq]
    by_cases hob : Odd b
    · simp only [hob, ↓reduceIte]
      have hnev : ¬ Even b := Nat.not_even_iff_odd.mpr hob
      have hd := h3pow_mod8 b
      simp only [hnev, ↓reduceIte] at hd
      rcases hd with ⟨q, hq⟩
      exact ⟨-5 * q - 2, by linear_combination -5 * hq⟩
    · simp only [hob, ↓reduceIte]
      have hev : Even b := Nat.not_odd_iff_even.mp hob
      have hd := h3pow_mod8 b
      simp only [hev, ↓reduceIte] at hd
      rcases hd with ⟨q, hq⟩
      exact ⟨-7 * q - 1, by linear_combination -7 * hq⟩
  refine ⟨hpart1, hpart2, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc 0
  have h2 := hc ((2 : ℤ_[2]) ^ b)
  have hd1 := dvd_sub hpart1 h1
  have hd2 := dvd_sub hpart2 h2
  have hd_diff := dvd_sub hd2 hd1
  -- Simplify difference: `4 * 2^b` divides into `2^(b+3)` — IMPOSSIBLE!
  have h4_eq : ((if Odd b then (5 : ℤ_[2]) else 7) - (if Odd b then (1 : ℤ_[2]) else 3)) = 4 := by
    by_cases hob : Odd b <;> simp [hob] <;> norm_num
  have h4_dvd : (2 : ℤ_[2]) ^ (b + 3) ∣ ((2 : ℤ_[2]) ^ b * 4) := by
    have hrew : (bitFlipInvolution ((2 : ℤ_[2]) ^ b + (2 : ℤ_[2]) ^ b) - bitFlipInvolution ((2 : ℤ_[2]) ^ b) -
          (if Odd b then (5 : ℤ_[2]) else 7) * (2 : ℤ_[2]) ^ b) -
        (bitFlipInvolution ((2 : ℤ_[2]) ^ b + (2 : ℤ_[2]) ^ b) - bitFlipInvolution ((2 : ℤ_[2]) ^ b) - c * (2 : ℤ_[2]) ^ b) -
        ((bitFlipInvolution (0 + (2 : ℤ_[2]) ^ b) - bitFlipInvolution 0 -
          (if Odd b then (1 : ℤ_[2]) else 3) * (2 : ℤ_[2]) ^ b) -
        (bitFlipInvolution (0 + (2 : ℤ_[2]) ^ b) - bitFlipInvolution 0 - c * (2 : ℤ_[2]) ^ b)) =
        -((2 : ℤ_[2]) ^ b * 4) := by
      linear_combination -(2 : ℤ_[2]) ^ b * h4_eq
    rw [hrew] at hd_diff
    exact dvd_neg.mp hd_diff
  rw [pow_add] at h4_dvd
  have h8_dvd_4 : (2 : ℤ_[2]) ^ 3 ∣ (4 : ℤ_[2]) :=
    (mul_dvd_mul_iff_left (pow_ne_zero b two_ne_zero_padic)).mp h4_dvd
  have h8Z : (8 : ℤ_[2]) ∣ (4 : ℤ_[2]) := by simpa [show (2 : ℤ_[2]) ^ 3 = 8 by norm_num] using h8_dvd_4
  rcases h8Z with ⟨u, hu⟩
  have hmod := congrArg (PadicInt.toZModPow (p := 2) 3) hu
  have h8zero : PadicInt.toZModPow (p := 2) 3 (8 : ℤ_[2]) = 0 := by
    have : (8 : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := by
      rw [PadicInt.ker_toZModPow (p := 2) 3, Ideal.mem_span_singleton]
      exact ⟨1, by norm_num⟩
    exact this
  rw [map_mul, map_ofNat, h8zero, zero_mul] at hmod
  exact (by decide : (4 : ZMod (2 ^ 3)) ≠ 0) hmod

end SuperHalvingEqualityAndModEightSharpness

/-!
## §5. Master Capstone
-/

/-- **Phase 25 Pillar 3 Batch 3 Master Capstone**:
unconditionally bundles:
1. Grand Singular `(v_2, v_3)`-Valuation + Arbitrary Mod-`M` Bounded-Variable-Horizon Lyapunov Obstruction
   (`no_singular_v2_v3_periodic_lyapunov_bounded_horizon`),
2. Grand Adelic `ℤ_[2] × ℤ_[3]` Singular Global Lyapunov Obstruction allowing arbitrary poles at `{-1, 0}`
   (`no_singular_adelic_23_lyapunov_any_horizon`),
3. Complete `{3, 5, 8}` Equality Classification for `A(n) = -num(J(n))` (`[IT3A]`),
4. Exact All-`b` Mod-`8` Sharpness of `(J(z + 2^b) - J(z)) / 2^b` (`[IT3B]`). -/
theorem adelic_singular_lyapunov_barriers_and_bitFlip_sharpness_master :
    (∀ M D : ℕ, 1 ≤ M → 1 ≤ D →
      ∀ g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ, (∀ a b c e u, 0 < g a b c e u) →
      ∀ α : ℝ, 0 < α → ∀ N₀ : ℕ,
      let L : ℕ → ℝ := fun n =>
        g (multiplicity 2 n) (multiplicity 2 (n + 1))
          (multiplicity 3 n) (multiplicity 3 (n + 1)) (n % M) * (n : ℝ) ^ α
      ¬ (∀ n : ℕ, N₀ ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ L (compIter j n) ≤ L n)) ∧
    (∀ c : ℤ_[2] × ℤ_[3] → ℝ,
      ContinuousAt c (-2, negHalfPadic3) → 0 < c (-2, negHalfPadic3) →
      ContinuousAt c (negThirdPadic2, negHalfPadic3) → 0 < c (negThirdPadic2, negHalfPadic3) →
      ∀ d : ℕ, 1 ≤ d → ∀ α : ℝ, 0 < α → ∀ N₀ : ℕ,
      ¬ (∀ n : ℕ, N₀ ≤ n →
        c (((compIter d n : ℕ) : ℤ_[2]), ((compIter d n : ℕ) : ℤ_[3])) * (compIter d n : ℝ) ^ α ≤
          c ((n : ℤ_[2]), (n : ℤ_[3])) * (n : ℝ) ^ α)) ∧
    (∀ n t : ℕ, 0 < n → compIter t n = 1 → (∀ j < t, compIter j n ≠ 1) →
      n ≠ 1 → n ≠ 2 → n ≠ 4 → ∀ q : ℚ, IsThreeLocalInt q →
      bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q →
      (-q.num = (2 : ℤ) ^ (t - 3) ↔ n = 3 ∨ n = 5 ∨ n = 8)) ∧
    (∀ b : ℕ, 1 ≤ b →
      ¬ (∃ c : ℤ_[2], ∀ z : ℤ_[2],
        (2 : ℤ_[2]) ^ (b + 3) ∣
          (bitFlipInvolution (z + (2 : ℤ_[2]) ^ b) - bitFlipInvolution z - c * (2 : ℤ_[2]) ^ b))) :=
  ⟨fun _ _ hM hD _ hg _ hα N₀ => no_singular_v2_v3_periodic_lyapunov_bounded_horizon hM hD hg hα N₀,
   fun _ hcs hps hce hpe _ hd _ hα N₀ =>
     no_singular_adelic_23_lyapunov_any_horizon hcs hps hce hpe hd hα N₀,
   fun _ _ hn ht hmin h1 h2 h4 _ h3q hJq =>
     bitFlip_num_sharp_equality_iff_three_five_eight hn ht hmin h1 h2 h4 h3q hJq,
   fun _ hb => (bitFlip_add_two_pow_exact_mod_eight_sharpness hb).2.2⟩

end AdelicSingularLyapunovBarriersAndBitFlipSharpness

end
