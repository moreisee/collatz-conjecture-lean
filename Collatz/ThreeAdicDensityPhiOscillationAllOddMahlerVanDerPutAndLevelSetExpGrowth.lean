module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.TwoAdicMahlerAndVanDerPut
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Collatz.TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
public import Collatz.TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
public import Collatz.BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower
public import Collatz.DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 Batch 7: Complete `3`-Adic Density of `B(1)` in ALL of `ℤ_[3]` & Maximal Oscillation `= 3` of `Φ` Everywhere on `ℤ_[3]`, Universal All-Odd `(a, b)` Consecutive-Scale Jump, Van der Put Spectrum & Mahler Non-`C^1` Rigidity of `J_{a,b}` (`[IY3A–B]`++), and Unconditional Exponential Growth Sandwich on the `J`-Level-Set Tower `S_d^+`

This pure-theory module develops three unconditional Phase 25 Pillar 3 breakthroughs:

1. **§1 Complete `3`-Adic Density of `B(1)` in `100%` of `ℤ_[3]`, Exact `3`-Adic Sphere Rigidity of `Φ`, & Nowhere `3`-Adic Continuity Across ALL of `ℤ_[3]`**:
   - `two_pow_two_mul_three_pow_exact_mod`: `(2 : ℤ) ^ (2 * 3 ^ v) ≡ 1 + (3 : ℤ) ^ (v + 1) [ZMOD (3 : ℤ) ^ (v + 2)]` (`∀ v : ℕ`).
   - `two_primitive_root_mod_three_pow`: elementary Hensel lift proving `2` generates `(ℤ / 3^k ℤ)ˣ` for ALL `k ≥ 1`.
   - `exists_B1_pair_exact_v3_opposite_parity`: for EVERY `v : ℕ`, explicit unconditional `x_v, y_v ∈ B(1)`
     with exact `3`-adic valuation `v` (`x_v / 3^v ≡ y_v / 3^v ≡ 1 [MOD 3]`) and OPPOSITE minimal first-hit parity
     (`Even t_1(x_v)` vs `Odd t_1(y_v)`!).
   - `phi_three_adic_sphere_B1_dense_and_nowhere_continuous_on_Z3`:
     1. **Global `3`-Adic Sphere**: ∀ `n ∈ B(1)`, the unique rational `r_n` (`Φ(n) = ratToPadicInt r_n`)
        obeys **`‖(r_n : ℚ_[3])‖ = 3`** constantly (globally bounded, in sharp contrast to `J(B(1))`'s
        double-exponential `3`-adic pole explosion!),
     2. **Complete `3`-Adic Density of `B(1)` in `100%` of `ℤ_[3]`**: ∀ `z : ℤ_[3]`, ∀ `k : ℕ`, there exist
        `n_e, n_o ∈ B(1)` BOTH within `(1/3)^k` of `z` in `ℤ_[3]` whose `Φ`-values satisfy
        **`‖(r_e : ℚ_[3]) - (r_o : ℚ_[3])‖ = 3`** (maximal oscillation on `{‖w‖_3 = 3}`!),
     3. **Nowhere `3`-Adic Continuity**: NO function `F : ℤ_[3] → ℚ_[3]` agreeing with `Φ` on `B(1)` is
        continuous at ANY point `z ∈ ℤ_[3]` (ZERO exceptions — units, `3^v`-multiples, and `0` alike!).
2. **§2 Universal All-Odd `(a, b)` Consecutive-Scale Jump, Exact Van der Put Spectrum, `a_2(Φ_{a,b}) = 0`, & All-`k` Mahler Non-`C^1` Rigidity of `J_{a,b}` (`[IY3A–B]`++)**:
   - `affBitFlip_add_two_pow_mul_congr_all_odd`: for ALL odd `a ≠ 1`, odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`),
     ALL `r : ℕ`, ALL `x, m : ℤ_[2]`:
     `(2 : ℤ_[2]) ^ (r + v + 1) ∣ (J_{a,b}(x + 2^r * m) - J_{a,b}(x) + a^r * 2^r * m)`!
   - `affBitFlip_consecutive_scale_jump_all_odd`: ∀ odd `a ≠ 1`, odd `b`, `x : ℤ_[2]`, `r : ℕ`:
     **`‖D_{r+1}(J_{a,b}, x) - D_r(J_{a,b}, x)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ = (1 / 2) ^ v > 0`**!
   - `affBitFlip_vdpCoeff_exact_spectrum`: for EVERY `n ≥ 1` (`r := Nat.log 2 n`),
     **`‖vdpCoeff 2 (affBitFlip a b ha hb) n‖ = (1 / 2) ^ r`** AND
     **`(2 : ℤ_[2]) ^ (r + v + 1) ∣ (vdpCoeff 2 (affBitFlip a b ha hb) n + a^r * 2^r)`**!
   - `affPhi_mahlerCoeff_two_eq_zero`: `mahlerCoeff (affPhi a b ha hb) 2 = 0` identically for ALL odd `a, b : ℤ`!
   - `affBitFlip_mahlerCoeff_two_pow_exact_all_odd`: for EVERY odd `a ≠ 1`, EVERY odd `b`, and EVERY `k ≥ 1`,
     **`‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = (1 / 2) ^ (k + v)`** AND
     **`(2 : ℝ) ^ k * ‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ > 0`**
     (`J_{a,b} ∉ C^1(ℤ_2)` for ALL odd `a ≠ 1, b`!)!
3. **§3 Unconditional Two-Sided Exponential Growth Sandwich on the Positive `J`-Level-Set Tower `S_d^+`**:
   - Computable collision-free odd-only binary tree `levelTreeChild`, `levelTreeWord` embedded inside `B(1) \ 3ℤ`.
   - `bitFlipLevelSet_pos_two_sided_exponential_sandwich`: unconditionally for ALL `d : ℕ`,
     `((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)`, AND for ALL `m : ℕ`,
     **`2 ^ m ≤ ((bitFlipLevelSet (6 * m + 2)).filter (0 < ·)).card`**, hence for ALL `d ≥ 2`,
     **`2 ^ ((d - 2) / 6) ≤ ((bitFlipLevelSet d).filter (0 < ·)).card`**!
4. **§4 Master Capstone**: `three_adic_density_phi_oscillation_all_odd_mahler_and_level_set_growth_master`.
-/

@[expose] public section

namespace ThreeAdicDensityPhiOscillationAllOddMahlerVanDerPutAndLevelSetExpGrowth

open scoped BigOperators Classical
open Filter Topology
open TwoAdicMahlerAndVanDerPut
open TwoAdicBitFlipInvolutionAndLocalization
open ConsecutiveCoalescenceAndPhiIntegrality
open TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
open TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
open BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower
open DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier

private instance instFactPrimeTwoP3B7 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFactPrimeThreeP3B7 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-!
## §1. Complete `3`-Adic Density of `B(1)` in `100%` of `ℤ_[3]`, Exact `3`-Adic Sphere Rigidity of `Φ`, & Nowhere `3`-Adic Continuity Across ALL of `ℤ_[3]`
-/

section ThreeAdicDensityAndPhiOscillation

/-- **Exact `3`-Adic Lifting Law for Powers of `2`**:
for EVERY `v : ℕ`, `(2 : ℤ) ^ (2 * 3 ^ v) ≡ 1 + (3 : ℤ) ^ (v + 1) [ZMOD (3 : ℤ) ^ (v + 2)]`! -/
theorem two_pow_two_mul_three_pow_exact_mod (v : ℕ) :
    (2 : ℤ) ^ (2 * 3 ^ v) ≡ 1 + (3 : ℤ) ^ (v + 1) [ZMOD (3 : ℤ) ^ (v + 2)] := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨q, hq⟩
    have hval : (2 : ℤ) ^ (2 * 3 ^ v) = 1 + (3 : ℤ) ^ (v + 1) * (1 - 3 * q) := by
      have hpow : (3 : ℤ) ^ (v + 2) = (3 : ℤ) ^ (v + 1) * 3 := by
        rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
      linear_combination -hq - q * hpow
    have hcube : (2 : ℤ) ^ (2 * 3 ^ (v + 1)) = ((2 : ℤ) ^ (2 * 3 ^ v)) ^ 3 := by
      rw [← pow_mul]
      congr 1; rw [pow_succ]; ring
    set w : ℤ := 1 - 3 * q
    set P : ℤ := (3 : ℤ) ^ (v + 1)
    have hP2 : (3 : ℤ) ^ (v + 2) = 3 * P := by
      dsimp only [P]; rw [show v + 2 = (v + 1) + 1 by omega, pow_succ']
    have hP3 : (3 : ℤ) ^ (v + 3) = 9 * P := by
      dsimp only [P]; rw [show v + 3 = (v + 1) + 2 by omega, pow_add]; ring
    have h3dvdP : (3 : ℤ) ∣ P := by
      dsimp only [P]; exact dvd_pow_self 3 (by omega)
    rcases h3dvdP with ⟨r, hr⟩
    have hP_sq : 3 * P ^ 2 = (3 : ℤ) ^ (v + 3) * r := by
      rw [hP3, hr]; ring
    have hP_cu : P ^ 3 = (3 : ℤ) ^ (v + 3) * (r ^ 2) := by
      rw [hP3, hr]; ring
    have hdiff : 1 + (3 : ℤ) ^ (v + 2) - (2 : ℤ) ^ (2 * 3 ^ (v + 1)) =
        (3 : ℤ) ^ (v + 3) * (q - r * w ^ 2 - r ^ 2 * w ^ 3) := by
      rw [hcube, hval]
      have h1 : (1 + P * w) ^ 3 = 1 + 3 * P * w + 3 * P ^ 2 * w ^ 2 + P ^ 3 * w ^ 3 := by ring
      rw [h1, hP_sq, hP_cu]
      dsimp only [w]
      linear_combination hP2 + q * hP3
    exact ⟨q - r * w ^ 2 - r ^ 2 * w ^ 3, hdiff⟩

/-- **Elementary Hensel Lift — `2` Is a Primitive Root Modulo `3^k` for ALL `k ≥ 1`**:
for EVERY `k ≥ 1` and EVERY `u : ℕ` with `¬ (3 ∣ u)`, there exists `a : ℕ` with
`1 ≤ a ∧ a ≤ 2 * 3 ^ (k - 1) ∧ 2 ^ a ≡ u [MOD 3 ^ k]`! -/
theorem two_primitive_root_mod_three_pow {k : ℕ} (hk : 1 ≤ k) {u : ℕ} (hu : ¬ (3 ∣ u)) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 2 * 3 ^ (k - 1) ∧ 2 ^ a ≡ u [MOD 3 ^ k] := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hu_mod : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hu_mod with h1 | h2
      · refine ⟨2, by decide, by decide, ?_⟩
        rw [Nat.ModEq]; omega
      · refine ⟨1, by decide, by decide, ?_⟩
        rw [Nat.ModEq]; omega
    | succ k' =>
      obtain ⟨a0, ha0_ge, ha0_le, ha0_mod⟩ := ih (by omega)
      have hpow_mod := two_pow_two_mul_three_pow_exact_mod k'
      -- Work in `ℤ` mod `3^(k' + 2)`: write `u - 2^a0 = 3^(k' + 1) * d`
      have hZ_dvd : (3 : ℤ) ^ (k' + 1) ∣ ((u : ℤ) - (2 : ℤ) ^ a0) := by
        have h1 : ((2 ^ a0 : ℕ) : ℤ) ≡ (u : ℤ) [ZMOD ((3 ^ (k' + 1) : ℕ) : ℤ)] :=
          Int.natCast_modEq_iff.mpr ha0_mod
        rw [Int.modEq_iff_dvd] at h1
        simpa using h1
      rcases hZ_dvd with ⟨d, hd⟩
      -- Note `3 ∤ 2 ^ a0`, so `(2 : ℤ) ^ a0 % 3 ∈ {1, 2}`
      have h2a0_ndvd : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ a0) := by
        intro h3
        have hnat : 3 ∣ 2 ^ a0 := by exact_mod_cast h3
        have hcop : Nat.Coprime 3 (2 ^ a0) := Nat.Coprime.pow_right a0 (by decide)
        have h1 := Nat.dvd_gcd (dvd_refl 3) hnat
        rw [hcop.gcd_eq_one] at h1; omega
      have h2a0_mod : (2 : ℤ) ^ a0 % 3 = 1 ∨ (2 : ℤ) ^ a0 % 3 = 2 := by
        have := Int.emod_nonneg ((2 : ℤ) ^ a0) (by decide : (3 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos ((2 : ℤ) ^ a0) (by decide : (0 : ℤ) < 3)
        have hne0 : (2 : ℤ) ^ a0 % 3 ≠ 0 := fun h0 => h2a0_ndvd (Int.dvd_of_emod_eq_zero h0)
        omega
      -- Pick `j ∈ {0, 1, 2}` with `(j : ℤ) * 2^a0 ≡ d [ZMOD 3]`!
      have hex_j : ∃ j : ℕ, j ≤ 2 ∧ (3 : ℤ) ∣ (d - (j : ℤ) * (2 : ℤ) ^ a0) := by
        have hd_mod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
        rcases h2a0_mod with h1 | h2
        · rcases hd_mod with hd0 | hd1 | hd2
          · exact ⟨0, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩
          · exact ⟨1, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
          · exact ⟨2, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
        · rcases hd_mod with hd0 | hd1 | hd2
          · exact ⟨0, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩
          · exact ⟨2, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
          · exact ⟨1, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
      obtain ⟨j, hj2, hjd⟩ := hex_j
      set a : ℕ := a0 + 2 * 3 ^ k' * j
      have ha_le : a ≤ 2 * 3 ^ (k' + 1) := by
        dsimp only [a]
        have h3p : 2 * 3 ^ (k' + 1) = 2 * 3 ^ k' + 2 * 3 ^ k' * 2 := by rw [pow_succ]; ring
        have hmul : 2 * 3 ^ k' * j ≤ 2 * 3 ^ k' * 2 := Nat.mul_le_mul_left _ hj2
        simp only [Nat.add_sub_cancel] at ha0_le
        omega
      have hlift : (2 : ℤ) ^ (2 * 3 ^ k' * j) ≡ 1 + (j : ℤ) * (3 : ℤ) ^ (k' + 1) [ZMOD (3 : ℤ) ^ (k' + 2)] := by
        have hpow_j := hpow_mod.pow j
        rw [← pow_mul] at hpow_j
        have hbin : (1 + (3 : ℤ) ^ (k' + 1)) ^ j ≡ 1 + (j : ℤ) * (3 : ℤ) ^ (k' + 1) [ZMOD (3 : ℤ) ^ (k' + 2)] := by
          interval_cases j
          · simp
          · simp
          · rw [Int.modEq_iff_dvd]
            have hsq : 1 + 2 * (3 : ℤ) ^ (k' + 1) - (1 + (3 : ℤ) ^ (k' + 1)) ^ 2 =
                -((3 : ℤ) ^ (k' + 1)) ^ 2 := by ring
            have hdvd_sq : (3 : ℤ) ^ (k' + 2) ∣ ((3 : ℤ) ^ (k' + 1)) ^ 2 := by
              rw [← pow_mul]
              exact pow_dvd_pow 3 (by omega)
            rcases hdvd_sq with ⟨t, ht⟩
            exact ⟨-t, by push_cast; linear_combination hsq - ht⟩
        exact hpow_j.trans hbin
      have ha_modZ : (2 : ℤ) ^ a ≡ (u : ℤ) [ZMOD (3 : ℤ) ^ (k' + 2)] := by
        dsimp only [a]
        conv_lhs => rw [pow_add]
        have hmul := (Int.ModEq.refl ((2 : ℤ) ^ a0)).mul hlift
        apply hmul.trans
        rw [Int.modEq_iff_dvd]
        rcases hjd with ⟨t, ht⟩
        have hrew : (u : ℤ) - (2 : ℤ) ^ a0 * (1 + (j : ℤ) * (3 : ℤ) ^ (k' + 1)) =
            (3 : ℤ) ^ (k' + 1) * (d - (j : ℤ) * (2 : ℤ) ^ a0) := by
          linear_combination hd
        rw [hrew, ht]
        refine ⟨t, ?_⟩
        rw [show k' + 2 = (k' + 1) + 1 by omega, pow_succ]; ring
      have ha_modN : 2 ^ a ≡ u [MOD 3 ^ (k' + 2)] :=
        Int.natCast_modEq_iff.mp (by simpa using ha_modZ)
      exact ⟨a, by omega, by simpa using ha_le, ha_modN⟩

private theorem compIter_two_pow_mul_b7 (a m : ℕ) :
    compIter a (m * 2 ^ a) = m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [compIter_succ]
    have hsp : m * 2 ^ (a + 1) = 2 * (m * 2 ^ a) := by rw [pow_succ']; ring
    rw [hsp, compStep_even (by omega), Nat.mul_div_right _ (by decide), ih]

private theorem min_hit_mul_two_pow_b7 {m t : ℕ} (hm : 1 ≤ m) (ht : compIter t m = 1)
    (hmin : ∀ j < t, compIter j m ≠ 1) (a : ℕ) :
    compIter (a + t) (m * 2 ^ a) = 1 ∧ ∀ j < a + t, compIter j (m * 2 ^ a) ≠ 1 := by
  refine ⟨by rw [add_comm a t, compIter_add, compIter_two_pow_mul_b7, ht], ?_⟩
  intro j hj
  by_cases hja : j < a
  · have hval : compIter j (m * 2 ^ a) = m * 2 ^ (a - j) := by
      have hsp : m * 2 ^ a = (m * 2 ^ (a - j)) * 2 ^ j := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hja)]
      rw [hsp, compIter_two_pow_mul_b7]
    rw [hval]
    have h2 : 2 ≤ 2 ^ (a - j) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (a - j) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  · have hsp : j = (j - a) + a := by omega
    rw [hsp, compIter_add, compIter_two_pow_mul_b7]
    exact hmin (j - a) (by omega)

/-- **Unconditional Exact-`v_3` Opposite-Parity Pairs in `B(1)`**:
for EVERY `v : ℕ`, there exist `x, tx, y, ty : ℕ` with:
- `1 ≤ x ∧ compIter tx x = 1 ∧ (∀ j < tx, compIter j x ≠ 1) ∧ Even tx`,
- `1 ≤ y ∧ compIter ty y = 1 ∧ (∀ j < ty, compIter j y ≠ 1) ∧ Odd ty`,
- `3 ^ v ∣ x ∧ (x / 3 ^ v) % 3 = 1`, AND `3 ^ v ∣ y ∧ (y / 3 ^ v) % 3 = 1`! -/
theorem exists_B1_pair_exact_v3_opposite_parity (v : ℕ) :
    ∃ x tx y ty : ℕ,
      1 ≤ x ∧ compIter tx x = 1 ∧ (∀ j < tx, compIter j x ≠ 1) ∧ Even tx ∧
      3 ^ v ∣ x ∧ (x / 3 ^ v) % 3 = 1 ∧
      1 ≤ y ∧ compIter ty y = 1 ∧ (∀ j < ty, compIter j y ≠ 1) ∧ Odd ty ∧
      3 ^ v ∣ y ∧ (y / 3 ^ v) % 3 = 1 := by
  cases v with
  | zero =>
    -- `x = 1` (`tx = 0` even), `y = 10` (`ty = 5` odd): BOTH `≡ 1 mod 3`!
    refine ⟨1, 0, 10, 5, by decide, rfl, fun j hj => by omega, Even.zero,
      by decide, by decide, by decide, by decide,
      fun j hj => by interval_cases j <;> decide, ⟨2, by omega⟩, by decide, by decide⟩
  | succ v' =>
    set v : ℕ := v' + 1
    -- Construct `x = (2 ^ (2 * 3 ^ v) - 1) / 3` (`tx = 2 * 3 ^ v` even!)
    have hx_mod := two_pow_two_mul_three_pow_exact_mod v
    have hx_dvd : (3 : ℤ) ^ (v + 2) ∣ ((2 : ℤ) ^ (2 * 3 ^ v) - (1 + (3 : ℤ) ^ (v + 1))) := by
      rw [Int.modEq_iff_dvd] at hx_mod
      have : (2 : ℤ) ^ (2 * 3 ^ v) - (1 + (3 : ℤ) ^ (v + 1)) =
          -((1 + (3 : ℤ) ^ (v + 1)) - (2 : ℤ) ^ (2 * 3 ^ v)) := by ring
      rw [this]; exact dvd_neg.mpr hx_mod
    rcases hx_dvd with ⟨qx, hqx⟩
    have h2ge : 1 ≤ 2 ^ (2 * 3 ^ v) := Nat.one_le_pow _ 2 (by decide)
    have hqx_nonneg : 0 ≤ qx := by
      have hge : 1 + 3 ^ (v + 1) ≤ 2 ^ (2 * 3 ^ v) := by
        have h3v : 2 * 3 ^ v ≥ 6 := by
          have : 3 ≤ 3 ^ v := by
            calc 3 = 3 ^ 1 := by decide
              _ ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        -- Induction or simple comparison `3^(v+1) < 2^(2*3^v)`: since `v + 1 < 2 * 3^v` and `3^m < 4^m`!
        have hlt : 3 ^ (v + 1) < 2 ^ (2 * 3 ^ v) := by
          have h1 : v + 1 ≤ 3 ^ v := by
            have hbase : ∀ n : ℕ, n + 1 ≤ 3 ^ n := by
              intro n; induction n with
              | zero => decide
              | succ n ih => rw [pow_succ]; omega
            exact hbase v
          calc 3 ^ (v + 1) < 4 ^ (v + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
            _ = 2 ^ (2 * (v + 1)) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
            _ ≤ 2 ^ (2 * 3 ^ v) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpos3 : (0 : ℤ) < (3 : ℤ) ^ (v + 2) := by positivity
      have hmul_nn : 0 ≤ (3 : ℤ) ^ (v + 2) * qx := by
        have : (1 : ℤ) + (3 : ℤ) ^ (v + 1) ≤ (2 : ℤ) ^ (2 * 3 ^ v) := by exact_mod_cast hge
        linarith
      nlinarith
    set qxN : ℕ := qx.toNat
    have hqx_nat : 2 ^ (2 * 3 ^ v) - 1 = 3 ^ (v + 1) * (1 + 3 * qxN) := by
      have hqZ : (qxN : ℤ) = qx := Int.toNat_of_nonneg hqx_nonneg
      have hZ : ((2 ^ (2 * 3 ^ v) - 1 : ℕ) : ℤ) = ((3 ^ (v + 1) * (1 + 3 * qxN) : ℕ) : ℤ) := by
        rw [Nat.cast_sub h2ge]; push_cast; rw [hqZ]
        have h3p : (3 : ℤ) ^ (v + 2) = (3 : ℤ) ^ (v + 1) * 3 := by
          rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
        linear_combination hqx + qx * h3p
      exact_mod_cast hZ
    set x : ℕ := 3 ^ v * (1 + 3 * qxN)
    have h3x : 3 * x + 1 = 2 ^ (2 * 3 ^ v) := by
      have h1 : 3 * x = 3 ^ (v + 1) * (1 + 3 * qxN) := by
        dsimp only [x]; rw [pow_succ']; ring
      omega
    have hx_ge2 : 2 ≤ x := by
      have h3v : 3 ≤ 3 ^ v := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [x]; nlinarith
    have h2ge1 : 1 ≤ 2 * 3 ^ v := by
      have := Nat.one_le_pow v 3 (by decide); omega
    have hx_odd : x % 2 = 1 := by
      have h2ev : 2 ^ (2 * 3 ^ v) % 2 = 0 := by
        rw [show 2 * 3 ^ v = (2 * 3 ^ v - 1) + 1 by omega, pow_succ']; omega
      omega
    have hstep_x : compStep x = 2 ^ (2 * 3 ^ v - 1) := by
      rw [compStep_odd hx_odd, h3x]
      have hsp : 2 ^ (2 * 3 ^ v) = 2 * 2 ^ (2 * 3 ^ v - 1) := by
        conv_lhs => rw [show 2 * 3 ^ v = (2 * 3 ^ v - 1) + 1 by omega, pow_succ']
      rw [hsp, Nat.mul_div_right _ (by decide)]
    have hmin_pow : ∀ e : ℕ, compIter e (2 ^ e) = 1 ∧ ∀ j < e, compIter j (2 ^ e) ≠ 1 := fun e => by
      have h := min_hit_mul_two_pow_b7 (m := 1) (t := 0) (by decide) rfl (fun j hj => by omega) e
      simpa using h
    have hx_hit : compIter (2 * 3 ^ v) x = 1 := by
      rw [show 2 * 3 ^ v = (2 * 3 ^ v - 1) + 1 by omega, compIter_succ, hstep_x]
      exact (hmin_pow (2 * 3 ^ v - 1)).1
    have hx_min : ∀ j < 2 * 3 ^ v, compIter j x ≠ 1 := by
      intro j hj
      cases j with
      | zero => rw [compIter_zero]; omega
      | succ j' =>
        rw [compIter_succ, hstep_x]
        exact (hmin_pow (2 * 3 ^ v - 1)).2 j' (by omega)
    have hx_dvd3 : 3 ^ v ∣ x := dvd_mul_right _ _
    have hx_div3 : (x / 3 ^ v) % 3 = 1 := by
      dsimp only [x]
      rw [Nat.mul_div_right _ (by positivity)]
      omega
    -- Construct `y = (5 * 2^a - 1) / 3` with `a` odd, `3^(v+1) ∣ (5*2^a - 1)`, `((5*2^a - 1)/3^(v+1)) % 3 = 1`!
    obtain ⟨b, hb1, hb_le, hb_mod⟩ :=
      two_primitive_root_mod_three_pow (k := v + 1) (by omega) (u := 5) (by decide)
    have hb_le' : b ≤ 2 * 3 ^ v := by simpa using hb_le
    -- `b` must be odd because `2^b ≡ 5 ≡ 2 [MOD 3]`!
    have hb_odd : b % 2 = 1 := by
      have hmod3 : 2 ^ b ≡ 5 [MOD 3] :=
        hb_mod.of_dvd (dvd_pow_self 3 (by omega))
      by_contra hev
      have hb_ev : Even b := Nat.even_iff.mpr (by omega)
      rcases hb_ev with ⟨m, hm⟩
      have h2m : 2 ^ b % 3 = 1 := by
        have h4 : 2 ^ b = 4 ^ m := by rw [hm, ← two_mul, pow_mul]; norm_num
        rw [h4]
        have h4m : 4 ^ m ≡ 1 ^ m [MOD 3] := Nat.ModEq.pow m (by decide : 4 ≡ 1 [MOD 3])
        simpa [Nat.ModEq] using h4m
      rw [Nat.ModEq] at hmod3; omega
    -- Set `a0 := 2 * 3 ^ v - b`: `a0` is ODD (`≥ 1`), and `5 * 2^a0 ≡ 1 [MOD 3^(v+1)]`!
    set a0 : ℕ := 2 * 3 ^ v - b
    have ha0_odd : a0 % 2 = 1 := by dsimp only [a0]; omega
    have ha0_pos : 1 ≤ a0 := by omega
    have h5a0_mod : (5 : ℤ) * (2 : ℤ) ^ a0 ≡ 1 [ZMOD (3 : ℤ) ^ (v + 1)] := by
      have h2full : (2 : ℤ) ^ (2 * 3 ^ v) ≡ 1 [ZMOD (3 : ℤ) ^ (v + 1)] := by
        have h1 := (two_pow_two_mul_three_pow_exact_mod v).of_dvd
          (pow_dvd_pow (3 : ℤ) (by omega : v + 1 ≤ v + 2))
        have h2 : 1 + (3 : ℤ) ^ (v + 1) ≡ 1 [ZMOD (3 : ℤ) ^ (v + 1)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
        exact h1.trans h2
      have hb_Z : (2 : ℤ) ^ b ≡ 5 [ZMOD (3 : ℤ) ^ (v + 1)] :=
        Int.natCast_modEq_iff.mpr hb_mod
      have hmul : (2 : ℤ) ^ b * (2 : ℤ) ^ a0 ≡ 5 * (2 : ℤ) ^ a0 [ZMOD (3 : ℤ) ^ (v + 1)] :=
        hb_Z.mul (Int.ModEq.refl _)
      have hadd : (2 : ℤ) ^ b * (2 : ℤ) ^ a0 = (2 : ℤ) ^ (2 * 3 ^ v) := by
        rw [← pow_add, show b + a0 = 2 * 3 ^ v by dsimp only [a0]; omega]
      rw [hadd] at hmul
      exact hmul.symm.trans h2full
    -- Write `5 * 2^a0 = 1 + 3^(v+1) * c`, shift `a = a0 + 2 * 3^v * j` (`j ∈ {0, 1, 2}`) to make quotient `≡ 1 mod 3`!
    have h5a0_dvd : (3 : ℤ) ^ (v + 1) ∣ ((5 : ℤ) * (2 : ℤ) ^ a0 - 1) := by
      rw [Int.modEq_iff_dvd] at h5a0_mod
      have : (5 : ℤ) * (2 : ℤ) ^ a0 - 1 = -(1 - 5 * (2 : ℤ) ^ a0) := by ring
      rw [this]; exact dvd_neg.mpr h5a0_mod
    rcases h5a0_dvd with ⟨c, hc⟩
    have hex_jy : ∃ j : ℕ, j ≤ 2 ∧ (3 : ℤ) ∣ (c + (j : ℤ) - 1) := by
      have hc_mod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases hc_mod with h0 | h1 | h2
      · exact ⟨1, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
      · exact ⟨0, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
      · exact ⟨2, by decide, Int.dvd_of_emod_eq_zero (by push_cast; omega)⟩
    obtain ⟨jy, hjy2, hjy_dvd⟩ := hex_jy
    set a : ℕ := a0 + 2 * 3 ^ v * jy
    have ha_odd : a % 2 = 1 := by
      dsimp only [a]
      rw [show 2 * 3 ^ v * jy = 2 * (3 ^ v * jy) by ring]
      omega
    have ha_pos : 1 ≤ a := Nat.le_add_right_of_le ha0_pos
    have hlift_jy : (2 : ℤ) ^ (2 * 3 ^ v * jy) ≡ 1 + (jy : ℤ) * (3 : ℤ) ^ (v + 1) [ZMOD (3 : ℤ) ^ (v + 2)] := by
      have hpj := (two_pow_two_mul_three_pow_exact_mod v).pow jy
      rw [← pow_mul] at hpj
      have hbin : (1 + (3 : ℤ) ^ (v + 1)) ^ jy ≡ 1 + (jy : ℤ) * (3 : ℤ) ^ (v + 1) [ZMOD (3 : ℤ) ^ (v + 2)] := by
        interval_cases jy
        · simp
        · simp
        · rw [Int.modEq_iff_dvd]
          have hsq : 1 + 2 * (3 : ℤ) ^ (v + 1) - (1 + (3 : ℤ) ^ (v + 1)) ^ 2 =
              -((3 : ℤ) ^ (v + 1)) ^ 2 := by ring
          have hdvd_sq : (3 : ℤ) ^ (v + 2) ∣ ((3 : ℤ) ^ (v + 1)) ^ 2 := by
            rw [← pow_mul]; exact pow_dvd_pow 3 (by omega)
          rcases hdvd_sq with ⟨t, ht⟩
          exact ⟨-t, by push_cast; linear_combination hsq - ht⟩
      exact hpj.trans hbin
    have h5a_exact : (5 : ℤ) * (2 : ℤ) ^ a ≡ 1 + (3 : ℤ) ^ (v + 1) [ZMOD (3 : ℤ) ^ (v + 2)] := by
      dsimp only [a]
      conv_lhs => rw [pow_add, ← mul_assoc]
      have hmul := (Int.ModEq.refl ((5 : ℤ) * (2 : ℤ) ^ a0)).mul hlift_jy
      apply hmul.trans
      rw [Int.modEq_iff_dvd]
      rcases hjy_dvd with ⟨t, ht⟩
      have h5a0_eq : (5 : ℤ) * (2 : ℤ) ^ a0 = 1 + (3 : ℤ) ^ (v + 1) * c := by linarith
      have hdvd_sq : (3 : ℤ) ^ (v + 2) ∣ ((3 : ℤ) ^ (v + 1)) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow 3 (by omega)
      rcases hdvd_sq with ⟨s, hs⟩
      refine ⟨-t - jy * c * s, ?_⟩
      have h3p : (3 : ℤ) ^ (v + 2) = (3 : ℤ) ^ (v + 1) * 3 := by
        rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
      rw [h5a0_eq]
      linear_combination -(3 : ℤ) ^ (v + 1) * ht - t * h3p - (jy : ℤ) * c * hs
    have h5a_dvd : (3 : ℤ) ^ (v + 2) ∣ ((5 : ℤ) * (2 : ℤ) ^ a - (1 + (3 : ℤ) ^ (v + 1))) := by
      rw [Int.modEq_iff_dvd] at h5a_exact
      have : (5 : ℤ) * (2 : ℤ) ^ a - (1 + (3 : ℤ) ^ (v + 1)) =
          -((1 + (3 : ℤ) ^ (v + 1)) - 5 * (2 : ℤ) ^ a) := by ring
      rw [this]; exact dvd_neg.mpr h5a_exact
    rcases h5a_dvd with ⟨qy, hqy⟩
    have hqy_nonneg : 0 ≤ qy := by
      -- Since `5 * 2^a ≥ 5 * 2 > 1` and `3^(v+1) ∣ (5 * 2^a - 1)` with quotient `1 + 3*qy > 0`, `qy ≥ 0`!
      have hpos : (0 : ℤ) < (5 : ℤ) * (2 : ℤ) ^ a - 1 := by
        have : (2 : ℤ) ≤ (2 : ℤ) ^ a := by
          have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_pos
          exact_mod_cast this
        linarith
      have h3p : (3 : ℤ) ^ (v + 2) = (3 : ℤ) ^ (v + 1) * 3 := by
        rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
      have hfac : (5 : ℤ) * (2 : ℤ) ^ a - 1 = (3 : ℤ) ^ (v + 1) * (1 + 3 * qy) := by
        linear_combination hqy + qy * h3p
      have h3pos : (0 : ℤ) < (3 : ℤ) ^ (v + 1) := by positivity
      have h13 : 0 < 1 + 3 * qy := by nlinarith
      omega
    set qyN : ℕ := qy.toNat
    have h5a_ge1 : 1 ≤ 5 * 2 ^ a := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide); omega
    have hqy_nat : 5 * 2 ^ a - 1 = 3 ^ (v + 1) * (1 + 3 * qyN) := by
      have hqZ : (qyN : ℤ) = qy := Int.toNat_of_nonneg hqy_nonneg
      have hZ : ((5 * 2 ^ a - 1 : ℕ) : ℤ) = ((3 ^ (v + 1) * (1 + 3 * qyN) : ℕ) : ℤ) := by
        rw [Nat.cast_sub h5a_ge1]; push_cast; rw [hqZ]
        have h3p : (3 : ℤ) ^ (v + 2) = (3 : ℤ) ^ (v + 1) * 3 := by
          rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
        linear_combination hqy + qy * h3p
      exact_mod_cast hZ
    set y : ℕ := 3 ^ v * (1 + 3 * qyN)
    have h3y : 3 * y + 1 = 5 * 2 ^ a := by
      have h1 : 3 * y = 3 ^ (v + 1) * (1 + 3 * qyN) := by
        dsimp only [y]; rw [pow_succ']; ring
      omega
    have hy_ge2 : 2 ≤ y := by
      have h3v : 3 ≤ 3 ^ v := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [y]; nlinarith
    have hy_odd : y % 2 = 1 := by
      have h2ev : (5 * 2 ^ a) % 2 = 0 := by
        rw [show a = (a - 1) + 1 by omega, pow_succ']; omega
      omega
    have hstep_y : compStep y = 5 * 2 ^ (a - 1) := by
      rw [compStep_odd hy_odd, h3y]
      have hsp : 5 * 2 ^ a = 2 * (5 * 2 ^ (a - 1)) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        ring
      rw [hsp, Nat.mul_div_right _ (by decide)]
    have h5_min : compIter 4 5 = 1 ∧ ∀ j < 4, compIter j 5 ≠ 1 :=
      ⟨by decide, fun j hj => by interval_cases j <;> decide⟩
    have h5a_min := min_hit_mul_two_pow_b7 (by decide) h5_min.1 h5_min.2 (a - 1)
    have hy_hit : compIter (a + 4) y = 1 := by
      rw [show a + 4 = (a - 1 + 4) + 1 by omega, compIter_succ, hstep_y]
      exact h5a_min.1
    have hy_min : ∀ j < a + 4, compIter j y ≠ 1 := by
      intro j hj
      cases j with
      | zero => rw [compIter_zero]; omega
      | succ j' =>
        rw [compIter_succ, hstep_y]
        exact h5a_min.2 j' (by omega)
    have hy_dvd3 : 3 ^ v ∣ y := dvd_mul_right _ _
    have hy_div3 : (y / 3 ^ v) % 3 = 1 := by
      dsimp only [y]
      rw [Nat.mul_div_right _ (by positivity)]
      omega
    exact ⟨x, 2 * 3 ^ v, y, a + 4, by omega, hx_hit, hx_min, ⟨3 ^ v, by ring⟩, hx_dvd3, hx_div3,
      by omega, hy_hit, hy_min, Nat.odd_iff.mpr (by omega), hy_dvd3, hy_div3⟩

private theorem phi_rat_of_first_hit_b7 {n t : ℕ} (hn : 0 < n)
    (ht : compIter t n = 1) (hmin : ∀ j < t, compIter j n ≠ 1) :
    let r : ℚ := -(phiLyapunovInt n t : ℚ) / 3
    IsTwoLocal r ∧ Phi (n : ℤ_[2]) = ratToPadicInt r ∧ ‖(r : ℚ_[3])‖ = 3 := by
  dsimp only
  have hphi := (phi_lyapunov_exact_bounds_and_one_step_descent hn ht hmin).1
  have hndvd3 := (phiLyapunovInt_dyadic_shell_mod_three_and_v2 hn ht hmin).2.2.2.1
  have hr_loc : IsTwoLocal (-(phiLyapunovInt n t : ℚ) / 3) := by
    rw [isTwoLocal_iff_odd_den]
    have h1 : -(phiLyapunovInt n t : ℚ) / 3 = (-(phiLyapunovInt n t : ℤ) : ℚ) * ((3 : ℚ)⁻¹) := by
      simp [div_eq_mul_inv]
    rw [h1]
    have hden1 : Odd ((-(phiLyapunovInt n t : ℤ) : ℚ).den) := by simp
    have hden2 : Odd (((3 : ℚ)⁻¹).den) := by norm_num
    exact Odd.of_dvd_nat (hden1.mul hden2) (Rat.mul_den_dvd _ _)
  have hPhi_eq : Phi (n : ℤ_[2]) = ratToPadicInt (-(phiLyapunovInt n t : ℚ) / 3) := by
    apply isUnit_three_padic.mul_left_cancel
    rw [hphi]
    apply PadicInt.coe_inj.mp
    push_cast
    rw [ratToPadicInt_coe_padic hr_loc]
    have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
    rw [h3c]; push_cast
    have h3ne : (3 : ℚ_[2]) ≠ 0 := by norm_num
    field_simp [h3ne]
  have hnorm_M : ‖((phiLyapunovInt n t : ℤ) : ℚ_[3])‖ = 1 := by
    have hM_pos := (phiLyapunovInt_dyadic_shell_mod_three_and_v2 hn ht hmin).1
    have hcast : ((phiLyapunovInt n t : ℤ) : ℚ_[3]) = (((phiLyapunovInt n t).toNat : ℕ) : ℚ_[3]) := by
      have : ((phiLyapunovInt n t).toNat : ℤ) = phiLyapunovInt n t :=
        Int.toNat_of_nonneg (le_of_lt hM_pos)
      exact_mod_cast this.symm
    rw [hcast]
    have hndN : ¬ (3 ∣ (phiLyapunovInt n t).toNat) := by
      intro hd
      apply hndvd3
      have h1 : ((3 : ℕ) : ℤ) ∣ ((phiLyapunovInt n t).toNat : ℤ) := Int.natCast_dvd_natCast.mpr hd
      rwa [Int.toNat_of_nonneg (le_of_lt hM_pos)] at h1
    have hmc : ((((phiLyapunovInt n t).toNat : ℕ) : ℤ_[3]) : ℚ_[3]) =
        (((phiLyapunovInt n t).toNat : ℕ) : ℚ_[3]) := by norm_cast
    rw [← hmc, ← PadicInt.norm_def, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndN
  have hnorm_r : ‖((-(phiLyapunovInt n t : ℚ) / 3 : ℚ) : ℚ_[3])‖ = 3 := by
    push_cast
    rw [norm_div, norm_neg, hnorm_M]
    have h3n : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
      change ‖((3 : ℕ) : ℚ_[3])‖ = 1 / 3
      simpa [one_div] using (Padic.norm_p (p := 3))
    rw [h3n]; norm_num
  exact ⟨hr_loc, hPhi_eq, hnorm_r⟩

private theorem padic3_norm_sub_eq_three_of_mod_three_ne_b7 {m1 m2 : ℤ}
    (h1 : m1 % 3 = 1) (h2 : m2 % 3 = 2) :
    ‖((-(m1 : ℚ) / 3 : ℚ) : ℚ_[3]) - ((-(m2 : ℚ) / 3 : ℚ) : ℚ_[3])‖ = 3 := by
  have hsub : ((-(m1 : ℚ) / 3 : ℚ) : ℚ_[3]) - ((-(m2 : ℚ) / 3 : ℚ) : ℚ_[3]) =
      (((m2 - m1 : ℤ) : ℚ_[3]) / (3 : ℚ_[3])) := by push_cast; ring
  rw [hsub, norm_div]
  have hnd : ¬ ((3 : ℤ) ∣ (m2 - m1)) := by
    intro hd
    have := Int.emod_eq_zero_of_dvd hd
    omega
  have hnorm_diff : ‖((m2 - m1 : ℤ) : ℚ_[3])‖ = 1 := by
    have hnat_nd : ¬ (3 ∣ (m2 - m1).natAbs) := by
      intro hd
      apply hnd
      have h1' : ((3 : ℕ) : ℤ) ∣ ((m2 - m1).natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hd
      exact Int.dvd_natAbs.mp h1'
    set dN : ℕ := (m2 - m1).natAbs
    have habs : ‖((m2 - m1 : ℤ) : ℚ_[3])‖ = ‖(dN : ℚ_[3])‖ := by
      by_cases hnn : 0 ≤ m2 - m1
      · have heq : (dN : ℤ) = m2 - m1 := Int.natAbs_of_nonneg hnn
        have hc : ((m2 - m1 : ℤ) : ℚ_[3]) = (dN : ℚ_[3]) := by
          rw [← heq, Int.cast_natCast]
        rw [hc]
      · have heq : (dN : ℤ) = -(m2 - m1) := Int.ofNat_natAbs_of_nonpos (by omega)
        have h' : m2 - m1 = -(dN : ℤ) := by omega
        have hc : ((m2 - m1 : ℤ) : ℚ_[3]) = -(dN : ℚ_[3]) := by
          rw [h', Int.cast_neg, Int.cast_natCast]
        rw [hc, norm_neg]
    rw [habs]
    have hmc : ((dN : ℤ_[3]) : ℚ_[3]) = (dN : ℚ_[3]) := by norm_cast
    rw [← hmc, ← PadicInt.norm_def, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnat_nd
  rw [hnorm_diff]
  have h3n : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
    change ‖((3 : ℕ) : ℚ_[3])‖ = 1 / 3
    simpa [one_div] using (Padic.norm_p (p := 3))
  rw [h3n]; norm_num

/-- **Complete `3`-Adic Sphere Rigidity, `100%` Density of `B(1)` in `ℤ_[3]`, & Nowhere `3`-Adic Continuity of `Φ` Across ALL of `ℤ_[3]`**:
1. **Exact Global `3`-Adic Sphere**: for EVERY `n ≥ 1` with `ReachesOne n`, the unique rational `r`
   with `Phi (n : ℤ_[2]) = ratToPadicInt r` satisfies **`‖(r : ℚ_[3])‖ = 3`**!
2. **Complete `3`-Adic Density of `B(1)` in `100%` of `ℤ_[3]` + Maximal Oscillation `= 3`**:
   for EVERY `z : ℤ_[3]` and EVERY `k : ℕ`, there exist `n₁, n₂ : ℕ` (`1 ≤ n₁, 1 ≤ n₂`, `ReachesOne n₁`,
   `ReachesOne n₂`) and unique rationals `r₁, r₂ : ℚ` (`IsTwoLocal`, `Phi n_i = ratToPadicInt r_i`) such that:
   - `‖(n₁ : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k` AND `‖(n₂ : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k`,
   - **`‖(r₁ : ℚ_[3]) - (r₂ : ℚ_[3])‖ = 3`**!
3. **Nowhere `3`-Adic Continuity Across `100%` of `ℤ_[3]`**:
   NO function `F : ℤ_[3] → ℚ_[3]` agreeing with `Φ` on `B(1)` is continuous at ANY `z : ℤ_[3]`! -/
theorem phi_three_adic_sphere_B1_dense_and_nowhere_continuous_on_Z3 :
    (∀ n : ℕ, 1 ≤ n → ReachesOne n →
      ∃ r : ℚ, IsTwoLocal r ∧ Phi (n : ℤ_[2]) = ratToPadicInt r ∧ ‖(r : ℚ_[3])‖ = 3) ∧
    (∀ (z : ℤ_[3]) (k : ℕ),
      ∃ (n₁ n₂ : ℕ) (r₁ r₂ : ℚ),
        1 ≤ n₁ ∧ ReachesOne n₁ ∧ IsTwoLocal r₁ ∧ Phi (n₁ : ℤ_[2]) = ratToPadicInt r₁ ∧
        1 ≤ n₂ ∧ ReachesOne n₂ ∧ IsTwoLocal r₂ ∧ Phi (n₂ : ℤ_[2]) = ratToPadicInt r₂ ∧
        ‖(n₁ : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k ∧
        ‖(n₂ : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k ∧
        ‖(r₁ : ℚ_[3]) - (r₂ : ℚ_[3])‖ = 3) ∧
    (∀ (F : ℤ_[3] → ℚ_[3]),
      (∀ (n : ℕ) (r : ℚ), 1 ≤ n → ReachesOne n → IsTwoLocal r →
        Phi (n : ℤ_[2]) = ratToPadicInt r → F (n : ℤ_[3]) = (r : ℚ_[3])) →
      ∀ z : ℤ_[3], ¬ ContinuousAt F z) := by
  -- Helper: minimal first-hit time for `ReachesOne n`
  have hmin_of_reach : ∀ {n : ℕ}, 1 ≤ n → ReachesOne n →
      ∃ t : ℕ, compIter t n = 1 ∧ ∀ j < t, compIter j n ≠ 1 := by
    intro n hn hr
    have hex : ∃ t : ℕ, compIter t n = 1 := (reachesOne_iff_compReachesOne (by omega)).mp hr
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  -- Part 1
  have hpart1 : ∀ n : ℕ, 1 ≤ n → ReachesOne n →
      ∃ r : ℚ, IsTwoLocal r ∧ Phi (n : ℤ_[2]) = ratToPadicInt r ∧ ‖(r : ℚ_[3])‖ = 3 := by
    intro n hn hr
    obtain ⟨t, ht, hmin⟩ := hmin_of_reach hn hr
    exact ⟨-(phiLyapunovInt n t : ℚ) / 3, phi_rat_of_first_hit_b7 (by omega) ht hmin⟩
  -- Helper for `3`-adic distance `‖(m : ℤ_[3]) - z‖ ≤ (1/3)^k` from `m ≡ z.appr k [MOD 3^k]`
  have hdist3_of_mod : ∀ (z : ℤ_[3]) (k m : ℕ), m ≡ z.appr k [MOD 3 ^ k] →
      ‖(m : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k := by
    intro z k m hmod
    have h1 : ‖z - (z.appr k : ℤ_[3])‖ ≤ (1 / 3 : ℝ) ^ k := by
      have hspec := PadicInt.appr_spec k z
      rw [Ideal.mem_span_singleton] at hspec
      rcases hspec with ⟨q, hq⟩
      rw [hq, norm_mul, norm_pow]
      have h3n : ‖((3 : ℕ) : ℤ_[3])‖ = 1 / 3 := by
        rw [PadicInt.norm_p]; norm_num
      rw [h3n]
      calc (1 / 3 : ℝ) ^ k * ‖q‖ ≤ (1 / 3 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = (1 / 3 : ℝ) ^ k := mul_one _
    have h2 : ‖(m : ℤ_[3]) - (z.appr k : ℤ_[3])‖ ≤ (1 / 3 : ℝ) ^ k := by
      have hdvd : (3 : ℤ) ^ k ∣ ((m : ℤ) - (z.appr k : ℤ)) := by
        have hZ := Int.natCast_modEq_iff.mpr hmod.symm
        rw [Int.modEq_iff_dvd] at hZ
        simpa using hZ
      rcases hdvd with ⟨q, hq⟩
      have hsub : (m : ℤ_[3]) - (z.appr k : ℤ_[3]) = (3 : ℤ_[3]) ^ k * (q : ℤ_[3]) := by
        have := congrArg (Int.cast : ℤ → ℤ_[3]) hq
        push_cast at this; exact this
      rw [hsub, norm_mul, norm_pow]
      have h3n : ‖(3 : ℤ_[3])‖ = 1 / 3 := by
        change ‖((3 : ℕ) : ℤ_[3])‖ = 1 / 3
        rw [PadicInt.norm_p]; norm_num
      rw [h3n]
      calc (1 / 3 : ℝ) ^ k * ‖(q : ℤ_[3])‖ ≤ (1 / 3 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = (1 / 3 : ℝ) ^ k := mul_one _
    have htri : ‖(m : ℤ_[3]) - z‖ ≤ max ‖(m : ℤ_[3]) - (z.appr k : ℤ_[3])‖ ‖z - (z.appr k : ℤ_[3])‖ := by
      have hrew : (m : ℤ_[3]) - z = ((m : ℤ_[3]) - (z.appr k : ℤ_[3])) - (z - (z.appr k : ℤ_[3])) := by
        ring
      rw [hrew]
      have hd := IsUltrametricDist.dist_triangle_max ((m : ℤ_[3]) - (z.appr k : ℤ_[3])) 0 (z - (z.appr k : ℤ_[3]))
      simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using hd
    exact le_trans htri (max_le h2 h1)
  -- Part 2
  have hpart2 : ∀ (z : ℤ_[3]) (k : ℕ),
      ∃ (n₁ n₂ : ℕ) (r₁ r₂ : ℚ),
        1 ≤ n₁ ∧ ReachesOne n₁ ∧ IsTwoLocal r₁ ∧ Phi (n₁ : ℤ_[2]) = ratToPadicInt r₁ ∧
        1 ≤ n₂ ∧ ReachesOne n₂ ∧ IsTwoLocal r₂ ∧ Phi (n₂ : ℤ_[2]) = ratToPadicInt r₂ ∧
        ‖(n₁ : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k ∧
        ‖(n₂ : ℤ_[3]) - z‖ ≤ (1 / 3 : ℝ) ^ k ∧
        ‖(r₁ : ℚ_[3]) - (r₂ : ℚ_[3])‖ = 3 := by
    intro z k
    set m : ℕ := z.appr k
    have hm_lt : m < 3 ^ k := PadicInt.appr_lt z k
    by_cases hm0 : m = 0
    · obtain ⟨x, tx, y, ty, hx1, hxhit, hxmin, hxeven, hxdvd, _, hy1, hyhit, hymin, hyodd, hydvd, _⟩ :=
        exists_B1_pair_exact_v3_opposite_parity k
      have hr1 := phi_rat_of_first_hit_b7 (by omega) hxhit hxmin
      have hr2 := phi_rat_of_first_hit_b7 (by omega) hyhit hymin
      have hm1 : phiLyapunovInt x tx % 3 = 1 :=
        (phiLyapunovInt_dyadic_shell_mod_three_and_v2 (by omega) hxhit hxmin).2.2.2.2.1.mpr hxeven
      have hm2 : phiLyapunovInt y ty % 3 = 2 :=
        (phiLyapunovInt_dyadic_shell_mod_three_and_v2 (by omega) hyhit hymin).2.2.2.2.2.1.mpr hyodd
      have hmx : x ≡ m [MOD 3 ^ k] := by
        rw [hm0, Nat.ModEq, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd hxdvd
      have hmy : y ≡ m [MOD 3 ^ k] := by
        rw [hm0, Nat.ModEq, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd hydvd
      exact ⟨x, y, -(phiLyapunovInt x tx : ℚ) / 3, -(phiLyapunovInt y ty : ℚ) / 3,
        hx1, (reachesOne_iff_compReachesOne (by omega)).mpr ⟨tx, hxhit⟩, hr1.1, hr1.2.1,
        hy1, (reachesOne_iff_compReachesOne (by omega)).mpr ⟨ty, hyhit⟩, hr2.1, hr2.2.1,
        hdist3_of_mod z k x hmx, hdist3_of_mod z k y hmy,
        padic3_norm_sub_eq_three_of_mod_three_ne_b7 hm1 hm2⟩
    · set v : ℕ := m.factorization 3
      have hv_dvd : 3 ^ v ∣ m := Nat.ordProj_dvd m 3
      rcases hv_dvd with ⟨u, hu_eq⟩
      have hv_lt : v < k := by
        by_contra hge
        have h3k_dvd : 3 ^ k ∣ m := dvd_trans (pow_dvd_pow 3 (by omega : k ≤ v)) ⟨u, hu_eq⟩
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h3k_dvd
        omega
      have hu_ndvd : ¬ (3 ∣ u) := by
        intro h3u
        rcases h3u with ⟨w, hw⟩
        have hsucc : 3 ^ (v + 1) ∣ m := ⟨w, by rw [hu_eq, hw, pow_succ]; ring⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm0).mp hsucc
        dsimp only [v] at hle; omega
      obtain ⟨x, tx, y, ty, hx1, hxhit, hxmin, hxeven, hxdvd, hxdiv,
        hy1, hyhit, hymin, hyodd, hydvd, hydiv⟩ := exists_B1_pair_exact_v3_opposite_parity v
      rcases hxdvd with ⟨ux, hux_eq⟩
      rcases hydvd with ⟨uy, huy_eq⟩
      have hux_mod : ux % 3 = 1 := by
        rwa [hux_eq, Nat.mul_div_right _ (by positivity)] at hxdiv
      have huy_mod : uy % 3 = 1 := by
        rwa [huy_eq, Nat.mul_div_right _ (by positivity)] at hydiv
      have hkv : 1 ≤ k - v := by omega
      -- Find `cx, cy` with `2^cx * ux ≡ u [MOD 3^(k-v)]` and `2^cy * uy ≡ u [MOD 3^(k-v)]`!
      obtain ⟨au, _, _, hau_mod⟩ := two_primitive_root_mod_three_pow hkv hu_ndvd
      obtain ⟨ax, _, hax_le, hax_mod⟩ := two_primitive_root_mod_three_pow hkv (u := ux) (by omega)
      obtain ⟨ay, _, hay_le, hay_mod⟩ := two_primitive_root_mod_three_pow hkv (u := uy) (by omega)
      set P : ℕ := 2 * 3 ^ (k - v - 1)
      have h2P_mod : 2 ^ P ≡ 1 [MOD 3 ^ (k - v)] := by
        have h1 := (two_pow_two_mul_three_pow_exact_mod (k - v - 1)).of_dvd
          (pow_dvd_pow (3 : ℤ) (by omega : k - v ≤ (k - v - 1) + 2))
        have h2 : 1 + (3 : ℤ) ^ (k - v - 1 + 1) ≡ 1 [ZMOD (3 : ℤ) ^ (k - v)] := by
          rw [Nat.sub_add_cancel hkv, Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
        have h1' : (2 : ℤ) ^ P ≡ 1 + (3 : ℤ) ^ (k - v - 1 + 1) [ZMOD (3 : ℤ) ^ (k - v)] := by
          simpa [P, Nat.sub_add_cancel hkv] using h1
        have h3 : (2 : ℤ) ^ P ≡ 1 [ZMOD (3 : ℤ) ^ (k - v)] := h1'.trans h2
        exact Int.natCast_modEq_iff.mp (by simpa using h3)
      set cx : ℕ := P - ax + au
      set cy : ℕ := P - ay + au
      have hcx_mod : ux * 2 ^ cx ≡ u [MOD 3 ^ (k - v)] := by
        have h1 : ux * 2 ^ cx ≡ 2 ^ ax * 2 ^ cx [MOD 3 ^ (k - v)] :=
          hax_mod.symm.mul_right _
        have h2 : 2 ^ ax * 2 ^ cx = 2 ^ P * 2 ^ au := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [cx, P]; omega
        rw [h2] at h1
        exact h1.trans ((h2P_mod.mul hau_mod).trans (by simpa using Nat.ModEq.refl u))
      have hcy_mod : uy * 2 ^ cy ≡ u [MOD 3 ^ (k - v)] := by
        have h1 : uy * 2 ^ cy ≡ 2 ^ ay * 2 ^ cy [MOD 3 ^ (k - v)] :=
          hay_mod.symm.mul_right _
        have h2 : 2 ^ ay * 2 ^ cy = 2 ^ P * 2 ^ au := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [cy, P]; omega
        rw [h2] at h1
        exact h1.trans ((h2P_mod.mul hau_mod).trans (by simpa using Nat.ModEq.refl u))
      -- Both `ax` and `ay` are EVEN (since `ux % 3 = 1` and `uy % 3 = 1`!), so `cx % 2 = cy % 2`!
      have heven_of_mod3_one : ∀ {e w : ℕ}, 2 ^ e ≡ w [MOD 3 ^ (k - v)] → w % 3 = 1 → e % 2 = 0 := by
        intro e w hmod hw1
        have h3 : 2 ^ e ≡ w [MOD 3] := hmod.of_dvd (dvd_pow_self 3 (by omega))
        by_contra hodd
        have h2e : 2 ^ e % 3 = 2 := by
          have : e = 2 * (e / 2) + 1 := by omega
          rw [this, pow_add, pow_one, pow_mul]
          have h4 : (2 ^ 2) ^ (e / 2) ≡ 1 ^ (e / 2) [MOD 3] := Nat.ModEq.pow _ (by decide)
          have h4' : 4 ^ (e / 2) % 3 = 1 := by simpa [Nat.ModEq] using h4
          have : 2 ^ 2 = 4 := by decide
          rw [this]; omega
        rw [Nat.ModEq] at h3; omega
      have hax_ev : ax % 2 = 0 := heven_of_mod3_one hax_mod hux_mod
      have hay_ev : ay % 2 = 0 := heven_of_mod3_one hay_mod huy_mod
      have hP_ev : P % 2 = 0 := by dsimp only [P]; omega
      have hcx_cy_par : cx % 2 = cy % 2 := by dsimp only [cx, cy]; omega
      set n1 : ℕ := x * 2 ^ cx
      set n2 : ℕ := y * 2 ^ cy
      have hn1_mod : n1 ≡ m [MOD 3 ^ k] := by
        have hmul : 3 ^ v * (ux * 2 ^ cx) ≡ 3 ^ v * u [MOD 3 ^ v * 3 ^ (k - v)] := by
          rw [Nat.ModEq] at hcx_mod ⊢
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hcx_mod]
        have hpow : 3 ^ v * 3 ^ (k - v) = 3 ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hv_lt)]
        rw [hpow, ← hu_eq] at hmul
        have hn1_eq : n1 = 3 ^ v * (ux * 2 ^ cx) := by dsimp only [n1]; rw [hux_eq]; ring
        rwa [hn1_eq]
      have hn2_mod : n2 ≡ m [MOD 3 ^ k] := by
        have hmul : 3 ^ v * (uy * 2 ^ cy) ≡ 3 ^ v * u [MOD 3 ^ v * 3 ^ (k - v)] := by
          rw [Nat.ModEq] at hcy_mod ⊢
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hcy_mod]
        have hpow : 3 ^ v * 3 ^ (k - v) = 3 ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hv_lt)]
        rw [hpow, ← hu_eq] at hmul
        have hn2_eq : n2 = 3 ^ v * (uy * 2 ^ cy) := by dsimp only [n2]; rw [huy_eq]; ring
        rwa [hn2_eq]
      have hm1_min := min_hit_mul_two_pow_b7 hx1 hxhit hxmin cx
      have hm2_min := min_hit_mul_two_pow_b7 hy1 hyhit hymin cy
      have hn1_pos : 1 ≤ n1 := Nat.mul_pos hx1 (Nat.two_pow_pos cx)
      have hn2_pos : 1 ≤ n2 := Nat.mul_pos hy1 (Nat.two_pow_pos cy)
      have hr1 := phi_rat_of_first_hit_b7 (by omega) hm1_min.1 hm1_min.2
      have hr2 := phi_rat_of_first_hit_b7 (by omega) hm2_min.1 hm2_min.2
      have hM1_mod : phiLyapunovInt n1 (cx + tx) % 3 = 1 ↔ Even (cx + tx) :=
        (phiLyapunovInt_dyadic_shell_mod_three_and_v2 (by omega) hm1_min.1 hm1_min.2).2.2.2.2.1
      have hM1_odd : phiLyapunovInt n1 (cx + tx) % 3 = 2 ↔ Odd (cx + tx) :=
        (phiLyapunovInt_dyadic_shell_mod_three_and_v2 (by omega) hm1_min.1 hm1_min.2).2.2.2.2.2.1
      have hM2_mod : phiLyapunovInt n2 (cy + ty) % 3 = 1 ↔ Even (cy + ty) :=
        (phiLyapunovInt_dyadic_shell_mod_three_and_v2 (by omega) hm2_min.1 hm2_min.2).2.2.2.2.1
      have hM2_odd : phiLyapunovInt n2 (cy + ty) % 3 = 2 ↔ Odd (cy + ty) :=
        (phiLyapunovInt_dyadic_shell_mod_three_and_v2 (by omega) hm2_min.1 hm2_min.2).2.2.2.2.2.1
      have hnorm_diff : ‖((-(phiLyapunovInt n1 (cx + tx) : ℚ) / 3 : ℚ) : ℚ_[3]) -
          ((-(phiLyapunovInt n2 (cy + ty) : ℚ) / 3 : ℚ) : ℚ_[3])‖ = 3 := by
        rcases Nat.even_or_odd cx with hcx_e | hcx_o
        · have hcy_e : Even cy := Nat.even_iff.mpr (by have := Nat.even_iff.mp hcx_e; omega)
          have h1 : phiLyapunovInt n1 (cx + tx) % 3 = 1 := hM1_mod.mpr (hcx_e.add hxeven)
          have h2 : phiLyapunovInt n2 (cy + ty) % 3 = 2 := hM2_odd.mpr (hcy_e.add_odd hyodd)
          exact padic3_norm_sub_eq_three_of_mod_three_ne_b7 h1 h2
        · have hcy_o : Odd cy := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hcx_o; omega)
          have h1 : phiLyapunovInt n1 (cx + tx) % 3 = 2 := hM1_odd.mpr (hcx_o.add_even hxeven)
          have h2 : phiLyapunovInt n2 (cy + ty) % 3 = 1 := hM2_mod.mpr (hcy_o.add_odd hyodd)
          rw [norm_sub_rev]
          exact padic3_norm_sub_eq_three_of_mod_three_ne_b7 h2 h1
      exact ⟨n1, n2, -(phiLyapunovInt n1 (cx + tx) : ℚ) / 3, -(phiLyapunovInt n2 (cy + ty) : ℚ) / 3,
        hn1_pos, (reachesOne_iff_compReachesOne (by omega)).mpr ⟨cx + tx, hm1_min.1⟩, hr1.1, hr1.2.1,
        hn2_pos, (reachesOne_iff_compReachesOne (by omega)).mpr ⟨cy + ty, hm2_min.1⟩, hr2.1, hr2.2.1,
        hdist3_of_mod z k n1 hn1_mod, hdist3_of_mod z k n2 hn2_mod, hnorm_diff⟩
  -- Part 3: Nowhere `3`-adic continuity on `100%` of `ℤ_[3]`!
  refine ⟨hpart1, hpart2, ?_⟩
  intro F hF z hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 3 : ℝ) ^ k < δ :=
    exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨n1, n2, r1, r2, hn1, hr1_reach, hr1_loc, hPhi1, hn2, hr2_reach, hr2_loc, hPhi2,
    hd1, hd2, hdiff3⟩ := hpart2 z k
  have hF1 : F (n1 : ℤ_[3]) = (r1 : ℚ_[3]) := hF n1 r1 hn1 hr1_reach hr1_loc hPhi1
  have hF2 : F (n2 : ℤ_[3]) = (r2 : ℚ_[3]) := hF n2 r2 hn2 hr2_reach hr2_loc hPhi2
  have h1lt : dist (F (n1 : ℤ_[3])) (F z) < 1 := hδ (by rw [dist_eq_norm]; exact lt_of_le_of_lt hd1 hk)
  have h2lt : dist (F (n2 : ℤ_[3])) (F z) < 1 := hδ (by rw [dist_eq_norm]; exact lt_of_le_of_lt hd2 hk)
  have htri : dist (r1 : ℚ_[3]) (r2 : ℚ_[3]) < 2 := by
    rw [← hF1, ← hF2]
    calc dist (F (n1 : ℤ_[3])) (F (n2 : ℤ_[3]))
        ≤ dist (F (n1 : ℤ_[3])) (F z) + dist (F z) (F (n2 : ℤ_[3])) := dist_triangle _ _ _
      _ = dist (F (n1 : ℤ_[3])) (F z) + dist (F (n2 : ℤ_[3])) (F z) := by rw [dist_comm (F z)]
      _ < 1 + 1 := add_lt_add h1lt h2lt
      _ = 2 := by norm_num
  rw [dist_eq_norm, hdiff3] at htri
  linarith

end ThreeAdicDensityAndPhiOscillation

/-!
## §2. Universal All-Odd `(a, b)` Consecutive-Scale Jump, Exact Van der Put Spectrum, `a_2(Φ_{a,b}) = 0`, & All-`k` Mahler Non-`C^1` Rigidity of `J_{a,b}` (`[IY3A–B]`++)
-/

section UniversalAllOddVanDerPutAndMahler

private theorem isUnit_odd_intCast_b7 {c : ℤ} (hc : Odd c) : IsUnit (c : ℤ_[2]) :=
  isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hc)

private theorem norm_odd_intCast_b7 {c : ℤ} (hc : Odd c) : ‖(c : ℤ_[2])‖ = 1 :=
  (PadicInt.isUnit_iff (p := 2)).mp (isUnit_odd_intCast_b7 hc)

private theorem two_pow_dvd_a_sq_sub_one_b7 {a u : ℤ} {v : ℕ} (ha : Odd a)
    (hfac : a - 1 = (2 : ℤ) ^ v * u) :
    (2 : ℤ_[2]) ^ (v + 1) ∣ ((a : ℤ_[2]) ^ 2 - 1) := by
  have hap1 : Even (a + 1) := by rcases ha with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
  rcases hap1 with ⟨c, hc⟩
  have hZ : a ^ 2 - 1 = (2 : ℤ) ^ (v + 1) * (u * c) := by
    have h1 : a + 1 = 2 * c := by omega
    calc a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
      _ = ((2 : ℤ) ^ v * u) * (2 * c) := by rw [hfac, h1]
      _ = (2 : ℤ) ^ (v + 1) * (u * c) := by rw [pow_succ]; ring
  refine ⟨((u * c : ℤ) : ℤ_[2]), ?_⟩
  exact_mod_cast hZ

/-- **Universal All-Odd `(a, b)` `2`-Adic Difference Congruence (`∀ r ≥ 0`, ALL `x, m : ℤ_[2]`)**:
for EVERY odd `a ≠ 1`, odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), EVERY `r : ℕ`,
and EVERY `x, m : ℤ_[2]`:
`(2 : ℤ_[2]) ^ (r + v + 1) ∣ (J_{a,b}(x + 2^r * m) - J_{a,b}(x) + a^r * 2^r * m)`! -/
theorem affBitFlip_add_two_pow_mul_congr_all_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    (r : ℕ) (x m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (r + v + 1) ∣
      (affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r * m) - affBitFlip a b ha hb x +
        (a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r * m) := by
  have hD := (affBitFlip_linear_defect_mod_exact ha hb hv hu hfac).1
  have ham2_odd : Odd (a - 2) := by rcases ha with ⟨k, rfl⟩; exact ⟨k - 1, by ring⟩
  have ham2_unit : IsUnit ((a - 2 : ℤ) : ℤ_[2]) := isUnit_odd_intCast_b7 ham2_odd
  have ha_unit : IsUnit (a : ℤ_[2]) := isUnit_odd_intCast_b7 ha
  -- Step 1: `2^{v+1} ∣ (J_{a,b}(y) - J_{a,b}(z) + (y - z))` for ALL `y, z : ℤ_[2]`!
  have hbase : ∀ y z : ℤ_[2],
      (2 : ℤ_[2]) ^ (v + 1) ∣ (affBitFlip a b ha hb y - affBitFlip a b ha hb z + (y - z)) := by
    intro y z
    apply ham2_unit.dvd_mul_left.mp
    have heq : ((a - 2 : ℤ) : ℤ_[2]) * (affBitFlip a b ha hb y - affBitFlip a b ha hb z + (y - z)) =
        (((a - 2 : ℤ) : ℤ_[2]) * (affBitFlip a b ha hb y + y) + (b : ℤ_[2])) -
        (((a - 2 : ℤ) : ℤ_[2]) * (affBitFlip a b ha hb z + z) + (b : ℤ_[2])) := by ring
    rw [heq]
    exact dvd_sub (hD y) (hD z)
  -- Step 2: Combine `affBitFlip_add_two_pow_cocycle` with `a^2 ≡ 1 (mod 2^{v+1})`!
  obtain ⟨e, o, heo, hcoc⟩ := affBitFlip_add_two_pow_cocycle ha hb r x
  have hc := hcoc m
  rw [mul_comm m ((2 : ℤ_[2]) ^ r)] at hc
  apply (ha_unit.pow e).dvd_mul_left.mp
  set w : ℤ_[2] := ((affStep2 a b ha hb)^[r]) x
  have hstep1 : (2 : ℤ_[2]) ^ (r + v + 1) ∣
      ((a : ℤ_[2]) ^ e * (affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r * m) - affBitFlip a b ha hb x) +
        (2 : ℤ_[2]) ^ r * (m * (a : ℤ_[2]) ^ o)) := by
    rw [hc]
    have h1 := hbase (w + m * (a : ℤ_[2]) ^ o) w
    have hsub : w + m * (a : ℤ_[2]) ^ o - w = m * (a : ℤ_[2]) ^ o := by ring
    rw [hsub] at h1
    have hrew : (2 : ℤ_[2]) ^ r * (affBitFlip a b ha hb (w + m * (a : ℤ_[2]) ^ o) - affBitFlip a b ha hb w) +
        (2 : ℤ_[2]) ^ r * (m * (a : ℤ_[2]) ^ o) =
        (2 : ℤ_[2]) ^ r * (affBitFlip a b ha hb (w + m * (a : ℤ_[2]) ^ o) - affBitFlip a b ha hb w +
          m * (a : ℤ_[2]) ^ o) := by ring
    rw [hrew, show r + v + 1 = r + (v + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ h1
  -- Show `2^{v+1} ∣ ((a^2)^e - 1)` so `2^{r+v+1} ∣ (a^e * a^r - a^o) * 2^r * m`!
  have ha2_e : (2 : ℤ_[2]) ^ (v + 1) ∣ (((a : ℤ_[2]) ^ 2) ^ e - 1) := by
    have hbase2 := two_pow_dvd_a_sq_sub_one_b7 ha hfac
    have hfac_sub : ((a : ℤ_[2]) ^ 2 - 1) ∣ (((a : ℤ_[2]) ^ 2) ^ e - 1 ^ e) :=
      sub_dvd_pow_sub_pow ((a : ℤ_[2]) ^ 2) 1 e
    rw [one_pow] at hfac_sub
    exact dvd_trans hbase2 hfac_sub
  have hstep2 : (2 : ℤ_[2]) ^ (r + v + 1) ∣
      ((a : ℤ_[2]) ^ e * ((a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r * m) -
        (2 : ℤ_[2]) ^ r * (m * (a : ℤ_[2]) ^ o)) := by
    have hpow_a : (a : ℤ_[2]) ^ e * (a : ℤ_[2]) ^ r = ((a : ℤ_[2]) ^ 2) ^ e * (a : ℤ_[2]) ^ o := by
      rw [← pow_add, ← pow_mul, ← pow_add]
      congr 1; omega
    have hrew : (a : ℤ_[2]) ^ e * ((a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r * m) -
        (2 : ℤ_[2]) ^ r * (m * (a : ℤ_[2]) ^ o) =
        (2 : ℤ_[2]) ^ r * ((((a : ℤ_[2]) ^ 2) ^ e - 1) * ((a : ℤ_[2]) ^ o * m)) := by
      linear_combination (2 : ℤ_[2]) ^ r * m * hpow_a
    rw [hrew, show r + v + 1 = r + (v + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left ha2_e _)
  have hcomb : (a : ℤ_[2]) ^ e *
      (affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r * m) - affBitFlip a b ha hb x +
        (a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r * m) =
      ((a : ℤ_[2]) ^ e * (affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r * m) - affBitFlip a b ha hb x) +
        (2 : ℤ_[2]) ^ r * (m * (a : ℤ_[2]) ^ o)) +
      ((a : ℤ_[2]) ^ e * ((a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r * m) -
        (2 : ℤ_[2]) ^ r * (m * (a : ℤ_[2]) ^ o)) := by ring
  rw [hcomb]
  exact dvd_add hstep1 hstep2

/-- **Universal All-Odd `(a, b)` Consecutive-Scale Jump Law (`[IY3A]`++!)**:
for EVERY odd `a ≠ 1`, odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), EVERY `x : ℤ_[2]`,
and EVERY `r : ℕ`:
`‖(J_{a,b}(x + 2^(r+1)) - J_{a,b}(x)) / 2^(r+1) - (J_{a,b}(x + 2^r) - J_{a,b}(x)) / 2^r‖ = (1 / 2) ^ v = ‖((a - 1 : ℤ) : ℤ_[2])‖`! -/
theorem affBitFlip_consecutive_scale_jump_all_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    (x : ℤ_[2]) (r : ℕ) :
    ‖(((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ (r + 1)) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
        ((2 : ℤ_[2]) ^ (r + 1) : ℚ_[2])) -
      (((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
        ((2 : ℤ_[2]) ^ r : ℚ_[2]))‖ = (1 / 2 : ℝ) ^ v ∧
    (1 / 2 : ℝ) ^ v = ‖((a - 1 : ℤ) : ℤ_[2])‖ := by
  have hc1 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac r x 1
  have hc2 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac (r + 1) x 1
  simp only [mul_one] at hc1 hc2
  rcases hc1 with ⟨q1, hq1⟩
  rcases hc2 with ⟨q2, hq2⟩
  have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
  have hdiff_Z :
      (affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ (r + 1)) - affBitFlip a b ha hb x) -
      2 * (affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r) - affBitFlip a b ha hb x) =
      (2 : ℤ_[2]) ^ (r + 1) * ((2 : ℤ_[2]) ^ v * (-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1))) := by
    have h1 : affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r) - affBitFlip a b ha hb x =
        -(a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (r + v + 1) * q1 := by
      linear_combination hq1
    have h2 : affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ (r + 1)) - affBitFlip a b ha hb x =
        -(a : ℤ_[2]) ^ (r + 1) * (2 : ℤ_[2]) ^ (r + 1) + (2 : ℤ_[2]) ^ (r + 1 + v + 1) * q2 := by
      linear_combination hq2
    have hpow1 : (2 : ℤ_[2]) ^ (r + 1) = 2 * (2 : ℤ_[2]) ^ r := by rw [pow_succ']
    have hpow2 : (2 : ℤ_[2]) ^ (r + v + 1) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ v * 2 := by
      rw [show r + v + 1 = r + v + 1 from rfl, pow_add, pow_add, pow_one]
    have hpow3 : (2 : ℤ_[2]) ^ (r + 1 + v + 1) = (2 : ℤ_[2]) ^ (r + 1) * (2 : ℤ_[2]) ^ v * 2 := by
      rw [pow_add, pow_add, pow_one]
    have ha_pow : (a : ℤ_[2]) ^ (r + 1) = (a : ℤ_[2]) ^ r * (a : ℤ_[2]) := by rw [pow_succ]
    have ham1 : (a : ℤ_[2]) - 1 = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by
      simpa using hfacP
    rw [h1, h2]
    linear_combination (-(a : ℤ_[2]) ^ r) * (2 : ℤ_[2]) ^ (r + 1) * ham1 -
      (2 : ℤ_[2]) ^ (r + 1) * ha_pow + (a : ℤ_[2]) ^ r * hpow1 +
      q2 * hpow3 - 2 * q1 * hpow2 - 2 * q1 * (2 : ℤ_[2]) ^ v * hpow1
  have hu_odd : ‖(-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1))‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra hnu
    have hlt : ‖(-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1))‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
    have hd : (2 : ℤ_[2]) ∣ (-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1)) :=
      (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have hau_dvd : (2 : ℤ_[2]) ∣ ((a : ℤ_[2]) ^ r * (u : ℤ_[2])) := by
      have : (a : ℤ_[2]) ^ r * (u : ℤ_[2]) =
          -((-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1)) - 2 * (q2 - q1)) := by ring
      rw [this]; exact dvd_neg.mpr (dvd_sub hd (dvd_mul_right 2 _))
    have hau_unit : IsUnit ((a : ℤ_[2]) ^ r * (u : ℤ_[2])) :=
      ((isUnit_odd_intCast_b7 ha).pow r).mul (isUnit_odd_intCast_b7 hu)
    have hnorm1 : ‖(a : ℤ_[2]) ^ r * (u : ℤ_[2])‖ = 1 := (PadicInt.isUnit_iff (p := 2)).mp hau_unit
    have hlt1 : ‖(a : ℤ_[2]) ^ r * (u : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hau_dvd
    linarith
  have hQ :
      (((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ (r + 1)) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ (r + 1) : ℚ_[2])) -
        (((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ r : ℚ_[2])) =
      (((2 : ℤ_[2]) ^ v * (-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1)) : ℤ_[2]) : ℚ_[2]) := by
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hdiff_Z
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    have h2p1 : (2 : ℚ_[2]) ^ (r + 1) = 2 * (2 : ℚ_[2]) ^ r := by rw [pow_succ']
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, h2c] at hZ ⊢
    have h2rp : (2 : ℚ_[2]) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2r0 : (2 : ℚ_[2]) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_sub_div _ _ h2rp h2r0, div_eq_iff (mul_ne_zero h2rp h2r0)]
    linear_combination (2 : ℚ_[2]) ^ r * hZ +
      (-(((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]))) *
        (2 : ℚ_[2]) ^ r * h2p1
  have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
    rw [PadicInt.norm_p]; norm_num
  have hnorm_res : ‖(((2 : ℤ_[2]) ^ v * (-(a : ℤ_[2]) ^ r * (u : ℤ_[2]) + 2 * (q2 - q1)) : ℤ_[2]) : ℚ_[2])‖ =
      (1 / 2 : ℝ) ^ v := by
    rw [← PadicInt.norm_def, norm_mul, norm_pow, h2n, hu_odd, mul_one]
  have hnorm_am1 : ‖((a - 1 : ℤ) : ℤ_[2])‖ = (1 / 2 : ℝ) ^ v := by
    rw [hfacP, norm_mul, norm_pow, h2n, norm_odd_intCast_b7 hu, mul_one]
  rw [hQ, hnorm_res]
  exact ⟨rfl, hnorm_am1.symm⟩

/-- **Exact Universal Van der Put Spectrum of `affBitFlip a b` (`[IY3A]`++)**:
for EVERY odd `a ≠ 1`, odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), and EVERY `n ≥ 1`,
letting `r := Nat.log 2 n`:
1. `‖vdpCoeff 2 (affBitFlip a b ha hb) n‖ = (1 / 2 : ℝ) ^ r`, AND
2. `(2 : ℤ_[2]) ^ (r + v + 1) ∣ (vdpCoeff 2 (affBitFlip a b ha hb) n + (a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r)`! -/
theorem affBitFlip_vdpCoeff_exact_spectrum {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    {n : ℕ} (hn : 1 ≤ n) :
    let r : ℕ := Nat.log 2 n
    ‖vdpCoeff 2 (affBitFlip a b ha hb) n‖ = (1 / 2 : ℝ) ^ r ∧
    (2 : ℤ_[2]) ^ (r + v + 1) ∣
      (vdpCoeff 2 (affBitFlip a b ha hb) n + (a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r) := by
  dsimp only
  set r : ℕ := Nat.log 2 n
  have hn0 : n ≠ 0 := by omega
  have hge : 2 ^ r ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hdiv1 : n / 2 ^ r = 1 := by
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have hq_ge : 1 ≤ n / 2 ^ r := Nat.div_pos hge (Nat.two_pow_pos r)
    have hq_lt : n / 2 ^ r < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hn_split : n = n % 2 ^ r + 2 ^ r := by
    have hdm := Nat.div_add_mod n (2 ^ r)
    rw [hdiv1, mul_one] at hdm
    omega
  have hvdp_eq : vdpCoeff 2 (affBitFlip a b ha hb) n =
      affBitFlip a b ha hb (((n % 2 ^ r : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ r * 1) -
        affBitFlip a b ha hb ((n % 2 ^ r : ℕ) : ℤ_[2]) := by
    unfold vdpCoeff
    simp only [hn0, ↓reduceIte]
    have hcast : (n : ℤ_[2]) = ((n % 2 ^ r : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ r * 1 := by
      conv_lhs => rw [hn_split]
      push_cast; ring
    rw [hcast]
  have hcong := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac r ((n % 2 ^ r : ℕ) : ℤ_[2]) 1
  simp only [mul_one] at hcong
  have hcong' : (2 : ℤ_[2]) ^ (r + v + 1) ∣
      (vdpCoeff 2 (affBitFlip a b ha hb) n + (a : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r) := by
    rw [hvdp_eq]; simpa only [mul_one] using hcong
  rcases hcong' with ⟨q, hq⟩
  have hfac_vdp : vdpCoeff 2 (affBitFlip a b ha hb) n =
      (2 : ℤ_[2]) ^ r * (-(a : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (v + 1) * q) := by
    have hpow : (2 : ℤ_[2]) ^ (r + v + 1) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ (v + 1) := by
      rw [show r + v + 1 = r + (v + 1) by omega, pow_add]
    linear_combination hq + q * hpow
  have hu_norm : ‖(-(a : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (v + 1) * q)‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra hnu
    have hlt1 : ‖(-(a : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (v + 1) * q)‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
    have hd : (2 : ℤ_[2]) ∣ (-(a : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (v + 1) * q) :=
      (PadicInt.norm_lt_one_iff_dvd _).mp hlt1
    have h2pow : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (v + 1) * q :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q
    have ha_dvd : (2 : ℤ_[2]) ∣ (a : ℤ_[2]) ^ r := by
      have : (a : ℤ_[2]) ^ r = -((-(a : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (v + 1) * q) - (2 : ℤ_[2]) ^ (v + 1) * q) := by
        ring
      rw [this]; exact dvd_neg.mpr (dvd_sub hd h2pow)
    have h1 : ‖(a : ℤ_[2]) ^ r‖ = 1 := by rw [norm_pow, norm_odd_intCast_b7 ha, one_pow]
    have h2 : ‖(a : ℤ_[2]) ^ r‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr ha_dvd
    linarith
  have hnorm_vdp : ‖vdpCoeff 2 (affBitFlip a b ha hb) n‖ = (1 / 2 : ℝ) ^ r := by
    rw [hfac_vdp, norm_mul, hu_norm, mul_one, norm_pow]
    have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
      rw [PadicInt.norm_p]; norm_num
    rw [h2n]
  exact ⟨hnorm_vdp, ⟨q, hq⟩⟩

/-- **Universal Vanishing `mahlerCoeff (affPhi a b) 2 = 0` (`[IY3B]`)**:
for EVERY odd `a, b : ℤ`, the second Mahler coefficient of `affPhi a b` vanishes identically! -/
theorem affPhi_mahlerCoeff_two_eq_zero {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    mahlerCoeff (affPhi a b ha hb) 2 = 0 := by
  have h0 : affPhi a b ha hb 0 = 0 := by
    have hstep := affPhi_step_even ha hb (x := 0) (dvd_zero _)
    have hm0 : affStep2 a b ha hb 0 = 0 := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [affStep2_even ha hb (dvd_zero _), mul_zero]
    rw [hm0] at hstep
    linear_combination -hstep
  have h2 : affPhi a b ha hb 2 = 2 * affPhi a b ha hb 1 := by
    have hstep := affPhi_step_even ha hb (x := 2) (dvd_refl 2)
    have hm2 : affStep2 a b ha hb 2 = 1 := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [affStep2_even ha hb (dvd_refl 2), mul_one]
    rw [hm2] at hstep
    exact hstep
  unfold mahlerCoeff
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.choose_self, Nat.choose_one_right,
    Nat.choose_zero_right]
  rw [h0, h2]
  norm_num

/-! ### Operator-Split Helpers for Universal All-Odd `(a, b)` Mahler Non-`C^1` Rigidity -/

private noncomputable def fwdDiffB7 (f : ℤ_[2] → ℤ_[2]) (n : ℕ) (x : ℤ_[2]) : ℤ_[2] :=
  mahlerCoeff (fun y => f (x + y)) n

private noncomputable def stepDiffB7 (h : ℕ) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  f (x + (h : ℤ_[2])) - f x

private noncomputable def remDiffB7 (h : ℕ) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  ∑ j ∈ Finset.Ico 1 h, (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x)

private theorem fwdDiffB7_add_index (f : ℤ_[2] → ℤ_[2]) (m n : ℕ) (x : ℤ_[2]) :
    fwdDiffB7 f (m + n) x = fwdDiffB7 (fwdDiffB7 f n) m x := by
  induction m generalizing x with
  | zero => simp [fwdDiffB7, mahlerCoeff_zero]
  | succ m ih =>
    have h1 : fwdDiffB7 f (m + 1 + n) x = fwdDiffB7 f (m + n) (x + 1) - fwdDiffB7 f (m + n) x := by
      unfold fwdDiffB7
      rw [show m + 1 + n = (m + n) + 1 by omega, mahlerCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring_nf
    have h2 : fwdDiffB7 (fwdDiffB7 f n) (m + 1) x =
        fwdDiffB7 (fwdDiffB7 f n) m (x + 1) - fwdDiffB7 (fwdDiffB7 f n) m x := by
      unfold fwdDiffB7
      rw [mahlerCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring_nf
    rw [h1, h2, ih (x + 1), ih x]

private theorem fwdDiffB7_eq_step_add_rem {h : ℕ} (hh : 1 ≤ h) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) :
    fwdDiffB7 f h x = stepDiffB7 h f x + remDiffB7 h f x := by
  unfold fwdDiffB7 mahlerCoeff stepDiffB7 remDiffB7
  have halt : ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) = 0 := by
    have hbin := add_pow (1 : ℤ_[2]) (-1 : ℤ_[2]) h
    rw [add_neg_cancel, zero_pow (by omega : h ≠ 0)] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_pow, one_mul]
  have hsub :
      ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f (x + (j : ℤ_[2])) =
      ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x) := by
    have h0 : ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f x = 0 := by
      rw [← Finset.sum_mul, halt, zero_mul]
    have heq :
        ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x) =
        (∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f (x + (j : ℤ_[2]))) -
          ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq, h0, sub_zero]
  rw [hsub, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
  have hrange : Finset.range h = insert 0 (Finset.Ico 1 h) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, add_zero, sub_self, mul_zero, zero_add, add_comm]

private theorem mahlerCoeff_two_mul_split_b7 {h : ℕ} (hh : 1 ≤ h) (f : ℤ_[2] → ℤ_[2]) :
    mahlerCoeff f (2 * h) =
      stepDiffB7 h (stepDiffB7 h f) 0 +
      2 * remDiffB7 h (stepDiffB7 h f) 0 +
      remDiffB7 h (remDiffB7 h f) 0 := by
  have h2h : mahlerCoeff f (2 * h) = fwdDiffB7 (fwdDiffB7 f h) h 0 := by
    have h0 : mahlerCoeff f (2 * h) = fwdDiffB7 f (h + h) 0 := by
      unfold fwdDiffB7; rw [two_mul]; congr 1; funext y; rw [zero_add]
    rw [h0, fwdDiffB7_add_index]
  rw [h2h, fwdDiffB7_eq_step_add_rem hh]
  have hfun : fwdDiffB7 f h = fun x => stepDiffB7 h f x + remDiffB7 h f x :=
    funext (fwdDiffB7_eq_step_add_rem hh f)
  rw [hfun]
  have hstep_add : stepDiffB7 h (fun x => stepDiffB7 h f x + remDiffB7 h f x) 0 =
      stepDiffB7 h (stepDiffB7 h f) 0 + stepDiffB7 h (remDiffB7 h f) 0 := by
    unfold stepDiffB7; ring
  have hrem_add : remDiffB7 h (fun x => stepDiffB7 h f x + remDiffB7 h f x) 0 =
      remDiffB7 h (stepDiffB7 h f) 0 + remDiffB7 h (remDiffB7 h f) 0 := by
    unfold remDiffB7
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomm : stepDiffB7 h (remDiffB7 h f) 0 = remDiffB7 h (stepDiffB7 h f) 0 := by
    unfold stepDiffB7 remDiffB7
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (0 : ℤ_[2]) + (h : ℤ_[2]) + (j : ℤ_[2]) = 0 + (j : ℤ_[2]) + (h : ℤ_[2]) := by ring
    rw [h1]; ring
  rw [hstep_add, hrem_add, hcomm]; ring

/-- **Universal All-Odd `(a, b)` All-`k` Mahler Non-`C^1` Rigidity Theorem for `J_{a,b}` (`[IY3B]`++)**:
for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), and EVERY `k ≥ 1`:
1. **`‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + v)`** EXACTLY, AND
2. **`(2 : ℝ) ^ k * ‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ > 0`**
   (hence `J_{a,b} ∉ C^1(ℤ_[2])` for EVERY odd `a ≠ 1, b`!)! -/
theorem affBitFlip_mahlerCoeff_two_pow_exact_all_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + v) ∧
    (2 : ℝ) ^ k * ‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ ∧
    0 < ‖((a - 1 : ℤ) : ℤ_[2])‖ := by
  have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
    rw [PadicInt.norm_p]; norm_num
  have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
  have hnorm_am1 : ‖((a - 1 : ℤ) : ℤ_[2])‖ = (1 / 2 : ℝ) ^ v := by
    rw [hfacP, norm_mul, norm_pow, h2n, norm_odd_intCast_b7 hu, mul_one]
  suffices hmain : ‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + v) by
    refine ⟨hmain, ?_, ?_⟩
    · rw [hmain, hnorm_am1, pow_add]
      have hmul : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, hmul, one_mul]
    · rw [hnorm_am1]; positivity
  by_cases hk1 : k = 1
  · subst hk1
    have hmc2 : mahlerCoeff (affBitFlip a b ha hb) 2 =
        affBitFlip a b ha hb ((1 : ℤ_[2]) + ((1 : ℤ) : ℤ_[2])) +
        affBitFlip a b ha hb ((1 : ℤ_[2]) - ((1 : ℤ) : ℤ_[2])) -
        2 * affBitFlip a b ha hb 1 := by
      unfold mahlerCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.choose_self, Nat.choose_one_right,
        Nat.choose_zero_right]
      norm_num; ring
    rw [pow_one, hmc2, add_comm 1 v]
    exact ((affBitFlip_linear_defect_mod_exact ha hb hv hu hfac).2.2.2 1 1 odd_one).2.1
  · have hk2 : 2 ≤ k := by omega
    set h : ℕ := 2 ^ (k - 1)
    have hh1 : 1 ≤ h := Nat.one_le_pow (k - 1) 2 (by decide)
    have h2h : 2 ^ k = 2 * h := by
      dsimp only [h]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h2h, mahlerCoeff_two_mul_split_b7 hh1]
    set J : ℤ_[2] → ℤ_[2] := affBitFlip a b ha hb
    -- Piece 1: `2^{k + v + 1} ∣ (D_h^2 J(0) + a^{k-1} * (a - 1) * 2^k)`!
    have hP1 : (2 : ℤ_[2]) ^ (k + v + 1) ∣
        (stepDiffB7 h (stepDiffB7 h J) 0 + (a : ℤ_[2]) ^ (k - 1) * ((a - 1 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ k) := by
      have hc_k := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac k 0 1
      have hc_km1 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac (k - 1) 0 1
      simp only [zero_add, mul_one] at hc_k hc_km1
      have h2_km1 : (2 : ℤ_[2]) ^ (k + v + 1) ∣
          2 * (J ((2 : ℤ_[2]) ^ (k - 1)) - J 0 + (a : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k - 1)) := by
        rcases hc_km1 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, show k + v + 1 = (k - 1 + v + 1) + 1 by omega, pow_succ']; ring
      have hD2_eq : stepDiffB7 h (stepDiffB7 h J) 0 =
          (J ((2 : ℤ_[2]) ^ k) - J 0) - 2 * (J ((2 : ℤ_[2]) ^ (k - 1)) - J 0) := by
        unfold stepDiffB7
        have hh_cast : (h : ℤ_[2]) = (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [h]; push_cast; rfl
        have h2h_cast : (0 : ℤ_[2]) + (h : ℤ_[2]) + (h : ℤ_[2]) = (2 : ℤ_[2]) ^ k := by
          rw [zero_add, hh_cast]
          have : (2 : ℤ_[2]) ^ k = 2 * (2 : ℤ_[2]) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [this]; ring
        rw [h2h_cast, zero_add, hh_cast]; ring
      have hcomb :
          stepDiffB7 h (stepDiffB7 h J) 0 + (a : ℤ_[2]) ^ (k - 1) * ((a - 1 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ k =
          (J ((2 : ℤ_[2]) ^ k) - J 0 + (a : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ k) -
          2 * (J ((2 : ℤ_[2]) ^ (k - 1)) - J 0 + (a : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k - 1)) := by
        rw [hD2_eq]
        have ha_k : (a : ℤ_[2]) ^ k = (a : ℤ_[2]) ^ (k - 1) * (a : ℤ_[2]) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have h2_k : (2 : ℤ_[2]) ^ k = 2 * (2 : ℤ_[2]) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        push_cast
        linear_combination -(2 : ℤ_[2]) ^ k * ha_k - (a : ℤ_[2]) ^ (k - 1) * h2_k
      rw [hcomb]
      exact dvd_sub hc_k h2_km1
    -- Piece 2: `2^{k + v + 1} ∣ 2 * R_h (D_h J)(0)`!
    have hP2 : (2 : ℤ_[2]) ^ (k + v + 1) ∣ (2 * remDiffB7 h (stepDiffB7 h J) 0) := by
      have hterm : ∀ j ∈ Finset.Ico 1 h,
          (2 : ℤ_[2]) ^ (k + v) ∣
            ((-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) *
              (stepDiffB7 h J (0 + (j : ℤ_[2])) - stepDiffB7 h J 0)) := by
        intro j _
        have h1 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac (k - 1) (j : ℤ_[2]) 1
        have h2 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac (k - 1) 0 1
        simp only [mul_one] at h1 h2
        have heq : stepDiffB7 h J (0 + (j : ℤ_[2])) - stepDiffB7 h J 0 =
            (J ((j : ℤ_[2]) + (2 : ℤ_[2]) ^ (k - 1)) - J (j : ℤ_[2]) + (a : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k - 1)) -
            (J (0 + (2 : ℤ_[2]) ^ (k - 1)) - J 0 + (a : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k - 1)) := by
          unfold stepDiffB7
          have hh_cast : (h : ℤ_[2]) = (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [h]; push_cast; rfl
          rw [zero_add, hh_cast]; ring
        have hd : (2 : ℤ_[2]) ^ (k + v) ∣ (stepDiffB7 h J (0 + (j : ℤ_[2])) - stepDiffB7 h J 0) := by
          rw [heq, show k + v = k - 1 + v + 1 by omega]
          exact dvd_sub h1 h2
        exact dvd_mul_of_dvd_right hd _
      rcases Finset.dvd_sum hterm with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      unfold remDiffB7; rw [hq, pow_succ']; ring
    -- Piece 3: `2^{k + v + 1} ∣ R_h^2 J(0)` — ONE uniform proof for ALL `k ≥ 2` and ALL `1 ≤ i, j < h`!
    have hP3 : (2 : ℤ_[2]) ^ (k + v + 1) ∣ remDiffB7 h (remDiffB7 h J) 0 := by
      have hexpand : remDiffB7 h (remDiffB7 h J) 0 =
          ∑ i ∈ Finset.Ico 1 h, ∑ j ∈ Finset.Ico 1 h,
            (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
              (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
              (J ((i + j : ℕ) : ℤ_[2]) - J (i : ℤ_[2]) - J (j : ℤ_[2]) + J 0) := by
        unfold remDiffB7
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [zero_add, zero_add]; ring
      rw [hexpand]
      refine Finset.dvd_sum fun i hi => Finset.dvd_sum fun j hj => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hih : i < 2 ^ (k - 1) := (Finset.mem_Ico.mp hi).2
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjh : j < 2 ^ (k - 1) := (Finset.mem_Ico.mp hj).2
      set ei : ℕ := multiplicity 2 i
      set ej : ℕ := multiplicity 2 j
      have hei_dvd : 2 ^ ei ∣ i := pow_multiplicity_dvd 2 i
      have hej_dvd : 2 ^ ej ∣ j := pow_multiplicity_dvd 2 j
      have hei_le : ei ≤ k - 2 := by
        have hle : 2 ^ ei ≤ i := Nat.le_of_dvd (by omega) hei_dvd
        have hlt : 2 ^ ei < 2 ^ (k - 1) := lt_of_le_of_lt hle hih
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      have hej_le : ej ≤ k - 2 := by
        have hle : 2 ^ ej ≤ j := Nat.le_of_dvd (by omega) hej_dvd
        have hlt : 2 ^ ej < 2 ^ (k - 1) := lt_of_le_of_lt hle hjh
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      have hci_dvd : (2 : ℤ_[2]) ^ (k - 1 - ei) ∣ (Nat.choose h i : ℤ_[2]) := by
        rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
        have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := i) (by omega) hi1 hih
        rw [← hm]
        exact pow_multiplicity_dvd 2 _
      have hcj_dvd : (2 : ℤ_[2]) ^ (k - 1 - ej) ∣ (Nat.choose h j : ℤ_[2]) := by
        rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
        have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := j) (by omega) hj1 hjh
        rw [← hm]
        exact pow_multiplicity_dvd 2 _
      have hdiff_j : (2 : ℤ_[2]) ^ (ej + v + 1) ∣
          (J ((i + j : ℕ) : ℤ_[2]) - J (i : ℤ_[2]) - J (j : ℤ_[2]) + J 0) := by
        rcases hej_dvd with ⟨mj, hmj⟩
        have h1 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac ej (i : ℤ_[2]) (mj : ℤ_[2])
        have h2 := affBitFlip_add_two_pow_mul_congr_all_odd ha hb hv hu hfac ej 0 (mj : ℤ_[2])
        have heq : J ((i + j : ℕ) : ℤ_[2]) - J (i : ℤ_[2]) - J (j : ℤ_[2]) + J 0 =
            (J ((i : ℤ_[2]) + (2 : ℤ_[2]) ^ ej * (mj : ℤ_[2])) - J (i : ℤ_[2]) +
              (a : ℤ_[2]) ^ ej * (2 : ℤ_[2]) ^ ej * (mj : ℤ_[2])) -
            (J (0 + (2 : ℤ_[2]) ^ ej * (mj : ℤ_[2])) - J 0 +
              (a : ℤ_[2]) ^ ej * (2 : ℤ_[2]) ^ ej * (mj : ℤ_[2])) := by
          rw [hmj]; push_cast; rw [zero_add]; ring
        rw [heq]; exact dvd_sub h1 h2
      have hprod := mul_dvd_mul (mul_dvd_mul hci_dvd hcj_dvd) hdiff_j
      rw [← pow_add, ← pow_add] at hprod
      have hexp : k + v + 1 ≤ (k - 1 - ei) + (k - 1 - ej) + (ej + v + 1) := by omega
      have hpow := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod
      have hrearr :
          (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
            (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
            (J ((i + j : ℕ) : ℤ_[2]) - J (i : ℤ_[2]) - J (j : ℤ_[2]) + J 0) =
          ((-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j)) *
            ((Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
              (J ((i + j : ℕ) : ℤ_[2]) - J (i : ℤ_[2]) - J (j : ℤ_[2]) + J 0)) := by ring
      rw [hrearr]
      exact dvd_mul_of_dvd_right hpow _
    -- Combine Pieces 1–3: `total ≡ -a^{k-1} * (a - 1) * 2^k = -2^{k + v} * (a^{k-1} * u) (mod 2^{k + v + 1})`!
    have htotal : (2 : ℤ_[2]) ^ (k + v + 1) ∣
        ((stepDiffB7 h (stepDiffB7 h J) 0 + 2 * remDiffB7 h (stepDiffB7 h J) 0 +
          remDiffB7 h (remDiffB7 h J) 0) +
          (a : ℤ_[2]) ^ (k - 1) * ((a - 1 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ k) := by
      have hrew :
          (stepDiffB7 h (stepDiffB7 h J) 0 + 2 * remDiffB7 h (stepDiffB7 h J) 0 +
            remDiffB7 h (remDiffB7 h J) 0) +
            (a : ℤ_[2]) ^ (k - 1) * ((a - 1 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ k =
          (stepDiffB7 h (stepDiffB7 h J) 0 +
            (a : ℤ_[2]) ^ (k - 1) * ((a - 1 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ k) +
          2 * remDiffB7 h (stepDiffB7 h J) 0 + remDiffB7 h (remDiffB7 h J) 0 := by ring
      rw [hrew]
      exact dvd_add (dvd_add hP1 hP2) hP3
    rcases htotal with ⟨q, hq⟩
    have hfac_tot :
        stepDiffB7 h (stepDiffB7 h J) 0 + 2 * remDiffB7 h (stepDiffB7 h J) 0 +
          remDiffB7 h (remDiffB7 h J) 0 =
        (2 : ℤ_[2]) ^ (k + v) * (-(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) + 2 * q) := by
      have hpow1 : (2 : ℤ_[2]) ^ (k + v + 1) = (2 : ℤ_[2]) ^ (k + v) * 2 := by rw [pow_succ]
      have hpow2 : (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ v = (2 : ℤ_[2]) ^ (k + v) := by rw [← pow_add]
      linear_combination hq + q * hpow1 - (a : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ k * hfacP -
        (a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) * hpow2
    have hu_norm : ‖(-(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) + 2 * q)‖ = 1 := by
      apply PadicInt.isUnit_iff.mp
      by_contra hnu
      have hlt1 : ‖(-(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) + 2 * q)‖ < 1 :=
        lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
      have hd : (2 : ℤ_[2]) ∣ (-(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) + 2 * q) :=
        (PadicInt.norm_lt_one_iff_dvd _).mp hlt1
      have hau_dvd : (2 : ℤ_[2]) ∣ ((a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2])) := by
        have : (a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) =
            -((-(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2]) + 2 * q) - 2 * q) := by ring
        rw [this]; exact dvd_neg.mpr (dvd_sub hd (dvd_mul_right 2 q))
      have hau_unit : IsUnit ((a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2])) :=
        ((isUnit_odd_intCast_b7 ha).pow (k - 1)).mul (isUnit_odd_intCast_b7 hu)
      have h1 : ‖(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2])‖ = 1 := (PadicInt.isUnit_iff (p := 2)).mp hau_unit
      have h2 : ‖(a : ℤ_[2]) ^ (k - 1) * (u : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hau_dvd
      linarith
    rw [hfac_tot, norm_mul, hu_norm, mul_one, norm_pow, h2n]

/-- **Grand `4`-Way `2`-Adic Analyticity Rigidity Equivalence (`∀` odd `a, b : ℤ`, `[IZ3A]`++)**:
for EVERY odd `a, b : ℤ`:
`a = 1 ↔ (∃ x, DifferentiableAt ℚ_[2] (padicExt (affPhi a b)) x) ↔ (∃ y, DifferentiableAt ℚ_[2] (padicExt (affPsi a b)) y) ↔ (∃ x, DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b)) x)`! -/
theorem affCollatz_four_way_analyticity_iff {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    ((∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPhi a b ha hb)) (x : ℚ_[2])) ↔ a = 1) ∧
    ((∃ y : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPsi a b ha hb)) (y : ℚ_[2])) ↔ a = 1) ∧
    ((∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b ha hb)) (x : ℚ_[2])) ↔ a = 1) :=
  ⟨(affPhi_differentiable_iff ha hb).1,
   (affPhi_differentiable_iff ha hb).2.2,
   (affBitFlip_differentiable_iff ha hb).2.1⟩

end UniversalAllOddVanDerPutAndMahler

/-!
## §3. Unconditional Two-Sided Exponential Growth Sandwich on the Positive `J`-Level-Set Tower `S_d^+`
-/

section LevelSetTowerExponentialGrowth

/-- Exponent selector `a ∈ {2..7}` for the collision-free odd-only binary tree inside `B(1) \ 3ℤ`. -/
def levelTreeExp (u : ℕ) (b : Bool) : ℕ :=
  match u % 9, b with
  | 1, false => 2
  | 1, true  => 4
  | 2, false => 3
  | 2, true  => 7
  | 4, false => 2
  | 4, true  => 6
  | 5, false => 3
  | 5, true  => 5
  | 7, false => 4
  | 7, true  => 6
  | 8, false => 5
  | 8, true  => 7
  | _, false => 2
  | _, true  => 4

/-- Computable odd-only binary child map `u ↦ (2 ^ levelTreeExp u b * u - 1) / 3`. -/
def levelTreeChild (u : ℕ) (b : Bool) : ℕ :=
  (2 ^ levelTreeExp u b * u - 1) / 3

/-- Depth-`m` leaf of the odd-only binary tree rooted at `5 ∈ S_2^+` indexed by `w : Fin m → Bool`. -/
def levelTreeWord : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 5
  | _ + 1, w => levelTreeChild (levelTreeWord (fun i => w i.castSucc)) (w (Fin.last _))

private theorem levelTreeChild_spec {u : ℕ} (hu5 : 5 ≤ u) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0) (b : Bool) :
    let a : ℕ := levelTreeExp u b
    let c : ℕ := levelTreeChild u b
    2 ≤ a ∧ a ≤ 7 ∧
    3 * c + 1 = 2 ^ a * u ∧
    5 ≤ c ∧ c % 2 = 1 ∧ c % 3 ≠ 0 ∧
    compStep c = u * 2 ^ (a - 1) := by
  dsimp only
  have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  have hcore :
      2 ≤ levelTreeExp u b ∧ levelTreeExp u b ≤ 7 ∧
      3 * levelTreeChild u b + 1 = 2 ^ levelTreeExp u b * u ∧
      5 ≤ levelTreeChild u b ∧ levelTreeChild u b % 2 = 1 ∧ levelTreeChild u b % 3 ≠ 0 := by
    rcases hmod9 with h | h | h | h | h | h <;> cases b <;>
      simp only [levelTreeChild, levelTreeExp, h] <;> norm_num <;> omega
  obtain ⟨ha2, ha7, h3c, hc5, hcodd, hc3⟩ := hcore
  refine ⟨ha2, ha7, h3c, hc5, hcodd, hc3, ?_⟩
  rw [compStep_odd hcodd, h3c]
  have hsp : 2 ^ levelTreeExp u b * u = 2 * (u * 2 ^ (levelTreeExp u b - 1)) := by
    conv_lhs => rw [show levelTreeExp u b = (levelTreeExp u b - 1) + 1 by omega, pow_succ']
    ring
  rw [hsp, Nat.mul_div_right _ (by decide)]

private theorem odd_part_unique_b7 {a1 a2 u1 u2 : ℕ} (hu1 : u1 % 2 = 1) (hu2 : u2 % 2 = 1)
    (heq : 2 ^ a1 * u1 = 2 ^ a2 * u2) : a1 = a2 ∧ u1 = u2 := by
  induction a1 generalizing a2 with
  | zero =>
    cases a2 with
    | zero => simpa using heq
    | succ a2' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
  | succ a1' ih =>
    cases a2 with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
    | succ a2' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      have h1 : 2 ^ a1' * u1 = 2 ^ a2' * u2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
      obtain ⟨ha, hu⟩ := ih h1
      exact ⟨by omega, hu⟩

private theorem levelTreeChild_injective {u1 u2 : ℕ} {b1 b2 : Bool}
    (h1 : 5 ≤ u1 ∧ u1 % 2 = 1 ∧ u1 % 3 ≠ 0)
    (h2 : 5 ≤ u2 ∧ u2 % 2 = 1 ∧ u2 % 3 ≠ 0)
    (heq : levelTreeChild u1 b1 = levelTreeChild u2 b2) :
    u1 = u2 ∧ b1 = b2 := by
  have hs1 := levelTreeChild_spec h1.1 h1.2.1 h1.2.2 b1
  have hs2 := levelTreeChild_spec h2.1 h2.2.1 h2.2.2 b2
  have hpow : 2 ^ levelTreeExp u1 b1 * u1 = 2 ^ levelTreeExp u2 b2 * u2 := by
    rw [← hs1.2.2.1, ← hs2.2.2.1, heq]
  obtain ⟨hexp, hu⟩ := odd_part_unique_b7 h1.2.1 h2.2.1 hpow
  subst hu
  refine ⟨rfl, ?_⟩
  have hmod9 : u1 % 9 = 1 ∨ u1 % 9 = 2 ∨ u1 % 9 = 4 ∨ u1 % 9 = 5 ∨ u1 % 9 = 7 ∨ u1 % 9 = 8 := by
    omega
  rcases hmod9 with h | h | h | h | h | h <;> cases b1 <;> cases b2 <;>
    simp only [levelTreeExp, h] at hexp ⊢ <;> omega

private theorem evenStepsCount_mul_two_pow_b7 (a t m : ℕ) :
    evenStepsCount (m * 2 ^ a) (a + t) = a + evenStepsCount m t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep : ∀ k x : ℕ, evenStepsCount x (k + 1) =
        (if x % 2 = 0 then 1 else 0) + evenStepsCount (compStep x) k := by
      intro k x
      unfold evenStepsCount
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      simp only [compIter_zero, compIter_succ]
      exact add_comm _ _
    have hsp : m * 2 ^ (a + 1) = 2 * (m * 2 ^ a) := by rw [pow_succ']; ring
    have hev : (m * 2 ^ (a + 1)) % 2 = 0 := by rw [hsp]; omega
    have hcs : compStep (m * 2 ^ (a + 1)) = m * 2 ^ a := by
      rw [hsp, compStep_even (by omega), Nat.mul_div_right _ (by decide)]
    rw [show a + 1 + t = (a + t) + 1 by omega]
    have h1 := hstep (a + t) (m * 2 ^ (a + 1))
    rw [hev, hcs] at h1
    simp only [↓reduceIte] at h1
    change evenStepsCount (m * 2 ^ (a + 1)) (a + t + 1) = a + 1 + evenStepsCount m t
    rw [h1, ih]; omega

private theorem levelTreeWord_spec : ∀ {m : ℕ} (w : Fin m → Bool),
    5 ≤ levelTreeWord w ∧ levelTreeWord w % 2 = 1 ∧ levelTreeWord w % 3 ≠ 0 ∧
    ∃ t : ℕ, compIter t (levelTreeWord w) = 1 ∧ (∀ j < t, compIter j (levelTreeWord w) ≠ 1) ∧
      evenStepsCount (levelTreeWord w) t ≤ 6 * m + 3 := by
  intro m
  induction m with
  | zero =>
    intro w
    change 5 ≤ 5 ∧ 5 % 2 = 1 ∧ 5 % 3 ≠ 0 ∧
      ∃ t : ℕ, compIter t 5 = 1 ∧ (∀ j < t, compIter j 5 ≠ 1) ∧ evenStepsCount 5 t ≤ 6 * 0 + 3
    refine ⟨by decide, by decide, by decide, 4, by decide,
      fun j hj => by interval_cases j <;> decide, by decide⟩
  | succ m ih =>
    intro w
    set w0 : Fin m → Bool := fun i => w i.castSucc
    obtain ⟨hu5, huodd, hu3, tu, huhit, humin, hue⟩ := ih w0
    have hs := levelTreeChild_spec hu5 huodd hu3 (w (Fin.last m))
    obtain ⟨ha2, ha7, _, hc5, hcodd, hc3, hstep_c⟩ := hs
    set a : ℕ := levelTreeExp (levelTreeWord w0) (w (Fin.last m))
    set c : ℕ := levelTreeChild (levelTreeWord w0) (w (Fin.last m))
    have hmin_pow := min_hit_mul_two_pow_b7 (by omega) huhit humin (a - 1)
    have hc_hit : compIter (a - 1 + tu + 1) c = 1 := by
      rw [compIter_succ, hstep_c]
      exact hmin_pow.1
    have hc_min : ∀ j < a - 1 + tu + 1, compIter j c ≠ 1 := by
      intro j hj
      cases j with
      | zero => rw [compIter_zero]; omega
      | succ j' =>
        rw [compIter_succ, hstep_c]
        exact hmin_pow.2 j' (by omega)
    have hc_even : evenStepsCount c (a - 1 + tu + 1) = a - 1 + evenStepsCount (levelTreeWord w0) tu := by
      have hpeel : evenStepsCount c (a - 1 + tu + 1) =
          (if c % 2 = 0 then 1 else 0) + evenStepsCount (compStep c) (a - 1 + tu) := by
        unfold evenStepsCount
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
        simp only [compIter_zero, compIter_succ]
        exact add_comm _ _
      rw [hpeel, hstep_c]
      have hne0 : ¬ (c % 2 = 0) := by omega
      simp only [hne0, ↓reduceIte, zero_add]
      exact evenStepsCount_mul_two_pow_b7 (a - 1) tu (levelTreeWord w0)
    refine ⟨hc5, hcodd, hc3, a - 1 + tu + 1, hc_hit, hc_min, ?_⟩
    change evenStepsCount c (a - 1 + tu + 1) ≤ 6 * (m + 1) + 3
    rw [hc_even]
    omega

private theorem levelTreeWord_injective {m : ℕ} : Function.Injective (@levelTreeWord m) := by
  induction m with
  | zero =>
    intro w1 w2 _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro w1 w2 heq
    set w10 : Fin m → Bool := fun i => w1 i.castSucc
    set w20 : Fin m → Bool := fun i => w2 i.castSucc
    have hs1 := levelTreeWord_spec w10
    have hs2 := levelTreeWord_spec w20
    have hch := levelTreeChild_injective ⟨hs1.1, hs1.2.1, hs1.2.2.1⟩ ⟨hs2.1, hs2.2.1, hs2.2.2.1⟩ heq
    have hw0 : w10 = w20 := ih hch.1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hch.2
    · exact congrFun hw0 j

private theorem bitFlipLevelSet_mono_b7 {d1 d2 : ℕ} (h : d1 ≤ d2) :
    bitFlipLevelSet d1 ⊆ bitFlipLevelSet d2 := by
  intro n hn
  rw [mem_bitFlipLevelSet_iff] at hn ⊢
  rcases hn with ⟨m, hm⟩
  refine ⟨m * (3 : ℤ) ^ (d2 - d1), ?_⟩
  have hpow : (3 : ℤ_[2]) ^ d2 = (3 : ℤ_[2]) ^ (d2 - d1) * (3 : ℤ_[2]) ^ d1 := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow, mul_assoc, hm]
  push_cast; ring

/-- **Unconditional Two-Sided Exponential Growth Sandwich on the Positive `J`-Level-Set Tower `S_d^+`**:
1. **Exponential Upper Bound (`∀ d : ℕ`)**:
   `((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)`,
2. **Exponential Lower Bound (`∀ m : ℕ`)**:
   `2 ^ m ≤ ((bitFlipLevelSet (6 * m + 2)).filter (0 < ·)).card`,
3. **All-`d` Exponential Sandwich (`∀ d ≥ 2`)**:
   **`2 ^ ((d - 2) / 6) ≤ ((bitFlipLevelSet d).filter (0 < ·)).card ∧ ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)`**! -/
theorem bitFlipLevelSet_pos_two_sided_exponential_sandwich :
    (∀ d : ℕ, ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)) ∧
    (∀ m : ℕ, 2 ^ m ≤ ((bitFlipLevelSet (6 * m + 2)).filter (0 < ·)).card) ∧
    (∀ d : ℕ, 2 ≤ d →
      2 ^ ((d - 2) / 6) ≤ ((bitFlipLevelSet d).filter (0 < ·)).card ∧
      ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)) := by
  have hupper : ∀ d : ℕ, ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1) := by
    intro d
    have hsub : (bitFlipLevelSet d).filter (0 < ·) ⊆ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ (d + 1)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_Icc]
      have hhi := (bitFlipLevelSet_envelope_and_unique_extrema d).1 n hn.1 |>.2
      exact ⟨by omega, hhi⟩
    calc ((bitFlipLevelSet d).filter (0 < ·)).card
        ≤ (Finset.Icc (1 : ℤ) ((2 : ℤ) ^ (d + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (d + 1) := by
          rw [Int.card_Icc]
          have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (d + 1) := by positivity
          have : (2 : ℤ) ^ (d + 1) + 1 - 1 = ((2 ^ (d + 1) : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
  have hlower_m : ∀ m : ℕ, 2 ^ m ≤ ((bitFlipLevelSet (6 * m + 2)).filter (0 < ·)).card := by
    intro m
    let emb : (Fin m → Bool) ↪ ℤ :=
      ⟨fun w => (levelTreeWord w : ℤ), fun w1 w2 h =>
        levelTreeWord_injective (Int.ofNat.inj h)⟩
    have hsub : Finset.univ.map emb ⊆ (bitFlipLevelSet (6 * m + 2)).filter (0 < ·) := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨w, _, rfl⟩
      rw [Finset.mem_filter]
      obtain ⟨h5, _, _, t, ht, hmin, he⟩ := levelTreeWord_spec w
      have hmem := (bitFlipLevelSet_pos_neg_decomposition_and_collatz_iff.1 (6 * m + 2)
        (levelTreeWord w) (by omega)).mpr ⟨t, ht, hmin, by omega⟩
      exact ⟨hmem, by change (0 : ℤ) < (levelTreeWord w : ℤ); omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨hupper, hlower_m, ?_⟩
  intro d hd
  refine ⟨?_, hupper d⟩
  set m : ℕ := (d - 2) / 6
  have hle : 6 * m + 2 ≤ d := by dsimp only [m]; omega
  have hsub : (bitFlipLevelSet (6 * m + 2)).filter (0 < ·) ⊆ (bitFlipLevelSet d).filter (0 < ·) :=
    Finset.filter_subset_filter _ (bitFlipLevelSet_mono_b7 hle)
  exact le_trans (hlower_m m) (Finset.card_le_card hsub)

end LevelSetTowerExponentialGrowth

/-!
## §4. Master Capstone
-/

/-- **Master Capstone (Phase 25 Pillar 3 Batch 7)**:
bundles (1) Complete `3`-adic density of `B(1)` in `100%` of `ℤ_[3]`, exact global `3`-adic sphere
`‖Φ(n)‖_3 = 3` on `B(1)`, and nowhere `3`-adic continuity of `Φ` across `100%` of `ℤ_[3]` with maximal
oscillation `= 3`;
(2) Universal all-odd `(a, b)` consecutive-scale jump `‖D_{r+1}(J_{a,b}, x) - D_r(J_{a,b}, x)‖ = ‖a - 1‖_2`,
exact universal Van der Put spectrum `vdpCoeff 2 J_{a,b} n`, universal `mahlerCoeff Φ_{a,b} 2 = 0`,
and universal all-odd `(a, b)` all-`k` Mahler non-`C^1` rigidity `‖mahlerCoeff J_{a,b} (2^k)‖ = 2^{-(k+v)}`;
and (3) Unconditional two-sided exponential growth sandwich `2 ^ ((d - 2) / 6) ≤ |S_d^+| ≤ 2 ^ (d + 1)`
on the positive `J`-level-set tower `S_d^+`! -/
theorem three_adic_density_phi_oscillation_all_odd_mahler_and_level_set_growth_master :
    (∀ n : ℕ, 1 ≤ n → ReachesOne n →
      ∃ r : ℚ, IsTwoLocal r ∧ Phi (n : ℤ_[2]) = ratToPadicInt r ∧ ‖(r : ℚ_[3])‖ = 3) ∧
    (∀ (F : ℤ_[3] → ℚ_[3]),
      (∀ (n : ℕ) (r : ℚ), 1 ≤ n → ReachesOne n → IsTwoLocal r →
        Phi (n : ℤ_[2]) = ratToPadicInt r → F (n : ℤ_[3]) = (r : ℚ_[3])) →
      ∀ z : ℤ_[3], ¬ ContinuousAt F z) ∧
    (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b), mahlerCoeff (affPhi a b ha hb) 2 = 0) ∧
    (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b) {v : ℕ} {u : ℤ},
      1 ≤ v → Odd u → a - 1 = (2 : ℤ) ^ v * u →
      (∀ (x : ℤ_[2]) (r : ℕ),
        ‖(((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ (r + 1)) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ (r + 1) : ℚ_[2])) -
          (((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ r) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ r : ℚ_[2]))‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖) ∧
      (∀ {n : ℕ}, 1 ≤ n → ‖vdpCoeff 2 (affBitFlip a b ha hb) n‖ = (1 / 2 : ℝ) ^ (Nat.log 2 n)) ∧
      (∀ {k : ℕ}, 1 ≤ k → ‖mahlerCoeff (affBitFlip a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + v))) ∧
    (∀ d : ℕ, 2 ≤ d →
      2 ^ ((d - 2) / 6) ≤ ((bitFlipLevelSet d).filter (0 < ·)).card ∧
      ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)) := by
  refine ⟨phi_three_adic_sphere_B1_dense_and_nowhere_continuous_on_Z3.1,
    phi_three_adic_sphere_B1_dense_and_nowhere_continuous_on_Z3.2.2,
    fun ha hb => affPhi_mahlerCoeff_two_eq_zero ha hb, ?_,
    bitFlipLevelSet_pos_two_sided_exponential_sandwich.2.2⟩
  intro a b ha hb v u hv hu hfac
  refine ⟨fun x r => ?_, fun hn => (affBitFlip_vdpCoeff_exact_spectrum ha hb hv hu hfac hn).1,
    fun hk => (affBitFlip_mahlerCoeff_two_pow_exact_all_odd ha hb hv hu hfac hk).1⟩
  have h := affBitFlip_consecutive_scale_jump_all_odd ha hb hv hu hfac x r
  exact h.1.trans h.2

end ThreeAdicDensityPhiOscillationAllOddMahlerVanDerPutAndLevelSetExpGrowth

end
