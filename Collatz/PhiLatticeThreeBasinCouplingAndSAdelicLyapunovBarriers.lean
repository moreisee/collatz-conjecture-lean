module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Collatz.TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
public import Collatz.TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
public import Collatz.AdelicSingularLyapunovBarriersAndBitFlipSharpness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 Batch 4: Unconditional `Φ`-Non-Integrality & `5x + 1` Product-Lyapunov Contrast, Exact `S_D` Conjugate Lattice Contraction & Global `3`-Basin Classification of `3 · Φ(x) ∈ ℤ` on All of `ℤ_[2]`, `8 A(n) ≥ 3 M(n)` Coupling, `J(z) ≠ ±z` & Half-Shift Fixed-Point Symmetry, and Grand Bounded-Horizon `ℤ_[2] × ℤ_[3]`, General `S`-Finite Adelic `∏_{p ∈ S} ℤ_[p]`, & Quantitative `Ω(log_2 n)` Singular-Weight Lyapunov Obstructions

This pure-theory module delivers five interlocking Phase 25 Pillar 3 breakthroughs
(incorporating Report `IU` `[IU3A]`, `[IU3B]`, `[IU3C]` and completing the adelic &
sub-logarithmic Lyapunov obstruction program from Batches 1–3):

1. **§1 Unconditional `Φ`-Non-Integrality (`[IU3A]`) & `5x + 1` Product-Lyapunov Falsification**:
   - `phi_not_int_of_pos`: UNCONDITIONAL `∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, Phi (n : ℤ_[2]) ≠ (k : ℤ_[2])`
     (ZERO Collatz assumption — applies to cycles and divergent orbits alike!).
   - `phi_int_iff_zero_or_reaches_neg_one`: for EVERY `n : ℤ`,
     `(∃ k : ℤ, Phi (n : ℤ_[2]) = (k : ℤ_[2])) ↔ (n = 0 ∨ ∃ t, compIterInt t n = -1)`,
     with certified witnesses `Phi (-3 : ℤ_[2]) = (-7 : ℤ_[2])` vs `Phi (-5), Phi (-17) ∉ ℤ`.
   - `fiveX_product_lyapunov_falsification`: under `5x + 1`, opposite-parity pairs satisfy
     `4 * T_5(x) * T_5(y) = x * (5 * y + 1) > 5 * x * y` (exponential `(5/4)^t` explosion,
     shattering `3x + 1`'s `(7/8)^t` product Lyapunov!), certified by the `20`-step complementary
     witness `(1, 710324)` with `4 ^ 20 * P_20 > 5 ^ 20 * P_0`.
2. **§2 General Odd-`D` `denomShift` Contraction & Global `3`-Basin Classification of `3 · Φ(x) ∈ ℤ` on ALL of `ℤ_[2]`**:
   - `denomShift D m := if m % 2 = 0 then m / 2 else (m + D) / 2` (`D` odd `≥ 1`):
     exact `shift2`-conjugacy on `-(1/D) ℤ ⊂ ℤ_[2]`, strict global contraction of `ℤ \ [0, D]`
     into `[0, D]`, and exact bijection on `{0, ..., D}` with `2 * denomShift D m ≡ m [ZMOD D]`.
   - `three_mul_phi_int_global_three_basin_classification`: extends `ConsecutiveCoalescenceAndPhiIntegrality`
     from `ℤ` to **EVERY `x : ℤ_[2]`**:
     * `Φ(x) ∈ ℕ ↔ ∃ t, (compStep2^[t]) x = 0`,
     * `Φ(x) ∈ ℤ_{< 0} ↔ ∃ t, (compStep2^[t]) x = -1`,
     * `3 · Φ(x) ∈ ℤ \ 3ℤ ↔ ∃ t, (compStep2^[t]) x = 1`,
     * `3 · Φ(x) ∈ ℤ ↔ ∃ t, (compStep2^[t]) x ∈ {0, -1, 1}`,
     * exact bit-flip reflection `3 · Φ(x) = -m → 3 · Φ(J(x)) = -(3 - m)`.
3. **§3 Exact Global Coupling `8 · (-q.num) ≥ M(n)` (`[IU3B]`), `J(z) ≠ ±z`, & Half-Shift Fixed-Point Symmetry (`[IU3C]`)**:
   - `bitFlip_phi_global_coupling_unique_eight`: on `B(1) \ {1, 2, 4}`, `M(n) ≤ 8 * (-q.num)`
     (i.e. `3 * M(n) ≤ 8 * A(n)` with `A(n) = 3 * (-q.num) = -3^{e_1(n)} J(n)`), with
     **UNIQUE equality at `n = 8`**, plus unbounded upper ratio `(3/2)^t - 3 → +∞` on `n = 2^t`.
   - `bitFlipInvolution_no_fixed_or_antifixed_points`: `∀ z : ℤ_[2], J(z) ≠ z ∧ J(z) ≠ -z`.
   - `phi_half_shift_fixed_point_symmetry`: `∀ k ≥ 1, ∀ z : ℤ_[2]`,
     `2 ^ k ∣ (Φ(z + 2^(k-1)) - (z + 2^(k-1))) ↔ 2 ^ k ∣ (Φ(z) - z)`.
4. **§4 Grand Adelic & Quantitative `Ω(log_2 n)` Singular-Weight Global Lyapunov Obstructions**:
   - `no_singular_adelic_23_lyapunov_bounded_horizon`: upgrades Batch 3's fixed-horizon `ℤ_[2] × ℤ_[3]`
     obstruction to **ARBITRARY BOUNDED VARIABLE HORIZON `∃ j ∈ [1, D]`** via the explicit CRT orbit
     `K_r = 2^(D+2) · 3^(r · 2^r)` whose `D + 1` limit points ALL avoid `{0, -1}` in BOTH `ℤ_[2]` and `ℤ_[3]`.
   - `no_singular_S_adelic_lyapunov_any_horizon`: **GENERAL `S`-FINITE ADELIC `∏_{i : ι} ℤ_[P i]`**
     singular global Lyapunov obstruction for ANY finite family of primes `P : ι → ℕ` and ANY fixed
     horizon `d ≥ 1`, allowing arbitrary poles/zeros at `{-1, 0}` across ALL primes simultaneously!
   - `no_polynomially_singular_lyapunov_sublog_horizon` & `no_inv_poly_v2_v3_periodic_lyapunov_sublog_horizon`:
     **QUANTITATIVE `Ω(log_2 n)` HORIZON LOWER BOUND `H(n) > (1/4) · log_2 n`** for ANY polynomially-singular
     weight `w(n) ≥ c₀ / (Nat.log 2 n + 2)^β` (and hence EVERY inverse-polynomial `(v_2, v_3, mod M)` weight!).
5. **§5 Master Capstone**: `phi_lattice_three_basin_coupling_and_S_adelic_lyapunov_barriers_master`.
-/

@[expose] public section

namespace PhiLatticeThreeBasinCouplingAndSAdelicLyapunovBarriers

open scoped Classical
open Filter Topology
open TwoAdicBitFlipInvolutionAndLocalization
open ConsecutiveCoalescenceAndPhiIntegrality
open TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
open TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
open AdelicSingularLyapunovBarriersAndBitFlipSharpness

private instance instFactPrimeTwoP4 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFactPrimeThreeP4 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-!
===============================================================================
SECTION 1: UNCONDITIONAL `Φ`-NON-INTEGRALITY (`[IU3A]`) & `5x + 1` PRODUCT
LYAPUNOV EXPONENTIAL EXPLOSION FALSIFICATION
===============================================================================
-/

section UnconditionalPhiNonIntegralityAndFiveXContrast

private theorem compIterInt_pos_p4 {n : ℤ} (hn : 0 < n) (t : ℕ) : 0 < compIterInt t n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [compIterInt_succ']
    unfold compStepInt
    split_ifs <;> omega

private theorem compStepInt_eq_self_iff_p4 (x : ℤ) :
    compStepInt x = x ↔ x = 0 ∨ x = -1 := by
  unfold compStepInt
  split_ifs <;> omega

private theorem compStepInt_eq_zero_iff_p4 (x : ℤ) :
    compStepInt x = 0 ↔ x = 0 := by
  unfold compStepInt
  split_ifs <;> omega

private theorem compIterInt_eq_zero_iff_p4 (t : ℕ) (n : ℤ) :
    compIterInt t n = 0 ↔ n = 0 := by
  induction t with
  | zero => simp [compIterInt]
  | succ t ih =>
    rw [compIterInt_succ', compStepInt_eq_zero_iff_p4, ih]

/-- **Unconditional Positive `Φ`-Non-Integrality (`[IU3A]`)**:
for EVERY positive integer `n ≥ 1` (with ZERO Collatz assumption — covering cycles and
divergent orbits alike!), `Φ(n) ∉ ℤ`. -/
theorem phi_not_int_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Phi (n : ℤ_[2]) ≠ (k : ℤ_[2]) := by
  intro hk
  have hkZ : (((2 : ℤ) ^ 1 - 1 : ℤ) : ℤ_[2]) * Phi ((n : ℤ) : ℤ_[2]) = (k : ℤ_[2]) := by
    simpa using hk
  obtain ⟨t, ht⟩ := (two_pow_sub_one_mul_Phi_int_iff (p := 1) le_rfl (n : ℤ)).mp ⟨k, hkZ⟩
  rw [compIterInt_succ'] at ht
  have hfix := (compStepInt_eq_self_iff_p4 (compIterInt t (n : ℤ))).mp ht
  have hpos := compIterInt_pos_p4 (by omega : (0 : ℤ) < (n : ℤ)) t
  omega

/-- **Complete Integer `Φ`-Integrality Classification (`[IU3A]`)**:
for EVERY integer `n : ℤ`, `Φ(n) ∈ ℤ` holds IF AND ONLY IF `n = 0` or `compIterInt t n = -1`
for some `t : ℕ` (so `Φ(n) ∈ ℤ` excludes EVERY positive integer AND EVERY negative cycle
such as `-5` and `-17`!). -/
theorem phi_int_iff_zero_or_reaches_neg_one (n : ℤ) :
    (∃ k : ℤ, Phi (n : ℤ_[2]) = (k : ℤ_[2])) ↔
      (n = 0 ∨ ∃ t : ℕ, compIterInt t n = -1) := by
  have hiff := two_pow_sub_one_mul_Phi_int_iff (p := 1) le_rfl n
  have hlhs : (∃ k : ℤ, Phi (n : ℤ_[2]) = (k : ℤ_[2])) ↔
      (∃ m : ℤ, (((2 : ℤ) ^ 1 - 1 : ℤ) : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) := by
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by simpa using hk⟩
  rw [hlhs, hiff]
  constructor
  · rintro ⟨t, ht⟩
    rw [compIterInt_succ'] at ht
    rcases (compStepInt_eq_self_iff_p4 (compIterInt t n)).mp ht with h0 | hm1
    · left; exact (compIterInt_eq_zero_iff_p4 t n).mp h0
    · right; exact ⟨t, hm1⟩
  · rintro (rfl | ⟨t, ht⟩)
    · exact ⟨0, by decide⟩
    · exact ⟨t, by rw [compIterInt_succ', ht]; decide⟩

/-- Certified `[IU3A]` witnesses separating negative basins from negative cycles:
`Phi (-3) = -7 ∈ ℤ`, while `Phi (-5) ∉ ℤ` and `Phi (-17) ∉ ℤ`. -/
theorem phi_neg_int_witnesses_and_cycle_exclusions :
    Phi ((-3 : ℤ) : ℤ_[2]) = ((-7 : ℤ) : ℤ_[2]) ∧
    (∀ k : ℤ, Phi ((-5 : ℤ) : ℤ_[2]) ≠ (k : ℤ_[2])) ∧
    (∀ k : ℤ, Phi ((-17 : ℤ) : ℤ_[2]) ≠ (k : ℤ_[2])) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `-3 → -4 → -2 → -1` (`compIterInt 3 (-3) = -1`), parity bits `1, 0, 0` (`phiNat (-3) 3 = 1`)
    have hhit : compIterInt 3 (-3) = -1 := by decide
    have hdec := two_pow_mul_Phi_compStep2_iter 3 ((-3 : ℤ) : ℤ_[2])
    rw [compStep2_iter_intCast, hhit] at hdec
    have hphi_m1 : Phi ((-1 : ℤ) : ℤ_[2]) = -1 := by simpa using Phi_zero_and_neg_one.2
    have hbit0 : collatzBit2 ((-3 : ℤ) : ℤ_[2]) 0 = 1 := by
      unfold collatzBit2
      have hnd : ¬ (2 : ℤ_[2]) ∣ ((-3 : ℤ) : ℤ_[2]) := by rw [two_dvd_intCast_iff]; omega
      simp only [Function.iterate_zero_apply, hnd, ↓reduceIte]
    have hbit1 : collatzBit2 ((-3 : ℤ) : ℤ_[2]) 1 = 0 := by
      unfold collatzBit2
      rw [compStep2_iter_intCast]
      have h1 : compIterInt 1 (-3) = -4 := by decide
      rw [h1]
      have hd : (2 : ℤ_[2]) ∣ ((-4 : ℤ) : ℤ_[2]) := by rw [two_dvd_intCast_iff]; omega
      simp only [hd, ↓reduceIte]
    have hbit2 : collatzBit2 ((-3 : ℤ) : ℤ_[2]) 2 = 0 := by
      unfold collatzBit2
      rw [compStep2_iter_intCast]
      have h2 : compIterInt 2 (-3) = -2 := by decide
      rw [h2]
      have hd : (2 : ℤ_[2]) ∣ ((-2 : ℤ) : ℤ_[2]) := by rw [two_dvd_intCast_iff]; omega
      simp only [hd, ↓reduceIte]
    have hpn : phiNat ((-3 : ℤ) : ℤ_[2]) 3 = 1 := by
      unfold phiNat
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      rw [hbit0, hbit1, hbit2]; norm_num
    rw [hphi_m1, hpn] at hdec
    push_cast at hdec ⊢
    linear_combination -hdec
  · -- `-5` lies in the 3-cycle `{-5, -7, -10}` so never reaches `-1`
    intro k hk
    rcases (phi_int_iff_zero_or_reaches_neg_one (-5)).mp ⟨k, hk⟩ with h0 | ⟨t, ht⟩
    · omega
    · have hper : ∀ m : ℕ, compIterInt m (-5) = -5 ∨ compIterInt m (-5) = -7 ∨ compIterInt m (-5) = -10 := by
        intro m; induction m with
        | zero => left; rfl
        | succ m ih =>
          rw [compIterInt_succ']
          rcases ih with h | h | h <;> rw [h]
          · right; left; decide
          · right; right; decide
          · left; decide
      rcases hper t with h | h | h <;> omega
  · -- `-17` lies in the 11-cycle so never reaches `-1`
    intro k hk
    rcases (phi_int_iff_zero_or_reaches_neg_one (-17)).mp ⟨k, hk⟩ with h0 | ⟨t, ht⟩
    · omega
    · have hper11 : compIterInt 11 (-17) = -17 := by decide
      have hmod : compIterInt t (-17) = compIterInt (t % 11) (-17) := by
        have hdiv : ∀ q r : ℕ, compIterInt (11 * q + r) (-17) = compIterInt r (-17) := by
          intro q r; induction q with
          | zero => simp
          | succ q ih =>
            have heq : 11 * (q + 1) + r = (11 * q + r) + 11 := by ring
            rw [heq, compIterInt_add, hper11, ih]
        have hsplit : t = 11 * (t / 11) + t % 11 := (Nat.div_add_mod t 11).symm
        conv_lhs => rw [hsplit]
        exact hdiv (t / 11) (t % 11)
      rw [hmod] at ht
      have hlt : t % 11 < 11 := Nat.mod_lt t (by decide)
      interval_cases (t % 11) <;> (revert ht; decide)

/-- Compressed `5x + 1` step on `ℕ`: `n / 2` if even, `(5 * n + 1) / 2` if odd. -/
def fiveXCompStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- **`5x + 1` Product-Lyapunov Exponential Explosion Contrast (`[IU3A]`)**:
1. For EVERY opposite-parity positive pair `(x, y)` (one even, one odd, `x ≥ 1, y ≥ 1`),
   `4 * (T_5 x * T_5 y) > 5 * (x * y)` — exploding exponentially at rate `> (5/4)^t`,
   shattering `3x + 1`'s `(7/8)^t` opposite-parity product contraction!
2. Certified `20`-step complementary witness `(n = 1, m = 710324)` whose `5x + 1` orbits have
   strictly opposite parities for all `20` steps and satisfy
   `4 ^ 20 * (T_5^[20] 1 * T_5^[20] 710324) > 5 ^ 20 * (1 * 710324)`! -/
theorem fiveX_product_lyapunov_falsification :
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      ((x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0)) →
      5 * (x * y) < 4 * (fiveXCompStep x * fiveXCompStep y)) ∧
    ((∀ i : Fin 20, ((fiveXCompStep^[i.1]) 1) % 2 ≠ ((fiveXCompStep^[i.1]) 710324) % 2) ∧
      5 ^ 20 * (1 * 710324) < 4 ^ 20 * ((fiveXCompStep^[20]) 1 * (fiveXCompStep^[20]) 710324)) := by
  constructor
  · intro x y hx hy hopp
    have hcore : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u % 2 = 0 → v % 2 = 1 →
        5 * (u * v) < 4 * (fiveXCompStep u * fiveXCompStep v) := by
      intro u v hu hv hu0 hv1
      have h1 : 2 * fiveXCompStep u = u := by unfold fiveXCompStep; simp only [hu0, ↓reduceIte]; omega
      have h2 : 2 * fiveXCompStep v = 5 * v + 1 := by
        unfold fiveXCompStep; simp only [show v % 2 ≠ 0 by omega, ↓reduceIte]; omega
      have hmul : 4 * (fiveXCompStep u * fiveXCompStep v) = u * (5 * v + 1) := by
        calc 4 * (fiveXCompStep u * fiveXCompStep v)
            = (2 * fiveXCompStep u) * (2 * fiveXCompStep v) := by ring
          _ = u * (5 * v + 1) := by rw [h1, h2]
      rw [hmul]; nlinarith
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcore x y hx hy h1 h2
    · rw [mul_comm x y, mul_comm (fiveXCompStep x)]
      exact hcore y x hy hx h2 h1
  · constructor
    · intro i
      fin_cases i <;> decide
    · decide

end UnconditionalPhiNonIntegralityAndFiveXContrast

/-!
===============================================================================
SECTION 2: GENERAL ODD-`D` `denomShift` CONTRACTION & COMPLETE GLOBAL `3`-BASIN
CLASSIFICATION OF `3 · Φ(x) ∈ ℤ` ON ALL OF `ℤ_[2]`
===============================================================================
-/

section DenomShiftAndGlobalThreeBasinClassification

/-- General odd-`D` conjugate shift map on `ℤ`:
`S_D(m) = m / 2` if `m` even, `(m + D) / 2` if `m` odd.
Tracks `-D * shift2 (-m / D)` in `ℤ_[2]` for EVERY odd `D ≥ 1`. -/
def denomShift (D : ℕ) (m : ℤ) : ℤ :=
  if m % 2 = 0 then m / 2 else (m + (D : ℤ)) / 2

/-- Exact `2`-adic conjugacy: for ANY odd `D ≥ 1`, if `(D : ℤ_[2]) * z = -(m : ℤ_[2])`,
then `(D : ℤ_[2]) * shift2 z = -(denomShift D m : ℤ_[2])`. -/
theorem denomShift_shift2_conj {D : ℕ} (hDodd : D % 2 = 1) {z : ℤ_[2]} {m : ℤ}
    (hm : (D : ℤ_[2]) * z = -(m : ℤ_[2])) :
    (D : ℤ_[2]) * shift2 z = -(denomShift D m : ℤ_[2]) := by
  have h2m_iff : m % 2 = 0 ↔ (2 : ℤ_[2]) ∣ z := by
    have hneg : m % 2 = 0 ↔ (-m) % 2 = 0 := by omega
    rw [hneg, ← two_dvd_intCast_iff, Int.cast_neg, ← hm]
    constructor
    · intro hdz
      by_contra hnz
      have hsub := two_dvd_sub_one_of_not_dvd hnz
      have h1 : (2 : ℤ_[2]) ∣ (D : ℤ_[2]) := by
        have heq : (D : ℤ_[2]) = (D : ℤ_[2]) * z - (D : ℤ_[2]) * (z - 1) := by ring
        rw [heq]; exact dvd_sub hdz (dvd_mul_of_dvd_right hsub _)
      have h1Z := (two_dvd_intCast_iff (D : ℤ)).mp (by simpa using h1)
      omega
    · intro hz; exact dvd_mul_of_dvd_right hz _
  apply mul_left_cancel₀ two_ne_zero_padic
  unfold denomShift
  by_cases h : m % 2 = 0
  · simp only [h, ↓reduceIte]
    have hz : (2 : ℤ_[2]) ∣ z := h2m_iff.mp h
    have hmul : (2 : ℤ_[2]) * ((D : ℤ_[2]) * shift2 z) = -(m : ℤ_[2]) := by
      rw [← mul_assoc, mul_comm (2 : ℤ_[2]), mul_assoc, two_mul_shift2_even hz, hm]
    rw [hmul]
    have hZ : (2 : ℤ) * (-(m / 2)) = -m := by omega
    have hc := congrArg (Int.cast : ℤ → ℤ_[2]) hZ
    push_cast at hc; exact hc.symm
  · simp only [h, ↓reduceIte]
    have hnz : ¬ (2 : ℤ_[2]) ∣ z := fun hz => h (h2m_iff.mpr hz)
    have hmul : (2 : ℤ_[2]) * ((D : ℤ_[2]) * shift2 z) = -((m + (D : ℤ) : ℤ) : ℤ_[2]) := by
      rw [← mul_assoc, mul_comm (2 : ℤ_[2]), mul_assoc, two_mul_shift2_odd hnz]
      push_cast; linear_combination hm
    rw [hmul]
    have hZ : (2 : ℤ) * (-((m + (D : ℤ)) / 2)) = -(m + (D : ℤ)) := by omega
    have hc := congrArg (Int.cast : ℤ → ℤ_[2]) hZ
    push_cast at hc ⊢; linear_combination hc.symm

private theorem denomShift_iter_conj {D : ℕ} (hDodd : D % 2 = 1) (t : ℕ) {z : ℤ_[2]} {m : ℤ}
    (hm : (D : ℤ_[2]) * z = -(m : ℤ_[2])) :
    (D : ℤ_[2]) * (shift2^[t]) z = -((denomShift D)^[t] m : ℤ_[2]) := by
  induction t generalizing z m with
  | zero => simpa using hm
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (denomShift_shift2_conj hDodd hm)

/-- **Global `denomShift D` Contraction & Interval Bijection Theorem**:
for EVERY odd `D ≥ 1`:
1. `m > D → 0 ≤ denomShift D m ∧ denomShift D m < m` (strict downward contraction),
2. `m < 0 → m < denomShift D m ∧ denomShift D m ≤ D` (strict upward contraction),
3. `0 ≤ m ≤ D → 0 ≤ denomShift D m ≤ D` AND `2 * denomShift D m ≡ m [ZMOD D]`,
4. `denomShift D` restricts to a **bijection** on `{m : ℤ | 0 ≤ m ∧ m ≤ D}`,
5. EVERY `m : ℤ` enters `[0, D]` in finitely many `denomShift D` steps! -/
theorem denomShift_global_contraction_and_bijection {D : ℕ} (hDodd : D % 2 = 1) :
    (∀ m : ℤ, (D : ℤ) < m → 0 ≤ denomShift D m ∧ denomShift D m < m) ∧
    (∀ m : ℤ, m < 0 → m < denomShift D m ∧ denomShift D m ≤ (D : ℤ)) ∧
    (∀ m : ℤ, 0 ≤ m → m ≤ (D : ℤ) →
      0 ≤ denomShift D m ∧ denomShift D m ≤ (D : ℤ) ∧
      (2 * denomShift D m) ≡ m [ZMOD (D : ℤ)]) ∧
    (∀ m₁ m₂ : ℤ, 0 ≤ m₁ → m₁ ≤ (D : ℤ) → 0 ≤ m₂ → m₂ ≤ (D : ℤ) →
      denomShift D m₁ = denomShift D m₂ → m₁ = m₂) ∧
    (∀ y : ℤ, 0 ≤ y → y ≤ (D : ℤ) → ∃ m : ℤ, 0 ≤ m ∧ m ≤ (D : ℤ) ∧ denomShift D m = y) ∧
    (∀ m : ℤ, ∃ t : ℕ, 0 ≤ (denomShift D)^[t] m ∧ (denomShift D)^[t] m ≤ (D : ℤ)) := by
  have hgt : ∀ m : ℤ, (D : ℤ) < m → 0 ≤ denomShift D m ∧ denomShift D m < m := by
    intro m hm; unfold denomShift; split_ifs <;> omega
  have hlt : ∀ m : ℤ, m < 0 → m < denomShift D m ∧ denomShift D m ≤ (D : ℤ) := by
    intro m hm; unfold denomShift; split_ifs <;> omega
  have hinv : ∀ m : ℤ, 0 ≤ m → m ≤ (D : ℤ) →
      0 ≤ denomShift D m ∧ denomShift D m ≤ (D : ℤ) ∧
      (2 * denomShift D m) ≡ m [ZMOD (D : ℤ)] := by
    intro m h0 hD
    refine ⟨?_, ?_, ?_⟩
    · unfold denomShift; split_ifs <;> omega
    · unfold denomShift; split_ifs <;> omega
    · unfold denomShift
      split_ifs with h
      · have : 2 * (m / 2) = m := by omega
        rw [this]
      · have : 2 * ((m + (D : ℤ)) / 2) = m + (D : ℤ) := by omega
        rw [this, Int.ModEq, Int.add_emod_right]
  have hinj : ∀ m₁ m₂ : ℤ, 0 ≤ m₁ → m₁ ≤ (D : ℤ) → 0 ≤ m₂ → m₂ ≤ (D : ℤ) →
      denomShift D m₁ = denomShift D m₂ → m₁ = m₂ := by
    intro m₁ m₂ h01 hD1 h02 hD2 heq
    unfold denomShift at heq
    split_ifs at heq <;> omega
  have hsurj : ∀ y : ℤ, 0 ≤ y → y ≤ (D : ℤ) → ∃ m : ℤ, 0 ≤ m ∧ m ≤ (D : ℤ) ∧ denomShift D m = y := by
    intro y h0 hD
    by_cases h2y : 2 * y ≤ (D : ℤ)
    · refine ⟨2 * y, by omega, h2y, ?_⟩
      unfold denomShift; simp [show (2 * y) % 2 = 0 by omega]
    · refine ⟨2 * y - (D : ℤ), by omega, by omega, ?_⟩
      unfold denomShift
      have hodd : (2 * y - (D : ℤ)) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]; omega
  have hentry : ∀ m : ℤ, ∃ t : ℕ, 0 ≤ (denomShift D)^[t] m ∧ (denomShift D)^[t] m ≤ (D : ℤ) := by
    intro m
    -- Distance outside `[0, D]` strictly decreases by induction on `dist`
    let dist : ℤ → ℕ := fun x => if x < 0 then (-x).toNat else if (D : ℤ) < x then (x - (D : ℤ)).toNat else 0
    suffices ∀ N : ℕ, ∀ x : ℤ, dist x ≤ N →
        ∃ t : ℕ, 0 ≤ (denomShift D)^[t] x ∧ (denomShift D)^[t] x ≤ (D : ℤ) from
      this (dist m) m le_rfl
    intro N
    induction N with
    | zero =>
      intro x hx
      refine ⟨0, ?_, ?_⟩ <;> (simp only [Function.iterate_zero_apply]; dsimp only [dist] at hx; split_ifs at hx <;> omega)
    | succ N ih =>
      intro x hx
      by_cases h0 : x < 0
      · obtain ⟨h1, h2⟩ := hlt x h0
        have hd : dist (denomShift D x) ≤ N := by
          dsimp only [dist] at hx ⊢
          simp only [h0, ↓reduceIte] at hx
          split_ifs <;> omega
        obtain ⟨t, ht0, htD⟩ := ih (denomShift D x) hd
        exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht0,
          by simpa [Function.iterate_succ_apply] using htD⟩
      · by_cases hD : (D : ℤ) < x
        · obtain ⟨h1, h2⟩ := hgt x hD
          have hd : dist (denomShift D x) ≤ N := by
            dsimp only [dist] at hx ⊢
            simp only [h0, hD, ↓reduceIte] at hx
            split_ifs <;> omega
          obtain ⟨t, ht0, htD⟩ := ih (denomShift D x) hd
          exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht0,
            by simpa [Function.iterate_succ_apply] using htD⟩
        · exact ⟨0, by simp only [Function.iterate_zero_apply]; omega,
            by simp only [Function.iterate_zero_apply]; omega⟩
  exact ⟨hgt, hlt, hinv, hinj, hsurj, hentry⟩

/-- **Complete Global `3`-Basin Classification of `3 · Φ(x) ∈ ℤ` on ALL of `ℤ_[2]`**:
extends `ConsecutiveCoalescenceAndPhiIntegrality` from `ℤ` to the entire `2`-adic ring `ℤ_[2]`!
For EVERY `x : ℤ_[2]`:
1. `(∃ k : ℕ, Phi x = (k : ℤ_[2])) ↔ ∃ t, (compStep2^[t]) x = 0`,
2. `(∃ k : ℕ, 1 ≤ k ∧ Phi x = -(k : ℤ_[2])) ↔ ∃ t, (compStep2^[t]) x = -1`,
3. `(∃ m : ℤ, ¬ (3 : ℤ) ∣ m ∧ 3 * Phi x = -(m : ℤ_[2])) ↔ ∃ t, (compStep2^[t]) x = 1`,
4. `(∃ m : ℤ, 3 * Phi x = (m : ℤ_[2])) ↔ ∃ t, (compStep2^[t]) x = 0 ∨ (compStep2^[t]) x = -1 ∨ (compStep2^[t]) x = 1`,
5. Exact bit-flip reflection on integer labels:
   `3 * Phi x = -(m : ℤ_[2]) → 3 * Phi (bitFlipInvolution x) = -((3 - m : ℤ) : ℤ_[2])`. -/
theorem three_mul_phi_int_global_three_basin_classification (x : ℤ_[2]) :
    ((∃ k : ℕ, Phi x = (k : ℤ_[2])) ↔ ∃ t : ℕ, (compStep2^[t]) x = 0) ∧
    ((∃ k : ℕ, 1 ≤ k ∧ Phi x = -(k : ℤ_[2])) ↔ ∃ t : ℕ, (compStep2^[t]) x = -1) ∧
    ((∃ m : ℤ, ¬ (3 : ℤ) ∣ m ∧ (3 : ℤ_[2]) * Phi x = -(m : ℤ_[2])) ↔
      ∃ t : ℕ, (compStep2^[t]) x = 1) ∧
    ((∃ m : ℤ, (3 : ℤ_[2]) * Phi x = (m : ℤ_[2])) ↔
      ∃ t : ℕ, (compStep2^[t]) x = 0 ∨ (compStep2^[t]) x = -1 ∨ (compStep2^[t]) x = 1) ∧
    (∀ m : ℤ, (3 : ℤ_[2]) * Phi x = -(m : ℤ_[2]) →
      (3 : ℤ_[2]) * Phi (bitFlipInvolution x) = -(((3 - m : ℤ) : ℤ_[2]))) := by
  have h1_phi : (3 : ℤ_[2]) * Phi (1 : ℤ_[2]) = -1 := by
    have := three_mul_Phi_one; exact this
  have h2_phi : (3 : ℤ_[2]) * Phi (2 : ℤ_[2]) = -2 := by
    have hdec := two_pow_mul_Phi_compStep2_iter 1 (2 : ℤ_[2])
    have hc : (compStep2^[1]) (2 : ℤ_[2]) = 1 := by
      have h := compStep2_iter_intCast 1 2
      have h1 : compIterInt 1 2 = 1 := by decide
      rw [h1] at h; simpa using h
    have hpn : phiNat (2 : ℤ_[2]) 1 = 0 := by
      unfold phiNat collatzBit2
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      simp
    rw [hc, hpn] at hdec
    push_cast at hdec
    linear_combination 3 * (-hdec) + 2 * h1_phi
  have h0_phi : Phi (0 : ℤ_[2]) = 0 := Phi_zero_and_neg_one.1
  have hm1_phi : Phi (-1 : ℤ_[2]) = -1 := Phi_zero_and_neg_one.2
  have hS1_nonpos : ∀ m : ℤ, m ≤ 0 → denomShift 1 m ≤ 0 := by
    intro m hm; unfold denomShift; split_ifs <;> omega
  have hS1_pos : ∀ m : ℤ, 1 ≤ m → 1 ≤ denomShift 1 m := by
    intro m hm; unfold denomShift; split_ifs <;> omega
  have hS3_ndvd : ∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ¬ (3 : ℤ) ∣ denomShift 3 m := by
    intro m hnd hd
    unfold denomShift at hd
    rcases hd with ⟨q, hq⟩
    split_ifs at hq with h
    · exact hnd ⟨2 * q, by omega⟩
    · exact hnd ⟨2 * q - 1, by omega⟩
  have hS1_iter_nonpos : ∀ t : ℕ, ∀ m : ℤ, m ≤ 0 → (denomShift 1)^[t] m ≤ 0 := by
    intro t; induction t with
    | zero => intro m hm; exact hm
    | succ t ih => intro m hm; rw [Function.iterate_succ_apply]; exact ih _ (hS1_nonpos m hm)
  have hS1_iter_pos : ∀ t : ℕ, ∀ m : ℤ, 1 ≤ m → 1 ≤ (denomShift 1)^[t] m := by
    intro t; induction t with
    | zero => intro m hm; exact hm
    | succ t ih => intro m hm; rw [Function.iterate_succ_apply]; exact ih _ (hS1_pos m hm)
  have hS3_iter_ndvd : ∀ t : ℕ, ∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ¬ (3 : ℤ) ∣ (denomShift 3)^[t] m := by
    intro t; induction t with
    | zero => intro m hm; exact hm
    | succ t ih => intro m hm; rw [Function.iterate_succ_apply]; exact ih _ (hS3_ndvd m hm)
  -- Helper: backward lifting `Phi (compStep2^[t] x) = z` from `two_pow_mul_Phi_compStep2_iter`
  have hpart1 : (∃ k : ℕ, Phi x = (k : ℤ_[2])) ↔ ∃ t : ℕ, (compStep2^[t]) x = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      have hm : ((1 : ℕ) : ℤ_[2]) * Phi x = -((-(k : ℤ) : ℤ) : ℤ_[2]) := by
        simp [hk]
      obtain ⟨t, ht0, ht1⟩ := (denomShift_global_contraction_and_bijection (D := 1) (by decide)).2.2.2.2.2 (-(k : ℤ))
      have hle0 := hS1_iter_nonpos t (-(k : ℤ)) (by omega)
      have hzero : (denomShift 1)^[t] (-(k : ℤ)) = 0 := by omega
      have hc := denomShift_iter_conj (D := 1) (by decide) t hm
      rw [hzero, ← Phi_compStep2_iter] at hc
      simp only [Nat.cast_one, one_mul, Int.cast_zero, neg_zero] at hc
      exact ⟨t, Phi_bijective.1 (hc.trans h0_phi.symm)⟩
    · rintro ⟨t, ht⟩
      have hdec := two_pow_mul_Phi_compStep2_iter t x
      rw [ht, h0_phi, mul_zero, zero_add] at hdec
      exact ⟨phiNat x t, hdec.symm⟩
  have hpart2 : (∃ k : ℕ, 1 ≤ k ∧ Phi x = -(k : ℤ_[2])) ↔ ∃ t : ℕ, (compStep2^[t]) x = -1 := by
    constructor
    · rintro ⟨k, hk1, hk⟩
      have hm : ((1 : ℕ) : ℤ_[2]) * Phi x = -((k : ℤ) : ℤ_[2]) := by simp [hk]
      obtain ⟨t, ht0, ht1⟩ := (denomShift_global_contraction_and_bijection (D := 1) (by decide)).2.2.2.2.2 (k : ℤ)
      have hge1 := hS1_iter_pos t (k : ℤ) (by omega)
      have hone : (denomShift 1)^[t] (k : ℤ) = 1 := by omega
      have hc := denomShift_iter_conj (D := 1) (by decide) t hm
      rw [hone, ← Phi_compStep2_iter] at hc
      simp only [Nat.cast_one, one_mul, Int.cast_one] at hc
      exact ⟨t, Phi_bijective.1 (hc.trans hm1_phi.symm)⟩
    · rintro ⟨t, ht⟩
      have hdec := two_pow_mul_Phi_compStep2_iter t x
      rw [ht, hm1_phi] at hdec
      have hlt : phiNat x t < 2 ^ t := phiNat_lt x t
      refine ⟨2 ^ t - phiNat x t, by omega, ?_⟩
      have hnat : (2 ^ t - phiNat x t : ℕ) + phiNat x t = 2 ^ t := Nat.sub_add_cancel (le_of_lt hlt)
      have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) hnat
      push_cast at hc
      linear_combination -hdec + hc
  have hpart3 : (∃ m : ℤ, ¬ (3 : ℤ) ∣ m ∧ (3 : ℤ_[2]) * Phi x = -(m : ℤ_[2])) ↔
      ∃ t : ℕ, (compStep2^[t]) x = 1 := by
    constructor
    · rintro ⟨m, hnd, hm⟩
      have hm' : ((3 : ℕ) : ℤ_[2]) * Phi x = -(m : ℤ_[2]) := by simpa using hm
      obtain ⟨t, ht0, ht3⟩ := (denomShift_global_contraction_and_bijection (D := 3) (by decide)).2.2.2.2.2 m
      have hnd_t := hS3_iter_ndvd t m hnd
      have h12 : (denomShift 3)^[t] m = 1 ∨ (denomShift 3)^[t] m = 2 := by omega
      have hc := denomShift_iter_conj (D := 3) (by decide) t hm'
      rw [← Phi_compStep2_iter] at hc
      simp only [Nat.cast_ofNat] at hc
      rcases h12 with h1 | h2
      · rw [h1, Int.cast_one] at hc
        exact ⟨t, Phi_bijective.1 (isUnit_three_padic.mul_left_cancel (hc.trans h1_phi.symm))⟩
      · rw [h2] at hc
        have hxt2 : (compStep2^[t]) x = 2 :=
          Phi_bijective.1 (isUnit_three_padic.mul_left_cancel (hc.trans (by simpa using h2_phi.symm)))
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply', hxt2]
        have := compStep2_intCast 2
        simpa [compStepInt] using this
    · rintro ⟨t, ht⟩
      have hdec := two_pow_mul_Phi_compStep2_iter t x
      rw [ht] at hdec
      refine ⟨(2 : ℤ) ^ t - 3 * (phiNat x t : ℤ), ?_, ?_⟩
      · intro ⟨q, hq⟩
        have h3nd : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ t := by
          intro h3
          have h3N : 3 ∣ 2 ^ t := Int.ofNat_dvd.mp (by simpa using h3)
          have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3N
          omega
        exact h3nd ⟨q + (phiNat x t : ℤ), by omega⟩
      · push_cast
        linear_combination 3 * (-hdec) + (2 : ℤ_[2]) ^ t * h1_phi
  have hpart4 : (∃ m : ℤ, (3 : ℤ_[2]) * Phi x = (m : ℤ_[2])) ↔
      ∃ t : ℕ, (compStep2^[t]) x = 0 ∨ (compStep2^[t]) x = -1 ∨ (compStep2^[t]) x = 1 := by
    constructor
    · rintro ⟨m, hm⟩
      by_cases h3 : (3 : ℤ) ∣ m
      · rcases h3 with ⟨q, rfl⟩
        have hphiq : Phi x = (q : ℤ_[2]) :=
          isUnit_three_padic.mul_left_cancel (by push_cast at hm; exact hm)
        by_cases hq0 : 0 ≤ q
        · obtain ⟨t, ht⟩ := hpart1.mp ⟨q.toNat, by rw [hphiq]; exact_mod_cast (Int.toNat_of_nonneg hq0).symm⟩
          exact ⟨t, Or.inl ht⟩
        · obtain ⟨t, ht⟩ := hpart2.mp ⟨(-q).toNat, by omega, by
            rw [hphiq]
            have : -(((-q).toNat : ℤ)) = q := by omega
            have hc := congrArg (Int.cast : ℤ → ℤ_[2]) this
            push_cast at hc; exact hc.symm⟩
          exact ⟨t, Or.inr (Or.inl ht)⟩
      · have hnd : ¬ (3 : ℤ) ∣ (-m) := fun ⟨q, hq⟩ => h3 ⟨-q, by omega⟩
        obtain ⟨t, ht⟩ := hpart3.mp ⟨-m, hnd, by simpa using hm⟩
        exact ⟨t, Or.inr (Or.inr ht)⟩
    · rintro ⟨t, ht | ht | ht⟩
      · obtain ⟨k, hk⟩ := hpart1.mpr ⟨t, ht⟩
        exact ⟨3 * (k : ℤ), by rw [hk]; push_cast; ring⟩
      · obtain ⟨k, _, hk⟩ := hpart2.mpr ⟨t, ht⟩
        exact ⟨-(3 * (k : ℤ)), by rw [hk]; push_cast; ring⟩
      · obtain ⟨m, _, hm⟩ := hpart3.mpr ⟨t, ht⟩
        exact ⟨-m, by simpa using hm⟩
  have hpart5 : ∀ m : ℤ, (3 : ℤ_[2]) * Phi x = -(m : ℤ_[2]) →
      (3 : ℤ_[2]) * Phi (bitFlipInvolution x) = -(((3 - m : ℤ) : ℤ_[2])) := by
    intro m hm
    unfold bitFlipInvolution; rw [Phi_Psi]
    push_cast
    linear_combination -hm
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

end DenomShiftAndGlobalThreeBasinClassification

/-!
===============================================================================
SECTION 3: EXACT GLOBAL COUPLING `8 · (-q.num) ≥ M(n)` (`[IU3B]`), `J(z) ≠ ±z`,
AND HALF-SHIFT FIXED-POINT SYMMETRY OF `Φ mod 2^k` (`[IU3C]`)
===============================================================================
-/

section CouplingAndSymmetries

/-- **Exact Global Coupling `8 · (-q.num) ≥ M(n)` (`8 A(n) ≥ 3 M(n)`) with UNIQUE Equality
at `n = 8`, PLUS Unbounded Upper Ratio `(3/2)^t - 3 → +∞` (`[IU3B]`)**:
1. For EVERY `n ∈ B(1) \ {1, 2, 4}` with first-hit time `t`, reduced `q = J(n)`, and
   `M = phiLyapunovInt n t = -3 · Φ(n)`:
   `M ≤ 8 * (-q.num)` (equivalently `3 * M ≤ 8 * (3 * (-q.num))`),
   AND **`M = 8 * (-q.num) ↔ n = 8`** (unique equality!).
2. Along `n = 2 ^ t` (`t ≥ 3`), `M = 2 ^ t` while `-q.num = 3 ^ (t - 1) - 2 ^ t`, so
   `3 * (-q.num) / M = (3 / 2) ^ t - 3 → +∞`! -/
theorem bitFlip_phi_global_coupling_unique_eight :
    (∀ {n t : ℕ}, 0 < n → compIter t n = 1 →
      (∀ s < t, compIter s n ≠ 1) →
      n ≠ 1 → n ≠ 2 → n ≠ 4 →
      ∀ {q : ℚ}, IsThreeLocalInt q → bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q →
      phiLyapunovInt n t ≤ 8 * (-q.num) ∧
      (phiLyapunovInt n t = 8 * (-q.num) ↔ n = 8)) ∧
    (∀ t : ℕ, 3 ≤ t →
      phiLyapunovInt (2 ^ t) t = (2 : ℤ) ^ t ∧
      ∀ {q : ℚ}, IsThreeLocalInt q → bitFlipInvolution ((2 ^ t : ℕ) : ℤ_[2]) = ratToPadicInt q →
        -q.num = (3 : ℤ) ^ (t - 1) - (2 : ℤ) ^ t ∧
        (3 : ℝ) * ((-q.num : ℤ) : ℝ) / ((phiLyapunovInt (2 ^ t) t : ℤ) : ℝ) =
          ((3 : ℝ) / 2) ^ t - 3) := by
  constructor
  · intro n t hn ht hmin hne1 hne2 hne4 q h3q hJq
    obtain ⟨_, _, _, _, hbig, _⟩ := phi_lyapunov_exact_bounds_and_one_step_descent hn ht hmin
    obtain ⟨ht3, _, hM_le⟩ := hbig hne1 hne2 hne4
    have hq_lb : (2 : ℤ) ^ (t - 3) ≤ -q.num := by
      -- Match `q` with the unique reduced rational from `bitFlip_num_exact_one_step_halving_lyapunov`
      obtain ⟨q₀, h3q₀, hJq₀, _, _, _, hlb₀, _⟩ :=
        bitFlip_num_exact_one_step_halving_lyapunov hn ht hmin hne1 hne2 hne4
      have hloc_q := isTwoLocal_of_isThreeLocalInt h3q
      have hloc_q₀ := isTwoLocal_of_isThreeLocalInt h3q₀
      have hqq₀ : q = q₀ := ratToPadicInt_injective hloc_q hloc_q₀ (hJq.symm.trans hJq₀)
      rwa [hqq₀]
    have hpow8 : (8 : ℤ) * (2 : ℤ) ^ (t - 3) = (2 : ℤ) ^ t := by
      have : t = (t - 3) + 3 := by omega
      conv_rhs => rw [this, pow_add]; norm_num
      ring
    have hle : phiLyapunovInt n t ≤ 8 * (-q.num) := by linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hnum_eq : -q.num = (2 : ℤ) ^ (t - 3) := by linarith
      have hM_eq : phiLyapunovInt n t = (2 : ℤ) ^ t := by linarith
      have h358 := (bitFlip_num_sharp_equality_iff_three_five_eight hn ht hmin hne1 hne2 hne4 h3q hJq).mp hnum_eq
      rcases h358 with rfl | rfl | rfl
      · -- `n = 3`: `t = 5`, `M(3) = 23 ≠ 32`!
        have ht5 : t = 5 := by
          have h5 : compIter 5 3 = 1 := by decide
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · interval_cases t <;> (revert ht; decide)
          · exact hmin 5 hgt h5
        subst ht5
        have hM3 : phiLyapunovInt 3 5 = 23 := by decide
        omega
      · -- `n = 5`: `t = 4`, `M(5) = 13 ≠ 16`!
        have ht4 : t = 4 := by
          have h4 : compIter 4 5 = 1 := by decide
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have ht3' : t = 3 := by omega
            subst ht3'; revert ht; decide
          · exact hmin 4 hgt h4
        subst ht4
        have hM5 : phiLyapunovInt 5 4 = 13 := by decide
        omega
      · rfl
    · rintro rfl
      have ht3_eq : t = 3 := by
        have h3 : compIter 3 8 = 1 := by decide
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · omega
        · exact hmin 3 hgt h3
      subst ht3_eq
      have hnum_eq : -q.num = (2 : ℤ) ^ (3 - 3) :=
        (bitFlip_num_sharp_equality_iff_three_five_eight hn ht hmin hne1 hne2 hne4 h3q hJq).mpr
          (Or.inr (Or.inr rfl))
      have hM8 : phiLyapunovInt 8 3 = 8 := by decide
      rw [hM8, hnum_eq]; norm_num
  · intro t ht3
    have hhit_pow : ∀ k : ℕ, compIter k (2 ^ k) = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [compIter_succ, pow_succ', compStep_even (by omega), Nat.mul_div_right _ (by decide), ih]
    have hodd_zero : ∀ k : ℕ, ∀ i < k, compIter i (2 ^ k) % 2 = 0 := by
      intro k i hi
      have hpow : compIter i (2 ^ k) = 2 ^ (k - i) := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [compIter_succ', ih (by omega)]
          have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - (i + 1)) := by
            rw [show k - i = (k - (i + 1)) + 1 by omega, pow_succ']
          rw [h2, compStep_even (by omega), Nat.mul_div_right _ (by decide)]
      rw [hpow]
      have h2 : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
      omega
    have hM_eq : phiLyapunovInt (2 ^ t) t = (2 : ℤ) ^ t := by
      unfold phiLyapunovInt
      have hsum : ∑ i ∈ (Finset.range t).filter (fun i => compIter i (2 ^ t) % 2 = 1), (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exfalso
        have h0 := hodd_zero t i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have h1 := (Finset.mem_filter.mp hi).2
        omega
      rw [hsum]; ring
    refine ⟨hM_eq, ?_⟩
    intro q h3q hJq
    have hclosed := bitFlip_two_pow_closed_form (by omega : 1 ≤ t)
    -- `gcd(2^t - 3^(t-1), 3^(t-1)) = 1`, construct the exact reduced rational `r`!
    have hcop : Nat.Coprime (((2 : ℤ) ^ t - (3 : ℤ) ^ (t - 1)).natAbs) (3 ^ (t - 1)) := by
      have h3nd : ¬ (3 : ℤ) ∣ ((2 : ℤ) ^ t - (3 : ℤ) ^ (t - 1)) := by
        intro hd
        have h3pow : (3 : ℤ) ∣ (3 : ℤ) ^ (t - 1) := dvd_pow_self (3 : ℤ) (by omega)
        have h3_2t : (3 : ℤ) ∣ (2 : ℤ) ^ t := by
          have := dvd_add hd h3pow; simpa using this
        have h3N : 3 ∣ 2 ^ t := Int.ofNat_dvd.mp (by simpa using h3_2t)
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3N
        omega
      have hcop3 : Nat.Coprime 3 (((2 : ℤ) ^ t - (3 : ℤ) ^ (t - 1)).natAbs) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
        intro h3N
        exact h3nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h3N))
      exact (hcop3.pow_left (t - 1)).symm
    let r : ℚ := ⟨(2 : ℤ) ^ t - (3 : ℤ) ^ (t - 1), 3 ^ (t - 1), by positivity, hcop⟩
    have h3r : IsThreeLocalInt r := ⟨t - 1, rfl⟩
    have hr_eq : r = ((2 : ℚ) ^ t - (3 : ℚ) ^ (t - 1)) / (3 : ℚ) ^ (t - 1) := by
      have h := (Rat.num_div_den r).symm
      dsimp only [r] at h; push_cast at h; exact h
    have hqr : q = r := by
      have hJr : bitFlipInvolution ((2 ^ t : ℕ) : ℤ_[2]) = ratToPadicInt r := by
        have hloc_r := isTwoLocal_of_isThreeLocalInt h3r
        have h3unit : IsUnit ((3 : ℤ_[2]) ^ (t - 1)) := isUnit_three_padic.pow (t - 1)
        apply h3unit.mul_left_cancel
        have hpad : (3 : ℤ_[2]) ^ (t - 1) * ratToPadicInt r = (2 : ℤ_[2]) ^ t - (3 : ℤ_[2]) ^ (t - 1) := by
          apply PadicInt.coe_inj.mp
          push_cast
          rw [ratToPadicInt_coe_padic hloc_r, hr_eq]
          push_cast
          have hne : ((3 : ℚ_[2]) ^ (t - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
          have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
          rw [h2c, h3c]; field_simp [hne]
        rw [hpad]; linear_combination hclosed
      exact ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3q) (isTwoLocal_of_isThreeLocalInt h3r)
        (hJq.symm.trans hJr)
    have hnum_eq : q.num = (2 : ℤ) ^ t - (3 : ℤ) ^ (t - 1) := by rw [hqr]
    refine ⟨by omega, ?_⟩
    rw [hM_eq, hnum_eq]
    have h2ne : ((2 : ℝ) ^ t) ≠ 0 := by positivity
    have h3t : (3 : ℝ) * (3 : ℝ) ^ (t - 1) = (3 : ℝ) ^ t := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    push_cast
    rw [div_pow]
    field_simp [h2ne]
    linarith [h3t]

/-- **Global Fixed-Point-Free & Anti-Fixed-Point-Free Law for `J` (`[IU3C]`)**:
for EVERY `z : ℤ_[2]`, `J(z) ≠ z` AND `J(z) ≠ -z`! -/
theorem bitFlipInvolution_no_fixed_or_antifixed_points (z : ℤ_[2]) :
    bitFlipInvolution z ≠ z ∧ bitFlipInvolution z ≠ -z := by
  constructor
  · exact bitFlipInvolution_ne_self z
  · intro heq
    have hpar := two_dvd_bitFlipInvolution_iff z
    rw [heq, dvd_neg] at hpar
    by_cases h : (2 : ℤ_[2]) ∣ z
    · exact (hpar.mp h) h
    · exact h (hpar.mpr h)

/-- **Exact Half-Shift Fixed-Point Symmetry of `Φ mod 2^k` (`[IU3C]`)**:
for EVERY `k ≥ 1` and EVERY `z : ℤ_[2]`:
`(2 : ℤ_[2]) ^ k ∣ (Φ(z + 2^(k - 1)) - (z + 2^(k - 1))) ↔ (2 : ℤ_[2]) ^ k ∣ (Φ(z) - z)`. -/
theorem phi_half_shift_fixed_point_symmetry {k : ℕ} (hk : 1 ≤ k) (z : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k ∣ (Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - (z + (2 : ℤ_[2]) ^ (k - 1))) ↔
      (2 : ℤ_[2]) ^ k ∣ (Phi z - z) := by
  -- Since `Phi` is an exact `2`-adic isometry (`‖Phi x - Phi y‖ = ‖x - y‖`),
  -- `2^(k-1) ∣ (Phi (z + 2^(k-1)) - Phi z)` AND `¬ (2^k ∣ Phi (z + 2^(k-1)) - Phi z)`,
  -- which forces `2^k ∣ (Phi (z + 2^(k-1)) - Phi z - 2^(k-1))`!
  set Δ : ℤ_[2] := Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - Phi z
  have h1 : (2 : ℤ_[2]) ^ (k - 1) ∣ Δ := by
    have heq := (Phi_dvd_iff (k - 1) (z + (2 : ℤ_[2]) ^ (k - 1)) z).mpr ⟨1, by ring⟩
    exact heq
  have h2 : ¬ (2 : ℤ_[2]) ^ k ∣ Δ := by
    intro hd
    have hdz := (Phi_dvd_iff k (z + (2 : ℤ_[2]) ^ (k - 1)) z).mp hd
    have hpow : (2 : ℤ_[2]) ^ k ∣ (2 : ℤ_[2]) ^ (k - 1) := by simpa using hdz
    rcases hpow with ⟨u, hu⟩
    have hsplit : (2 : ℤ_[2]) ^ k = (2 : ℤ_[2]) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hsplit, mul_assoc] at hu
    have hne : (2 : ℤ_[2]) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero_padic
    have h2u : (1 : ℤ_[2]) = 2 * u := mul_left_cancel₀ hne (by simpa [mul_one] using hu)
    have h2dvd : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := ⟨u, h2u⟩
    have h2Z := (two_dvd_intCast_iff 1).mp (by simpa using h2dvd)
    omega
  rcases h1 with ⟨q, hq⟩
  have hq_odd : ¬ (2 : ℤ_[2]) ∣ q := by
    intro ⟨u, hu⟩
    apply h2
    refine ⟨u, ?_⟩
    rw [hq, hu, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hq_sub : (2 : ℤ_[2]) ∣ (q - 1) := two_dvd_sub_one_of_not_dvd hq_odd
  rcases hq_sub with ⟨v, hv⟩
  have hdiff : (2 : ℤ_[2]) ^ k ∣ (Δ - (2 : ℤ_[2]) ^ (k - 1)) := by
    refine ⟨v, ?_⟩
    have hsplit : (2 : ℤ_[2]) ^ k = (2 : ℤ_[2]) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    calc Δ - (2 : ℤ_[2]) ^ (k - 1)
        = (2 : ℤ_[2]) ^ (k - 1) * (q - 1) := by rw [hq]; ring
      _ = (2 : ℤ_[2]) ^ (k - 1) * (2 * v) := by rw [hv]
      _ = (2 : ℤ_[2]) ^ k * v := by rw [hsplit, mul_assoc]
  have hident : (Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - (z + (2 : ℤ_[2]) ^ (k - 1))) - (Phi z - z) =
      Δ - (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [Δ]; ring
  constructor
  · intro hL
    have heq : Phi z - z =
        (Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - (z + (2 : ℤ_[2]) ^ (k - 1))) -
        ((Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - (z + (2 : ℤ_[2]) ^ (k - 1))) - (Phi z - z)) := by ring
    rw [heq, hident]
    exact dvd_sub hL hdiff
  · intro hR
    have heq : Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - (z + (2 : ℤ_[2]) ^ (k - 1)) =
        (Phi z - z) + (Δ - (2 : ℤ_[2]) ^ (k - 1)) := by dsimp only [Δ]; ring
    rw [heq]
    exact dvd_add hR hdiff

end CouplingAndSymmetries

/-!
===============================================================================
SECTION 4: GRAND ADELIC & QUANTITATIVE `Ω(log_2 n)` SINGULAR-WEIGHT GLOBAL
LYAPUNOV OBSTRUCTIONS (BOUNDED-HORIZON `ℤ_[2] × ℤ_[3]`, GENERAL `S`-FINITE
ADELIC `∏_{p ∈ S} ℤ_[p]`, AND SUBLOG-HORIZON POLYNOMIALLY-SINGULAR WEIGHTS)
===============================================================================
-/

section GrandAdelicAndSublogObstructions

/-! ### 4.1 Bounded-Variable-Horizon Singular `ℤ_[2] × ℤ_[3]` Obstruction -/

/-- Exact `2`-adic landing limit `z2_s` for the bounded-horizon CRT orbit
`K_r = 2^(D+2) * 3^(r * 2^r)`:
- `s = 0`: `(3^(2^(D+2) - 1) - 1) / 2` (positive natural cast in `ℤ_[2]`),
- `s ≥ 1`: `(3^(2^(D+2)) - 1) / 2^(s + 1)` (positive natural cast in `ℤ_[2]`). -/
noncomputable def adelic23BHLandingTwo (D s : ℕ) : ℤ_[2] :=
  if s = 0 then (((3 ^ (2 ^ (D + 2) - 1) - 1) / 2 : ℕ) : ℤ_[2])
  else (((3 ^ (2 ^ (D + 2)) - 1) / 2 ^ (s + 1) : ℕ) : ℤ_[2])

/-- Exact `3`-adic landing limit `z3_s = -1 / 2^(s + 1)` in `ℤ_[3]` (uniquely
characterized by `2^(s + 1) * z3_s = -1`). -/
noncomputable def adelic23BHLandingThree (s : ℕ) : ℤ_[3] :=
  -((isUnit_iff_exists_inv.mp (isUnit_two_padic3.pow (s + 1))).choose)

private theorem two_pow_mul_adelic23BHLandingThree (s : ℕ) :
    (2 : ℤ_[3]) ^ (s + 1) * adelic23BHLandingThree s = -1 := by
  unfold adelic23BHLandingThree
  rw [mul_neg, (isUnit_iff_exists_inv.mp (isUnit_two_padic3.pow (s + 1))).choose_spec]

/-- Every landing point `(adelic23BHLandingTwo D s, adelic23BHLandingThree s)` (`s < D`)
strictly avoids `{0, -1}` in BOTH `ℤ_[2]` AND `ℤ_[3]`! -/
theorem adelic23BHLanding_non_singular {D s : ℕ} (hD : 1 ≤ D) (hs : s < D) :
    adelic23BHLandingTwo D s ≠ 0 ∧ adelic23BHLandingTwo D s ≠ -1 ∧
    adelic23BHLandingThree s ≠ 0 ∧ adelic23BHLandingThree s ≠ -1 := by
  have hE8 : 8 ≤ 2 ^ (D + 2) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (D + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos_nat : ∀ m : ℕ, 1 ≤ m → (m : ℤ_[2]) ≠ 0 ∧ (m : ℤ_[2]) ≠ -1 := by
    intro m hm
    constructor
    · intro h
      have : m = 0 := by simpa using h
      omega
    · intro h
      have h0 : ((m + 1 : ℕ) : ℤ_[2]) = 0 := by push_cast; linear_combination h
      have : m + 1 = 0 := by exact_mod_cast h0
      omega
  have h2_ns : adelic23BHLandingTwo D s ≠ 0 ∧ adelic23BHLandingTwo D s ≠ -1 := by
    unfold adelic23BHLandingTwo
    split_ifs with hs0
    · apply hpos_nat
      have : 9 ≤ 3 ^ (2 ^ (D + 2) - 1) := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ (2 ^ (D + 2) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · apply hpos_nat
      have hle : 2 ^ (s + 1) + 1 ≤ 3 ^ (2 ^ (D + 2)) := by
        have h1 : s + 1 ≤ 2 ^ (D + 2) := by
          have : D < 2 ^ D := Nat.lt_two_pow_self
          have : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
          omega
        have h2 : 2 ^ (s + 1) ≤ 2 ^ (2 ^ (D + 2)) := Nat.pow_le_pow_right (by decide) h1
        have h3 : 2 ^ (2 ^ (D + 2)) + 1 ≤ 3 ^ (2 ^ (D + 2)) := by
          have h32 : 2 ^ 8 + 1 ≤ 3 ^ 8 := by decide
          have hpow : ∀ k : ℕ, 2 ≤ k → 2 ^ k + 1 ≤ 3 ^ k := by
            intro k hk; induction k with
            | zero => omega
            | succ k ih =>
              by_cases hk2 : k = 1
              · subst hk2; decide
              · have := ih (by omega); rw [pow_succ', pow_succ']; omega
          exact hpow (2 ^ (D + 2)) (by omega)
        omega
      exact Nat.div_pos (by omega) (by positivity)
  have h3_ns : adelic23BHLandingThree s ≠ 0 ∧ adelic23BHLandingThree s ≠ -1 := by
    have hmul := two_pow_mul_adelic23BHLandingThree s
    constructor
    · intro h0; rw [h0, mul_zero] at hmul
      exact (by norm_num : (0 : ℤ_[3]) ≠ -1) hmul
    · intro hm1; rw [hm1, mul_neg_one] at hmul
      have h1 : ((2 ^ (s + 1) : ℕ) : ℤ_[3]) = ((1 : ℕ) : ℤ_[3]) := by
        push_cast; linear_combination -hmul
      have hN : 2 ^ (s + 1) = 1 := Nat.cast_injective h1
      have : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  exact ⟨h2_ns.1, h2_ns.2, h3_ns.1, h3_ns.2⟩

/-- Helper: `2 ^ (e + 2) ∣ 3 ^ (2 ^ e * m) - 1` for every `e ≥ 1` and `m : ℕ` (pure `ℕ`!). -/
private theorem two_pow_dvd_three_pow_mul_sub_one {e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    2 ^ (e + 2) ∣ 3 ^ (2 ^ e * m) - 1 := by
  have hbase : 2 ^ (e + 2) ∣ 3 ^ (2 ^ e) - 1 := by
    have hmul := multiplicity_two_three_pow_even_sub_one he (by decide : Odd 1)
    rw [mul_one] at hmul
    have hd := pow_multiplicity_dvd 2 (3 ^ 2 ^ e - 1)
    rwa [hmul] at hd
  have hstep : 3 ^ (2 ^ e) - 1 ∣ (3 ^ (2 ^ e)) ^ m - 1 := by
    have hsub_dvd : ∀ a q : ℕ, 1 ≤ a → a - 1 ∣ a ^ q - 1 := by
      intro a q ha; induction q with
      | zero => simp
      | succ q ih =>
        have hge : 1 ≤ a ^ q := Nat.one_le_pow q a ha
        have hsp : a ^ (q + 1) - 1 = a * (a ^ q - 1) + (a - 1) := by
          rw [pow_succ']; zify [ha, hge, show 1 ≤ a * a ^ q by nlinarith]; ring
        rw [hsp]; exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)
    exact hsub_dvd (3 ^ 2 ^ e) m (Nat.one_le_pow _ 3 (by decide))
  rw [pow_mul]
  exact dvd_trans hbase hstep

/-- **GRAND BOUNDED-VARIABLE-HORIZON SINGULAR `ℤ_[2] × ℤ_[3]` LYAPUNOV OBSTRUCTION**:
Upgrades Batch 3's fixed-horizon `ℤ_[2] × ℤ_[3]` obstruction to **ARBITRARY BOUNDED VARIABLE
HORIZON `∃ j ∈ [1, D]`**!
For EVERY `D ≥ 1`, EVERY `α > 0`, EVERY threshold `N₀`, and EVERY weight `c : ℤ_[2] × ℤ_[3] → ℝ`
that is continuous and strictly positive ONLY at the `D + 1` explicit non-singular limit points
`(-2, negHalfPadic3)` and `(adelic23BHLandingTwo D s, adelic23BHLandingThree s)` (`s < D`)
— allowing **ARBITRARY poles, zeros, and discontinuities at `{-1, 0}` and EVERYWHERE ELSE in
`ℤ_[2] × ℤ_[3]`!** — `L(n) := c (n, n) * n ^ α` CANNOT satisfy
`∀ n ≥ N₀, ∃ j, 1 ≤ j ∧ j ≤ D ∧ L (compIter j n) ≤ L n`! -/
theorem no_singular_adelic_23_lyapunov_bounded_horizon
    (c : ℤ_[2] × ℤ_[3] → ℝ)
    {D : ℕ} (hD : 1 ≤ D)
    (hc_start : ContinuousAt c (-2, negHalfPadic3))
    (hpos_start : 0 < c (-2, negHalfPadic3))
    (hc_land : ∀ s < D, ContinuousAt c (adelic23BHLandingTwo D s, adelic23BHLandingThree s))
    (hpos_land : ∀ s < D, 0 < c (adelic23BHLandingTwo D s, adelic23BHLandingThree s))
    {α : ℝ} (hα : 0 < α) (N₀ : ℕ) :
    ¬ (∀ n : ℕ, N₀ ≤ n →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧
        c (((compIter j n : ℕ) : ℤ_[2]), ((compIter j n : ℕ) : ℤ_[3])) * (compIter j n : ℝ) ^ α ≤
          c (((n : ℕ) : ℤ_[2]), ((n : ℕ) : ℤ_[3])) * (n : ℝ) ^ α) := by
  intro hdesc
  set E : ℕ := 2 ^ (D + 2)
  have hE_ge8 : 8 ≤ E := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (D + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  let K : ℕ → ℕ := fun r => E * 3 ^ (r * 2 ^ r)
  let y : ℕ → ℕ := fun r => 3 * 2 ^ (K r - 1) - 2
  -- Key properties of `K r` for `r ≥ 1`
  have hK_ge : ∀ r : ℕ, 1 ≤ r → r + 8 ≤ K r ∧ 2 ^ (D + 2) ∣ K r ∧ 2 * 3 ^ r ∣ K r := by
    intro r hr
    have hpow_ge : r ≤ r * 2 ^ r := Nat.le_mul_of_pos_right r (by positivity)
    have h3r_ge : r + 1 ≤ 3 ^ (r * 2 ^ r) := by
      have h1 : r < 2 ^ r := Nat.lt_two_pow_self
      have h2 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
      have h3 : 3 ^ r ≤ 3 ^ (r * 2 ^ r) := Nat.pow_le_pow_right (by decide) hpow_ge
      omega
    have hK_big : r + 8 ≤ K r := by
      dsimp only [K]; nlinarith
    have h2E : 2 ∣ E := dvd_pow_self 2 (by omega)
    have h3r_dvd : 3 ^ r ∣ 3 ^ (r * 2 ^ r) := Nat.pow_dvd_pow 3 hpow_ge
    refine ⟨hK_big, ⟨3 ^ (r * 2 ^ r), rfl⟩, ?_⟩
    rcases h2E with ⟨q2, hq2⟩; rcases h3r_dvd with ⟨q3, hq3⟩
    exact ⟨q2 * q3, by dsimp only [K]; rw [hq2, hq3]; ring⟩
  -- Helper: `2 ^ (D + 4 + r) ∣ (3 ^ (K r) - 3 ^ E)` for `r ≥ 1`!
  have h3diff_dvd : ∀ r : ℕ, 1 ≤ r → 2 ^ (D + 4 + r) ∣ 3 ^ (K r) - 3 ^ E := by
    intro r hr
    have h1 : 2 ^ (r + 2) ∣ 3 ^ (r * 2 ^ r) - 1 := by
      have : r * 2 ^ r = 2 ^ r * r := mul_comm _ _
      rw [this]; exact two_pow_dvd_three_pow_mul_sub_one hr r
    have hKE_sub : K r - E = E * (3 ^ (r * 2 ^ r) - 1) := by
      dsimp only [K]
      have h1 : 1 ≤ 3 ^ (r * 2 ^ r) := Nat.one_le_pow _ 3 (by decide)
      have hE_le : E ≤ E * 3 ^ (r * 2 ^ r) := Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide))
      zify [h1, hE_le]; ring
    have h2KE : 2 ^ (D + 2 + (r + 2)) ∣ K r - E := by
      rw [hKE_sub, pow_add]; exact mul_dvd_mul_left E h1
    rcases h2KE with ⟨m, hm⟩
    have hKE_ge : E ≤ K r := by
      dsimp only [K]; exact Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide))
    have hfac : 3 ^ (K r) - 3 ^ E = 3 ^ E * (3 ^ (K r - E) - 1) := by
      have hge1 : 1 ≤ 3 ^ (K r - E) := Nat.one_le_pow _ 3 (by decide)
      have hsp : 3 ^ (K r) = 3 ^ E * 3 ^ (K r - E) := by rw [← pow_add, Nat.add_sub_of_le hKE_ge]
      have hle_mul : 3 ^ E ≤ 3 ^ E * 3 ^ (K r - E) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      rw [hsp]; zify [hge1, hle_mul]; ring
    rw [hfac]
    have hdvd_inner : 2 ^ (D + 2 + (r + 2) + 2) ∣ 3 ^ (K r - E) - 1 := by
      rw [hm]; exact two_pow_dvd_three_pow_mul_sub_one (by omega) m
    have hdvd_weak : 2 ^ (D + 4 + r) ∣ 3 ^ (K r - E) - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd_inner
    exact dvd_mul_of_dvd_right hdvd_weak (3 ^ E)
  -- `Tendsto` of `y r` to `(-2, negHalfPadic3)`
  have ht_y : Tendsto (fun r => (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])))
      atTop (𝓝 (-2, negHalfPadic3)) := by
    rw [nhds_prod_eq]; apply Filter.Tendsto.prodMk
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨R + 2, fun r hr => ?_⟩
      have hKr := (hK_ge r (by omega)).1
      rw [dist_eq_norm]
      have hsub : ((y r : ℕ) : ℤ_[2]) - (-2 : ℤ_[2]) = (3 : ℤ_[2]) * (2 : ℤ_[2]) ^ (K r - 1) := by
        have hge : 2 ≤ 3 * 2 ^ (K r - 1) := by
          have : 1 ≤ 2 ^ (K r - 1) := Nat.one_le_pow _ 2 (by decide); omega
        have hnat : y r + 2 = 3 * 2 ^ (K r - 1) := Nat.sub_add_cancel hge
        have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) hnat
        push_cast at hc; linear_combination hc
      rw [hsub, norm_mul, norm_pow]
      have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
        change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
      rw [h2n]
      calc ‖(3 : ℤ_[2])‖ * (1 / 2 : ℝ) ^ (K r - 1)
          ≤ 1 * (1 / 2 : ℝ) ^ (K r - 1) :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (K r - 1) := one_mul _
        _ ≤ (1 / 2 : ℝ) ^ R := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ < ε := hR
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
      refine ⟨R + 2, fun r hr => ?_⟩
      obtain ⟨hKr, _, h23r⟩ := hK_ge r (by omega)
      rw [dist_eq_norm]
      have h2norm : ‖(2 : ℤ_[3])‖ = 1 := PadicInt.isUnit_iff.mp isUnit_two_padic3
      have hmul : ‖((y r : ℕ) : ℤ_[3]) - negHalfPadic3‖ =
          ‖(2 : ℤ_[3]) * (((y r : ℕ) : ℤ_[3]) - negHalfPadic3)‖ := by rw [norm_mul, h2norm, one_mul]
      rw [hmul]
      have h2y_id : (2 : ℤ_[3]) * (((y r : ℕ) : ℤ_[3]) - negHalfPadic3) =
          (3 : ℤ_[3]) * (((2 ^ (K r) - 1 : ℕ) : ℤ_[3])) := by
        have h2m : 2 * 2 ^ (K r - 1) = 2 ^ (K r) := by
          conv_rhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
        have hge2 : 2 ≤ 3 * 2 ^ (K r - 1) := by
          have : 1 ≤ 2 ^ (K r - 1) := Nat.one_le_pow _ 2 (by decide); omega
        have hge1 : 1 ≤ 2 ^ (K r) := Nat.one_le_pow _ 2 (by decide)
        have hnat : 2 * y r + 1 = 3 * (2 ^ (K r) - 1) := by
          dsimp only [y]; zify [hge2, hge1]; rw [show (2 : ℤ) ^ (K r) = 2 * (2 : ℤ) ^ (K r - 1) by exact_mod_cast h2m.symm]; ring
        have hc := congrArg (Nat.cast : ℕ → ℤ_[3]) hnat
        push_cast at hc
        have h2nh : (2 : ℤ_[3]) * negHalfPadic3 = -1 := by
          unfold negHalfPadic3
          rw [mul_neg, (isUnit_iff_exists_inv.mp isUnit_two_padic3).choose_spec]
        linear_combination hc - h2nh
      rw [h2y_id]
      rcases h23r with ⟨q, hq⟩
      have hdvd3 : 3 ^ r ∣ 2 ^ (K r) - 1 := by
        have hstep : 2 ^ (2 * 3 ^ r) - 1 ∣ 2 ^ (K r) - 1 := by
          rw [hq]; conv_rhs => rw [pow_mul]
          have hsub_dvd : ∀ a m : ℕ, 1 ≤ a → a - 1 ∣ a ^ m - 1 := by
            intro a m ha; induction m with
            | zero => simp
            | succ m ih =>
              have hge : 1 ≤ a ^ m := Nat.one_le_pow m a ha
              have hsp : a ^ (m + 1) - 1 = a * (a ^ m - 1) + (a - 1) := by
                rw [pow_succ']; zify [ha, hge, show 1 ≤ a * a ^ m by nlinarith]; ring
              rw [hsp]; exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)
          exact hsub_dvd (2 ^ (2 * 3 ^ r)) q (Nat.one_le_pow _ 2 (by decide))
        exact dvd_trans (three_pow_dvd_two_pow_sub_one r) hstep
      rcases hdvd3 with ⟨u, hu⟩
      rw [hu]; push_cast
      rw [norm_mul, norm_mul, norm_pow]
      have h3n : ‖(3 : ℤ_[3])‖ = 1 / 3 := by
        change ‖((3 : ℕ) : ℤ_[3])‖ = 1 / 3; simpa using PadicInt.norm_p (p := 3)
      rw [h3n]
      calc (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ r * ‖(u : ℤ_[3])‖)
          ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ r * 1) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
            · positivity
        _ ≤ (1 / 3 : ℝ) ^ r := by nlinarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ r by positivity]
        _ ≤ (1 / 3 : ℝ) ^ R := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ < ε := hR
  -- `Tendsto` of `compIter (K r + s) (y r)` to `(adelic23BHLandingTwo D s, adelic23BHLandingThree s)` for EVERY `s < D`!
  have ht_land : ∀ s < D,
      Tendsto (fun r => (((compIter (K r + s) (y r) : ℕ) : ℤ_[2]),
                         ((compIter (K r + s) (y r) : ℕ) : ℤ_[3])))
        atTop (𝓝 (adelic23BHLandingTwo D s, adelic23BHLandingThree s)) := by
    intro s hs
    rw [nhds_prod_eq]; apply Filter.Tendsto.prodMk
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨R + 2, fun r hr => ?_⟩
      obtain ⟨hKr, hEK, _⟩ := hK_ge r (by omega)
      have horb := adelic_orbit_exact_trajectory (K := K r) (by omega)
      rw [dist_eq_norm]
      have h3diff := h3diff_dvd r (by omega)
      have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
        change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
      by_cases hs0 : s = 0
      · subst hs0
        have hz_eq : compIter (K r + 0) (y r) = (3 ^ (K r - 1) - 1) / 2 := by
          simpa using horb.2.1.2
        have h2dvd_K : 2 ∣ 3 ^ (K r - 1) - 1 := horb.2.1.1
        have h2dvd_E : 2 ∣ 3 ^ (E - 1) - 1 := by
          have : Odd (3 ^ (E - 1)) := Odd.pow (by decide : Odd 3)
          rcases this with ⟨t, ht⟩; omega
        have h3norm : ‖(3 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp isUnit_three_padic
        have h6diff : 6 * (compIter (K r + 0) (y r) - (3 ^ (E - 1) - 1) / 2) = 3 ^ (K r) - 3 ^ E := by
          rw [hz_eq]
          have h1 : 2 * ((3 ^ (K r - 1) - 1) / 2) = 3 ^ (K r - 1) - 1 := Nat.mul_div_cancel' h2dvd_K
          have h2 : 2 * ((3 ^ (E - 1) - 1) / 2) = 3 ^ (E - 1) - 1 := Nat.mul_div_cancel' h2dvd_E
          have h3K : 3 ^ (K r) = 3 * 3 ^ (K r - 1) := by
            conv_lhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
          have h3E : 3 ^ E = 3 * 3 ^ (E - 1) := by
            conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ']
          have hle : (3 ^ (E - 1) - 1) / 2 ≤ (3 ^ (K r - 1) - 1) / 2 :=
            Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
              (by dsimp only [K]; have := Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide) : 0 < 3 ^ (r * 2 ^ r)); omega)) 1)
          have hge1K : 1 ≤ 3 ^ (K r - 1) := Nat.one_le_pow _ 3 (by decide)
          have hge1E : 1 ≤ 3 ^ (E - 1) := Nat.one_le_pow _ 3 (by decide)
          have hge3 : 3 ^ E ≤ 3 ^ (K r) := Nat.pow_le_pow_right (by decide)
            (Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide)))
          have h6K : 6 * ((3 ^ (K r - 1) - 1) / 2) = 3 ^ (K r) - 3 := by
            have : 6 * ((3 ^ (K r - 1) - 1) / 2) = 3 * (2 * ((3 ^ (K r - 1) - 1) / 2)) := by ring
            rw [this, h1, Nat.mul_sub_left_distrib, mul_one, ← h3K]
          have h6E : 6 * ((3 ^ (E - 1) - 1) / 2) = 3 ^ E - 3 := by
            have : 6 * ((3 ^ (E - 1) - 1) / 2) = 3 * (2 * ((3 ^ (E - 1) - 1) / 2)) := by ring
            rw [this, h2, Nat.mul_sub_left_distrib, mul_one, ← h3E]
          have h3E_ge : 3 ≤ 3 ^ E := by
            calc 3 = 3 ^ 1 := by decide
              _ ≤ 3 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.mul_sub_left_distrib, h6K, h6E]; omega
        -- `2 ^ (D + 4 + r) ∣ 6 * diff`, and `2 ^ (D + 3 + r) ∣ diff` since `gcd(3, 2) = 1`!
        have hdvd_diff : 2 ^ (D + 3 + r) ∣ (compIter (K r + 0) (y r) - (3 ^ (E - 1) - 1) / 2) := by
          have h2 : 2 ^ (D + 4 + r) ∣ 2 * (3 * (compIter (K r + 0) (y r) - (3 ^ (E - 1) - 1) / 2)) := by
            rw [← mul_assoc]; exact h6diff.symm ▸ h3diff
          have hsp : 2 ^ (D + 4 + r) = 2 * 2 ^ (D + 3 + r) := by
            rw [show D + 4 + r = (D + 3 + r) + 1 by omega, pow_succ']
          rw [hsp] at h2
          have h3d : 2 ^ (D + 3 + r) ∣ 3 * (compIter (K r + 0) (y r) - (3 ^ (E - 1) - 1) / 2) :=
            (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h2
          exact (Nat.Coprime.pow_left (D + 3 + r) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3d
        rcases hdvd_diff with ⟨u, hu⟩
        have hle : (3 ^ (E - 1) - 1) / 2 ≤ compIter (K r + 0) (y r) := by
          rw [hz_eq]
          exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
            (by dsimp only [K]; have := Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide) : 0 < 3 ^ (r * 2 ^ r)); omega)) 1)
        have hcast : ((compIter (K r + 0) (y r) : ℕ) : ℤ_[2]) - adelic23BHLandingTwo D 0 =
            (2 : ℤ_[2]) ^ (D + 3 + r) * (u : ℤ_[2]) := by
          unfold adelic23BHLandingTwo; simp only [↓reduceIte]
          have hnat := Nat.sub_add_cancel hle
          rw [hu] at hnat
          have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) hnat
          push_cast at hc; linear_combination -hc
        rw [hcast, norm_mul, norm_pow, h2n]
        calc (1 / 2 : ℝ) ^ (D + 3 + r) * ‖(u : ℤ_[2])‖
            ≤ (1 / 2 : ℝ) ^ (D + 3 + r) * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (D + 3 + r) := mul_one _
          _ ≤ (1 / 2 : ℝ) ^ R := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ < ε := hR
      · have hs1 : 1 ≤ s := by omega
        obtain ⟨hdvd_K, hz_eq⟩ := horb.2.2 D hEK s hs1 (by omega)
        have hdvd_E : 2 ^ (s + 1) ∣ 3 ^ E - 1 := by
          have hE_full : 2 ^ (D + 4) ∣ 3 ^ E - 1 := by
            have := two_pow_dvd_three_pow_mul_sub_one (e := D + 2) (by omega) 1
            simpa [E] using this
          exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hE_full
        have hle : (3 ^ E - 1) / 2 ^ (s + 1) ≤ compIter (K r + s) (y r) := by
          rw [hz_eq]
          exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
            (Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide)))) 1)
        have hmul_diff : 2 ^ (s + 1) * (compIter (K r + s) (y r) - (3 ^ E - 1) / 2 ^ (s + 1)) =
            3 ^ (K r) - 3 ^ E := by
          rw [hz_eq]
          have h1 := Nat.mul_div_cancel' hdvd_K
          have h2 := Nat.mul_div_cancel' hdvd_E
          have hgeE : 3 ^ E ≤ 3 ^ (K r) := Nat.pow_le_pow_right (by decide)
            (Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide)))
          have h1E : 1 ≤ 3 ^ E := Nat.one_le_pow _ 3 (by decide)
          have hle' : (3 ^ E - 1) / 2 ^ (s + 1) ≤ (3 ^ (K r) - 1) / 2 ^ (s + 1) := by
            rwa [← hz_eq]
          rw [Nat.mul_sub_left_distrib, h1, h2]; omega
        have hdvd_diff : 2 ^ r ∣ (compIter (K r + s) (y r) - (3 ^ E - 1) / 2 ^ (s + 1)) := by
          have hsp : 2 ^ (s + 1) * 2 ^ r ∣ 3 ^ (K r) - 3 ^ E := by
            rw [← pow_add]
            exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h3diff
          rw [← hmul_diff] at hsp
          exact (mul_dvd_mul_iff_left (by positivity : 2 ^ (s + 1) ≠ 0)).mp hsp
        rcases hdvd_diff with ⟨u, hu⟩
        have hcast : ((compIter (K r + s) (y r) : ℕ) : ℤ_[2]) - adelic23BHLandingTwo D s =
            (2 : ℤ_[2]) ^ r * (u : ℤ_[2]) := by
          unfold adelic23BHLandingTwo; simp only [hs0, ↓reduceIte]
          have hnat := Nat.sub_add_cancel hle
          rw [hu] at hnat
          have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) hnat
          push_cast at hc; linear_combination -hc
        rw [hcast, norm_mul, norm_pow, h2n]
        calc (1 / 2 : ℝ) ^ r * ‖(u : ℤ_[2])‖
            ≤ (1 / 2 : ℝ) ^ r * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
          _ = (1 / 2 : ℝ) ^ r := mul_one _
          _ ≤ (1 / 2 : ℝ) ^ R := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ < ε := hR
    · -- `3`-adic convergence of `compIter (K r + s) (y r)` to `adelic23BHLandingThree s`
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
      refine ⟨R + 2, fun r hr => ?_⟩
      obtain ⟨hKr, hEK, _⟩ := hK_ge r (by omega)
      have horb := adelic_orbit_exact_trajectory (K := K r) (by omega)
      rw [dist_eq_norm]
      have h2pow_norm : ‖(2 : ℤ_[3]) ^ (s + 1)‖ = 1 :=
        PadicInt.isUnit_iff.mp (isUnit_two_padic3.pow (s + 1))
      have hmul : ‖((compIter (K r + s) (y r) : ℕ) : ℤ_[3]) - adelic23BHLandingThree s‖ =
          ‖(2 : ℤ_[3]) ^ (s + 1) * (((compIter (K r + s) (y r) : ℕ) : ℤ_[3]) - adelic23BHLandingThree s)‖ := by
        rw [norm_mul, h2pow_norm, one_mul]
      rw [hmul]
      have h3n : ‖(3 : ℤ_[3])‖ = 1 / 3 := by
        change ‖((3 : ℕ) : ℤ_[3])‖ = 1 / 3; simpa using PadicInt.norm_p (p := 3)
      have h2_id := two_pow_mul_adelic23BHLandingThree s
      by_cases hs0 : s = 0
      · subst hs0
        have h2z : 2 * compIter (K r + 0) (y r) + 1 = 3 ^ (K r - 1) := by
          have hz_eq : compIter (K r + 0) (y r) = (3 ^ (K r - 1) - 1) / 2 := by simpa using horb.2.1.2
          rw [hz_eq, Nat.mul_div_cancel' horb.2.1.1]
          exact Nat.sub_add_cancel (Nat.one_le_pow _ 3 (by decide))
        have hc := congrArg (Nat.cast : ℕ → ℤ_[3]) h2z
        push_cast at hc
        have hrew : (2 : ℤ_[3]) ^ 1 * (((compIter (K r + 0) (y r) : ℕ) : ℤ_[3]) - adelic23BHLandingThree 0) =
            (3 : ℤ_[3]) ^ (K r - 1) := by
          simp only [pow_one] at h2_id ⊢; linear_combination hc - h2_id
        rw [hrew, norm_pow, h3n]
        exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hR
      · obtain ⟨hdvd_K, hz_eq⟩ := horb.2.2 D hEK s (by omega) (by omega)
        have h2z : 2 ^ (s + 1) * compIter (K r + s) (y r) + 1 = 3 ^ (K r) := by
          rw [hz_eq, Nat.mul_div_cancel' hdvd_K]
          exact Nat.sub_add_cancel (Nat.one_le_pow _ 3 (by decide))
        have hc := congrArg (Nat.cast : ℕ → ℤ_[3]) h2z
        push_cast at hc
        have hrew : (2 : ℤ_[3]) ^ (s + 1) * (((compIter (K r + s) (y r) : ℕ) : ℤ_[3]) - adelic23BHLandingThree s) =
            (3 : ℤ_[3]) ^ (K r) := by
          linear_combination hc - h2_id
        rw [hrew, norm_pow, h3n]
        exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hR
  -- Extract uniform threshold `R_all` where `c(y r) < 2 * c_start` and `c(land s) > c_min / 2` for ALL `s < D`!
  have hcy := Metric.tendsto_atTop.mp (hc_start.tendsto.comp ht_y)
  obtain ⟨R1, hR1⟩ := hcy (c (-2, negHalfPadic3)) hpos_start
  let landVal : ℕ → ℝ := fun s =>
    if h : s < D then c (adelic23BHLandingTwo D s, adelic23BHLandingThree s) else 1
  have hS_ne : (Finset.range D).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let cmin : ℝ := ((Finset.range D).image landVal).min' (Finset.image_nonempty.mpr hS_ne)
  have hcmin_pos : 0 < cmin := by
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((Finset.range D).image landVal) (Finset.image_nonempty.mpr hS_ne))
    have hsD : s < D := Finset.mem_range.mp hs
    dsimp only [cmin]; rw [← heq]; dsimp only [landVal]; simp only [hsD, ↓reduceDIte]
    exact hpos_land s hsD
  have hcmin_le : ∀ s < D, cmin ≤ c (adelic23BHLandingTwo D s, adelic23BHLandingThree s) := by
    intro s hs
    have hmem : landVal s ∈ (Finset.range D).image landVal :=
      Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    have hle := Finset.min'_le _ _ hmem
    dsimp only [landVal] at hle; simp only [hs, ↓reduceDIte] at hle; exact hle
  have hex_R2 : ∃ R2 : ℕ, ∀ s < D, ∀ r ≥ R2,
      cmin / 2 < c (((compIter (K r + s) (y r) : ℕ) : ℤ_[2]),
                    ((compIter (K r + s) (y r) : ℕ) : ℤ_[3])) := by
    have hper : ∀ s < D, ∃ Rs : ℕ, ∀ r ≥ Rs,
        cmin / 2 < c (((compIter (K r + s) (y r) : ℕ) : ℤ_[2]),
                      ((compIter (K r + s) (y r) : ℕ) : ℤ_[3])) := by
      intro s hs
      have hcs := Metric.tendsto_atTop.mp ((hc_land s hs).tendsto.comp (ht_land s hs))
      obtain ⟨Rs, hRs⟩ := hcs (cmin / 2) (by positivity)
      refine ⟨Rs, fun r hr => ?_⟩
      have hd := hRs r hr
      simp only [Function.comp_apply, Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1, hcmin_le s hs]
    let fR : ℕ → ℕ := fun s => if h : s < D then (hper s h).choose else 0
    refine ⟨(Finset.range D).sup fR, fun s hs r hr => ?_⟩
    have hle : fR s ≤ (Finset.range D).sup fR := Finset.le_sup (f := fR) (Finset.mem_range.mpr hs)
    have hspec := (hper s hs).choose_spec
    dsimp only [fR] at hle; simp only [hs, ↓reduceDIte] at hle
    exact hspec r (le_trans hle hr)
  obtain ⟨R2, hR2⟩ := hex_R2
  have h32_gt1 : (1 : ℝ) < (3 : ℝ) / 2 := by norm_num
  obtain ⟨R3, hR3⟩ : ∃ R3 : ℕ,
      (4 * c (-2, negHalfPadic3) / cmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α) <
        (((3 : ℝ) / 2) ^ α) ^ R3 :=
    pow_unbounded_of_one_lt _ (Real.one_lt_rpow h32_gt1 hα)
  set r : ℕ := max (max R1 R2) (max (N₀ + D + 4) (R3 + 4))
  obtain ⟨hKr, hEK, _⟩ := hK_ge r (by omega)
  have horb := adelic_orbit_exact_trajectory (K := K r) (by omega)
  -- Uniform orbit lower bound `N₀ ≤ compIter m (y r)` for `m < K r + D`
  have horb_ge : ∀ m < K r + D, N₀ ≤ compIter m (y r) := by
    have hrN : N₀ + D + 4 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [compIter_zero]; dsimp only [y]
      have : r + 2 ≤ 2 ^ (K r - 1) := by
        have hlt : K r - 1 < 2 ^ (K r - 1) := Nat.lt_two_pow_self; omega
      omega
    · by_cases hmK : m ≤ K r - 1
      · rw [horb.1 m (by omega) hmK]
        have h1 : 2 ^ (K r - 1) ≤ 3 ^ m * 2 ^ (K r - 1 - m) := by
          have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
          calc 2 ^ (K r - 1) = 2 ^ m * 2 ^ (K r - 1 - m) := by rw [← pow_add, Nat.add_sub_of_le hmK]
            _ ≤ 3 ^ m * 2 ^ (K r - 1 - m) := Nat.mul_le_mul_right _ this
        have h2 : K r - 1 < 2 ^ (K r - 1) := Nat.lt_two_pow_self
        omega
      · by_cases hmEq : m = K r
        · subst hmEq; rw [horb.2.1.2]
          have h3ge : 2 * (K r - 1) + 4 ≤ 3 ^ (K r - 1) := by
            have : ∀ a : ℕ, 3 ≤ a → 2 * a + 4 ≤ 3 ^ a := by
              intro a ha; induction a with
              | zero => omega
              | succ a ih =>
                by_cases ha3 : a = 2
                · subst ha3; decide
                · have := ih (by omega); rw [pow_succ']; omega
            exact this (K r - 1) (by omega)
          omega
        · set s := m - K r
          have hs1 : 1 ≤ s := by omega
          have hsD : s < D := by omega
          have hm_eq : m = K r + s := by omega
          rw [hm_eq, (horb.2.2 D hEK s hs1 (by omega)).2]
          have hdiv_ge : 2 ^ (s + 1) * (N₀ + 2) ≤ 3 ^ (K r) := by
            have h2s : 2 ^ (s + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
            have hN_le : N₀ + 2 ≤ 2 ^ (K r - D) := by
              have hlt : K r - D < 2 ^ (K r - D) := Nat.lt_two_pow_self
              omega
            calc 2 ^ (s + 1) * (N₀ + 2)
                ≤ 2 ^ D * 2 ^ (K r - D) := Nat.mul_le_mul h2s hN_le
              _ = 2 ^ (K r) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
              _ ≤ 3 ^ (K r) := Nat.pow_le_pow_left (by decide) _
          have hq : N₀ + 1 ≤ (3 ^ (K r) - 1) / 2 ^ (s + 1) := by
            rw [Nat.le_div_iff_mul_le (by positivity)]
            have h2p : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ 2 (by decide)
            have hsp : (N₀ + 1) * 2 ^ (s + 1) + 2 ^ (s + 1) = 2 ^ (s + 1) * (N₀ + 2) := by ring
            omega
          omega
  -- Telescoping bounded-horizon descent lands at `K r + s` (`0 ≤ s < D`) with `L(z) ≤ L(y r)`!
  have hland_exists : ∃ m : ℕ, K r ≤ m ∧ m < K r + D ∧
      c (((compIter m (y r) : ℕ) : ℤ_[2]), ((compIter m (y r) : ℕ) : ℤ_[3])) * (compIter m (y r) : ℝ) ^ α ≤
        c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α := by
    suffices ∀ rem : ℕ, ∀ m : ℕ, m < K r → K r - m ≤ rem →
        c (((compIter m (y r) : ℕ) : ℤ_[2]), ((compIter m (y r) : ℕ) : ℤ_[3])) * (compIter m (y r) : ℝ) ^ α ≤
          c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α →
        ∃ m' : ℕ, K r ≤ m' ∧ m' < K r + D ∧
          c (((compIter m' (y r) : ℕ) : ℤ_[2]), ((compIter m' (y r) : ℕ) : ℤ_[3])) * (compIter m' (y r) : ℝ) ^ α ≤
            c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α from
      this (K r) 0 (by omega) (by omega) le_rfl
    intro rem
    induction rem with
    | zero => intro m hm hle _; omega
    | succ rem ih =>
      intro m hm hle hLm
      obtain ⟨j, hj1, hjD, hjle⟩ := hdesc (compIter m (y r)) (horb_ge m (by omega))
      rw [← compIter_add, add_comm j m] at hjle
      have hLmj := le_trans hjle hLm
      by_cases hcross : K r ≤ m + j
      · exact ⟨m + j, hcross, by omega, hLmj⟩
      · exact ih (m + j) (by omega) (by omega) hLmj
  obtain ⟨m, hmK, hmKD, hLz_le⟩ := hland_exists
  set s := m - K r
  have hsD : s < D := by omega
  have hm_eq : m = K r + s := by omega
  rw [hm_eq] at hLz_le
  set z := compIter (K r + s) (y r)
  have hcy_lt : c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) < 2 * c (-2, negHalfPadic3) := by
    have h := hR1 r (le_trans (le_max_left R1 R2) (le_max_left _ _))
    simp only [Function.comp_apply, Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hcz_gt : cmin / 2 < c (((z : ℕ) : ℤ_[2]), ((z : ℕ) : ℤ_[3])) :=
    hR2 s hsD r (le_trans (le_max_right R1 R2) (le_max_left _ _))
  -- Exact size comparison `3^(K r) * y r ≤ (3 * 2^(D+1)) * 2^(K r) * z`!
  have hratio : (3 : ℝ) ^ (K r) * (y r : ℝ) ≤ (3 * (2 : ℝ) ^ (D + 1)) * (2 : ℝ) ^ (K r) * (z : ℝ) := by
    have hy_le : 2 * y r ≤ 3 * 2 ^ (K r) := by
      dsimp only [y]
      have : 2 * 2 ^ (K r - 1) = 2 ^ (K r) := by
        conv_rhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
      omega
    have h2D : 2 ≤ 2 ^ D := by calc 2 = 2 ^ 1 := by decide
                                  _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD
    have h3z : 3 ^ (K r) ≤ 4 * 2 ^ D * z := by
      by_cases hs0 : s = 0
      · have hz_eq : z = (3 ^ (K r - 1) - 1) / 2 := by dsimp only [z]; rw [hs0, add_zero]; exact horb.2.1.2
        have h2z : 2 * z = 3 ^ (K r - 1) - 1 := by rw [hz_eq]; exact Nat.mul_div_cancel' horb.2.1.1
        have h3K : 3 ^ (K r) = 3 * 3 ^ (K r - 1) := by
          conv_lhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
        have h27 : 27 ≤ 3 ^ (K r - 1) := by
          calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hle1 : 3 ^ (K r) ≤ 8 * z := by omega
        calc 3 ^ (K r) ≤ 8 * z := hle1
          _ = 4 * 2 * z := by ring
          _ ≤ 4 * 2 ^ D * z := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 4 h2D)
      · obtain ⟨hdvd, hz_eq⟩ := horb.2.2 D hEK s (by omega) (by omega)
        have h2z : 2 ^ (s + 1) * z = 3 ^ (K r) - 1 := by
          dsimp only [z]; rw [hz_eq]; exact Nat.mul_div_cancel' hdvd
        have h2s : 2 ^ (s + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
        have h3big : 4 * 2 ^ D ≤ 3 ^ (K r) := by
          have : D + 2 ≤ K r := by
            have : D + 2 < 2 ^ (D + 2) := Nat.lt_two_pow_self
            have : 2 ^ (D + 2) ≤ K r := Nat.le_of_dvd (by omega) hEK
            omega
          calc 4 * 2 ^ D = 2 ^ (D + 2) := by rw [pow_add]; ring
            _ ≤ 2 ^ (K r) := Nat.pow_le_pow_right (by decide) this
            _ ≤ 3 ^ (K r) := Nat.pow_le_pow_left (by decide) _
        have hz1 : 1 ≤ z := by
          by_contra h0
          have hz0 : z = 0 := by omega
          rw [hz0, mul_zero] at h2z; omega
        have h1 : 3 ^ (K r) ≤ 2 ^ D * z + 1 := by
          have := Nat.mul_le_mul_right z h2s; omega
        have h2 : 1 ≤ 2 ^ D * z := Nat.mul_pos (by positivity) hz1
        calc 3 ^ (K r) ≤ 2 ^ D * z + 1 := h1
          _ ≤ 2 ^ D * z + 2 ^ D * z := Nat.add_le_add_left h2 _
          _ ≤ 4 * 2 ^ D * z := by
              have h4 : 4 * 2 ^ D * z = 4 * (2 ^ D * z) := by ring
              omega
    have hN' : 3 ^ (K r) * y r ≤ 3 * 2 ^ (D + 1) * 2 ^ (K r) * z := by
      have hmul := Nat.mul_le_mul h3z hy_le
      have h2D1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ']
      have hL : 2 * (3 ^ (K r) * y r) = 3 ^ (K r) * (2 * y r) := by ring
      have hR : 2 * (3 * 2 ^ (D + 1) * 2 ^ (K r) * z) = 4 * 2 ^ D * z * (3 * 2 ^ (K r)) := by
        rw [h2D1]; ring
      omega
    exact_mod_cast hN'
  -- Raise ratio to power `α` and derive contradiction with `hR3`!
  have hy_pos : (0 : ℝ) < (y r : ℝ) := by
    have : 1 ≤ y r := by
      dsimp only [y]; have : 2 ≤ 2 ^ (K r - 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact_mod_cast this
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    have h1 : (0 : ℝ) < (3 : ℝ) ^ (K r) * (y r : ℝ) := by positivity
    nlinarith [show (0 : ℝ) < (3 * (2 : ℝ) ^ (D + 1)) * (2 : ℝ) ^ (K r) by positivity]
  have hrpow : (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α ≤
      ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (z : ℝ) ^ α := by
    have hdiv : ((3 : ℝ) / 2) ^ (K r) * (y r : ℝ) ≤ (3 * (2 : ℝ) ^ (D + 1)) * (z : ℝ) := by
      rw [div_pow]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (K r) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h2p]
      linarith
    have hrp := Real.rpow_le_rpow (by positivity) hdiv (le_of_lt hα)
    rw [Real.mul_rpow (by positivity) (le_of_lt hy_pos),
        Real.mul_rpow (by positivity) (le_of_lt hz_pos),
        ← Real.rpow_natCast ((3 : ℝ) / 2) (K r), ← Real.rpow_mul (by positivity),
        mul_comm ((K r : ℕ) : ℝ) α, Real.rpow_mul (by positivity),
        Real.rpow_natCast] at hrp
    exact hrp
  have hpow_big : (4 * c (-2, negHalfPadic3) / cmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α) <
      (((3 : ℝ) / 2) ^ α) ^ (K r) := by
    calc (4 * c (-2, negHalfPadic3) / cmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α)
        < (((3 : ℝ) / 2) ^ α) ^ R3 := hR3
      _ ≤ (((3 : ℝ) / 2) ^ α) ^ (K r) :=
          pow_le_pow_right₀ (le_of_lt (Real.one_lt_rpow h32_gt1 hα)) (by omega)
  have h1 : (cmin / 2) * (z : ℝ) ^ α < c (((z : ℕ) : ℤ_[2]), ((z : ℕ) : ℤ_[3])) * (z : ℝ) ^ α :=
    mul_lt_mul_of_pos_right hcz_gt (Real.rpow_pos_of_pos hz_pos α)
  have h2 : c (((y r : ℕ) : ℤ_[2]), ((y r : ℕ) : ℤ_[3])) * (y r : ℝ) ^ α <
      (2 * c (-2, negHalfPadic3)) * (y r : ℝ) ^ α :=
    mul_lt_mul_of_pos_right hcy_lt (Real.rpow_pos_of_pos hy_pos α)
  have h3 : (cmin / 2) * (z : ℝ) ^ α < (2 * c (-2, negHalfPadic3)) * (y r : ℝ) ^ α := by linarith
  have h4 : (z : ℝ) ^ α < (4 * c (-2, negHalfPadic3) / cmin) * (y r : ℝ) ^ α := by
    have : cmin / 2 * (z : ℝ) ^ α < cmin / 2 * ((4 * c (-2, negHalfPadic3) / cmin) * (y r : ℝ) ^ α) := by
      have hne : cmin ≠ 0 := ne_of_gt hcmin_pos
      have heq : cmin / 2 * (4 * c (-2, negHalfPadic3) / cmin) = 2 * c (-2, negHalfPadic3) := by
        field_simp [hne]; ring
      nlinarith [heq]
    nlinarith
  have h5 : ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (z : ℝ) ^ α <
      (4 * c (-2, negHalfPadic3) / cmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (y r : ℝ) ^ α := by
    have hA : (0 : ℝ) < (3 * (2 : ℝ) ^ (D + 1)) ^ α := by positivity
    have hY : (0 : ℝ) < (y r : ℝ) ^ α := Real.rpow_pos_of_pos hy_pos α
    nlinarith
  have h6 : ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (z : ℝ) ^ α <
      (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α := by
    have hY : (0 : ℝ) < (y r : ℝ) ^ α := Real.rpow_pos_of_pos hy_pos α
    calc ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (z : ℝ) ^ α
        < (4 * c (-2, negHalfPadic3) / cmin + 1) * ((3 * (2 : ℝ) ^ (D + 1)) ^ α) * (y r : ℝ) ^ α := h5
      _ < (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α := mul_lt_mul_of_pos_right hpow_big hY
  linarith

/-! ### 4.2 General `S`-Finite Adelic `∏_{i : ι} ℤ_[P i]` Singular Global Lyapunov Obstruction -/

/-- For ANY prime `p ≠ 2`, `(2 : ℤ_[p])` is a unit in `ℤ_[p]`. -/
theorem isUnit_two_padic_of_ne_two (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)]
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    have hge := (Fact.out : Nat.Prime p).two_le
    omega
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr hcop

/-- For ANY prime `p ≠ 3`, `(3 : ℤ_[p])` is a unit in `ℤ_[p]`. -/
theorem isUnit_three_padic_of_ne_three (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3) :
    IsUnit (3 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hcop : Nat.Coprime p 3 := by
    rw [Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)]
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    have hge := (Fact.out : Nat.Prime p).two_le
    have hp : Nat.Prime p := Fact.out
    interval_cases p <;> contradiction
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 3)).mpr hcop

/-- Exact `-1 / 2` in `ℤ_[p]` for any prime `p ≠ 2`. -/
noncomputable def negHalfPadicGen (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) : ℤ_[p] :=
  -((isUnit_iff_exists_inv.mp (isUnit_two_padic_of_ne_two p hp2)).choose)

/-- Exact `-1 / 3` in `ℤ_[p]` for any prime `p ≠ 3`. -/
noncomputable def negThirdPadicGen (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3) : ℤ_[p] :=
  -((isUnit_iff_exists_inv.mp (isUnit_three_padic_of_ne_three p hp3)).choose)

private theorem two_mul_negHalfPadicGen (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    (2 : ℤ_[p]) * negHalfPadicGen p hp2 = -1 := by
  unfold negHalfPadicGen
  rw [mul_neg, (isUnit_iff_exists_inv.mp (isUnit_two_padic_of_ne_two p hp2)).choose_spec]

private theorem three_mul_negThirdPadicGen (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3) :
    (3 : ℤ_[p]) * negThirdPadicGen p hp3 = -1 := by
  unfold negThirdPadicGen
  rw [mul_neg, (isUnit_iff_exists_inv.mp (isUnit_three_padic_of_ne_three p hp3)).choose_spec]

/-- Exact `S`-adelic start limit point `y_∞ ∈ ∏_{i} ℤ_[P i]`: `-2` at `p = 2` and `-1/2` at odd `p`. -/
noncomputable def adelicStartPt {ι : Type*} (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))] :
    ∀ i : ι, ℤ_[P i] := fun i =>
  if h2 : P i = 2 then (-2 : ℤ_[P i]) else negHalfPadicGen (P i) h2

/-- Exact `S`-adelic end limit point `z_∞ ∈ ∏_{i} ℤ_[P i]`: `-1/2` at `p = 3` and `-1/3` at `p ≠ 3`. -/
noncomputable def adelicEndPt {ι : Type*} (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))] :
    ∀ i : ι, ℤ_[P i] := fun i =>
  if h3 : P i = 3 then negHalfPadicGen (P i) (by omega) else negThirdPadicGen (P i) h3

/-- Every coordinate of BOTH `adelicStartPt P` AND `adelicEndPt P` strictly avoids `{0, -1}`! -/
theorem adelicStartEndPt_non_singular {ι : Type*} (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))] (i : ι) :
    adelicStartPt P i ≠ 0 ∧ adelicStartPt P i ≠ -1 ∧
    adelicEndPt P i ≠ 0 ∧ adelicEndPt P i ≠ -1 := by
  have hne_half : ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2),
      negHalfPadicGen p hp2 ≠ 0 ∧ negHalfPadicGen p hp2 ≠ -1 := by
    intro p _ hp2
    have hm := two_mul_negHalfPadicGen p hp2
    constructor
    · intro h0; rw [h0, mul_zero] at hm; exact (by norm_num : (0 : ℤ_[p]) ≠ -1) hm
    · intro hm1; rw [hm1, mul_neg_one] at hm
      have h1 : ((2 : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by push_cast; linear_combination -hm
      exact (by decide : (2 : ℕ) ≠ 1) (Nat.cast_injective h1)
  have hne_third : ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3),
      negThirdPadicGen p hp3 ≠ 0 ∧ negThirdPadicGen p hp3 ≠ -1 := by
    intro p _ hp3
    have hm := three_mul_negThirdPadicGen p hp3
    constructor
    · intro h0; rw [h0, mul_zero] at hm; exact (by norm_num : (0 : ℤ_[p]) ≠ -1) hm
    · intro hm1; rw [hm1, mul_neg_one] at hm
      have h1 : ((3 : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by push_cast; linear_combination -hm
      exact (by decide : (3 : ℕ) ≠ 1) (Nat.cast_injective h1)
  have hstart : adelicStartPt P i ≠ 0 ∧ adelicStartPt P i ≠ -1 := by
    unfold adelicStartPt
    split_ifs with h2
    · constructor
      · intro h0
        have h1 : ((2 : ℕ) : ℤ_[P i]) = ((0 : ℕ) : ℤ_[P i]) := by push_cast; linear_combination -h0
        exact (by decide : (2 : ℕ) ≠ 0) (Nat.cast_injective h1)
      · intro hm1
        have h1 : ((2 : ℕ) : ℤ_[P i]) = ((1 : ℕ) : ℤ_[P i]) := by push_cast; linear_combination -hm1
        exact (by decide : (2 : ℕ) ≠ 1) (Nat.cast_injective h1)
    · exact hne_half (P i) h2
  have hend : adelicEndPt P i ≠ 0 ∧ adelicEndPt P i ≠ -1 := by
    unfold adelicEndPt
    split_ifs with h3
    · exact hne_half (P i) (by omega)
    · exact hne_third (P i) h3
  exact ⟨hstart.1, hstart.2, hend.1, hend.2⟩

/-- **GRAND GENERAL `S`-FINITE ADELIC `∏_{i : ι} ℤ_[P i]` SINGULAR GLOBAL LYAPUNOV OBSTRUCTION**:
For **ANY finite family of primes `P : ι → ℕ`** (`[Fintype ι]`, `[∀ i, Fact (Nat.Prime (P i))]`),
ANY fixed horizon `d ≥ 1`, ANY `α > 0`, ANY threshold `N₀`, and ANY weight
`c : (∀ i : ι, ℤ_[P i]) → ℝ` continuous and strictly positive ONLY at the two non-singular points
`adelicStartPt P` and `adelicEndPt P` — allowing **ARBITRARY poles, zeros, and discontinuities at
`{-1, 0}` and EVERYWHERE ELSE across ALL primes `P i` simultaneously!** —
`L(n) := c (fun i => (n : ℤ_[P i])) * n ^ α` CANNOT satisfy `d`-step power-law descent! -/
theorem no_singular_S_adelic_lyapunov_any_horizon
    {ι : Type*} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
    (c : (∀ i : ι, ℤ_[P i]) → ℝ)
    (hc_start : ContinuousAt c (adelicStartPt P))
    (hpos_start : 0 < c (adelicStartPt P))
    (hc_end : ContinuousAt c (adelicEndPt P))
    (hpos_end : 0 < c (adelicEndPt P))
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (N₀ : ℕ) :
    ¬ (∀ n : ℕ, N₀ ≤ n →
      c (fun i => ((compIter d n : ℕ) : ℤ_[P i])) * (compIter d n : ℝ) ^ α ≤
        c (fun i => ((n : ℕ) : ℤ_[P i])) * (n : ℝ) ^ α) := by
  intro hdesc
  let Mprod : ℕ → ℕ := fun r => ∏ i : ι, (P i) ^ r * (P i - 1)
  have hMprod_pos : ∀ r : ℕ, 1 ≤ Mprod r := by
    intro r
    exact Finset.one_le_prod (fun i _ => Nat.mul_pos (Nat.pow_pos (Fact.out : Nat.Prime (P i)).pos)
      (by have := (Fact.out : Nat.Prime (P i)).two_le; omega))
  let K : ℕ → ℕ := fun r => 2 * 6 ^ r * d * Mprod r
  let y : ℕ → ℕ := fun r => 3 * 2 ^ (K r - 1) - 2
  have hK_ge : ∀ r : ℕ, r + 2 ≤ K r := by
    intro r
    have h6 : r + 1 ≤ 6 ^ r := by
      have : r < 2 ^ r := Nat.lt_two_pow_self
      have : 2 ^ r ≤ 6 ^ r := Nat.pow_le_pow_left (by decide) r
      omega
    have hM := hMprod_pos r
    have hprod_ge : r + 1 ≤ 6 ^ r * (d * Mprod r) := by
      calc r + 1 ≤ 6 ^ r := h6
        _ = 6 ^ r * 1 := (mul_one _).symm
        _ ≤ 6 ^ r * (d * Mprod r) := Nat.mul_le_mul_left _ (Nat.mul_pos hd hM)
    have hK_eq : K r = 2 * (6 ^ r * (d * Mprod r)) := by dsimp only [K]; ring
    omega
  have h2K_dvd : ∀ r : ℕ, 2 ^ (r + 1) ∣ K r := by
    intro r
    refine ⟨3 ^ r * d * Mprod r, ?_⟩
    dsimp only [K]
    have h6 : 6 ^ r = 2 ^ r * 3 ^ r := by rw [← mul_pow]; norm_num
    rw [h6, pow_succ']; ring
  have h23K_dvd : ∀ r : ℕ, 2 * 3 ^ r ∣ K r := by
    intro r
    refine ⟨2 ^ r * d * Mprod r, ?_⟩
    dsimp only [K]
    have h6 : 6 ^ r = 3 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
    rw [h6]; ring
  have htot_dvd : ∀ (r : ℕ) (i : ι), Nat.totient ((P i) ^ (r + 1)) ∣ K r := by
    intro r i
    rw [Nat.totient_prime_pow_succ (Fact.out : Nat.Prime (P i)) r]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  -- Simultaneous `S`-adelic convergence of `y r → adelicStartPt P`
  have ht_y : Tendsto (fun r => (fun i : ι => ((y r : ℕ) : ℤ_[P i])))
      atTop (𝓝 (adelicStartPt P)) := by
    rw [tendsto_pi_nhds]; intro i
    have hp_prime : Nat.Prime (P i) := Fact.out
    have hp_gt1 : (1 : ℝ) < (P i : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hpinv_lt1 : (1 / (P i : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; exact hp_gt1
    have hp_norm : ‖((P i : ℕ) : ℤ_[P i])‖ = 1 / (P i : ℝ) := by
      simp [one_div]
    unfold adelicStartPt
    split_ifs with h2
    · -- `P i = 2`
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε hpinv_lt1
      refine ⟨R + 2, fun r hr => ?_⟩
      have hKr := hK_ge r
      rw [dist_eq_norm]
      have hsub : ((y r : ℕ) : ℤ_[P i]) - (-2 : ℤ_[P i]) = (3 : ℤ_[P i]) * (2 : ℤ_[P i]) ^ (K r - 1) := by
        have hge : 2 ≤ 3 * 2 ^ (K r - 1) := by
          have : 1 ≤ 2 ^ (K r - 1) := Nat.one_le_pow _ 2 (by decide); omega
        have hnat : y r + 2 = 3 * 2 ^ (K r - 1) := Nat.sub_add_cancel hge
        have hc := congrArg (Nat.cast : ℕ → ℤ_[P i]) hnat
        push_cast at hc; linear_combination hc
      rw [hsub, norm_mul, norm_pow]
      have h2n : ‖(2 : ℤ_[P i])‖ = 1 / (P i : ℝ) := by
        have hcast2 : ((2 : ℕ) : ℤ_[P i]) = ((P i : ℕ) : ℤ_[P i]) :=
          congrArg (Nat.cast : ℕ → ℤ_[P i]) h2.symm
        change ‖((2 : ℕ) : ℤ_[P i])‖ = 1 / (P i : ℝ)
        rw [hcast2]; exact hp_norm
      rw [h2n]
      calc ‖(3 : ℤ_[P i])‖ * (1 / (P i : ℝ)) ^ (K r - 1)
          ≤ 1 * (1 / (P i : ℝ)) ^ (K r - 1) :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
        _ = (1 / (P i : ℝ)) ^ (K r - 1) := one_mul _
        _ ≤ (1 / (P i : ℝ)) ^ R := pow_le_pow_of_le_one (by positivity) (le_of_lt hpinv_lt1) (by omega)
        _ < ε := hR
    · -- `P i ≠ 2` (covers BOTH `P i = 3` and `P i ≥ 5` uniformly via Euler's theorem!)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε hpinv_lt1
      refine ⟨R + 2, fun r hr => ?_⟩
      have hKr := hK_ge r
      rw [dist_eq_norm]
      have h2u : ‖(2 : ℤ_[P i])‖ = 1 := PadicInt.isUnit_iff.mp (isUnit_two_padic_of_ne_two (P i) h2)
      have hmul : ‖((y r : ℕ) : ℤ_[P i]) - negHalfPadicGen (P i) h2‖ =
          ‖(2 : ℤ_[P i]) * (((y r : ℕ) : ℤ_[P i]) - negHalfPadicGen (P i) h2)‖ := by
        rw [norm_mul, h2u, one_mul]
      rw [hmul]
      have h2y_id : (2 : ℤ_[P i]) * (((y r : ℕ) : ℤ_[P i]) - negHalfPadicGen (P i) h2) =
          (3 : ℤ_[P i]) * (((2 ^ (K r) - 1 : ℕ) : ℤ_[P i])) := by
        have h2m : 2 * 2 ^ (K r - 1) = 2 ^ (K r) := by
          conv_rhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
        have hge2 : 2 ≤ 3 * 2 ^ (K r - 1) := by
          have : 1 ≤ 2 ^ (K r - 1) := Nat.one_le_pow _ 2 (by decide); omega
        have hge1 : 1 ≤ 2 ^ (K r) := Nat.one_le_pow _ 2 (by decide)
        have hnat : 2 * y r + 1 = 3 * (2 ^ (K r) - 1) := by
          dsimp only [y]; zify [hge2, hge1]
          rw [show (2 : ℤ) ^ (K r) = 2 * (2 : ℤ) ^ (K r - 1) by exact_mod_cast h2m.symm]; ring
        have hc := congrArg (Nat.cast : ℕ → ℤ_[P i]) hnat
        push_cast at hc
        linear_combination hc - two_mul_negHalfPadicGen (P i) h2
      rw [h2y_id]
      have hcop2 : Nat.Coprime 2 ((P i) ^ (r + 1)) := by
        have hcp : Nat.Coprime (P i) 2 := by
          rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
          intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp_prime.two_le; omega
        exact (hcp.pow_left (r + 1)).symm
      have heuler : 2 ^ Nat.totient ((P i) ^ (r + 1)) ≡ 1 [MOD (P i) ^ (r + 1)] :=
        Nat.ModEq.pow_totient hcop2
      rcases htot_dvd r i with ⟨q, hq⟩
      have hmod1 : 2 ^ (K r) ≡ 1 [MOD (P i) ^ (r + 1)] := by
        rw [hq, pow_mul]
        simpa using heuler.pow q
      have hdvd : (P i) ^ (r + 1) ∣ 2 ^ (K r) - 1 := by
        have h1 : 1 ≤ 2 ^ (K r) := Nat.one_le_pow _ 2 (by decide)
        exact (Nat.modEq_iff_dvd' h1).mp hmod1.symm
      rcases hdvd with ⟨u, hu⟩
      rw [hu]; push_cast
      rw [norm_mul, norm_mul, norm_pow, hp_norm]
      calc ‖(3 : ℤ_[P i])‖ * ((1 / (P i : ℝ)) ^ (r + 1) * ‖(u : ℤ_[P i])‖)
          ≤ 1 * ((1 / (P i : ℝ)) ^ (r + 1) * 1) := by
            apply mul_le_mul (PadicInt.norm_le_one _)
            · exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
            · positivity
            · norm_num
        _ = (1 / (P i : ℝ)) ^ (r + 1) := by ring
        _ ≤ (1 / (P i : ℝ)) ^ R := pow_le_pow_of_le_one (by positivity) (le_of_lt hpinv_lt1) (by omega)
        _ < ε := hR
  -- Simultaneous `S`-adelic convergence of `compIter (K r) (y r) → adelicEndPt P`
  have ht_z : Tendsto (fun r => (fun i : ι => ((compIter (K r) (y r) : ℕ) : ℤ_[P i])))
      atTop (𝓝 (adelicEndPt P)) := by
    rw [tendsto_pi_nhds]; intro i
    have hp_prime : Nat.Prime (P i) := Fact.out
    have hp_gt1 : (1 : ℝ) < (P i : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hpinv_lt1 : (1 / (P i : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; exact hp_gt1
    have hp_norm : ‖((P i : ℕ) : ℤ_[P i])‖ = 1 / (P i : ℝ) := by
      simp [one_div]
    unfold adelicEndPt
    split_ifs with h3
    · -- `P i = 3`: `2 * z_r + 1 = 3 ^ (K r - 1) → 0` in `ℤ_[3]`
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε hpinv_lt1
      refine ⟨R + 2, fun r hr => ?_⟩
      have hKr := hK_ge r
      have horb := adelic_orbit_exact_trajectory (K := K r) (by omega)
      rw [dist_eq_norm]
      have h2u : ‖(2 : ℤ_[P i])‖ = 1 :=
        PadicInt.isUnit_iff.mp (isUnit_two_padic_of_ne_two (P i) (by omega))
      have hmul : ‖((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negHalfPadicGen (P i) (by omega)‖ =
          ‖(2 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negHalfPadicGen (P i) (by omega))‖ := by
        rw [norm_mul, h2u, one_mul]
      rw [hmul]
      have h2z : 2 * compIter (K r) (y r) + 1 = 3 ^ (K r - 1) := by
        rw [horb.2.1.2, Nat.mul_div_cancel' horb.2.1.1]
        exact Nat.sub_add_cancel (Nat.one_le_pow _ 3 (by decide))
      have hc := congrArg (Nat.cast : ℕ → ℤ_[P i]) h2z
      push_cast at hc
      have hrew : (2 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negHalfPadicGen (P i) (by omega)) =
          (3 : ℤ_[P i]) ^ (K r - 1) := by
        linear_combination hc - two_mul_negHalfPadicGen (P i) (by omega)
      rw [hrew, norm_pow]
      have h3n : ‖(3 : ℤ_[P i])‖ = 1 / (P i : ℝ) := by
        have hcast3 : ((3 : ℕ) : ℤ_[P i]) = ((P i : ℕ) : ℤ_[P i]) :=
          congrArg (Nat.cast : ℕ → ℤ_[P i]) h3.symm
        change ‖((3 : ℕ) : ℤ_[P i])‖ = 1 / (P i : ℝ)
        rw [hcast3]; exact hp_norm
      rw [h3n]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (le_of_lt hpinv_lt1) (by omega)) hR
    · -- `P i ≠ 3`: `2 * (3 * z_r + 1) = 3 ^ (K r) - 1`, divisible by `2 ^ (r + 3)` if `P i = 2` or `(P i)^(r+1)` if `P i ≥ 5`!
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε hpinv_lt1
      refine ⟨R + 2, fun r hr => ?_⟩
      have hKr := hK_ge r
      have horb := adelic_orbit_exact_trajectory (K := K r) (by omega)
      rw [dist_eq_norm]
      have h3u : ‖(3 : ℤ_[P i])‖ = 1 :=
        PadicInt.isUnit_iff.mp (isUnit_three_padic_of_ne_three (P i) h3)
      have hmul3 : ‖((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negThirdPadicGen (P i) h3‖ =
          ‖(3 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negThirdPadicGen (P i) h3)‖ := by
        rw [norm_mul, h3u, one_mul]
      rw [hmul3]
      have h6z : 2 * (3 * compIter (K r) (y r) + 1) = 3 ^ (K r) - 1 := by
        have h2z : 2 * compIter (K r) (y r) = 3 ^ (K r - 1) - 1 := by
          rw [horb.2.1.2]; exact Nat.mul_div_cancel' horb.2.1.1
        have h3K : 3 ^ (K r) = 3 * 3 ^ (K r - 1) := by
          conv_lhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
        have h1 : 1 ≤ 3 ^ (K r - 1) := Nat.one_le_pow _ 3 (by decide)
        omega
      by_cases h2 : P i = 2
      · -- `P i = 2`: `2 ^ (r + 3) ∣ 3 ^ (K r) - 1`, so `2 ^ (r + 2) ∣ 3 * z_r + 1`!
        rcases h2K_dvd r with ⟨m, hm⟩
        have hdvd_full : 2 ^ (r + 3) ∣ 3 ^ (K r) - 1 := by
          rw [hm]; exact two_pow_dvd_three_pow_mul_sub_one (e := r + 1) (by omega) m
        rw [← h6z, show r + 3 = (r + 2) + 1 by omega, pow_succ'] at hdvd_full
        have hdvd_half : 2 ^ (r + 2) ∣ 3 * compIter (K r) (y r) + 1 :=
          (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd_full
        rcases hdvd_half with ⟨u, hu⟩
        have hrew : (3 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negThirdPadicGen (P i) h3) =
            (2 : ℤ_[P i]) ^ (r + 2) * (u : ℤ_[P i]) := by
          have hc := congrArg (Nat.cast : ℕ → ℤ_[P i]) hu
          push_cast at hc
          linear_combination hc - three_mul_negThirdPadicGen (P i) h3
        rw [hrew, norm_mul, norm_pow]
        have h2n : ‖(2 : ℤ_[P i])‖ = 1 / (P i : ℝ) := by
          have hcast2 : ((2 : ℕ) : ℤ_[P i]) = ((P i : ℕ) : ℤ_[P i]) :=
            congrArg (Nat.cast : ℕ → ℤ_[P i]) h2.symm
          change ‖((2 : ℕ) : ℤ_[P i])‖ = 1 / (P i : ℝ)
          rw [hcast2]; exact hp_norm
        rw [h2n]
        calc (1 / (P i : ℝ)) ^ (r + 2) * ‖(u : ℤ_[P i])‖
            ≤ (1 / (P i : ℝ)) ^ (r + 2) * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
          _ = (1 / (P i : ℝ)) ^ (r + 2) := mul_one _
          _ ≤ (1 / (P i : ℝ)) ^ R := pow_le_pow_of_le_one (by positivity) (le_of_lt hpinv_lt1) (by omega)
          _ < ε := hR
      · -- `P i ≥ 5`: `‖2‖_p = 1` AND `(P i)^(r + 1) ∣ 3 ^ (K r) - 1` by Euler's theorem!
        have h2u : ‖(2 : ℤ_[P i])‖ = 1 :=
          PadicInt.isUnit_iff.mp (isUnit_two_padic_of_ne_two (P i) h2)
        have hmul2 : ‖(3 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negThirdPadicGen (P i) h3)‖ =
            ‖(2 : ℤ_[P i]) * ((3 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negThirdPadicGen (P i) h3))‖ := by
          conv_rhs => rw [norm_mul, h2u, one_mul]
        rw [hmul2]
        have hcop3 : Nat.Coprime 3 ((P i) ^ (r + 1)) := by
          have hcp : Nat.Coprime (P i) 3 := by
            rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
            intro hd
            have hle := Nat.le_of_dvd (by decide) hd
            have hge := hp_prime.two_le
            have : P i = 2 ∨ P i = 3 := by omega
            omega
          exact (hcp.pow_left (r + 1)).symm
        have heuler : 3 ^ Nat.totient ((P i) ^ (r + 1)) ≡ 1 [MOD (P i) ^ (r + 1)] :=
          Nat.ModEq.pow_totient hcop3
        rcases htot_dvd r i with ⟨q, hq⟩
        have hmod1 : 3 ^ (K r) ≡ 1 [MOD (P i) ^ (r + 1)] := by
          rw [hq, pow_mul]; simpa using heuler.pow q
        have hdvd : (P i) ^ (r + 1) ∣ 3 ^ (K r) - 1 :=
          (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 3 (by decide))).mp hmod1.symm
        rcases hdvd with ⟨u, hu⟩
        have hrew : (2 : ℤ_[P i]) * ((3 : ℤ_[P i]) * (((compIter (K r) (y r) : ℕ) : ℤ_[P i]) - negThirdPadicGen (P i) h3)) =
            ((P i : ℕ) : ℤ_[P i]) ^ (r + 1) * (u : ℤ_[P i]) := by
          have hc := congrArg (Nat.cast : ℕ → ℤ_[P i]) (h6z.trans hu)
          push_cast at hc
          linear_combination hc - 2 * three_mul_negThirdPadicGen (P i) h3
        rw [hrew, norm_mul, norm_pow, hp_norm]
        calc (1 / (P i : ℝ)) ^ (r + 1) * ‖(u : ℤ_[P i])‖
            ≤ (1 / (P i : ℝ)) ^ (r + 1) * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
          _ = (1 / (P i : ℝ)) ^ (r + 1) := mul_one _
          _ ≤ (1 / (P i : ℝ)) ^ R := pow_le_pow_of_le_one (by positivity) (le_of_lt hpinv_lt1) (by omega)
          _ < ε := hR
  -- Telescope `2 * 6^r * Mprod r` steps of `compIter d` on `y r` and derive exponential contradiction!
  have hcy := Metric.tendsto_atTop.mp (hc_start.tendsto.comp ht_y)
  have hcz := Metric.tendsto_atTop.mp (hc_end.tendsto.comp ht_z)
  obtain ⟨R1, hR1⟩ := hcy (c (adelicStartPt P)) hpos_start
  obtain ⟨R2, hR2⟩ := hcz (c (adelicEndPt P) / 2) (by positivity)
  have h32_gt1 : (1 : ℝ) < (3 : ℝ) / 2 := by norm_num
  obtain ⟨R3, hR3⟩ : ∃ R3 : ℕ,
      (4 * c (adelicStartPt P) / c (adelicEndPt P) + 1) * (12 : ℝ) ^ α < (((3 : ℝ) / 2) ^ α) ^ R3 :=
    pow_unbounded_of_one_lt _ (Real.one_lt_rpow h32_gt1 hα)
  set r : ℕ := max (max R1 R2) (max (N₀ + 4) (R3 + 4))
  have hKr := hK_ge r
  have horb := adelic_orbit_exact_trajectory (K := K r) (by omega)
  have horb_ge : ∀ m < K r, N₀ ≤ compIter m (y r) := by
    have hrN : N₀ + 4 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [compIter_zero]; dsimp only [y]
      have : K r - 1 < 2 ^ (K r - 1) := Nat.lt_two_pow_self; omega
    · rw [horb.1 m (by omega) (by omega)]
      have h1 : 2 ^ (K r - 1) ≤ 3 ^ m * 2 ^ (K r - 1 - m) := by
        have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
        calc 2 ^ (K r - 1) = 2 ^ m * 2 ^ (K r - 1 - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ 3 ^ m * 2 ^ (K r - 1 - m) := Nat.mul_le_mul_right _ this
      have : K r - 1 < 2 ^ (K r - 1) := Nat.lt_two_pow_self
      omega
  set Q : ℕ := 2 * 6 ^ r * Mprod r
  have hKQ : K r = Q * d := by dsimp only [K, Q]; ring
  have htele : ∀ j ≤ Q,
      c (fun i => ((compIter (j * d) (y r) : ℕ) : ℤ_[P i])) * (compIter (j * d) (y r) : ℝ) ^ α ≤
        c (fun i => ((y r : ℕ) : ℤ_[P i])) * (y r : ℝ) ^ α := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hge := horb_ge (j * d) (by rw [hKQ]; nlinarith)
      have hstep := hdesc (compIter (j * d) (y r)) hge
      rw [← compIter_add, show d + j * d = (j + 1) * d by ring] at hstep
      exact le_trans hstep hprev
  have hLz_le := htele Q le_rfl
  rw [← hKQ] at hLz_le
  set z := compIter (K r) (y r)
  have hcy_lt : c (fun i => ((y r : ℕ) : ℤ_[P i])) < 2 * c (adelicStartPt P) := by
    have h := hR1 r (le_trans (le_max_left R1 R2) (le_max_left _ _))
    simp only [Function.comp_apply, Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hcz_gt : c (adelicEndPt P) / 2 < c (fun i => ((z : ℕ) : ℤ_[P i])) := by
    have h := hR2 r (le_trans (le_max_right R1 R2) (le_max_left _ _))
    simp only [Function.comp_apply, Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  -- Exact size bound `3^(K r) * y r ≤ 12 * 2^(K r) * z`
  have h2z : 2 * z = 3 ^ (K r - 1) - 1 := by
    dsimp only [z]; rw [horb.2.1.2]; exact Nat.mul_div_cancel' horb.2.1.1
  have h3K : 3 ^ (K r) = 3 * 3 ^ (K r - 1) := by
    conv_lhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
  have h6z : 6 * z + 3 = 3 ^ (K r) := by
    have : 1 ≤ 3 ^ (K r - 1) := Nat.one_le_pow _ 3 (by decide); omega
  have hz_ge4 : 4 ≤ z := by
    have : 9 ≤ 3 ^ (K r - 1) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hy_le : 2 * y r ≤ 3 * 2 ^ (K r) := by
    dsimp only [y]
    have : 2 * 2 ^ (K r - 1) = 2 ^ (K r) := by
      conv_rhs => rw [show K r = (K r - 1) + 1 by omega, pow_succ']
    omega
  have hratio_N : 3 ^ (K r) * y r ≤ 12 * 2 ^ (K r) * z := by
    have : 2 * (3 ^ (K r) * y r) ≤ 2 * (12 * 2 ^ (K r) * z) := by nlinarith
    omega
  have hy_pos : (0 : ℝ) < (y r : ℝ) := by
    have : 1 ≤ y r := by
      dsimp only [y]
      have : 2 ≤ 2 ^ (K r - 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (K r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact_mod_cast this
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hdiv : ((3 : ℝ) / 2) ^ (K r) * (y r : ℝ) ≤ 12 * (z : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K r))]
    have hR : (3 : ℝ) ^ (K r) * (y r : ℝ) ≤ 12 * (2 : ℝ) ^ (K r) * (z : ℝ) := by exact_mod_cast hratio_N
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (le_of_lt hα)
  rw [Real.mul_rpow (by positivity) (le_of_lt hy_pos),
      Real.mul_rpow (by positivity) (le_of_lt hz_pos),
      ← Real.rpow_natCast ((3 : ℝ) / 2) (K r), ← Real.rpow_mul (by positivity),
      mul_comm ((K r : ℕ) : ℝ) α, Real.rpow_mul (by positivity),
      Real.rpow_natCast] at hrpow
  have hpow_big : (4 * c (adelicStartPt P) / c (adelicEndPt P) + 1) * (12 : ℝ) ^ α <
      (((3 : ℝ) / 2) ^ α) ^ (K r) := by
    calc (4 * c (adelicStartPt P) / c (adelicEndPt P) + 1) * (12 : ℝ) ^ α
        < (((3 : ℝ) / 2) ^ α) ^ R3 := hR3
      _ ≤ (((3 : ℝ) / 2) ^ α) ^ (K r) :=
          pow_le_pow_right₀ (le_of_lt (Real.one_lt_rpow h32_gt1 hα)) (by omega)
  have h1 : (c (adelicEndPt P) / 2) * (z : ℝ) ^ α < c (fun i => ((z : ℕ) : ℤ_[P i])) * (z : ℝ) ^ α :=
    mul_lt_mul_of_pos_right hcz_gt (Real.rpow_pos_of_pos hz_pos α)
  have h2 : c (fun i => ((y r : ℕ) : ℤ_[P i])) * (y r : ℝ) ^ α < (2 * c (adelicStartPt P)) * (y r : ℝ) ^ α :=
    mul_lt_mul_of_pos_right hcy_lt (Real.rpow_pos_of_pos hy_pos α)
  have h3 : (c (adelicEndPt P) / 2) * (z : ℝ) ^ α < (2 * c (adelicStartPt P)) * (y r : ℝ) ^ α := by linarith
  have h4 : (z : ℝ) ^ α < (4 * c (adelicStartPt P) / c (adelicEndPt P)) * (y r : ℝ) ^ α := by
    have hne : c (adelicEndPt P) ≠ 0 := ne_of_gt hpos_end
    have hpos_half : (0 : ℝ) < c (adelicEndPt P) / 2 := by positivity
    have heq : (c (adelicEndPt P) / 2) * ((4 * c (adelicStartPt P) / c (adelicEndPt P)) * (y r : ℝ) ^ α) =
        (2 * c (adelicStartPt P)) * (y r : ℝ) ^ α := by
      field_simp [hne]; ring
    exact (mul_lt_mul_iff_right₀ hpos_half).mp (by rw [heq]; exact h3)
  have h5 : (12 : ℝ) ^ α * (z : ℝ) ^ α <
      (4 * c (adelicStartPt P) / c (adelicEndPt P) + 1) * (12 : ℝ) ^ α * (y r : ℝ) ^ α := by
    have h12 : (0 : ℝ) < (12 : ℝ) ^ α := by positivity
    have hY : (0 : ℝ) < (y r : ℝ) ^ α := Real.rpow_pos_of_pos hy_pos α
    nlinarith
  have h6 : (12 : ℝ) ^ α * (z : ℝ) ^ α < (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α := by
    have hY : (0 : ℝ) < (y r : ℝ) ^ α := Real.rpow_pos_of_pos hy_pos α
    calc (12 : ℝ) ^ α * (z : ℝ) ^ α
        < (4 * c (adelicStartPt P) / c (adelicEndPt P) + 1) * (12 : ℝ) ^ α * (y r : ℝ) ^ α := h5
      _ < (((3 : ℝ) / 2) ^ α) ^ (K r) * (y r : ℝ) ^ α := mul_lt_mul_of_pos_right hpow_big hY
  linarith

/-! ### 4.3 Quantitative `Ω(log_2 n)` Horizon Lower Bound for Polynomially-Singular Weights -/

/-- Elementary 10-line polynomial-vs-exponential domination:
for EVERY `ρ > 1`, `C : ℝ`, and `β : ℕ`, there exists `K : ℕ` with `C * (K : ℝ) ^ β < ρ ^ K`. -/
private theorem exists_const_mul_pow_lt_exp_p4 {ρ : ℝ} (hρ : 1 < ρ) (C : ℝ) (β M : ℕ) :
    ∃ K : ℕ, M ≤ K ∧ C * ((K : ℝ) ^ β) < ρ ^ K := by
  have hpos_b : (0 : ℝ) < (β + 1 : ℝ) := by positivity
  set r : ℝ := ρ ^ (1 / (β + 1 : ℝ))
  have hr1 : 1 < r := Real.one_lt_rpow hρ (by positivity)
  set δ : ℝ := r - 1
  have hδ : 0 < δ := by linarith
  have hr_pow : r ^ (β + 1) = ρ := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (1 / ((β : ℝ) + 1)) * ((β + 1 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [ne_of_gt hpos_b]
    rw [this, Real.rpow_one]
  obtain ⟨K, hK⟩ := exists_nat_gt (max (max (M : ℝ) 1) (C / δ ^ (β + 1)))
  have hKM : M ≤ K := by
    have : (M : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have : M < K := by exact_mod_cast this
    omega
  have hK_pos : (0 : ℝ) < (K : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK))
  have hK_gt : C / δ ^ (β + 1) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  refine ⟨K, hKM, ?_⟩
  have hbern : 1 + (K : ℝ) * δ ≤ r ^ K := by
    have hind : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        push_cast; rw [pow_succ]
        have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hnn : (0 : ℝ) ≤ (n : ℝ) * δ ^ 2 := by positivity
        nlinarith
    have hr_eq : 1 + δ = r := by dsimp only [δ]; ring
    simpa [hr_eq] using hind K
  have hKd_le : (K : ℝ) * δ ≤ r ^ K := by linarith
  have hpow_le : ((K : ℝ) * δ) ^ (β + 1) ≤ (r ^ K) ^ (β + 1) :=
    pow_le_pow_left₀ (by positivity) hKd_le (β + 1)
  have hrK : (r ^ K) ^ (β + 1) = ρ ^ K := by
    rw [← pow_mul, mul_comm K (β + 1), pow_mul, hr_pow]
  have hC_lt : C < (K : ℝ) * δ ^ (β + 1) := by
    have hδp : (0 : ℝ) < δ ^ (β + 1) := by positivity
    exact (div_lt_iff₀ hδp).mp hK_gt
  calc C * (K : ℝ) ^ β
      < ((K : ℝ) * δ ^ (β + 1)) * (K : ℝ) ^ β := mul_lt_mul_of_pos_right hC_lt (by positivity)
    _ = ((K : ℝ) * δ) ^ (β + 1) := by rw [mul_pow, pow_succ']; ring
    _ ≤ ρ ^ K := hrK ▸ hpow_le

private theorem two_pow_mul_compIter_ge (s x : ℕ) : x ≤ 2 ^ s * compIter s x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [compIter_succ, pow_succ', mul_assoc]
    have h1 : x ≤ 2 * compStep x := by unfold compStep; split_ifs <;> omega
    exact le_trans h1 (Nat.mul_le_mul_left 2 (ih (compStep x)))

/-- **QUANTITATIVE `Ω(log_2 n)` STOPPING-HORIZON LOWER BOUND FOR POLYNOMIALLY-SINGULAR WEIGHTS**:
For ANY `α > 0`, `β : ℕ`, `c₀ > 0`, `C₀ > 0`, `N₀ : ℕ`, and ANY weight `w : ℕ → ℝ` that:
1. has at most polynomial-in-`log_2 n` singularities (`c₀ / (Nat.log 2 n + 2)^β ≤ w n` for `n ≥ N₀`),
2. is bounded above along the fixed-valuation climb seed `y_K = 3 * 2^(K - 1) - 2` (`w (y_K) ≤ C₀`),
NO variable-horizon function `H : ℕ → ℕ` satisfying `∀ n ≥ N₀, 4 * H n ≤ Nat.log 2 n` can give
`∀ n ≥ N₀, ∃ j, 1 ≤ j ∧ j ≤ H n ∧ w (compIter j n) * (compIter j n : ℝ) ^ α ≤ w n * (n : ℝ) ^ α`! -/
theorem no_polynomially_singular_lyapunov_sublog_horizon
    (w : ℕ → ℝ) (H : ℕ → ℕ)
    {α c₀ : ℝ} (C₀ : ℝ) (hα : 0 < α) (hc₀ : 0 < c₀) (β N₀ : ℕ)
    (hw_lb : ∀ n : ℕ, N₀ ≤ n → c₀ / ((Nat.log 2 n + 2 : ℕ) : ℝ) ^ β ≤ w n)
    (hw_ub : ∀ K : ℕ, 4 ≤ K → w (3 * 2 ^ (K - 1) - 2) ≤ C₀)
    (hH_sub : ∀ n : ℕ, N₀ ≤ n → 4 * H n ≤ Nat.log 2 n) :
    ¬ (∀ n : ℕ, N₀ ≤ n →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ H n ∧
        w (compIter j n) * (compIter j n : ℝ) ^ α ≤ w n * (n : ℝ) ^ α) := by
  intro hdesc
  have h98 : (1 : ℝ) < (9 : ℝ) / 8 := by norm_num
  set ρ : ℝ := ((9 : ℝ) / 8) ^ (α / 2)
  have hρ1 : 1 < ρ := Real.one_lt_rpow h98 (by positivity)
  set Cconst : ℝ := (C₀ / c₀) * ((27 / 2 : ℝ) ^ α) * ((3 : ℝ) ^ β)
  obtain ⟨K, hK_ge, hK_dom⟩ := exists_const_mul_pow_lt_exp_p4 hρ1 Cconst β (N₀ + 12)
  set y := 3 * 2 ^ (K - 1) - 2
  have horb := adelic_orbit_exact_trajectory (K := K) (by omega)
  -- Uniform orbit floor & ceiling along `0 ≤ m < K`: `N₀ ≤ compIter m y ≤ 3 ^ (K - 1)`
  have horb_bounds : ∀ m < K, N₀ ≤ compIter m y ∧ compIter m y ≤ 3 ^ (K - 1) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [compIter_zero]; dsimp only [y]
      have h1 : K - 1 < 2 ^ (K - 1) := Nat.lt_two_pow_self
      have h2 : 3 * 2 ^ (K - 1) ≤ 3 ^ (K - 1) := by
        have h3 : 2 ^ (K - 1) ≤ 3 ^ (K - 2) := by
          have : ∀ a : ℕ, 4 ≤ a → 2 ^ (a + 1) ≤ 3 ^ a := by
            intro a ha; induction a with
            | zero => omega
            | succ a ih =>
              by_cases ha4 : a = 3
              · subst ha4; decide
              · have := ih (by omega); rw [pow_succ', pow_succ']; omega
          have := this (K - 2) (by omega)
          rwa [show K - 2 + 1 = K - 1 by omega] at this
        conv_rhs => rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
        omega
      omega
    · rw [horb.1 m (by omega) (by omega)]
      have hlo : 2 ^ (K - 1) ≤ 3 ^ m * 2 ^ (K - 1 - m) := by
        calc 2 ^ (K - 1) = 2 ^ m * 2 ^ (K - 1 - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ 3 ^ m * 2 ^ (K - 1 - m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) m)
      have hhi : 3 ^ m * 2 ^ (K - 1 - m) ≤ 3 ^ (K - 1) := by
        calc 3 ^ m * 2 ^ (K - 1 - m)
            ≤ 3 ^ m * 3 ^ (K - 1 - m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
          _ = 3 ^ (K - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have : K - 1 < 2 ^ (K - 1) := Nat.lt_two_pow_self
      omega
  -- For EVERY `m < K`, `Nat.log 2 (compIter m y) ≤ 2 * K`, hence `H (compIter m y) ≤ K / 2`!
  have hH_le_half : ∀ m < K, H (compIter m y) ≤ K / 2 := by
    intro m hm
    obtain ⟨hge, hle⟩ := horb_bounds m hm
    have hsub := hH_sub (compIter m y) hge
    have hlog : Nat.log 2 (compIter m y) < 2 * K := by
      rw [Nat.log_lt_iff_lt_pow (by decide) (by
        have hpos : 0 < compIter m y := by
          by_cases hm0 : m = 0
          · subst hm0; rw [compIter_zero]; dsimp only [y]
            have : 2 ≤ 2 ^ (K - 1) := by calc 2 = 2 ^ 1 := by decide
                                          _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · rw [horb.1 m (by omega) (by omega)]
            have : 2 ≤ 3 ^ m * 2 ^ (K - 1 - m) := by
              have h1 : 3 ≤ 3 ^ m := by calc 3 = 3 ^ 1 := by decide
                                          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
              have h2 : 1 ≤ 2 ^ (K - 1 - m) := Nat.one_le_pow _ 2 (by decide)
              nlinarith
            omega
        omega)]
      calc compIter m y ≤ 3 ^ (K - 1) := hle
        _ < 4 ^ K := by
          calc 3 ^ (K - 1) ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
            _ < 4 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
    omega
  -- Telescope variable-horizon descent until crossing `K`, landing at `m = K + s` with `0 ≤ s ≤ K / 2`!
  have hland : ∃ m : ℕ, K ≤ m ∧ m ≤ K + K / 2 ∧
      w (compIter m y) * (compIter m y : ℝ) ^ α ≤ w y * (y : ℝ) ^ α := by
    suffices ∀ rem : ℕ, ∀ m : ℕ, m < K → K - m ≤ rem →
        w (compIter m y) * (compIter m y : ℝ) ^ α ≤ w y * (y : ℝ) ^ α →
        ∃ m' : ℕ, K ≤ m' ∧ m' ≤ K + K / 2 ∧
          w (compIter m' y) * (compIter m' y : ℝ) ^ α ≤ w y * (y : ℝ) ^ α from
      this K 0 (by omega) (by omega) le_rfl
    intro rem; induction rem with
    | zero => intro m hm hle _; omega
    | succ rem ih =>
      intro m hm hle hLm
      obtain ⟨j, hj1, hjH, hjle⟩ := hdesc (compIter m y) (horb_bounds m hm).1
      rw [← compIter_add, add_comm j m] at hjle
      have hLmj := le_trans hjle hLm
      have hj_half := le_trans hjH (hH_le_half m hm)
      by_cases hcross : K ≤ m + j
      · exact ⟨m + j, hcross, by omega, hLmj⟩
      · exact ih (m + j) (by omega) (by omega) hLmj
  obtain ⟨m, hmK, hmUB, hLz_le⟩ := hland
  set s := m - K
  have hs_le : 2 * s ≤ K := by omega
  have hm_eq : m = K + s := by omega
  set z := compIter m y
  -- Lower bound on `z`: `2 ^ s * z ≥ compIter K y = (3^(K-1) - 1) / 2`!
  have hz_step : compIter K y ≤ 2 ^ s * z := by
    have : z = compIter s (compIter K y) := by dsimp only [z]; rw [hm_eq, add_comm K s, compIter_add]
    rw [this]; exact two_pow_mul_compIter_ge s (compIter K y)
  have h2z0 : 2 * compIter K y = 3 ^ (K - 1) - 1 := by
    rw [horb.2.1.2]; exact Nat.mul_div_cancel' horb.2.1.1
  -- Upper bound on `z`: every step multiplies by at most `2` (`compStep x ≤ 2 * x`), so `z ≤ 2 ^ s * 3 ^ (K - 1) < 2 ^ (3 * K - 2)`!
  have hcomp_le2 : ∀ k x : ℕ, compIter k x ≤ 2 ^ k * x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [compIter_succ, pow_succ, mul_assoc]
      have h1 : compStep x ≤ 2 * x := by unfold compStep; split_ifs <;> omega
      exact le_trans (ih (compStep x)) (Nat.mul_le_mul_left _ h1)
  have hz_ub : z < 2 ^ (3 * K - 2) := by
    have hz1 : z ≤ 2 ^ s * compIter K y := by
      have : z = compIter s (compIter K y) := by dsimp only [z]; rw [hm_eq, add_comm K s, compIter_add]
      rw [this]; exact hcomp_le2 s (compIter K y)
    have hzk : compIter K y ≤ 3 ^ (K - 1) := by
      have hle := Nat.sub_le (3 ^ (K - 1)) 1; linarith [h2z0]
    have h34 : 3 ^ (K - 1) < 2 ^ (2 * (K - 1)) := by
      calc 3 ^ (K - 1) < 4 ^ (K - 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * (K - 1)) := by rw [pow_mul]; norm_num
    calc z ≤ 2 ^ s * 3 ^ (K - 1) := le_trans hz1 (Nat.mul_le_mul_left _ hzk)
      _ < 2 ^ s * 2 ^ (2 * (K - 1)) := Nat.mul_lt_mul_of_pos_left h34 (by positivity)
      _ = 2 ^ (s + 2 * (K - 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (3 * K - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Lower bound `N₀ ≤ z` AND `(27/2) * z / y ≥ (9/8)^(K/2)`!
  have hz_sq : 4 * (9 ^ K) * (y * y) ≤ 729 * (8 ^ K) * (z * z) := by
    have h3_ge : 2 * 3 ^ (K - 2) ≤ 3 ^ (K - 1) - 1 := by
      have h3 : 3 ^ (K - 1) = 3 * 3 ^ (K - 2) := by
        conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
      have : 1 ≤ 3 ^ (K - 2) := Nat.one_le_pow _ 3 (by decide)
      omega
    have h2sz : 3 ^ (K - 2) ≤ 2 ^ s * z := by omega
    have hy_le : 2 * y ≤ 3 * 2 ^ K := by
      dsimp only [y]
      have : 2 * 2 ^ (K - 1) = 2 ^ K := by conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      omega
    have h9K : 9 ^ K = 81 * (3 ^ (K - 2)) ^ 2 := by
      have h1 : 3 ^ K = 9 * 3 ^ (K - 2) := by
        conv_lhs => rw [show K = (K - 2) + 2 by omega, pow_add]
        ring
      have h2 : 9 ^ K = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h2, h1]; ring
    have h2s2 : (2 ^ s) ^ 2 ≤ 2 ^ K := by
      rw [← pow_mul, mul_comm s 2]; exact Nat.pow_le_pow_right (by decide) hs_le
    have h8K : 8 ^ K = (2 ^ K) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq1 : (3 ^ (K - 2)) ^ 2 ≤ (2 ^ s) ^ 2 * (z * z) := by
      calc (3 ^ (K - 2)) ^ 2 ≤ (2 ^ s * z) ^ 2 := Nat.pow_le_pow_left h2sz 2
        _ = (2 ^ s) ^ 2 * (z * z) := by ring
    have hsq2 : 4 * (y * y) ≤ 9 * (2 ^ K) ^ 2 := by nlinarith
    calc 4 * 9 ^ K * (y * y)
        = 9 ^ K * (4 * (y * y)) := by ring
      _ ≤ 9 ^ K * (9 * (2 ^ K) ^ 2) := Nat.mul_le_mul_left _ hsq2
      _ = 729 * (2 ^ K) ^ 2 * (3 ^ (K - 2)) ^ 2 := by rw [h9K]; ring
      _ ≤ 729 * (2 ^ K) ^ 2 * ((2 ^ s) ^ 2 * (z * z)) := Nat.mul_le_mul_left _ hsq1
      _ ≤ 729 * (2 ^ K) ^ 2 * (2 ^ K * (z * z)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2s2)
      _ = 729 * 8 ^ K * (z * z) := by rw [h8K]; ring
  have hz_geN : N₀ ≤ z := by
    by_contra hlt
    have hz_lt : z < N₀ := by omega
    have hy_ge : 2 ^ (K - 1) ≤ y := by
      dsimp only [y]
      have : 2 ≤ 2 ^ (K - 1) := by calc 2 = 2 ^ 1 := by decide
                                    _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2K_ge : 27 * N₀ ≤ 2 ^ (K - 1) := by
      have : ∀ a : ℕ, 10 ≤ a → 27 * (a - 9) ≤ 2 ^ a := by
        intro a ha; induction a with
        | zero => omega
        | succ a ih =>
          by_cases ha10 : a = 9
          · subst ha10; decide
          · have := ih (by omega); rw [pow_succ']; omega
      have := this (K - 1) (by omega); omega
    have h8le9 : 8 ^ K ≤ 9 ^ K := Nat.pow_le_pow_left (by decide) K
    have h27y : 27 * z < y := by omega
    have hsq_lt : 729 * (z * z) < y * y := by
      have h1 : (27 * z) * (27 * z) < y * y := Nat.mul_lt_mul_of_lt_of_lt h27y h27y
      linarith
    have hmul_lt : 729 * 8 ^ K * (z * z) < 4 * 9 ^ K * (y * y) := by
      calc 729 * 8 ^ K * (z * z)
          = 8 ^ K * (729 * (z * z)) := by ring
        _ < 8 ^ K * (y * y) := Nat.mul_lt_mul_of_pos_left hsq_lt (by positivity)
        _ ≤ 9 ^ K * (y * y) := Nat.mul_le_mul_right _ h8le9
        _ ≤ 4 * 9 ^ K * (y * y) := by
            have : 1 * (9 ^ K * (y * y)) ≤ 4 * (9 ^ K * (y * y)) :=
              Nat.mul_le_mul_right _ (by decide)
            linarith
    omega
  have hz_pos : 0 < z := by
    have : 1 ≤ y := by
      dsimp only [y]
      have : 2 ≤ 2 ^ (K - 1) := by calc 2 = 2 ^ 1 := by decide
                                    _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    by_contra h0; have hz0 : z = 0 := by omega
    rw [hz0] at hz_sq; simp at hz_sq
    have : 0 < 4 * 9 ^ K * (y * y) := by positivity
    omega
  have hlog_z : Nat.log 2 z + 2 ≤ 3 * K := by
    have hlt : Nat.log 2 z < 3 * K - 2 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hz_ub
    omega
  have hwz_lb : c₀ / ((3 * K : ℕ) : ℝ) ^ β ≤ w z := by
    calc c₀ / ((3 * K : ℕ) : ℝ) ^ β
        ≤ c₀ / ((Nat.log 2 z + 2 : ℕ) : ℝ) ^ β := by
          apply div_le_div_of_nonneg_left (le_of_lt hc₀) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlog_z) β
      _ ≤ w z := hw_lb z hz_geN
  have hwy_ub : w y ≤ C₀ := hw_ub K (by omega)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by
    have : 1 ≤ y := by
      dsimp only [y]
      have : 2 ≤ 2 ^ (K - 1) := by calc 2 = 2 ^ 1 := by decide
                                    _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact_mod_cast this
  have hz_posR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  -- From `hz_sq`: `(9/8)^(K/2) * y ≤ (27/2) * z`!
  have hzy : ((9 : ℝ) / 8) ^ ((K : ℝ) / 2) * (y : ℝ) ≤ (27 / 2 : ℝ) * (z : ℝ) := by
    have hsqR : 4 * (9 : ℝ) ^ K * ((y : ℝ) ^ 2) ≤ 729 * (8 : ℝ) ^ K * ((z : ℝ) ^ 2) := by
      have : (4 * 9 ^ K * (y * y) : ℝ) ≤ (729 * 8 ^ K * (z * z) : ℝ) := by exact_mod_cast hz_sq
      linarith
    have hsq_div : ((9 : ℝ) / 8) ^ K * (y : ℝ) ^ 2 ≤ ((27 / 2 : ℝ) * (z : ℝ)) ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (8 : ℝ) ^ K)]
      linarith
    have hsqrt := Real.rpow_le_rpow (by positivity) hsq_div (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((9 : ℝ) / 8) K, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (y : ℝ) 2, ← Real.rpow_mul (le_of_lt hy_pos),
        ← Real.rpow_natCast ((27 / 2 : ℝ) * (z : ℝ)) 2, ← Real.rpow_mul (by positivity)] at hsqrt
    have h2h : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have hKh : (K : ℝ) * (2⁻¹ : ℝ) = (K : ℝ) / 2 := by ring
    simpa [h2h, hKh] using hsqrt
  have hrpow := Real.rpow_le_rpow (by positivity) hzy (le_of_lt hα)
  rw [Real.mul_rpow (by positivity) (le_of_lt hy_pos),
      Real.mul_rpow (by positivity) (le_of_lt hz_posR),
      ← Real.rpow_mul (by positivity)] at hrpow
  have hρK : ((9 : ℝ) / 8) ^ ((K : ℝ) / 2 * α) = ρ ^ K := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hρK] at hrpow
  -- Combine `hwz_lb`, `hLz_le`, `hwy_ub`, `hrpow` to contradict `hK_dom`!
  have h1 : (c₀ / ((3 * K : ℕ) : ℝ) ^ β) * (z : ℝ) ^ α ≤ C₀ * (y : ℝ) ^ α :=
    le_trans (mul_le_mul_of_nonneg_right hwz_lb (by positivity))
      (le_trans hLz_le (mul_le_mul_of_nonneg_right hwy_ub (by positivity)))
  have h2 : (z : ℝ) ^ α ≤ (C₀ / c₀) * (((3 : ℝ) ^ β) * ((K : ℝ) ^ β)) * (y : ℝ) ^ α := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have h3K_eq : ((3 * K : ℕ) : ℝ) ^ β = (3 : ℝ) ^ β * (K : ℝ) ^ β := by
      push_cast; rw [mul_pow]
    rw [h3K_eq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((3 : ℝ) ^ β * (K : ℝ) ^ β) / c₀ by positivity)
    have hcancel : ((3 : ℝ) ^ β * (K : ℝ) ^ β) / c₀ * (c₀ / ((3 : ℝ) ^ β * (K : ℝ) ^ β)) = 1 := by
      have hne1 : c₀ ≠ 0 := ne_of_gt hc₀
      have hne2 : (3 : ℝ) ^ β * (K : ℝ) ^ β ≠ 0 := by positivity
      field_simp [hne1, hne2]
    have hL : ((3 : ℝ) ^ β * (K : ℝ) ^ β) / c₀ * (c₀ / ((3 : ℝ) ^ β * (K : ℝ) ^ β) * (z : ℝ) ^ α) = (z : ℝ) ^ α := by
      rw [← mul_assoc, hcancel, one_mul]
    have hR : ((3 : ℝ) ^ β * (K : ℝ) ^ β) / c₀ * (C₀ * (y : ℝ) ^ α) =
        (C₀ / c₀) * ((3 : ℝ) ^ β * (K : ℝ) ^ β) * (y : ℝ) ^ α := by ring
    linarith [hmul, hL, hR]
  have h3 : ρ ^ K * (y : ℝ) ^ α ≤ Cconst * (K : ℝ) ^ β * (y : ℝ) ^ α := by
    calc ρ ^ K * (y : ℝ) ^ α
        ≤ (27 / 2 : ℝ) ^ α * (z : ℝ) ^ α := hrpow
      _ ≤ (27 / 2 : ℝ) ^ α * ((C₀ / c₀) * ((3 : ℝ) ^ β * (K : ℝ) ^ β) * (y : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cconst * (K : ℝ) ^ β * (y : ℝ) ^ α := by dsimp only [Cconst]; ring
  have hY : (0 : ℝ) < (y : ℝ) ^ α := Real.rpow_pos_of_pos hy_pos α
  have h4 : ρ ^ K ≤ Cconst * (K : ℝ) ^ β := le_of_mul_le_mul_right h3 hY
  linarith

/-- **Corollary: Quantitative `Ω(log_2 n)` Horizon Barrier for Inverse-Polynomial `(v_2, v_3, mod M)` Weights**:
ANY weight `g(v_2(n), v_2(n+1), v_3(n), v_3(n+1), n % M) ≥ c₀ / (1 + v_2(n) + v_2(n+1) + v_3(n) + v_3(n+1))^β`
MUST fail variable-horizon descent whenever `4 * H n ≤ Nat.log 2 n`! -/
theorem no_inv_poly_v2_v3_periodic_lyapunov_sublog_horizon
    {M : ℕ} (hM : 1 ≤ M)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (H : ℕ → ℕ)
    {α c₀ : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀) (β N₀ : ℕ)
    (hg_lb : ∀ a b c e u : ℕ, c₀ / ((1 + a + b + c + e : ℕ) : ℝ) ^ β ≤ g a b c e u)
    (hH_sub : ∀ n : ℕ, N₀ ≤ n → 4 * H n ≤ Nat.log 2 n) :
    ¬ (∀ n : ℕ, N₀ ≤ n →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ H n ∧
        g (multiplicity 2 (compIter j n)) (multiplicity 2 (compIter j n + 1))
          (multiplicity 3 (compIter j n)) (multiplicity 3 (compIter j n + 1))
          (compIter j n % M) * (compIter j n : ℝ) ^ α ≤
        g (multiplicity 2 n) (multiplicity 2 (n + 1))
          (multiplicity 3 n) (multiplicity 3 (n + 1))
          (n % M) * (n : ℝ) ^ α) := by
  let w : ℕ → ℝ := fun n =>
    g (multiplicity 2 n) (multiplicity 2 (n + 1))
      (multiplicity 3 n) (multiplicity 3 (n + 1)) (n % M)
  -- `multiplicity p n ≤ Nat.log 2 n` for `p ≥ 2, n ≥ 1`
  have hmult_le_log : ∀ p n : ℕ, 2 ≤ p → 1 ≤ n → multiplicity p n ≤ Nat.log 2 n := by
    intro p n hp hn
    have hd : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd p n
    have hle : p ^ multiplicity p n ≤ n := Nat.le_of_dvd hn hd
    have h2le : 2 ^ multiplicity p n ≤ n :=
      le_trans (Nat.pow_le_pow_left hp _) hle
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2le
  -- Upper bound `C₀` on `w (3 * 2^(K-1) - 2)` for `K ≥ 4`: valuations are FIXED `(1, 0, 0, 0)`!
  have hM_ne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let Gmax : ℝ := ((Finset.range M).image (fun u => g 1 0 0 0 u)).max' (Finset.image_nonempty.mpr hM_ne)
  let C₀ : ℝ := max Gmax 1
  have hw_ub : ∀ K : ℕ, 4 ≤ K → w (3 * 2 ^ (K - 1) - 2) ≤ C₀ := by
    intro K hK4
    set y := 3 * 2 ^ (K - 1) - 2
    have h2pow : 2 ^ (K - 1) = 4 * 2 ^ (K - 3) := by
      rw [show K - 1 = (K - 3) + 2 by omega, pow_add]; ring
    have hge : 1 ≤ 2 ^ (K - 3) := Nat.one_le_pow _ 2 (by decide)
    have hy_ne : y ≠ 0 := by dsimp only [y]; rw [h2pow]; omega
    have hyp1_ne : y + 1 ≠ 0 := by omega
    have hv2_y : multiplicity 2 y = 1 := by
      have hdiv : 2 ^ 1 ∣ y := ⟨6 * 2 ^ (K - 3) - 1, by dsimp only [y]; rw [h2pow]; omega⟩
      have hndiv : ¬ 2 ^ 2 ∣ y := by dsimp only [y]; rw [h2pow]; omega
      have hge1 := (multiplicity_dvd_iff_le hy_ne).mp hdiv
      have hlt2 : ¬ 2 ≤ multiplicity 2 y := fun h => hndiv ((multiplicity_dvd_iff_le hy_ne).mpr h)
      omega
    have hv2_yp1 : multiplicity 2 (y + 1) = 0 := by
      have hnd : ¬ 2 ^ 1 ∣ y + 1 := by dsimp only [y]; rw [h2pow]; omega
      by_contra hne
      exact hnd ((multiplicity_dvd_iff_le hyp1_ne).mpr (by omega))
    have hv3_y : multiplicity 3 y = 0 := by
      have hnd : ¬ 3 ^ 1 ∣ y := by dsimp only [y]; rw [h2pow]; omega
      by_contra hne
      exact hnd ((multiplicity_dvd_iff_le hy_ne).mpr (by omega))
    have hv3_yp1 : multiplicity 3 (y + 1) = 0 := by
      have hnd : ¬ 3 ^ 1 ∣ y + 1 := by dsimp only [y]; rw [h2pow]; omega
      by_contra hne
      exact hnd ((multiplicity_dvd_iff_le hyp1_ne).mpr (by omega))
    dsimp only [w]; rw [hv2_y, hv2_yp1, hv3_y, hv3_yp1]
    exact le_trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨y % M, Finset.mem_range.mpr (Nat.mod_lt y hM), rfl⟩))
      (le_max_left Gmax 1)
  have hw_lb : ∀ n : ℕ, max N₀ 2 ≤ n → c₀ / (4 ^ β : ℝ) / ((Nat.log 2 n + 2 : ℕ) : ℝ) ^ β ≤ w n := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
    have hlog_p1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
      have hlt : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
        have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by rw [pow_succ']
        have h3 : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
      omega
    have hsum_le : 1 + multiplicity 2 n + multiplicity 2 (n + 1) +
        multiplicity 3 n + multiplicity 3 (n + 1) ≤ 4 * (Nat.log 2 n + 2) := by
      have h1 := hmult_le_log 2 n (by decide) (by omega)
      have h2 := hmult_le_log 2 (n + 1) (by decide) (by omega)
      have h3 := hmult_le_log 3 n (by decide) (by omega)
      have h4 := hmult_le_log 3 (n + 1) (by decide) (by omega)
      omega
    calc c₀ / (4 ^ β : ℝ) / ((Nat.log 2 n + 2 : ℕ) : ℝ) ^ β
        = c₀ / ((4 * (Nat.log 2 n + 2) : ℕ) : ℝ) ^ β := by
          push_cast; rw [mul_pow, div_div]
      _ ≤ c₀ / ((1 + multiplicity 2 n + multiplicity 2 (n + 1) +
            multiplicity 3 n + multiplicity 3 (n + 1) : ℕ) : ℝ) ^ β := by
          apply div_le_div_of_nonneg_left (le_of_lt hc₀) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsum_le) β
      _ ≤ w n := hg_lb _ _ _ _ _
  intro hdesc
  exact no_polynomially_singular_lyapunov_sublog_horizon w H C₀ hα (by positivity : 0 < c₀ / (4 ^ β : ℝ))
    β (max N₀ 2) hw_lb hw_ub
    (fun n hn => hH_sub n (le_trans (le_max_left N₀ 2) hn))
    (fun n hn => hdesc n (le_trans (le_max_left N₀ 2) hn))

end GrandAdelicAndSublogObstructions

/-!
===============================================================================
SECTION 5: MASTER CAPSTONE
===============================================================================
-/

section MasterCapstone

/-- **Phase 25 Pillar 3 Batch 4 Master Capstone**:
packages all five unconditional pure-theory breakthroughs:
1. Unconditional `Φ(n) ∉ ℤ` (`∀ n ≥ 1`) & complete `ℤ`-classification + `5x + 1` product explosion (`[IU3A]`),
2. General odd-`D` `denomShift` global contraction/bijection & complete `ℤ_[2]` 3-basin classification of `3 · Φ(x) ∈ ℤ`,
3. Exact global coupling `8 · (-q.num) ≥ M(n)` with unique equality at `n = 8` (`[IU3B]`), `J(z) ≠ ±z`, & half-shift fixed-point symmetry (`[IU3C]`),
4. Grand bounded-variable-horizon `ℤ_[2] × ℤ_[3]` & general `S`-finite adelic `∏_{i} ℤ_[P i]` singular Lyapunov obstructions,
5. Quantitative `Ω(log_2 n)` stopping-horizon lower bound for inverse-polynomial `(v_2, v_3, mod M)` weights! -/
theorem phi_lattice_three_basin_coupling_and_S_adelic_lyapunov_barriers_master :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, Phi (n : ℤ_[2]) ≠ (k : ℤ_[2])) ∧
    (∀ n : ℤ, (∃ k : ℤ, Phi (n : ℤ_[2]) = (k : ℤ_[2])) ↔ (n = 0 ∨ ∃ t : ℕ, compIterInt t n = -1)) ∧
    ((∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
        ((x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0)) →
        5 * (x * y) < 4 * (fiveXCompStep x * fiveXCompStep y)) ∧
      ((∀ i : Fin 20, ((fiveXCompStep^[i.1]) 1) % 2 ≠ ((fiveXCompStep^[i.1]) 710324) % 2) ∧
        5 ^ 20 * (1 * 710324) < 4 ^ 20 * ((fiveXCompStep^[20]) 1 * (fiveXCompStep^[20]) 710324))) ∧
    (∀ x : ℤ_[2],
      ((∃ m : ℤ, (3 : ℤ_[2]) * Phi x = (m : ℤ_[2])) ↔
        ∃ t : ℕ, (compStep2^[t]) x = 0 ∨ (compStep2^[t]) x = -1 ∨ (compStep2^[t]) x = 1) ∧
      (bitFlipInvolution x ≠ x ∧ bitFlipInvolution x ≠ -x)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ z : ℤ_[2],
      (2 : ℤ_[2]) ^ k ∣ (Phi (z + (2 : ℤ_[2]) ^ (k - 1)) - (z + (2 : ℤ_[2]) ^ (k - 1))) ↔
        (2 : ℤ_[2]) ^ k ∣ (Phi z - z)) ∧
    (∀ (c : ℤ_[2] × ℤ_[3] → ℝ) (D : ℕ) (_ : 1 ≤ D),
      ContinuousAt c (-2, negHalfPadic3) → 0 < c (-2, negHalfPadic3) →
      (∀ s < D, ContinuousAt c (adelic23BHLandingTwo D s, adelic23BHLandingThree s)) →
      (∀ s < D, 0 < c (adelic23BHLandingTwo D s, adelic23BHLandingThree s)) →
      ∀ (α : ℝ), 0 < α → ∀ N₀ : ℕ,
        ¬ (∀ n : ℕ, N₀ ≤ n →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧
            c (((compIter j n : ℕ) : ℤ_[2]), ((compIter j n : ℕ) : ℤ_[3])) * (compIter j n : ℝ) ^ α ≤
              c (((n : ℕ) : ℤ_[2]), ((n : ℕ) : ℤ_[3])) * (n : ℝ) ^ α)) ∧
    (∀ (M : ℕ) (_ : 1 ≤ M) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (H : ℕ → ℕ)
      (α c₀ : ℝ) (_ : 0 < α) (_ : 0 < c₀) (β N₀ : ℕ),
      (∀ a b c e u : ℕ, c₀ / ((1 + a + b + c + e : ℕ) : ℝ) ^ β ≤ g a b c e u) →
      (∀ n : ℕ, N₀ ≤ n → 4 * H n ≤ Nat.log 2 n) →
      ¬ (∀ n : ℕ, N₀ ≤ n →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ H n ∧
          g (multiplicity 2 (compIter j n)) (multiplicity 2 (compIter j n + 1))
            (multiplicity 3 (compIter j n)) (multiplicity 3 (compIter j n + 1))
            (compIter j n % M) * (compIter j n : ℝ) ^ α ≤
          g (multiplicity 2 n) (multiplicity 2 (n + 1))
            (multiplicity 3 n) (multiplicity 3 (n + 1))
            (n % M) * (n : ℝ) ^ α)) := by
  refine ⟨fun _ hn => phi_not_int_of_pos hn,
    phi_int_iff_zero_or_reaches_neg_one,
    fiveX_product_lyapunov_falsification,
    fun x => ⟨(three_mul_phi_int_global_three_basin_classification x).2.2.2.1,
              bitFlipInvolution_no_fixed_or_antifixed_points x⟩,
    fun _ hk => phi_half_shift_fixed_point_symmetry hk,
    fun c D hD hcs hps hcl hpl α hα N₀ =>
      no_singular_adelic_23_lyapunov_bounded_horizon c hD hcs hps hcl hpl hα N₀,
    fun M hM g H α c₀ hα hc₀ β N₀ hg hH =>
      no_inv_poly_v2_v3_periodic_lyapunov_sublog_horizon hM g H hα hc₀ β N₀ hg hH⟩

end MasterCapstone

end PhiLatticeThreeBasinCouplingAndSAdelicLyapunovBarriers

end
