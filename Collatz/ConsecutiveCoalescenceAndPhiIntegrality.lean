module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.Terras
public import Collatz.Density
public import Collatz.TwoAdic
public import Collatz.Coalescence
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.NegativeCollatzMCycles
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact `2`-Adic `Φ`-Integrality Reformulation, Pure-Kernel `CertTrie` Consecutive Coalescence,
# `D`-Power Symbolic Merge Gadgets up to `L = 53`, & the `3x ± 1` vs `5x ± 1` vs `7x ± 1` Dichotomy

This standalone module proves four interconnected unconditional theorems of `2`-adic Collatz
dynamics and consecutive-integer coalescence, using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), pure-kernel evaluation, and zero banned tokens:

1. **Part 1 — Exact `2`-Adic Integrality Reformulation `(0 < n ∧ ReachesOne n) ↔ 3 · Φ(n) ∈ ℤ \ 3ℤ`
   & General Period-`p` Law**:
   - Universal period-`p` characterization (`two_pow_sub_one_mul_Phi_int_iff`): for ALL `n : ℤ` and
     `p ≥ 1`, `(∃ m : ℤ, ((2^p - 1 : ℤ) : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) ↔
     ∃ t : ℕ, compIterInt (t + p) n = compIterInt t n` (certified explicitly for `p = 1, 2, 3, 11`:
     `{0, -1}`, `{1, 2}`, `{-5, -7, -10}`, and `2047 * Phi (-17) = -239`).
   - Exact strict negativity, exponential upper bound `m(n) ≤ -2^(t - 2) - 3 < 0` (`t ≥ 2`),
     `m(n) ≡ -2^t [ZMOD 3]` parity encoding (`3 ∤ m(n)`), and strict injectivity `n ↦ m(n)`.
   - Headline equivalences `pos_reachesOne_iff_three_mul_phi_int_not_dvd` on ALL `ℤ` and
     `collatzConjecture_iff_forall_three_mul_phi_int` on `ℕ⁺`.
2. **Part 2 — Pure-Kernel `CertTrie` Consecutive-Pair & Triple Coalescence Densities**:
   - `IsCoalescingTuple k L r` lift to infinite progressions sharing `ReachesOne`, tail, and
     `totalStoppingTime`; exact `k = 10` `(7, 8)` spurious value-only trap.
   - `inductive CertTrie | coal | skip | branch (l r : CertTrie)` with sound pure-kernel `rfl`
     evaluators certifying exact `c_3^{(2)} = 1/8`, `c_5^{(2)} = 1/4`, `c_{10}^{(2)} = 351/1024 > 1/3`,
     `c_{15}^{(2)} = 12450/32768 > 3/8`, `c_{10}^{(3)} = 100/1024`, and
     `c_{15}^{(3)} = 4516/32768 > 1/8`, plus `lowerNatDensity` transport.
3. **Part 3 — `D`-Power Symbolic Merge Gadgets & Certified Infinite Progressions up to `L = 53`**:
   - Exact `D`-Power Symbolic Merge-Gadget Theorem (`dPower_merge_gadget_lift`) certifying explicit
     infinite arithmetic progressions of `L` consecutive coalescing integers for
     `L ∈ {2, 3, 5, 6, 7, 9, 11, 12, 23, 25, 27, 30, 34, 53}` (culminating in **`L = 53`** via
     `D = 3, K = 107, o = 51` from `[120833..120885]`).
4. **Part 4 — Stark Algebraic Coalescence Dichotomy (`3x ± 1` vs `5x ± 1` vs `7x ± 1`)**:
   - Theorem 1 (`+1 ↔ -1` Reflection Bijection): `coalPairCount a (-1) k = coalPairCount a 1 k`
     for ALL odd `a : ℤ` and ALL `k : ℕ`.
   - Theorem 2 (Exact Mersenne `o = 1` Law): `o = 1` consecutive coalescence for `a x + 1` exists
     IFF `∃ s ≥ 2, a = 2^s - 1` (launching `3x ± 1` at `k = 3` and `7x ± 1` at `k = 4`, blocking `5x ± 1`).
   - Theorem 3 (Complete Elementary `v_2` Obstruction for `5x ± 1`): ZERO `o ∈ {1, 2, 3}`
     consecutive coalescence for ALL `k ≥ 1`, ZERO pairs for `1 ≤ k ≤ 10`, and certified minimum
     `o = 4, k = 11` witness `(909, 910) mod 2048` (reflected `(1138, 1139)` for `5x - 1`).
5. **Part 5 — Master Capstone**: `consecutive_coalescence_and_phi_integrality_master`.
-/

@[expose] public section

open scoped Classical
open TwoAdicBitFlipInvolutionAndLocalization

namespace ConsecutiveCoalescenceAndPhiIntegrality

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
===============================================================================
PART 1: EXACT `2`-ADIC `Φ`-INTEGRALITY REFORMULATION & GENERAL PERIOD-`p` LAW
===============================================================================
-/

section PhiIntegralityAndPeriodicity

/-! ### 1.1 Exact Prefix-Remainder Identity for `shift2` & `Phi` -/

/-- Exact 1-step binary decomposition of any `2`-adic integer under `shift2`:
`2 * shift2 z + (z.appr 1 : ℤ_[2]) = z`. -/
theorem two_mul_shift2_add_appr_one (z : ℤ_[2]) :
    (2 : ℤ_[2]) * shift2 z + (z.appr 1 : ℤ_[2]) = z := by
  by_cases h : (2 : ℤ_[2]) ∣ z
  · have ha : z.appr 1 = 0 := (two_dvd_iff_appr_one z).mp h
    rw [ha, Nat.cast_zero, add_zero, two_mul_shift2_even h]
  · have hlt : z.appr 1 < 2 := by simpa using PadicInt.appr_lt z 1
    have hne : z.appr 1 ≠ 0 := mt (two_dvd_iff_appr_one z).mpr h
    have ha : z.appr 1 = 1 := by omega
    rw [ha, Nat.cast_one]
    have hs := two_mul_shift2_odd h
    linear_combination hs

/-- Helper: existence of an integer prefix `< 2^k` in `2^k * shift2^[k] z + r = z`. -/
private theorem exists_prefix_shift2_iter (k : ℕ) (z : ℤ_[2]) :
    ∃ r : ℕ, r < 2 ^ k ∧ (2 : ℤ_[2]) ^ k * (shift2^[k]) z + (r : ℤ_[2]) = z := by
  induction k generalizing z with
  | zero =>
    exact ⟨0, by norm_num, by simp⟩
  | succ k ih =>
    obtain ⟨r', hr', heq'⟩ := ih (shift2 z)
    refine ⟨z.appr 1 + 2 * r', ?_, ?_⟩
    · have ha : z.appr 1 < 2 := by simpa using PadicInt.appr_lt z 1
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · have h1 := two_mul_shift2_add_appr_one z
      rw [Function.iterate_succ_apply]
      push_cast
      have hpow : (2 : ℤ_[2]) ^ (k + 1) = 2 * (2 : ℤ_[2]) ^ k := by ring
      rw [hpow]
      linear_combination h1 + 2 * heq'

/-- Uniqueness of the remainder `< 2^k`: any `r < 2^k` with `2^k ∣ z - r` equals `z.appr k`. -/
private theorem eq_appr_of_two_pow_dvd {k r : ℕ} {z : ℤ_[2]} (hr : r < 2 ^ k)
    (hdvd : (2 : ℤ_[2]) ^ k ∣ (z - (r : ℤ_[2]))) : r = z.appr k := by
  have hspec := two_dvd_sub_appr z k
  have hdiff : (2 : ℤ_[2]) ^ k ∣ (((z.appr k : ℤ) - (r : ℤ) : ℤ) : ℤ_[2]) := by
    have heq : (((z.appr k : ℤ) - (r : ℤ) : ℤ) : ℤ_[2]) = (z - (r : ℤ_[2])) - (z - (z.appr k : ℤ_[2])) := by
      push_cast; ring
    rw [heq]
    exact dvd_sub hdvd hspec
  have hZ : ((2 : ℤ) ^ k) ∣ ((z.appr k : ℤ) - (r : ℤ)) := by
    have := (PadicInt.pow_p_dvd_int_iff (p := 2) k ((z.appr k : ℤ) - (r : ℤ))).mp (by simpa using hdiff)
    simpa using this
  have halt : z.appr k < 2 ^ k := by simpa using PadicInt.appr_lt z k
  have hrZ : (r : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hr
  have haZ : (z.appr k : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast halt
  obtain ⟨q, hq⟩ := hZ
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℤ) ^ k * q ≤ -((2 : ℤ) ^ k) := by nlinarith
      linarith
    · have : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ k * q := by nlinarith
      linarith
  linarith [show (z.appr k : ℤ) - (r : ℤ) = 0 by rw [hq, hq0, mul_zero]]

/-- Exact `k`-step binary decomposition of any `2`-adic integer under `shift2`:
`(2 : ℤ_[2]) ^ k * (shift2^[k]) z + (z.appr k : ℤ_[2]) = z`. -/
theorem two_pow_mul_shift2_iter (k : ℕ) (z : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k * (shift2^[k]) z + (z.appr k : ℤ_[2]) = z := by
  obtain ⟨r, hr, heq⟩ := exists_prefix_shift2_iter k z
  have hdvd : (2 : ℤ_[2]) ^ k ∣ (z - (r : ℤ_[2])) := ⟨(shift2^[k]) z, by linear_combination -heq⟩
  rw [← eq_appr_of_two_pow_dvd hr hdvd]
  exact heq

/-- `Phi x` has `k`-bit `2`-adic approximation equal to `phiNat x k`. -/
theorem Phi_appr_eq_phiNat (x : ℤ_[2]) (k : ℕ) : (Phi x).appr k = phiNat x k := by
  have hdvd : (2 : ℤ_[2]) ^ k ∣ (Phi x - (phiNat x k : ℤ_[2])) := by
    rw [two_pow_dvd_iff_toZModPow, toZModPow_Phi]
    simp
  exact (eq_appr_of_two_pow_dvd (phiNat_lt x k) hdvd).symm

/-- Exact `k`-step `2`-adic decomposition of `Phi x`:
`(2 : ℤ_[2]) ^ k * Phi ((compStep2^[k]) x) + (phiNat x k : ℤ_[2]) = Phi x`. -/
theorem two_pow_mul_Phi_compStep2_iter (k : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k * Phi ((compStep2^[k]) x) + (phiNat x k : ℤ_[2]) = Phi x := by
  rw [Phi_compStep2_iter, ← Phi_appr_eq_phiNat]
  exact two_pow_mul_shift2_iter k (Phi x)

/-! ### 1.2 General Period-`p` Integrality Theorem (`(2^p - 1) * Φ(n) ∈ ℤ ↔ T^{t+p}(n) = T^t(n)`) -/

/-- Cyclic right bit-rotation on `p`-bit natural numbers `y < 2^p`. -/
def bitRotR (p y : ℕ) : ℕ :=
  if y % 2 = 0 then y / 2 else y / 2 + 2 ^ (p - 1)

private theorem bitRotR_lt {p y : ℕ} (hp : 1 ≤ p) (hy : y < 2 ^ p) : bitRotR p y < 2 ^ p := by
  unfold bitRotR
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  split_ifs <;> omega

private theorem two_mul_bitRotR {p y : ℕ} (hp : 1 ≤ p) :
    2 * bitRotR p y = y + (y % 2) * (2 ^ p - 1) := by
  unfold bitRotR
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
  split_ifs with h
  · rw [h]; omega
  · have h1 : y % 2 = 1 := by omega
    rw [h1]; omega

/-- Exact `k`-step formula for `bitRotR`: for all `k ≤ p` and `y < 2^p`,
`bitRotR p^[k] y = y / 2^k + (y % 2^k) * 2^(p - k)`. -/
private theorem bitRotR_iter_eq {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (hk : k ≤ p) (y : ℕ) (hy : y < 2 ^ p) :
    (bitRotR p)^[k] y = y / 2 ^ k + (y % 2 ^ k) * 2 ^ (p - k) := by
  induction k generalizing y with
  | zero =>
    simp [Nat.mod_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (by omega) (bitRotR p y) (bitRotR_lt hp hy)]
    unfold bitRotR
    have hpow_split : 2 ^ (p - 1) = 2 ^ k * 2 ^ (p - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hsub : p - 1 - k = p - (k + 1) := by omega
    have hpk : 2 ^ (p - k) = 2 * 2 ^ (p - (k + 1)) := by
      have : p - k = (p - (k + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hdiv_div : (y / 2) / 2 ^ k = y / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, hpow_succ]
    have hmod_step : y % 2 ^ (k + 1) = y % 2 + 2 * ((y / 2) % 2 ^ k) := by
      have h1 := Nat.div_add_mod y 2
      have h2 := Nat.div_add_mod (y / 2) (2 ^ k)
      have h3 := Nat.div_add_mod y (2 ^ (k + 1))
      have hlt2 : y % 2 < 2 := Nat.mod_lt y (by norm_num)
      have hltk : (y / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hltm : y % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (by positivity)
      rw [hdiv_div] at h2
      have heq : 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + (y % 2 + 2 * ((y / 2) % 2 ^ k)) =
          2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ (k + 1) := by
        calc 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + (y % 2 + 2 * ((y / 2) % 2 ^ k))
            = 2 * (2 ^ k * (y / 2 ^ (k + 1)) + (y / 2) % 2 ^ k) + y % 2 := by rw [hpow_succ]; ring
          _ = 2 * (y / 2) + y % 2 := by rw [h2]
          _ = y := h1
          _ = 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ (k + 1) := h3.symm
      omega
    split_ifs with h0
    · rw [hdiv_div, hmod_step, h0, zero_add, hpk]; ring
    · have h1 : y % 2 = 1 := by omega
      have hdiv_add : (y / 2 + 2 ^ (p - 1)) / 2 ^ k = (y / 2) / 2 ^ k + 2 ^ (p - (k + 1)) := by
        rw [hpow_split, hsub, Nat.add_mul_div_left _ _ (by positivity)]
      have hmod_add : (y / 2 + 2 ^ (p - 1)) % 2 ^ k = (y / 2) % 2 ^ k := by
        rw [hpow_split, Nat.add_mul_mod_self_left]
      rw [hdiv_add, hmod_add, hdiv_div, hmod_step, h1, hpk]; ring

/-- Every `p`-bit natural number `y < 2^p` is `p`-periodic under `bitRotR p`. -/
private theorem bitRotR_iter_self {p y : ℕ} (hp : 1 ≤ p) (hy : y < 2 ^ p) :
    (bitRotR p)^[p] y = y := by
  rw [bitRotR_iter_eq hp p le_rfl y hy, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  simp

/-- `((2^p - 1 : ℤ) : ℤ_[2]) ≠ 0` for every `p ≥ 1`. -/
private theorem two_pow_sub_one_ne_zero_padic {p : ℕ} (hp : 1 ≤ p) :
    (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) ≠ 0 := by
  intro h
  have h1 : (2 : ℤ) ^ p - 1 = 0 := by exact_mod_cast h
  have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ p := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    exact_mod_cast this
  omega

/-- Auxiliary integer step lifting `shift2` on `m = (2^p - 1) * z ∈ ℤ`. -/
private def shiftMultStep (p : ℕ) (m : ℤ) : ℤ :=
  if m % 2 = 0 then m / 2 else (m - ((2 : ℤ) ^ p - 1)) / 2

private theorem shiftMultStep_spec {p : ℕ} (hp : 1 ≤ p) {z : ℤ_[2]} {m : ℤ}
    (hm : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * z = (m : ℤ_[2])) :
    (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * shift2 z = (shiftMultStep p m : ℤ_[2]) := by
  have hodd_c : ((2 : ℤ) ^ p - 1) % 2 = 1 := by
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ p := dvd_pow_self (2 : ℤ) (by omega)
    obtain ⟨q, hq⟩ := h2
    omega
  have h2m_iff : m % 2 = 0 ↔ (2 : ℤ_[2]) ∣ z := by
    rw [← two_dvd_intCast_iff, ← hm]
    constructor
    · intro hdz
      by_contra hnz
      have hsub := two_dvd_sub_one_of_not_dvd hnz
      have h1 : (2 : ℤ_[2]) ∣ (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) := by
        have heq : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) =
            (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * z - (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * (z - 1) := by ring
        rw [heq]
        exact dvd_sub hdz (dvd_mul_of_dvd_right hsub _)
      have h1Z := (two_dvd_intCast_iff ((2 : ℤ) ^ p - 1)).mp h1
      omega
    · intro hz
      exact dvd_mul_of_dvd_right hz _
  apply mul_left_cancel₀ two_ne_zero_padic
  unfold shiftMultStep
  by_cases h : m % 2 = 0
  · simp only [h, ↓reduceIte]
    have hz : (2 : ℤ_[2]) ∣ z := h2m_iff.mp h
    have hmul : (2 : ℤ_[2]) * ((((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * shift2 z) = (m : ℤ_[2]) := by
      rw [← mul_assoc, mul_comm (2 : ℤ_[2]), mul_assoc, two_mul_shift2_even hz, hm]
    rw [hmul]
    have hZ : (2 : ℤ) * (m / 2) = m := by omega
    exact_mod_cast hZ.symm
  · simp only [h, ↓reduceIte]
    have hnz : ¬ (2 : ℤ_[2]) ∣ z := fun hz => h (h2m_iff.mpr hz)
    have hmul : (2 : ℤ_[2]) * ((((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * shift2 z) =
        ((m - ((2 : ℤ) ^ p - 1) : ℤ) : ℤ_[2]) := by
      rw [← mul_assoc, mul_comm (2 : ℤ_[2]), mul_assoc, two_mul_shift2_odd hnz]
      push_cast at hm ⊢
      linear_combination hm
    rw [hmul]
    have hZ : (2 : ℤ) * ((m - ((2 : ℤ) ^ p - 1)) / 2) = m - ((2 : ℤ) ^ p - 1) := by omega
    exact_mod_cast hZ.symm

private theorem shiftMultStep_iter_spec {p : ℕ} (hp : 1 ≤ p) (t : ℕ) {z : ℤ_[2]} {m : ℤ}
    (hm : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * z = (m : ℤ_[2])) :
    (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * (shift2^[t]) z = ((shiftMultStep p)^[t] m : ℤ_[2]) := by
  induction t generalizing z m with
  | zero => simpa using hm
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (shiftMultStep_spec hp hm)

/-- Inside the invariant interval `[-(2^p - 1), 0]`, `shiftMultStep p` is literally `-bitRotR p (-m)`. -/
private theorem shiftMultStep_eq_neg_bitRotR {p y : ℕ} (hp : 1 ≤ p) :
    shiftMultStep p (-(y : ℤ)) = -(bitRotR p y : ℤ) := by
  unfold shiftMultStep
  have h2 := two_mul_bitRotR (p := p) (y := y) hp
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
  by_cases h : y % 2 = 0
  · have hZ : (-(y : ℤ)) % 2 = 0 := by omega
    simp only [hZ, ↓reduceIte]
    have : 2 * bitRotR p y = y := by rw [h, zero_mul, add_zero] at h2; exact h2
    omega
  · have h1 : y % 2 = 1 := by omega
    have hZ : ¬ (-(y : ℤ)) % 2 = 0 := by omega
    simp only [hZ, ↓reduceIte]
    have : 2 * bitRotR p y = y + (2 ^ p - 1) := by rw [h1, one_mul] at h2; exact h2
    have hZ2 : (2 : ℤ) * (bitRotR p y : ℤ) = (y : ℤ) + ((2 : ℤ) ^ p - 1) := by
      have : (2 : ℤ) * (bitRotR p y : ℤ) = (y : ℤ) + ((2 ^ p - 1 : ℕ) : ℤ) := by exact_mod_cast this
      rw [Nat.cast_sub hpos] at this
      simpa using this
    omega

private theorem shiftMultStep_iter_eq_neg_bitRotR {p : ℕ} (hp : 1 ≤ p) (k y : ℕ) :
    (shiftMultStep p)^[k] (-(y : ℤ)) = -(((bitRotR p)^[k] y : ℕ) : ℤ) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shiftMultStep_eq_neg_bitRotR hp, ih]

/-- Every integer `m : ℤ` enters `[-(2^p - 1), 0]` under `shiftMultStep p`, hence becomes `p`-periodic. -/
private theorem shiftMultStep_eventually_periodic {p : ℕ} (hp : 1 ≤ p) (m : ℤ) :
    ∃ t : ℕ, (shiftMultStep p)^[t + p] m = (shiftMultStep p)^[t] m := by
  suffices hband : ∀ m : ℤ, ∃ t : ℕ, -((2 : ℤ) ^ p - 1) ≤ (shiftMultStep p)^[t] m ∧
      (shiftMultStep p)^[t] m ≤ 0 by
    obtain ⟨t, hlo, hhi⟩ := hband m
    refine ⟨t, ?_⟩
    set w := (shiftMultStep p)^[t] m
    have hy_eq : w = -((-w).toNat : ℤ) := by omega
    have hy_lt : (-w).toNat < 2 ^ p := by
      have hle : -w ≤ (2 : ℤ) ^ p - 1 := by omega
      have : ((-w).toNat : ℤ) < (2 : ℤ) ^ p := by omega
      exact_mod_cast this
    rw [add_comm t p, Function.iterate_add_apply]
    change (shiftMultStep p)^[p] w = w
    rw [hy_eq, shiftMultStep_iter_eq_neg_bitRotR hp p (-w).toNat, bitRotR_iter_self hp hy_lt]
  intro m0
  -- Measure distance outside `[-(2^p - 1), 0]`
  have hdist : ∀ d : ℕ, ∀ m : ℤ,
      (if 0 < m then m.toNat else if m < -((2 : ℤ) ^ p - 1) then (-((2 : ℤ) ^ p - 1) - m).toNat else 0) ≤ d →
      ∃ t : ℕ, -((2 : ℤ) ^ p - 1) ≤ (shiftMultStep p)^[t] m ∧ (shiftMultStep p)^[t] m ≤ 0 := by
    intro d
    induction d with
    | zero =>
      intro m hm
      refine ⟨0, ?_, ?_⟩ <;> simp only [Function.iterate_zero, id_eq]
      · by_contra hlt
        push Not at hlt
        have hpos : ¬ (0 < m) := by
          have : (2 : ℤ) ≤ (2 : ℤ) ^ p := by
            have : 2 ≤ 2 ^ p := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
            exact_mod_cast this
          omega
        simp only [hpos, ↓reduceIte, hlt] at hm
        omega
      · by_contra hgt
        push Not at hgt
        simp only [hgt, ↓reduceIte] at hm
        omega
    | succ d ih =>
      intro m hm
      have h2p : (2 : ℤ) ≤ (2 : ℤ) ^ p := by
        have : 2 ≤ 2 ^ p := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
        exact_mod_cast this
      have h2p_even : ((2 : ℤ) ^ p) % 2 = 0 := by
        obtain ⟨q, hq⟩ := dvd_pow_self (2 : ℤ) (by omega : p ≠ 0)
        omega
      by_cases hgt : 0 < m
      · simp only [hgt, ↓reduceIte] at hm
        obtain ⟨t, h1, h2⟩ := ih (shiftMultStep p m) (by
          unfold shiftMultStep
          split_ifs <;> omega)
        exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using h1,
          by simpa [Function.iterate_succ_apply] using h2⟩
      · by_cases hlt : m < -((2 : ℤ) ^ p - 1)
        · simp only [hgt, ↓reduceIte, hlt] at hm
          obtain ⟨t, h1, h2⟩ := ih (shiftMultStep p m) (by
            unfold shiftMultStep
            split_ifs <;> omega)
          exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using h1,
            by simpa [Function.iterate_succ_apply] using h2⟩
        · exact ⟨0, by simp; omega, by simp; omega⟩
  exact hdist _ m0 le_rfl

/-- **Exact `2`-Adic Shift Periodicity Characterization**:
for ALL `z : ℤ_[2]` and `p ≥ 1`, `(2^p - 1) * z ∈ ℤ` iff `z` is eventually `p`-periodic under `shift2`. -/
theorem shift2_eventuallyPeriodic_iff_int_mul {p : ℕ} (hp : 1 ≤ p) (z : ℤ_[2]) :
    (∃ m : ℤ, (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * z = (m : ℤ_[2])) ↔
      ∃ t : ℕ, (shift2^[t + p]) z = (shift2^[t]) z := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨t, ht⟩ := shiftMultStep_eventually_periodic hp m
    refine ⟨t, ?_⟩
    have h1 := shiftMultStep_iter_spec hp (t + p) hm
    have h2 := shiftMultStep_iter_spec hp t hm
    rw [ht] at h1
    exact mul_left_cancel₀ (two_pow_sub_one_ne_zero_padic hp) (h1.trans h2.symm)
  · rintro ⟨t, ht⟩
    set w := (shift2^[t]) z
    have hwp : (shift2^[p]) w = w := by
      dsimp only [w]
      rw [← Function.iterate_add_apply, add_comm p t, ht]
    have hdec_w := two_pow_mul_shift2_iter p w
    rw [hwp] at hdec_w
    have hw_mul : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * w = -((w.appr p : ℤ) : ℤ_[2]) := by
      push_cast
      linear_combination hdec_w
    have hdec_z := two_pow_mul_shift2_iter t z
    refine ⟨((2 : ℤ) ^ p - 1) * (z.appr t : ℤ) - (2 : ℤ) ^ t * (w.appr p : ℤ), ?_⟩
    have hsub : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * z =
        (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * ((2 : ℤ_[2]) ^ t * w + (z.appr t : ℤ_[2])) := by
      rw [hdec_z]
    rw [hsub]
    push_cast at hw_mul ⊢
    linear_combination (2 : ℤ_[2]) ^ t * hw_mul

/-- **General Period-`p` `2`-Adic Integrality Theorem (`[CE2]`)**:
for ALL integers `n : ℤ` and ALL `p ≥ 1`,
`(2^p - 1) * Φ(n) ∈ ℤ` iff the integer compressed Collatz orbit of `n` is eventually `p`-periodic! -/
theorem two_pow_sub_one_mul_Phi_int_iff {p : ℕ} (hp : 1 ≤ p) (n : ℤ) :
    (∃ m : ℤ, (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) ↔
      ∃ t : ℕ, compIterInt (t + p) n = compIterInt t n := by
  rw [shift2_eventuallyPeriodic_iff_int_mul hp (Phi (n : ℤ_[2]))]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← Phi_compStep2_iter, ← Phi_compStep2_iter, compStep2_iter_intCast, compStep2_iter_intCast] at ht
    have hpadic : (compIterInt (t + p) n : ℤ_[2]) = (compIterInt t n : ℤ_[2]) := Phi_bijective.1 ht
    exact_mod_cast hpadic
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← Phi_compStep2_iter, ← Phi_compStep2_iter, compStep2_iter_intCast, compStep2_iter_intCast, ht]

/-- Exact `p`-periodic formula: if `compIterInt p n = n`, then
`(2^p - 1) * Phi n = -(phiNat n p)`. -/
theorem two_pow_sub_one_mul_Phi_of_periodic {p : ℕ} {n : ℤ} (hper : compIterInt p n = n) :
    (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * Phi (n : ℤ_[2]) = -((phiNat (n : ℤ_[2]) p : ℤ) : ℤ_[2]) := by
  have hdec := two_pow_mul_Phi_compStep2_iter p (n : ℤ_[2])
  rw [compStep2_iter_intCast, hper] at hdec
  push_cast
  linear_combination hdec

/-- Certified `p = 1` integrality on `{0, -1}`: `Phi 0 = 0` and `Phi (-1) = -1`. -/
theorem Phi_zero_and_neg_one :
    Phi (0 : ℤ_[2]) = 0 ∧ Phi (-1 : ℤ_[2]) = -1 := by
  have h0 : compIterInt 1 0 = 0 := by decide
  have hm1 : compIterInt 1 (-1) = -1 := by decide
  have h0' := two_pow_sub_one_mul_Phi_of_periodic h0
  have hm1' := two_pow_sub_one_mul_Phi_of_periodic hm1
  have hb0 : phiNat (0 : ℤ_[2]) 1 = 0 := by
    unfold phiNat collatzBit2
    simp
  have hbm1 : phiNat (-1 : ℤ_[2]) 1 = 1 := by
    have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := by
      have := two_dvd_intCast_iff (-1)
      simpa using this
    unfold phiNat collatzBit2
    simp [hodd]
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_one] at h0' hm1'
  rw [hb0] at h0'
  rw [hbm1] at hm1'
  constructor
  · simpa using h0'
  · simpa using hm1'

/-- Certified `p = 2, 3, 11` integrality on the known integer Collatz cycles
`{1, 2}`, `{-5, -7, -10}`, and `{-17, …, -34}` (`2047 * Phi (-17) = -239`). -/
theorem Phi_known_cycles_certified :
    (3 : ℤ_[2]) * Phi (1 : ℤ_[2]) = -1 ∧
    (3 : ℤ_[2]) * Phi (2 : ℤ_[2]) = -2 ∧
    (7 : ℤ_[2]) * Phi (-5 : ℤ_[2]) = -3 ∧
    (7 : ℤ_[2]) * Phi (-7 : ℤ_[2]) = -5 ∧
    (7 : ℤ_[2]) * Phi (-10 : ℤ_[2]) = -6 ∧
    (2047 : ℤ_[2]) * Phi (-17 : ℤ_[2]) = -239 := by
  have hbit : ∀ (x : ℤ) (j : ℕ), collatzBit2 (x : ℤ_[2]) j = if compIterInt j x % 2 = 0 then 0 else 1 := by
    intro x j
    unfold collatzBit2
    rw [compStep2_iter_intCast, two_dvd_intCast_iff]
    by_cases hc : compIterInt j x % 2 = 0 <;> simp [hc]
  have hphi_eq : ∀ (x : ℤ) (k : ℕ),
      phiNat (x : ℤ_[2]) k = ∑ j ∈ Finset.range k, (if compIterInt j x % 2 = 0 then 0 else 1) * 2 ^ j := by
    intro x k
    unfold phiNat
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbit]
  refine ⟨three_mul_Phi_one, ?_, ?_, ?_, ?_, ?_⟩
  · have hper : compIterInt 2 2 = 2 := by decide
    have h := two_pow_sub_one_mul_Phi_of_periodic hper
    rw [hphi_eq] at h
    have hval : (∑ j ∈ Finset.range 2, (if compIterInt j 2 % 2 = 0 then 0 else 1) * 2 ^ j) = 2 := by decide
    rw [hval] at h
    simpa using h
  · have hper : compIterInt 3 (-5) = -5 := by decide
    have h := two_pow_sub_one_mul_Phi_of_periodic hper
    rw [hphi_eq] at h
    have hval : (∑ j ∈ Finset.range 3, (if compIterInt j (-5) % 2 = 0 then 0 else 1) * 2 ^ j) = 3 := by decide
    rw [hval] at h
    simpa using h
  · have hper : compIterInt 3 (-7) = -7 := by decide
    have h := two_pow_sub_one_mul_Phi_of_periodic hper
    rw [hphi_eq] at h
    have hval : (∑ j ∈ Finset.range 3, (if compIterInt j (-7) % 2 = 0 then 0 else 1) * 2 ^ j) = 5 := by decide
    rw [hval] at h
    simpa using h
  · have hper : compIterInt 3 (-10) = -10 := by decide
    have h := two_pow_sub_one_mul_Phi_of_periodic hper
    rw [hphi_eq] at h
    have hval : (∑ j ∈ Finset.range 3, (if compIterInt j (-10) % 2 = 0 then 0 else 1) * 2 ^ j) = 6 := by decide
    rw [hval] at h
    simpa using h
  · have hper : compIterInt 11 (-17) = -17 := by decide
    have h := two_pow_sub_one_mul_Phi_of_periodic hper
    rw [hphi_eq] at h
    have hval : (∑ j ∈ Finset.range 11, (if compIterInt j (-17) % 2 = 0 then 0 else 1) * 2 ^ j) = 239 := by decide
    rw [hval] at h
    simpa using h

/-! ### 1.3 Strict Negativity, `mod 3` Parity Law, Injectivity, & Headline Collatz Equivalences -/

/-- Exact classification of all `2`-periodic integer points of `compStepInt`:
`compIterInt 2 x = x ↔ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2`. -/
theorem compIterInt_two_eq_self_iff (x : ℤ) :
    compIterInt 2 x = x ↔ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
  constructor
  · intro h
    simp only [compIterInt, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h
    unfold compStepInt at h
    by_cases h1 : x % 2 = 0
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (x / 2) % 2 = 0 <;> simp only [h2, ↓reduceIte] at h <;> omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : ((3 * x + 1) / 2) % 2 = 0 <;> simp only [h2, ↓reduceIte] at h <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private theorem compIterInt_pos_of_pos {n : ℤ} (hn : 0 < n) (t : ℕ) : 0 < compIterInt t n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih =>
    rw [compIterInt_succ]
    apply ih
    unfold compStepInt
    split_ifs <;> omega

private theorem compIterInt_nonpos_of_nonpos {n : ℤ} (hn : n ≤ 0) (t : ℕ) : compIterInt t n ≤ 0 := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih =>
    rw [compIterInt_succ]
    apply ih
    unfold compStepInt
    split_ifs <;> omega

private theorem compIterInt_natCast (k n : ℕ) : compIterInt k (n : ℤ) = (compIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterInt_succ, compIter_succ]
    have h1 : compStepInt (n : ℤ) = (compStep n : ℤ) := by
      unfold compStepInt compStep
      by_cases h : n % 2 = 0
      · have hZ : (n : ℤ) % 2 = 0 := by omega
        simp only [h, hZ, ↓reduceIte]
        omega
      · have hZ : ¬ ((n : ℤ) % 2 = 0) := by omega
        simp only [h, hZ, ↓reduceIte]
        omega
    rw [h1, ih]

/-- **3-Line Unconditional Exact Formula, Strict Negativity, & `mod 3` Law**:
For EVERY `n : ℕ` with `0 < n` and `ReachesOne n`, letting `t` be the minimal index with
`compIter t n = 1`, `m := 3 * phiNat (n : ℤ_[2]) t - 2^t` satisfies:
1. `(3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])`,
2. `m < 0`, and for `t ≥ 2`, `m ≤ -(2 ^ (t - 2) : ℤ) - 3`,
3. `m ≡ -((2 : ℤ) ^ t) [ZMOD 3]` (hence `¬ (3 : ℤ) ∣ m`, and `m mod 3` encodes `t mod 2`!). -/
theorem three_mul_Phi_of_reachesOne {n : ℕ} (hn : 0 < n) (hreach : ReachesOne n) :
    let hcomp : ∃ k : ℕ, compIter k n = 1 := (reachesOne_iff_compReachesOne hn).mp hreach
    let t : ℕ := Nat.find hcomp
    let m : ℤ := 3 * (phiNat (n : ℤ_[2]) t : ℤ) - (2 : ℤ) ^ t
    (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) ∧
    m < 0 ∧
    (2 ≤ t → m ≤ -((2 : ℤ) ^ (t - 2)) - 3) ∧
    m ≡ -((2 : ℤ) ^ t) [ZMOD 3] ∧
    ¬ (3 : ℤ) ∣ m := by
  intro hcomp t m
  have ht_eq : compIter t n = 1 := Nat.find_spec hcomp
  have ht_min : ∀ j < t, compIter j n ≠ 1 := fun j hj => Nat.find_min hcomp hj
  -- 1. Exact formula `3 * Phi n = 3 * R - 2^t`
  have h3phi : (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) := by
    have hdec := two_pow_mul_Phi_compStep2_iter t (n : ℤ_[2])
    rw [compStep2_iter_natCast, ht_eq, Nat.cast_one] at hdec
    dsimp only [m]
    push_cast
    linear_combination -3 * hdec + (2 : ℤ_[2]) ^ t * three_mul_Phi_one
  -- 2. Strict negativity & exponential upper bound for t ≥ 2
  have hbound : 2 ≤ t → m ≤ -((2 : ℤ) ^ (t - 2)) - 3 := by
    intro ht2
    have hprev1_ne : compIter (t - 1) n ≠ 1 := ht_min (t - 1) (by omega)
    have hprev1_step : compStep (compIter (t - 1) n) = 1 := by
      have : t = (t - 1) + 1 := by omega
      rw [this, compIter_succ'] at ht_eq
      exact ht_eq
    have hprev1_eq : compIter (t - 1) n = 2 := by
      unfold compStep at hprev1_step
      split_ifs at hprev1_step <;> omega
    have hprev2_ne : compIter (t - 2) n ≠ 1 := ht_min (t - 2) (by omega)
    have hprev2_step : compStep (compIter (t - 2) n) = 2 := by
      have : t - 1 = (t - 2) + 1 := by omega
      rw [this, compIter_succ'] at hprev1_eq
      exact hprev1_eq
    have hprev2_eq : compIter (t - 2) n = 4 := by
      unfold compStep at hprev2_step
      split_ifs at hprev2_step <;> omega
    have hbit_even : ∀ j : ℕ, compIter j n % 2 = 0 → collatzBit2 (n : ℤ_[2]) j = 0 := by
      intro j hj
      unfold collatzBit2
      rw [compStep2_iter_natCast, two_dvd_natCast_iff]
      simp [hj]
    have hb1 : collatzBit2 (n : ℤ_[2]) (t - 1) = 0 := hbit_even (t - 1) (by rw [hprev1_eq])
    have hb2 : collatzBit2 (n : ℤ_[2]) (t - 2) = 0 := hbit_even (t - 2) (by rw [hprev2_eq])
    have hphi_eq : phiNat (n : ℤ_[2]) t = phiNat (n : ℤ_[2]) (t - 2) := by
      unfold phiNat
      have ht_split : t = (t - 2) + 2 := by omega
      conv_lhs => rw [ht_split]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (t - 2) + 1 = t - 1 := by omega
      rw [h1, hb1, hb2]
      simp
    have hlt : phiNat (n : ℤ_[2]) t < 2 ^ (t - 2) := by
      rw [hphi_eq]; exact phiNat_lt (n : ℤ_[2]) (t - 2)
    have h2t : (2 : ℤ) ^ t = 4 * (2 : ℤ) ^ (t - 2) := by
      have : t = (t - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hle : (phiNat (n : ℤ_[2]) t : ℤ) ≤ (2 : ℤ) ^ (t - 2) - 1 := by
      have : (phiNat (n : ℤ_[2]) t : ℤ) < (2 : ℤ) ^ (t - 2) := by exact_mod_cast hlt
      omega
    dsimp only [m]
    linarith
  have hneg : m < 0 := by
    by_cases ht2 : 2 ≤ t
    · have := hbound ht2
      have : (1 : ℤ) ≤ (2 : ℤ) ^ (t - 2) := by exact_mod_cast Nat.one_le_pow (t - 2) 2 (by norm_num)
      linarith
    · rcases (by omega : t = 0 ∨ t = 1) with ht0 | ht1
      · dsimp only [m, phiNat]
        rw [ht0]; simp
      · have hne1 : n ≠ 1 := by
          have := ht_min 0 (by omega)
          simpa using this
        have hstep : compStep n = 1 := by
          rw [ht1] at ht_eq
          simpa [compIter] using ht_eq
        have hn2 : n = 2 := by unfold compStep at hstep; split_ifs at hstep <;> omega
        have hb0 : collatzBit2 (n : ℤ_[2]) 0 = 0 := by
          unfold collatzBit2; rw [hn2]; simp
        dsimp only [m, phiNat]
        rw [ht1]
        simp [hb0]
  -- 3. Mod 3 law & non-divisibility by 3
  have hmod3 : m ≡ -((2 : ℤ) ^ t) [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(phiNat (n : ℤ_[2]) t : ℤ), ?_⟩
    dsimp only [m]; ring
  have hndvd : ¬ (3 : ℤ) ∣ m := by
    intro h3m
    have h3pow : (3 : ℤ) ∣ (2 : ℤ) ^ t := by
      obtain ⟨k, hk⟩ := h3m
      have : (2 : ℤ) ^ t = 3 * ((phiNat (n : ℤ_[2]) t : ℤ) - k) := by dsimp only [m] at hk; linarith
      exact ⟨_, this⟩
    have h3nat : 3 ∣ 2 ^ t := Int.ofNat_dvd.mp (by simpa using h3pow)
    have hcop : Nat.Coprime 3 (2 ^ t) := Nat.Coprime.pow_right t (by decide)
    have := Nat.Coprime.eq_one_of_dvd hcop h3nat
    omega
  exact ⟨h3phi, hneg, hbound, hmod3, hndvd⟩

/-- Strict injectivity of `n ↦ 3 * Φ(n)` on `ℤ`: equal integer multiples force equal inputs. -/
theorem three_mul_Phi_injective {n₁ n₂ : ℤ} {m : ℤ}
    (h₁ : (3 : ℤ_[2]) * Phi (n₁ : ℤ_[2]) = (m : ℤ_[2]))
    (h₂ : (3 : ℤ_[2]) * Phi (n₂ : ℤ_[2]) = (m : ℤ_[2])) : n₁ = n₂ := by
  have hphi : Phi (n₁ : ℤ_[2]) = Phi (n₂ : ℤ_[2]) :=
    isUnit_three_padic.mul_left_cancel (h₁.trans h₂.symm)
  have hcast : (n₁ : ℤ_[2]) = (n₂ : ℤ_[2]) := Phi_bijective.1 hphi
  exact_mod_cast hcast

/-- For every non-positive integer `n ≤ 0`, if `3 * Φ(n) = m ∈ ℤ`, then `3 ∣ m`
(since any `2`-periodic point in `ℤ_{≤ 0}` lies in `{0, -1}`, which is `1`-periodic!). -/
theorem three_dvd_of_nonpos_three_mul_Phi {n m : ℤ} (hn : n ≤ 0)
    (hm : (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) : (3 : ℤ) ∣ m := by
  have hper2 : ∃ t : ℕ, compIterInt (t + 2) n = compIterInt t n :=
    (two_pow_sub_one_mul_Phi_int_iff (p := 2) (by norm_num) n).mp ⟨m, by simpa using hm⟩
  obtain ⟨t, ht⟩ := hper2
  have h2x : compIterInt 2 (compIterInt t n) = compIterInt t n := by
    rw [← compIterInt_add, add_comm 2 t, ht]
  have hcases := (compIterInt_two_eq_self_iff (compIterInt t n)).mp h2x
  have hle0 := compIterInt_nonpos_of_nonpos hn t
  have hper1 : compIterInt (t + 1) n = compIterInt t n := by
    rw [add_comm t 1, compIterInt_add]
    rcases hcases with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · omega
    · omega
  obtain ⟨k, hk⟩ := (two_pow_sub_one_mul_Phi_int_iff (p := 1) le_rfl n).mpr ⟨t, hper1⟩
  have hk' : Phi (n : ℤ_[2]) = (k : ℤ_[2]) := by simpa using hk
  rw [hk'] at hm
  have h3k : (3 * k : ℤ) = m := by exact_mod_cast hm
  exact ⟨k, h3k.symm⟩

/-- **Headline Equivalence 1 (`[CE2]`, ALL `n : ℤ`)**:
`(0 < n ∧ ReachesOne n.toNat) ↔ ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) ∧ ¬ (3 : ℤ) ∣ m`! -/
theorem pos_reachesOne_iff_three_mul_phi_int_not_dvd (n : ℤ) :
    (0 < n ∧ ReachesOne n.toNat) ↔
      ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) ∧ ¬ (3 : ℤ) ∣ m := by
  constructor
  · rintro ⟨hn, hreach⟩
    have hn_nat : 0 < n.toNat := by omega
    have hcast : ((n.toNat : ℕ) : ℤ_[2]) = (n : ℤ_[2]) := by
      have : (n.toNat : ℤ) = n := by omega
      exact_mod_cast this
    have hspec := three_mul_Phi_of_reachesOne hn_nat hreach
    refine ⟨_, ?_, hspec.2.2.2.2⟩
    simpa [hcast] using hspec.1
  · rintro ⟨m, hm, hndvd⟩
    have hn_pos : 0 < n := by
      by_contra hle
      push Not at hle
      exact hndvd (three_dvd_of_nonpos_three_mul_Phi hle hm)
    refine ⟨hn_pos, ?_⟩
    obtain ⟨t, ht⟩ := (two_pow_sub_one_mul_Phi_int_iff (p := 2) (by norm_num) n).mp ⟨m, by simpa using hm⟩
    have h2x : compIterInt 2 (compIterInt t n) = compIterInt t n := by
      rw [← compIterInt_add, add_comm 2 t, ht]
    have hcases := (compIterInt_two_eq_self_iff (compIterInt t n)).mp h2x
    have hpos_t := compIterInt_pos_of_pos hn_pos t
    have hcast_n : (n.toNat : ℤ) = n := by omega
    rw [reachesOne_iff_compReachesOne (by omega)]
    rcases hcases with h | h | h | h
    · omega
    · omega
    · refine ⟨t, ?_⟩
      rw [← hcast_n, compIterInt_natCast] at h
      exact_mod_cast h
    · refine ⟨t + 1, ?_⟩
      have h1 : compIterInt (t + 1) n = 1 := by
        rw [compIterInt_succ', h]; decide
      rw [← hcast_n, compIterInt_natCast] at h1
      exact_mod_cast h1

/-- **Headline Equivalence 2 (`[CE2]`)**:
`CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])`! -/
theorem collatzConjecture_iff_forall_three_mul_phi_int :
    CollatzConjecture ↔
      ∀ n : ℕ, 0 < n → ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) := by
  constructor
  · intro hC n hn
    have hspec := three_mul_Phi_of_reachesOne hn (hC n hn)
    exact ⟨_, hspec.1⟩
  · intro hPhi n hn
    obtain ⟨m, hm⟩ := hPhi n hn
    have hm' : (3 : ℤ_[2]) * Phi ((n : ℤ) : ℤ_[2]) = (m : ℤ_[2]) := by simpa using hm
    obtain ⟨t, ht⟩ := (two_pow_sub_one_mul_Phi_int_iff (p := 2) (by norm_num) (n : ℤ)).mp ⟨m, by simpa using hm'⟩
    have h2x : compIterInt 2 (compIterInt t (n : ℤ)) = compIterInt t (n : ℤ) := by
      rw [← compIterInt_add, add_comm 2 t, ht]
    have hcases := (compIterInt_two_eq_self_iff _).mp h2x
    have hpos_t := compIterInt_pos_of_pos (by omega : (0 : ℤ) < (n : ℤ)) t
    rw [reachesOne_iff_compReachesOne hn]
    rcases hcases with h | h | h | h
    · omega
    · omega
    · rw [compIterInt_natCast] at h
      exact ⟨t, by exact_mod_cast h⟩
    · have h1 : compIterInt (t + 1) (n : ℤ) = 1 := by rw [compIterInt_succ', h]; decide
      rw [compIterInt_natCast] at h1
      exact ⟨t + 1, by exact_mod_cast h1⟩

/-- Certified small values of `m(n) = 3 * Φ(n)` for `n = 1, 2, 3, 4, 5` (including `m(5) = -13`). -/
theorem three_mul_Phi_small :
    (3 : ℤ_[2]) * Phi (1 : ℤ_[2]) = (-1 : ℤ) ∧
    (3 : ℤ_[2]) * Phi (2 : ℤ_[2]) = (-2 : ℤ) ∧
    (3 : ℤ_[2]) * Phi (3 : ℤ_[2]) = (-23 : ℤ) ∧
    (3 : ℤ_[2]) * Phi (4 : ℤ_[2]) = (-4 : ℤ) ∧
    (3 : ℤ_[2]) * Phi (5 : ℤ_[2]) = (-13 : ℤ) := by
  have hstep : ∀ (n t : ℕ), compIter t n = 1 →
      (3 : ℤ_[2]) * Phi (n : ℤ_[2]) =
        ((3 * (∑ j ∈ Finset.range t, (if compIter j n % 2 = 0 then 0 else 1) * 2 ^ j : ℕ) - (2 : ℤ) ^ t : ℤ) : ℤ_[2]) := by
    intro n t ht
    have hdec := two_pow_mul_Phi_compStep2_iter t (n : ℤ_[2])
    rw [compStep2_iter_natCast, ht, Nat.cast_one] at hdec
    have hphi : phiNat (n : ℤ_[2]) t =
        ∑ j ∈ Finset.range t, (if compIter j n % 2 = 0 then 0 else 1) * 2 ^ j := by
      unfold phiNat
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold collatzBit2
      rw [compStep2_iter_natCast, two_dvd_natCast_iff]
      by_cases hc : compIter j n % 2 = 0 <;> simp [hc]
    rw [hphi] at hdec
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]
    linear_combination -3 * hdec + (2 : ℤ_[2]) ^ t * three_mul_Phi_one
  refine ⟨three_mul_Phi_one, ?_, ?_, ?_, ?_⟩
  · have h := hstep 2 1 (by decide)
    have hv : (3 * (∑ j ∈ Finset.range 1, (if compIter j 2 % 2 = 0 then 0 else 1) * 2 ^ j : ℕ) - (2 : ℤ) ^ 1 : ℤ) = -2 := by decide
    rw [hv] at h; simpa using h
  · have h := hstep 3 5 (by decide)
    have hv : (3 * (∑ j ∈ Finset.range 5, (if compIter j 3 % 2 = 0 then 0 else 1) * 2 ^ j : ℕ) - (2 : ℤ) ^ 5 : ℤ) = -23 := by decide
    rw [hv] at h; simpa using h
  · have h := hstep 4 2 (by decide)
    have hv : (3 * (∑ j ∈ Finset.range 2, (if compIter j 4 % 2 = 0 then 0 else 1) * 2 ^ j : ℕ) - (2 : ℤ) ^ 2 : ℤ) = -4 := by decide
    rw [hv] at h; simpa using h
  · have h := hstep 5 4 (by decide)
    have hv : (3 * (∑ j ∈ Finset.range 4, (if compIter j 5 % 2 = 0 then 0 else 1) * 2 ^ j : ℕ) - (2 : ℤ) ^ 4 : ℤ) = -13 := by decide
    rw [hv] at h; simpa using h

end PhiIntegralityAndPeriodicity

/-!
===============================================================================
PART 2: PURE-KERNEL `CertTrie` CONSECUTIVE-PAIR & TRIPLE COALESCENCE DENSITIES
===============================================================================
-/

section CertTrieCoalescenceDensity

/-! ### 2.1 `IsCoalescingTuple`, Infinite Progression Lift, & Spurious `(7, 8)` Trap -/

/-- `L` consecutive integers `r, r + 1, …, r + L - 1` strictly coalesce in `k` compressed steps
with equal odd-step count `compOddCount k` AND equal value `compIter k`. -/
def IsCoalescingTuple (k L r : ℕ) : Prop :=
  ∀ j < L, compOddCount k (r + j) = compOddCount k r ∧ compIter k (r + j) = compIter k r

/-- Exact count of residues `r ∈ {0, …, 2^k - 1}` such that `(r, …, r + L - 1)` is a
strict equal-`o_k` coalescing `L`-tuple in `k` compressed steps. -/
noncomputable def coalTupleCount (k L : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (IsCoalescingTuple k L)).card

/-- Helper: step identity `compOddCount (k + 1) n = compOddCount k n + (if compIter k n % 2 = 0 then 0 else 1)`. -/
private theorem compOddCount_succ_right (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + if compIter k n % 2 = 0 then 0 else 1 := by
  have h := compOddCount_add_right k 1 n
  simpa [compOddCount] using h

/-- Monotonicity of strict equal-`o_k` tuple coalescence: if `(r, …, r + L - 1)` strictly coalesces
in `k` steps, it strictly coalesces in EVERY `k' ≥ k` steps! -/
theorem isCoalescingTuple_mono {k k' L r : ℕ} (hkk' : k ≤ k') (h : IsCoalescingTuple k L r) :
    IsCoalescingTuple k' L r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction d with
  | zero => simpa using h
  | succ d ih =>
    intro j hj
    have ⟨ho, hv⟩ := ih j hj
    rw [show k + (d + 1) = (k + d) + 1 by omega]
    constructor
    · rw [compOddCount_succ_right, compOddCount_succ_right, ho, hv]
    · rw [compIter_succ', compIter_succ', hv]

/-- Exact infinite-progression lift: if `IsCoalescingTuple k L r`, then for EVERY `m : ℕ` and
EVERY `j < L`, `2^k * m + r + j` shares identical `compOddCount k` and identical `compIter k`
with `2^k * m + r`! -/
theorem isCoalescingTuple_lift {k L r : ℕ} (h : IsCoalescingTuple k L r) (m : ℕ) :
    IsCoalescingTuple k L (2 ^ k * m + r) := by
  intro j hj
  have ⟨ho, hv⟩ := h j hj
  have hassoc : 2 ^ k * m + r + j = 2 ^ k * m + (r + j) := by omega
  rw [hassoc]
  constructor
  · rw [compOddCount_add_two_pow_mul, compOddCount_add_two_pow_mul, ho]
  · rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, ho, hv]

/-- Exact `ReachesOne`, Collatz tail, and `totalStoppingTime` sharing across all `L` consecutive
integers in any lifted coalescing `L`-tuple! -/
theorem isCoalescingTuple_collatz_and_stoppingTime {k L r : ℕ} (h : IsCoalescingTuple k L r)
    (m : ℕ) {j : ℕ} (hj : j < L) :
    let N := 2 ^ k * m + r
    let T := k + compOddCount k N
    collatzIter T (N + j) = collatzIter T N ∧
    (ReachesOne (N + j) ↔ ReachesOne N) ∧
    (2 ^ T ≤ N → totalStoppingTime (N + j) = totalStoppingTime N) := by
  intro N T
  have ⟨ho, hv⟩ := isCoalescingTuple_lift h m j hj
  have hcol : collatzIter T (N + j) = collatzIter T N := by
    have h1 := collatzIter_eq_of_comp_eq ho hv
    simpa only [ho, T, N] using h1
  refine ⟨hcol, reachesOne_iff_of_collatzIter_eq hcol, ?_⟩
  intro hge
  exact totalStoppingTime_eq_of_collatzIter_eq (by omega) hge hcol

/-- **Exact `k = 10` `(7, 8)` Spurious Value-Only Trap (`[CE4]`)**:
`compIter 10 7 = 2 = compIter 10 8`, YET `compOddCount 10 7 = 5 ≠ 4 = compOddCount 10 8`,
causing immediate divergence at `m = 1`: `compIter 10 1031 = 245 ≠ 83 = compIter 10 1032`! -/
theorem spurious_value_only_trap_k10 :
    compIter 10 7 = 2 ∧
    compIter 10 8 = 2 ∧
    compOddCount 10 7 = 5 ∧
    compOddCount 10 8 = 4 ∧
    compIter 10 1031 = 245 ∧
    compIter 10 1032 = 83 ∧
    ¬ IsCoalescingTuple 10 2 7 := by
  have h1 : compIter 10 7 = 2 := by decide
  have h2 : compIter 10 8 = 2 := by decide
  have h3 : compOddCount 10 7 = 5 := by decide
  have h4 : compOddCount 10 8 = 4 := by decide
  have h5 : compIter 10 1031 = 245 := by decide
  have h6 : compIter 10 1032 = 83 := by decide
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  intro hcoal
  have ho := (hcoal 1 (by omega)).1
  simp only [show 7 + 1 = 8 from rfl, h3, h4] at ho
  omega

/-! ### 2.2 Pure-Kernel `CertTrie` & Exact Pruned Affine-DFS Engine -/

/-- Pure-kernel binary certificate trie for consecutive `L`-tuple coalescence densities. -/
inductive CertTrie where
  | coal : CertTrie
  | skip : CertTrie
  | branch : CertTrie → CertTrie → CertTrie

/-- Single-bit affine state advance `(o, 3^o, b) ↦ (o', 3^{o'}, b')` along high bit `bit ∈ {0, 1}`
using direct pattern matching on `v % 2` for fast pure-kernel reduction. -/
def trieStep (o p b bit : ℕ) : ℕ × ℕ × ℕ :=
  let v := match bit with | 0 => b | _ => b + p
  match v % 2 with
  | 0 => (o, p, v / 2)
  | _ => (o + 1, 3 * p, (3 * v + 1) / 2)

/-- Pure-kernel soundness checker for a consecutive-pair (`L = 2`) `CertTrie`. -/
def CertTrie.checkPair : CertTrie → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .coal, _, o0, _, b0, o1, _, b1 => o0 == o1 && b0 == b1
  | .skip, _, _, _, _, _, _, _ => true
  | .branch _ _, 0, _, _, _, _, _, _ => false
  | .branch l r, rem + 1, o0, p0, b0, o1, p1, b1 =>
    let s00 := trieStep o0 p0 b0 0
    let s10 := trieStep o1 p1 b1 0
    let s01 := trieStep o0 p0 b0 1
    let s11 := trieStep o1 p1 b1 1
    l.checkPair rem s00.1 s00.2.1 s00.2.2 s10.1 s10.2.1 s10.2.2 &&
    r.checkPair rem s01.1 s01.2.1 s01.2.2 s11.1 s11.2.1 s11.2.2

/-- Pure-kernel soundness checker for a consecutive-triple (`L = 3`) `CertTrie`. -/
def CertTrie.checkTriple : CertTrie → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .coal, _, o0, _, b0, o1, _, b1, o2, _, b2 =>
    o0 == o1 && b0 == b1 && o0 == o2 && b0 == b2
  | .skip, _, _, _, _, _, _, _, _, _, _ => true
  | .branch _ _, 0, _, _, _, _, _, _, _, _, _ => false
  | .branch l r, rem + 1, o0, p0, b0, o1, p1, b1, o2, p2, b2 =>
    let s00 := trieStep o0 p0 b0 0
    let s10 := trieStep o1 p1 b1 0
    let s20 := trieStep o2 p2 b2 0
    let s01 := trieStep o0 p0 b0 1
    let s11 := trieStep o1 p1 b1 1
    let s21 := trieStep o2 p2 b2 1
    l.checkTriple rem s00.1 s00.2.1 s00.2.2 s10.1 s10.2.1 s10.2.2 s20.1 s20.2.1 s20.2.2 &&
    r.checkTriple rem s01.1 s01.2.1 s01.2.2 s11.1 s11.2.1 s11.2.2 s21.1 s21.2.1 s21.2.2

/-- Total residue-class mass certified by a `CertTrie` at remaining depth `rem`. -/
def CertTrie.mass : CertTrie → ℕ → ℕ
  | .coal, rem => 2 ^ rem
  | .skip, _ => 0
  | .branch _ _, 0 => 0
  | .branch l r, rem + 1 => l.mass rem + r.mass rem

/-- Exact pruned affine-DFS counter for consecutive-pair (`L = 2`) coalescence at depth `rem`
(top-level structural recursion on `rem` for instant pure-kernel `rfl` evaluation). -/
def exactCoalPairCount : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, o0, _, b0, o1, _, b1 => if o0 == o1 && b0 == b1 then 1 else 0
  | rem + 1, o0, p0, b0, o1, p1, b1 =>
    if o0 == o1 && b0 == b1 then 2 ^ (rem + 1)
    else
      let s00 := trieStep o0 p0 b0 0
      let s10 := trieStep o1 p1 b1 0
      let s01 := trieStep o0 p0 b0 1
      let s11 := trieStep o1 p1 b1 1
      exactCoalPairCount rem s00.1 s00.2.1 s00.2.2 s10.1 s10.2.1 s10.2.2 +
      exactCoalPairCount rem s01.1 s01.2.1 s01.2.2 s11.1 s11.2.1 s11.2.2

/-- Exact pruned affine-DFS counter for consecutive-triple (`L = 3`) coalescence at depth `rem`
(top-level structural recursion on `rem` for instant pure-kernel `rfl` evaluation). -/
def exactCoalTripleCount : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, o0, _, b0, o1, _, b1, o2, _, b2 =>
    if o0 == o1 && b0 == b1 && o0 == o2 && b0 == b2 then 1 else 0
  | rem + 1, o0, p0, b0, o1, p1, b1, o2, p2, b2 =>
    if o0 == o1 && b0 == b1 && o0 == o2 && b0 == b2 then 2 ^ (rem + 1)
    else
      let s00 := trieStep o0 p0 b0 0
      let s10 := trieStep o1 p1 b1 0
      let s20 := trieStep o2 p2 b2 0
      let s01 := trieStep o0 p0 b0 1
      let s11 := trieStep o1 p1 b1 1
      let s21 := trieStep o2 p2 b2 1
      exactCoalTripleCount rem s00.1 s00.2.1 s00.2.2 s10.1 s10.2.1 s10.2.2 s20.1 s20.2.1 s20.2.2 +
      exactCoalTripleCount rem s01.1 s01.2.1 s01.2.2 s11.1 s11.2.1 s11.2.2 s21.1 s21.2.1 s21.2.2

/-- Exact invariant lemma for `trieStep`: advancing a residue `r` by high bit `bit ∈ {0, 1}`
at depth `d` computes `(compOddCount (d + 1), 3 ^ compOddCount (d + 1), compIter (d + 1))`. -/
private theorem trieStep_inv {d x o p b bit : ℕ}
    (ho : o = compOddCount d x) (hp : p = 3 ^ o) (hb : b = compIter d x) (hbit : bit = 0 ∨ bit = 1) :
    let s := trieStep o p b bit
    s.1 = compOddCount (d + 1) (x + 2 ^ d * bit) ∧
    s.2.1 = 3 ^ s.1 ∧
    s.2.2 = compIter (d + 1) (x + 2 ^ d * bit) := by
  rcases hbit with rfl | rfl
  · simp only [mul_zero, add_zero]
    dsimp only [trieStep]
    rw [hb]
    rcases hvm : compIter d x % 2 with _ | n
    · simp only
      refine ⟨?_, hp, ?_⟩
      · rw [compOddCount_succ_right]; simp [hvm, ho]
      · rw [compIter_succ']; unfold compStep; simp [hvm]
    · simp only
      refine ⟨?_, ?_, ?_⟩
      · rw [compOddCount_succ_right]; simp [hvm, ho]
      · rw [hp, pow_succ']
      · rw [compIter_succ']; unfold compStep; simp [hvm]
  · simp only [mul_one]
    have hx_add : x + 2 ^ d = 2 ^ d * 1 + x := by ring
    have hv_eq : b + p = compIter d (x + 2 ^ d) := by
      rw [hx_add, compIter_add_two_pow_mul, ← ho, ← hp, ← hb]; ring
    have hod_eq : o = compOddCount d (x + 2 ^ d) := by
      rw [hx_add, compOddCount_add_two_pow_mul, ← ho]
    dsimp only [trieStep]
    rw [hv_eq]
    rcases hvm : compIter d (x + 2 ^ d) % 2 with _ | n
    · simp only
      refine ⟨?_, hp, ?_⟩
      · rw [compOddCount_succ_right]; simp [hvm, hod_eq]
      · rw [compIter_succ']; unfold compStep; simp [hvm]
    · simp only
      refine ⟨?_, ?_, ?_⟩
      · rw [compOddCount_succ_right]; simp [hvm, hod_eq]
      · rw [hp, pow_succ']
      · rw [compIter_succ']; unfold compStep; simp [hvm]

/-- Exact even/odd partition of `Finset.range (2 ^ (rem + 1))` for cylinder counting. -/
private theorem card_filter_range_two_pow_succ (rem : ℕ) (P : ℕ → Prop) :
    ((Finset.range (2 ^ (rem + 1))).filter P).card =
      ((Finset.range (2 ^ rem)).filter (fun q => P (2 * q))).card +
      ((Finset.range (2 ^ rem)).filter (fun q => P (2 * q + 1))).card := by
  have hdisj : Disjoint
      (((Finset.range (2 ^ rem)).filter (fun q => P (2 * q))).image (fun q => 2 * q))
      (((Finset.range (2 ^ rem)).filter (fun q => P (2 * q + 1))).image (fun q => 2 * q + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨q1, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q2, _, h⟩
    omega
  have hunion : ((Finset.range (2 ^ (rem + 1))).filter P) =
      (((Finset.range (2 ^ rem)).filter (fun q => P (2 * q))).image (fun q => 2 * q)) ∪
      (((Finset.range (2 ^ rem)).filter (fun q => P (2 * q + 1))).image (fun q => 2 * q + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    have hpow : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [pow_succ]; ring
    constructor
    · rintro ⟨hx, hP⟩
      by_cases he : x % 2 = 0
      · left; exact ⟨x / 2, ⟨by omega, by rwa [show 2 * (x / 2) = x by omega]⟩, by omega⟩
      · right; exact ⟨x / 2, ⟨by omega, by rwa [show 2 * (x / 2) + 1 = x by omega]⟩, by omega⟩
    · rintro (⟨q, ⟨hq, hPq⟩, rfl⟩ | ⟨q, ⟨hq, hPq⟩, rfl⟩)
      · exact ⟨by omega, hPq⟩
      · exact ⟨by omega, hPq⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_image_of_injective _ (fun a b h => by omega)]

private theorem isCoalescingTuple_two_iff (k r : ℕ) :
    IsCoalescingTuple k 2 r ↔
      compOddCount k (r + 1) = compOddCount k r ∧ compIter k (r + 1) = compIter k r := by
  constructor
  · intro h; exact h 1 (by omega)
  · intro ⟨ho, hv⟩ j hj
    interval_cases j
    · simp
    · exact ⟨ho, hv⟩

private theorem isCoalescingTuple_three_iff (k r : ℕ) :
    IsCoalescingTuple k 3 r ↔
      (compOddCount k (r + 1) = compOddCount k r ∧ compIter k (r + 1) = compIter k r) ∧
      (compOddCount k (r + 2) = compOddCount k r ∧ compIter k (r + 2) = compIter k r) := by
  constructor
  · intro h; exact ⟨h 1 (by omega), h 2 (by omega)⟩
  · intro ⟨h1, h2⟩ j hj
    interval_cases j
    · simp
    · exact h1
    · exact h2

/-- Cylinder soundness of `CertTrie.checkPair`: any valid pair `CertTrie` certifies a lower bound
on the number of coalescing pairs in the cylinder `r + 2^d * q` (`q < 2^rem`). -/
private theorem CertTrie.checkPair_sound (t : CertTrie) :
    ∀ (rem d r o0 p0 b0 o1 p1 b1 : ℕ),
      o0 = compOddCount d r → p0 = 3 ^ o0 → b0 = compIter d r →
      o1 = compOddCount d (r + 1) → p1 = 3 ^ o1 → b1 = compIter d (r + 1) →
      t.checkPair rem o0 p0 b0 o1 p1 b1 = true →
      t.mass rem ≤ ((Finset.range (2 ^ rem)).filter (fun q => IsCoalescingTuple (d + rem) 2 (r + 2 ^ d * q))).card := by
  induction t with
  | coal =>
    intro rem d r o0 p0 b0 o1 p1 b1 ho0 _ hb0 ho1 _ hb1 hchk
    simp only [CertTrie.checkPair, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨heqo, heqb⟩ := hchk
    have hbase : IsCoalescingTuple d 2 r := by
      rw [isCoalescingTuple_two_iff]
      exact ⟨by omega, by omega⟩
    have hall : ∀ q ∈ Finset.range (2 ^ rem), IsCoalescingTuple (d + rem) 2 (r + 2 ^ d * q) := by
      intro q _
      have hl := isCoalescingTuple_lift hbase q
      rw [add_comm (2 ^ d * q) r] at hl
      exact isCoalescingTuple_mono (Nat.le_add_right d rem) hl
    have hfilt : (Finset.range (2 ^ rem)).filter (fun q => IsCoalescingTuple (d + rem) 2 (r + 2 ^ d * q)) =
        Finset.range (2 ^ rem) := Finset.filter_true_of_mem hall
    rw [hfilt, Finset.card_range]
    simp [CertTrie.mass]
  | skip =>
    intro rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [CertTrie.mass]
  | branch l r ihl ihr =>
    intro rem d base o0 p0 b0 o1 p1 b1 ho0 hp0 hb0 ho1 hp1 hb1 hchk
    cases rem with
    | zero => simp [CertTrie.checkPair] at hchk
    | succ rem' =>
      simp only [CertTrie.checkPair, Bool.and_eq_true] at hchk
      obtain ⟨hchkL, hchkR⟩ := hchk
      have hinv00 := trieStep_inv ho0 hp0 hb0 (Or.inl rfl)
      have hinv10 := trieStep_inv ho1 hp1 hb1 (Or.inl rfl)
      have hinv01 := trieStep_inv ho0 hp0 hb0 (Or.inr rfl)
      have hinv11 := trieStep_inv ho1 hp1 hb1 (Or.inr rfl)
      simp only [mul_zero, add_zero] at hinv00 hinv10
      have hadd1 : base + 1 + 2 ^ d * 1 = (base + 2 ^ d * 1) + 1 := by omega
      rw [hadd1] at hinv11
      have hL := ihl rem' (d + 1) base _ _ _ _ _ _
        hinv00.1 hinv00.2.1 hinv00.2.2 hinv10.1 hinv10.2.1 hinv10.2.2 hchkL
      have hR := ihr rem' (d + 1) (base + 2 ^ d * 1) _ _ _ _ _ _
        hinv01.1 hinv01.2.1 hinv01.2.2 hinv11.1 hinv11.2.1 hinv11.2.2 hchkR
      rw [card_filter_range_two_pow_succ]
      have hstep_eq : d + (rem' + 1) = (d + 1) + rem' := by omega
      have hL_eq : ∀ q, base + 2 ^ d * (2 * q) = base + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      have hR_eq : ∀ q, base + 2 ^ d * (2 * q + 1) = (base + 2 ^ d * 1) + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      simp only [hstep_eq, hL_eq, hR_eq]
      simp only [CertTrie.mass]
      omega

/-- Top-level soundness of `CertTrie.checkPair` at `d = 0, r = 0`. -/
theorem CertTrie.checkPair_le_coalTupleCount (t : CertTrie) (K : ℕ)
    (h : t.checkPair K 0 1 0 0 1 1 = true) :
    t.mass K ≤ coalTupleCount K 2 := by
  have hsound := t.checkPair_sound K 0 0 0 1 0 0 1 1
    rfl rfl rfl rfl rfl rfl h
  simpa [coalTupleCount] using hsound

/-- Cylinder soundness of `CertTrie.checkTriple`. -/
private theorem CertTrie.checkTriple_sound (t : CertTrie) :
    ∀ (rem d r o0 p0 b0 o1 p1 b1 o2 p2 b2 : ℕ),
      o0 = compOddCount d r → p0 = 3 ^ o0 → b0 = compIter d r →
      o1 = compOddCount d (r + 1) → p1 = 3 ^ o1 → b1 = compIter d (r + 1) →
      o2 = compOddCount d (r + 2) → p2 = 3 ^ o2 → b2 = compIter d (r + 2) →
      t.checkTriple rem o0 p0 b0 o1 p1 b1 o2 p2 b2 = true →
      t.mass rem ≤ ((Finset.range (2 ^ rem)).filter (fun q => IsCoalescingTuple (d + rem) 3 (r + 2 ^ d * q))).card := by
  induction t with
  | coal =>
    intro rem d r o0 p0 b0 o1 p1 b1 o2 p2 b2 ho0 _ hb0 ho1 _ hb1 ho2 _ hb2 hchk
    simp only [CertTrie.checkTriple, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨heqo1, heqb1⟩, heqo2⟩, heqb2⟩ := hchk
    have hbase : IsCoalescingTuple d 3 r := by
      rw [isCoalescingTuple_three_iff]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hall : ∀ q ∈ Finset.range (2 ^ rem), IsCoalescingTuple (d + rem) 3 (r + 2 ^ d * q) := by
      intro q _
      have hl := isCoalescingTuple_lift hbase q
      rw [add_comm (2 ^ d * q) r] at hl
      exact isCoalescingTuple_mono (Nat.le_add_right d rem) hl
    have hfilt : (Finset.range (2 ^ rem)).filter (fun q => IsCoalescingTuple (d + rem) 3 (r + 2 ^ d * q)) =
        Finset.range (2 ^ rem) := Finset.filter_true_of_mem hall
    rw [hfilt, Finset.card_range]
    simp [CertTrie.mass]
  | skip =>
    intro rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [CertTrie.mass]
  | branch l r ihl ihr =>
    intro rem d base o0 p0 b0 o1 p1 b1 o2 p2 b2 ho0 hp0 hb0 ho1 hp1 hb1 ho2 hp2 hb2 hchk
    cases rem with
    | zero => simp [CertTrie.checkTriple] at hchk
    | succ rem' =>
      simp only [CertTrie.checkTriple, Bool.and_eq_true] at hchk
      obtain ⟨hchkL, hchkR⟩ := hchk
      have hinv00 := trieStep_inv ho0 hp0 hb0 (Or.inl rfl)
      have hinv10 := trieStep_inv ho1 hp1 hb1 (Or.inl rfl)
      have hinv20 := trieStep_inv ho2 hp2 hb2 (Or.inl rfl)
      have hinv01 := trieStep_inv ho0 hp0 hb0 (Or.inr rfl)
      have hinv11 := trieStep_inv ho1 hp1 hb1 (Or.inr rfl)
      have hinv21 := trieStep_inv ho2 hp2 hb2 (Or.inr rfl)
      simp only [mul_zero, add_zero] at hinv00 hinv10 hinv20
      have hadd1 : base + 1 + 2 ^ d * 1 = (base + 2 ^ d * 1) + 1 := by omega
      have hadd2 : base + 2 + 2 ^ d * 1 = (base + 2 ^ d * 1) + 2 := by omega
      rw [hadd1] at hinv11
      rw [hadd2] at hinv21
      have hL := ihl rem' (d + 1) base _ _ _ _ _ _ _ _ _
        hinv00.1 hinv00.2.1 hinv00.2.2 hinv10.1 hinv10.2.1 hinv10.2.2 hinv20.1 hinv20.2.1 hinv20.2.2 hchkL
      have hR := ihr rem' (d + 1) (base + 2 ^ d * 1) _ _ _ _ _ _ _ _ _
        hinv01.1 hinv01.2.1 hinv01.2.2 hinv11.1 hinv11.2.1 hinv11.2.2 hinv21.1 hinv21.2.1 hinv21.2.2 hchkR
      rw [card_filter_range_two_pow_succ]
      have hstep_eq : d + (rem' + 1) = (d + 1) + rem' := by omega
      have hL_eq : ∀ q, base + 2 ^ d * (2 * q) = base + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      have hR_eq : ∀ q, base + 2 ^ d * (2 * q + 1) = (base + 2 ^ d * 1) + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      simp only [hstep_eq, hL_eq, hR_eq]
      simp only [CertTrie.mass]
      omega

/-- Top-level soundness of `CertTrie.checkTriple` at `d = 0, r = 0`. -/
theorem CertTrie.checkTriple_le_coalTupleCount (t : CertTrie) (K : ℕ)
    (h : t.checkTriple K 0 1 0 0 1 1 0 1 2 = true) :
    t.mass K ≤ coalTupleCount K 3 := by
  have hsound := t.checkTriple_sound K 0 0 0 1 0 0 1 1 0 1 2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl h
  simpa [coalTupleCount] using hsound

/-- Exact equality soundness of `exactCoalPairCount`. -/
private theorem exactCoalPairCount_eq (rem : ℕ) :
    ∀ (d r o0 p0 b0 o1 p1 b1 : ℕ),
      o0 = compOddCount d r → p0 = 3 ^ o0 → b0 = compIter d r →
      o1 = compOddCount d (r + 1) → p1 = 3 ^ o1 → b1 = compIter d (r + 1) →
      exactCoalPairCount rem o0 p0 b0 o1 p1 b1 =
        ((Finset.range (2 ^ rem)).filter (fun q => IsCoalescingTuple (d + rem) 2 (r + 2 ^ d * q))).card := by
  induction rem with
  | zero =>
    intro d r o0 p0 b0 o1 p1 b1 ho0 _ hb0 ho1 _ hb1
    unfold exactCoalPairCount
    by_cases h : o0 == o1 && b0 == b1
    · simp only [h, ↓reduceIte, pow_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hbase : IsCoalescingTuple d 2 r := by
        rw [isCoalescingTuple_two_iff]; exact ⟨by omega, by omega⟩
      simp only [add_zero, Finset.range_one, Finset.filter_singleton, mul_zero, hbase,
        ↓reduceIte, Finset.card_singleton]
    · simp only [h, pow_zero]
      have hnot : ¬ IsCoalescingTuple d 2 r := by
        rw [isCoalescingTuple_two_iff]
        intro ⟨h1, h2⟩
        apply h
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨by omega, by omega⟩
      simp only [add_zero, Finset.range_one, Finset.filter_singleton, mul_zero, hnot,
        Bool.false_eq_true, ↓reduceIte, Finset.card_empty]
  | succ rem' ih =>
    intro d base o0 p0 b0 o1 p1 b1 ho0 hp0 hb0 ho1 hp1 hb1
    unfold exactCoalPairCount
    by_cases h : o0 == o1 && b0 == b1
    · simp only [h, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hbase : IsCoalescingTuple d 2 base := by
        rw [isCoalescingTuple_two_iff]; exact ⟨by omega, by omega⟩
      have hall : ∀ q ∈ Finset.range (2 ^ (rem' + 1)),
          IsCoalescingTuple (d + (rem' + 1)) 2 (base + 2 ^ d * q) := by
        intro q _
        have hl := isCoalescingTuple_lift hbase q
        rw [add_comm (2 ^ d * q) base] at hl
        exact isCoalescingTuple_mono (Nat.le_add_right d (rem' + 1)) hl
      rw [Finset.filter_true_of_mem hall, Finset.card_range]
    · simp only [h]
      have hinv00 := trieStep_inv ho0 hp0 hb0 (Or.inl rfl)
      have hinv10 := trieStep_inv ho1 hp1 hb1 (Or.inl rfl)
      have hinv01 := trieStep_inv ho0 hp0 hb0 (Or.inr rfl)
      have hinv11 := trieStep_inv ho1 hp1 hb1 (Or.inr rfl)
      simp only [mul_zero, add_zero] at hinv00 hinv10
      have hadd1 : base + 1 + 2 ^ d * 1 = (base + 2 ^ d * 1) + 1 := by omega
      rw [hadd1] at hinv11
      have hL := ih (d + 1) base _ _ _ _ _ _
        hinv00.1 hinv00.2.1 hinv00.2.2 hinv10.1 hinv10.2.1 hinv10.2.2
      have hR := ih (d + 1) (base + 2 ^ d * 1) _ _ _ _ _ _
        hinv01.1 hinv01.2.1 hinv01.2.2 hinv11.1 hinv11.2.1 hinv11.2.2
      rw [card_filter_range_two_pow_succ]
      have hstep_eq : d + (rem' + 1) = (d + 1) + rem' := by omega
      have hL_eq : ∀ q, base + 2 ^ d * (2 * q) = base + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      have hR_eq : ∀ q, base + 2 ^ d * (2 * q + 1) = (base + 2 ^ d * 1) + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      simp only [hstep_eq, hL_eq, hR_eq]
      exact congrArg₂ (· + ·) hL hR

/-- Top-level exact pair-count identity: `coalTupleCount K 2 = exactCoalPairCount K 0 1 0 0 1 1`. -/
theorem coalTupleCount_two_eq (K : ℕ) :
    coalTupleCount K 2 = exactCoalPairCount K 0 1 0 0 1 1 := by
  have h := exactCoalPairCount_eq K 0 0 0 1 0 0 1 1 rfl rfl rfl rfl rfl rfl
  simpa [coalTupleCount] using h.symm

/-- Exact equality soundness of `exactCoalTripleCount`. -/
private theorem exactCoalTripleCount_eq (rem : ℕ) :
    ∀ (d r o0 p0 b0 o1 p1 b1 o2 p2 b2 : ℕ),
      o0 = compOddCount d r → p0 = 3 ^ o0 → b0 = compIter d r →
      o1 = compOddCount d (r + 1) → p1 = 3 ^ o1 → b1 = compIter d (r + 1) →
      o2 = compOddCount d (r + 2) → p2 = 3 ^ o2 → b2 = compIter d (r + 2) →
      exactCoalTripleCount rem o0 p0 b0 o1 p1 b1 o2 p2 b2 =
        ((Finset.range (2 ^ rem)).filter (fun q => IsCoalescingTuple (d + rem) 3 (r + 2 ^ d * q))).card := by
  induction rem with
  | zero =>
    intro d r o0 p0 b0 o1 p1 b1 o2 p2 b2 ho0 _ hb0 ho1 _ hb1 ho2 _ hb2
    unfold exactCoalTripleCount
    by_cases h : o0 == o1 && b0 == b1 && o0 == o2 && b0 == b2
    · simp only [h, ↓reduceIte, pow_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hbase : IsCoalescingTuple d 3 r := by
        rw [isCoalescingTuple_three_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      simp only [add_zero, Finset.range_one, Finset.filter_singleton, mul_zero, hbase,
        ↓reduceIte, Finset.card_singleton]
    · simp only [h, pow_zero]
      have hnot : ¬ IsCoalescingTuple d 3 r := by
        rw [isCoalescingTuple_three_iff]
        intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        apply h
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      simp only [add_zero, Finset.range_one, Finset.filter_singleton, mul_zero, hnot,
        Bool.false_eq_true, ↓reduceIte, Finset.card_empty]
  | succ rem' ih =>
    intro d base o0 p0 b0 o1 p1 b1 o2 p2 b2 ho0 hp0 hb0 ho1 hp1 hb1 ho2 hp2 hb2
    unfold exactCoalTripleCount
    by_cases h : o0 == o1 && b0 == b1 && o0 == o2 && b0 == b2
    · simp only [h, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hbase : IsCoalescingTuple d 3 base := by
        rw [isCoalescingTuple_three_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hall : ∀ q ∈ Finset.range (2 ^ (rem' + 1)),
          IsCoalescingTuple (d + (rem' + 1)) 3 (base + 2 ^ d * q) := by
        intro q _
        have hl := isCoalescingTuple_lift hbase q
        rw [add_comm (2 ^ d * q) base] at hl
        exact isCoalescingTuple_mono (Nat.le_add_right d (rem' + 1)) hl
      rw [Finset.filter_true_of_mem hall, Finset.card_range]
    · simp only [h]
      have hinv00 := trieStep_inv ho0 hp0 hb0 (Or.inl rfl)
      have hinv10 := trieStep_inv ho1 hp1 hb1 (Or.inl rfl)
      have hinv20 := trieStep_inv ho2 hp2 hb2 (Or.inl rfl)
      have hinv01 := trieStep_inv ho0 hp0 hb0 (Or.inr rfl)
      have hinv11 := trieStep_inv ho1 hp1 hb1 (Or.inr rfl)
      have hinv21 := trieStep_inv ho2 hp2 hb2 (Or.inr rfl)
      simp only [mul_zero, add_zero] at hinv00 hinv10 hinv20
      have hadd1 : base + 1 + 2 ^ d * 1 = (base + 2 ^ d * 1) + 1 := by omega
      have hadd2 : base + 2 + 2 ^ d * 1 = (base + 2 ^ d * 1) + 2 := by omega
      rw [hadd1] at hinv11
      rw [hadd2] at hinv21
      have hL := ih (d + 1) base _ _ _ _ _ _ _ _ _
        hinv00.1 hinv00.2.1 hinv00.2.2 hinv10.1 hinv10.2.1 hinv10.2.2 hinv20.1 hinv20.2.1 hinv20.2.2
      have hR := ih (d + 1) (base + 2 ^ d * 1) _ _ _ _ _ _ _ _ _
        hinv01.1 hinv01.2.1 hinv01.2.2 hinv11.1 hinv11.2.1 hinv11.2.2 hinv21.1 hinv21.2.1 hinv21.2.2
      rw [card_filter_range_two_pow_succ]
      have hstep_eq : d + (rem' + 1) = (d + 1) + rem' := by omega
      have hL_eq : ∀ q, base + 2 ^ d * (2 * q) = base + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      have hR_eq : ∀ q, base + 2 ^ d * (2 * q + 1) = (base + 2 ^ d * 1) + 2 ^ (d + 1) * q := by
        intro q; rw [pow_succ]; ring
      simp only [hstep_eq, hL_eq, hR_eq]
      exact congrArg₂ (· + ·) hL hR

/-- Top-level exact triple-count identity: `coalTupleCount K 3 = exactCoalTripleCount K 0 1 0 0 1 1 0 1 2`. -/
theorem coalTupleCount_three_eq (K : ℕ) :
    coalTupleCount K 3 = exactCoalTripleCount K 0 1 0 0 1 1 0 1 2 := by
  have h := exactCoalTripleCount_eq K 0 0 0 1 0 0 1 1 0 1 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simpa [coalTupleCount] using h.symm

/-! ### 2.3 Pure-Kernel `CertTrie` Certificates & Exact Densities (`c_3..c_{15}` Pairs & Triples) -/

section CertTrieInstances
open CertTrie
/-- Exact minimal `CertTrie` certifying `c_3^(2) >= 1 / 8`. -/
def certTriePair3 : CertTrie :=
  (branch (branch (branch skip coal) skip) skip)

/-- Exact minimal `CertTrie` certifying `c_5^(2) >= 8 / 32`. -/
def certTriePair5 : CertTrie :=
  (branch (branch (branch skip coal) (branch (branch coal skip) (branch (branch skip coal) skip)))
  (branch (branch skip (branch (branch coal skip) skip)) skip))

/-- Exact minimal `CertTrie` certifying `c_10^(2) >= 351 / 1024`. -/
def certTriePair10 : CertTrie :=
  (branch (branch (branch (branch (branch skip (branch skip (branch skip (branch (branch skip
  coal) (branch (branch coal skip) skip))))) (branch skip (branch (branch skip (branch skip
  (branch skip (branch coal skip)))) skip))) coal) (branch (branch coal (branch (branch (branch
  skip (branch (branch (branch skip coal) skip) skip)) skip) skip)) (branch (branch skip coal)
  (branch (branch coal skip) (branch (branch skip coal) (branch (branch coal skip) (branch (branch
  skip coal) (branch (branch coal skip) skip)))))))) (branch (branch (branch (branch (branch
  (branch skip (branch (branch coal skip) (branch (branch coal skip) skip))) skip) (branch (branch
  (branch skip coal) (branch (branch (branch skip coal) skip) (branch coal skip))) (branch coal
  skip))) (branch skip (branch (branch skip (branch skip (branch skip (branch coal skip))))
  skip))) (branch (branch coal skip) (branch (branch skip coal) (branch (branch coal skip) (branch
  (branch skip coal) (branch (branch coal skip) (branch (branch skip coal) skip))))))) (branch
  (branch (branch (branch (branch (branch skip (branch (branch coal skip) skip)) skip) (branch
  (branch (branch skip coal) (branch skip (branch coal skip))) (branch coal skip))) skip) (branch
  (branch (branch skip (branch (branch (branch skip coal) skip) skip)) skip) skip)) skip)))

/-- Exact minimal `CertTrie` certifying `c_15^(2) >= 12450 / 32768`. -/
def certTriePair15 : CertTrie :=
  (branch (branch (branch (branch (branch (branch (branch skip (branch (branch skip (branch skip
  (branch (branch skip (branch skip (branch skip (branch coal skip)))) skip))) skip)) skip)
  (branch (branch (branch (branch (branch (branch (branch skip (branch (branch (branch coal skip)
  skip) (branch coal skip))) skip) (branch (branch coal skip) (branch (branch coal skip) (branch
  (branch skip (branch skip coal)) (branch coal skip))))) (branch (branch (branch skip (branch
  (branch skip (branch skip coal)) skip)) skip) skip)) (branch (branch skip (branch skip (branch
  (branch (branch (branch coal skip) skip) skip) skip))) (branch (branch (branch (branch (branch
  skip coal) (branch (branch coal skip) skip)) skip) skip) skip))) (branch skip (branch skip
  (branch (branch skip (branch skip (branch (branch skip (branch skip coal)) skip))) skip))))
  (branch (branch (branch skip (branch skip (branch skip (branch skip (branch (branch (branch skip
  coal) skip) (branch coal skip)))))) (branch (branch skip (branch (branch skip (branch skip
  (branch skip (branch coal skip)))) (branch (branch skip coal) (branch (branch skip coal) (branch
  skip (branch coal skip)))))) (branch (branch (branch (branch (branch skip coal) (branch (branch
  coal skip) skip)) (branch skip coal)) (branch skip coal)) (branch coal skip)))) (branch (branch
  (branch (branch (branch skip (branch skip (branch (branch coal skip) skip))) skip) skip) coal)
  (branch (branch coal skip) (branch (branch skip coal) (branch (branch coal skip) (branch (branch
  skip coal) (branch (branch coal skip) (branch (branch skip coal) skip)))))))))) (branch (branch
  (branch skip (branch (branch skip (branch skip (branch (branch (branch (branch coal skip)
  (branch (branch skip coal) skip)) skip) skip))) (branch (branch (branch (branch (branch skip
  coal) (branch (branch coal skip) (branch (branch coal skip) skip))) (branch (branch skip (branch
  (branch coal skip) skip)) skip)) skip) (branch (branch skip (branch (branch (branch (branch skip
  coal) skip) skip) skip)) skip)))) skip) (branch (branch (branch skip (branch (branch (branch
  skip (branch (branch (branch skip (branch coal skip)) skip) skip)) skip) (branch skip (branch
  (branch (branch skip (branch skip (branch skip coal))) skip) (branch (branch (branch skip coal)
  (branch skip (branch skip coal))) (branch coal skip)))))) (branch (branch (branch (branch
  (branch skip (branch skip (branch skip (branch skip coal)))) skip) skip) (branch (branch skip
  (branch skip (branch (branch skip (branch coal skip)) (branch coal skip)))) (branch (branch skip
  coal) (branch (branch skip coal) (branch (branch (branch skip coal) skip) (branch coal
  skip)))))) (branch (branch (branch (branch (branch skip coal) (branch (branch coal skip) (branch
  (branch coal skip) skip))) (branch skip coal)) (branch skip coal)) (branch coal skip)))) (branch
  (branch (branch (branch (branch (branch skip (branch (branch (branch skip coal) skip) (branch
  skip coal))) skip) skip) (branch skip (branch skip (branch skip (branch (branch skip (branch
  skip coal)) skip))))) (branch (branch skip (branch (branch skip (branch skip (branch skip
  (branch coal skip)))) skip)) (branch (branch (branch (branch (branch skip coal) (branch (branch
  coal skip) skip)) (branch skip coal)) (branch skip coal)) (branch skip (branch skip (branch
  (branch skip (branch skip coal)) (branch coal skip))))))) (branch skip (branch (branch skip
  (branch (branch (branch (branch (branch skip coal) skip) skip) skip) (branch (branch skip coal)
  (branch (branch skip (branch skip coal)) (branch skip coal))))) skip)))))) coal) (branch (branch
  coal (branch (branch (branch (branch (branch (branch (branch (branch (branch skip (branch
  (branch coal skip) skip)) skip) (branch (branch (branch coal skip) (branch (branch coal skip)
  skip)) (branch coal skip))) skip) (branch (branch (branch (branch (branch (branch skip coal)
  skip) skip) skip) skip) skip)) skip) (branch (branch (branch skip coal) (branch (branch (branch
  skip coal) (branch (branch (branch skip coal) (branch skip (branch coal skip))) (branch coal
  skip))) (branch coal skip))) (branch (branch (branch skip (branch (branch skip (branch (branch
  coal skip) skip)) skip)) skip) (branch (branch (branch skip (branch (branch (branch skip coal)
  skip) (branch skip coal))) skip) (branch (branch (branch skip coal) (branch (branch skip (branch
  skip coal)) (branch skip coal))) (branch coal skip)))))) skip) (branch (branch skip (branch skip
  (branch (branch (branch skip (branch skip (branch (branch skip (branch coal skip)) skip))) skip)
  (branch (branch skip (branch (branch (branch (branch coal skip) skip) (branch skip coal)) skip))
  skip)))) (branch (branch (branch (branch skip (branch (branch (branch skip coal) (branch (branch
  skip (branch skip coal)) (branch skip coal))) (branch skip (branch skip (branch skip (branch
  coal skip)))))) (branch (branch coal skip) (branch (branch (branch skip coal) (branch (branch
  coal skip) (branch (branch skip coal) skip))) (branch skip coal)))) (branch skip (branch skip
  (branch skip (branch skip (branch (branch skip (branch skip coal)) (branch coal skip)))))))
  (branch (branch (branch skip (branch (branch skip (branch (branch skip (branch skip coal))
  skip)) (branch (branch (branch skip coal) (branch (branch coal skip) skip)) (branch skip
  coal)))) (branch (branch skip (branch (branch (branch skip (branch coal skip)) skip) skip))
  skip)) (branch skip (branch (branch (branch skip (branch (branch skip (branch coal skip))
  (branch skip coal))) skip) skip))))))) (branch (branch (branch (branch (branch (branch (branch
  (branch (branch skip (branch (branch coal skip) (branch (branch skip coal) skip))) skip) skip)
  skip) (branch (branch skip (branch (branch (branch (branch skip coal) (branch (branch skip coal)
  skip)) (branch skip coal)) (branch (branch (branch skip (branch coal skip)) skip) skip)))
  (branch (branch coal skip) (branch (branch (branch (branch (branch skip coal) skip) (branch skip
  coal)) (branch skip coal)) (branch coal skip))))) skip) (branch (branch (branch (branch (branch
  skip (branch skip (branch (branch coal skip) (branch skip (branch skip coal))))) (branch (branch
  (branch (branch skip coal) (branch skip (branch coal skip))) (branch coal skip)) (branch coal
  skip))) (branch (branch skip (branch (branch skip (branch (branch coal skip) skip)) skip))
  skip)) (branch (branch skip (branch skip (branch (branch (branch skip (branch coal skip)) skip)
  skip))) (branch (branch (branch skip (branch (branch skip coal) (branch (branch coal skip)
  skip))) skip) skip))) (branch skip (branch skip (branch skip (branch (branch (branch (branch
  skip (branch coal skip)) skip) skip) skip)))))) coal) (branch (branch coal (branch (branch skip
  (branch (branch skip (branch (branch skip (branch skip (branch (branch skip coal) skip))) skip))
  (branch (branch (branch (branch (branch (branch skip coal) skip) (branch coal skip)) skip) skip)
  (branch (branch skip coal) (branch (branch (branch skip coal) (branch skip (branch skip coal)))
  (branch coal skip)))))) (branch (branch (branch skip (branch skip (branch (branch (branch
  (branch skip coal) skip) skip) skip))) (branch (branch (branch (branch (branch (branch skip
  coal) skip) (branch skip coal)) (branch skip coal)) (branch skip (branch skip (branch (branch
  skip coal) skip)))) skip)) skip))) (branch (branch (branch (branch skip (branch (branch (branch
  (branch (branch skip (branch skip coal)) skip) skip) (branch (branch (branch (branch skip coal)
  skip) (branch skip coal)) (branch skip coal))) skip)) (branch skip (branch skip (branch (branch
  skip (branch (branch (branch skip coal) skip) (branch skip coal))) skip)))) coal) (branch
  (branch coal (branch (branch (branch (branch skip (branch (branch skip coal) (branch skip
  (branch skip coal)))) skip) skip) (branch skip (branch skip (branch (branch (branch skip (branch
  coal skip)) skip) skip))))) (branch (branch (branch (branch (branch (branch skip (branch skip
  (branch skip coal))) skip) skip) skip) coal) (branch (branch coal skip) (branch (branch skip
  coal) (branch (branch coal skip) (branch (branch skip coal) (branch (branch coal skip) (branch
  (branch skip coal) skip))))))))))))) (branch (branch (branch (branch (branch (branch (branch
  (branch (branch (branch (branch (branch skip (branch skip (branch coal skip))) skip) (branch
  (branch coal skip) (branch (branch skip coal) (branch (branch skip coal) skip)))) skip) (branch
  (branch (branch coal skip) (branch (branch coal skip) (branch (branch (branch skip coal) skip)
  (branch skip coal)))) (branch coal skip))) (branch skip (branch (branch (branch (branch (branch
  skip (branch skip coal)) (branch coal skip)) skip) skip) skip))) (branch (branch coal (branch
  skip (branch skip (branch skip (branch (branch (branch skip coal) skip) skip))))) (branch
  (branch coal skip) (branch (branch (branch (branch (branch skip coal) (branch (branch coal skip)
  skip)) (branch skip coal)) (branch skip coal)) (branch coal skip))))) (branch (branch (branch
  (branch skip (branch (branch skip (branch (branch skip (branch skip coal)) skip)) skip)) (branch
  (branch (branch (branch (branch (branch skip coal) skip) (branch coal skip)) (branch coal skip))
  (branch skip coal)) (branch skip (branch skip (branch (branch coal skip) (branch (branch coal
  skip) skip)))))) (branch (branch skip (branch skip (branch skip (branch skip (branch (branch
  coal skip) skip))))) (branch skip (branch skip (branch (branch (branch skip coal) (branch skip
  (branch skip coal))) skip))))) (branch (branch (branch skip (branch skip (branch (branch skip
  (branch (branch coal skip) skip)) skip))) skip) skip))) (branch (branch (branch (branch (branch
  (branch skip (branch (branch (branch coal skip) (branch (branch coal skip) skip)) skip)) skip)
  (branch skip (branch (branch skip (branch skip (branch skip (branch coal skip)))) skip))) coal)
  (branch (branch (branch skip coal) (branch (branch (branch skip coal) (branch (branch (branch
  skip coal) (branch skip (branch coal skip))) (branch coal skip))) (branch coal skip))) (branch
  coal (branch (branch (branch skip (branch (branch (branch skip coal) skip) skip)) skip) skip))))
  (branch coal (branch (branch skip (branch skip (branch (branch (branch (branch (branch skip
  coal) skip) (branch skip coal)) (branch skip coal)) (branch skip (branch skip (branch skip
  (branch coal skip))))))) (branch skip (branch (branch skip (branch skip (branch (branch skip
  coal) (branch skip (branch skip coal))))) skip)))))) (branch (branch (branch skip (branch
  (branch skip (branch skip (branch (branch (branch (branch coal skip) (branch (branch skip coal)
  skip)) skip) skip))) (branch (branch (branch (branch (branch skip coal) (branch (branch coal
  skip) (branch (branch coal skip) skip))) (branch (branch skip (branch (branch coal skip) skip))
  skip)) skip) (branch (branch skip (branch (branch (branch (branch skip coal) skip) skip) skip))
  skip)))) skip) (branch (branch (branch skip (branch (branch (branch skip (branch (branch (branch
  skip (branch coal skip)) skip) skip)) skip) (branch skip (branch (branch (branch skip (branch
  skip (branch skip coal))) skip) (branch (branch (branch skip coal) (branch skip (branch skip
  coal))) (branch coal skip)))))) (branch (branch (branch (branch (branch skip (branch skip
  (branch skip (branch skip coal)))) skip) skip) (branch (branch skip (branch skip (branch (branch
  skip (branch coal skip)) (branch coal skip)))) (branch (branch skip coal) (branch (branch skip
  coal) (branch (branch (branch skip coal) skip) (branch coal skip)))))) (branch (branch (branch
  (branch (branch skip coal) (branch (branch coal skip) (branch (branch coal skip) skip))) (branch
  skip coal)) (branch skip coal)) (branch coal skip)))) (branch (branch (branch (branch (branch
  (branch skip (branch (branch (branch skip coal) skip) (branch skip coal))) skip) skip) (branch
  skip (branch skip (branch skip (branch (branch skip (branch skip coal)) skip))))) (branch
  (branch skip (branch (branch skip (branch skip (branch skip (branch coal skip)))) skip)) (branch
  (branch (branch (branch (branch skip coal) (branch (branch coal skip) skip)) (branch skip coal))
  (branch skip coal)) (branch skip (branch skip (branch (branch skip (branch skip coal)) (branch
  coal skip))))))) (branch skip (branch (branch skip (branch (branch (branch (branch (branch skip
  coal) skip) skip) skip) (branch (branch skip coal) (branch (branch skip (branch skip coal))
  (branch skip coal))))) skip)))))) (branch (branch coal (branch (branch (branch (branch (branch
  (branch (branch skip (branch (branch (branch coal skip) skip) (branch coal skip))) skip) skip)
  skip) (branch (branch (branch skip coal) (branch (branch (branch skip coal) (branch (branch
  (branch skip coal) skip) (branch coal skip))) (branch coal skip))) (branch skip (branch (branch
  (branch skip (branch skip (branch skip coal))) skip) (branch (branch (branch skip coal) (branch
  skip (branch skip coal))) (branch coal skip)))))) skip) (branch (branch skip (branch skip
  (branch skip (branch (branch skip (branch (branch skip (branch skip coal)) skip)) skip))))
  (branch (branch (branch (branch skip (branch (branch (branch skip coal) (branch skip (branch
  skip coal))) skip)) (branch (branch coal skip) (branch (branch (branch skip coal) (branch
  (branch coal skip) skip)) (branch skip coal)))) (branch skip (branch skip (branch skip (branch
  skip (branch skip (branch coal skip))))))) (branch (branch (branch skip (branch skip (branch
  (branch (branch skip coal) skip) (branch skip coal)))) skip) (branch skip (branch (branch
  (branch skip (branch skip (branch skip coal))) skip) skip))))))) (branch (branch (branch (branch
  (branch (branch (branch (branch (branch skip (branch (branch coal skip) skip)) skip) skip) skip)
  (branch (branch skip (branch (branch (branch (branch skip coal) skip) (branch skip coal)) skip))
  (branch (branch coal skip) (branch (branch (branch skip (branch skip coal)) (branch skip coal))
  (branch coal skip))))) skip) (branch (branch (branch (branch (branch skip (branch skip (branch
  (branch coal skip) skip))) (branch (branch (branch (branch skip coal) skip) (branch coal skip))
  (branch coal skip))) skip) (branch skip (branch (branch (branch skip (branch (branch skip coal)
  skip)) skip) skip))) skip)) coal) (branch (branch coal (branch (branch skip (branch skip (branch
  (branch (branch (branch skip (branch coal skip)) skip) skip) (branch (branch skip coal) (branch
  (branch (branch skip coal) skip) (branch coal skip)))))) (branch (branch skip (branch (branch
  (branch (branch skip (branch skip coal)) (branch skip coal)) skip) skip)) skip))) (branch
  (branch (branch (branch skip (branch (branch skip (branch (branch skip (branch skip coal))
  (branch skip coal))) skip)) (branch skip (branch skip (branch (branch skip (branch skip (branch
  skip coal))) skip)))) coal) (branch (branch coal (branch (branch (branch (branch skip (branch
  (branch skip coal) skip)) skip) skip) skip)) (branch (branch skip coal) (branch (branch coal
  skip) (branch (branch skip coal) (branch (branch coal skip) (branch (branch skip coal) (branch
  (branch coal skip) skip)))))))))))) (branch (branch (branch (branch (branch (branch (branch
  (branch (branch (branch skip (branch (branch coal skip) (branch (branch skip coal) skip))) skip)
  (branch (branch (branch coal skip) (branch (branch coal skip) (branch skip (branch skip coal))))
  (branch coal skip))) (branch skip (branch (branch (branch (branch skip (branch coal skip)) skip)
  skip) skip))) (branch (branch coal skip) (branch (branch coal skip) (branch (branch (branch
  (branch (branch skip coal) skip) (branch skip coal)) (branch skip coal)) (branch coal skip)))))
  (branch (branch (branch skip (branch (branch (branch (branch skip (branch coal skip)) (branch
  coal skip)) (branch skip coal)) (branch skip (branch skip (branch (branch coal skip) skip)))))
  (branch skip (branch skip (branch skip (branch (branch (branch skip coal) skip) skip))))) skip))
  (branch (branch (branch (branch (branch (branch skip (branch (branch (branch coal skip) skip)
  skip)) skip) skip) coal) (branch (branch (branch skip coal) (branch (branch (branch skip coal)
  (branch (branch (branch skip coal) skip) (branch coal skip))) (branch coal skip))) (branch coal
  skip))) (branch coal (branch (branch skip (branch skip (branch (branch (branch skip (branch skip
  coal)) (branch skip coal)) skip))) (branch skip (branch (branch skip (branch skip (branch
  (branch skip coal) skip))) skip)))))) (branch (branch (branch skip (branch (branch skip (branch
  skip (branch (branch (branch (branch coal skip) skip) skip) skip))) (branch (branch (branch
  (branch (branch skip coal) (branch (branch coal skip) skip)) skip) skip) skip))) skip) (branch
  (branch (branch skip (branch skip (branch skip (branch skip (branch (branch (branch skip coal)
  skip) (branch coal skip)))))) (branch (branch skip (branch (branch skip (branch skip (branch
  skip (branch coal skip)))) (branch (branch skip coal) (branch (branch skip coal) (branch skip
  (branch coal skip)))))) (branch (branch (branch (branch (branch skip coal) (branch (branch coal
  skip) skip)) (branch skip coal)) (branch skip coal)) (branch coal skip)))) (branch (branch
  (branch (branch (branch (branch skip (branch skip (branch skip coal))) skip) skip) skip) (branch
  skip (branch (branch (branch (branch (branch skip coal) skip) (branch skip coal)) (branch skip
  coal)) (branch skip (branch skip (branch skip (branch coal skip))))))) (branch skip (branch
  (branch skip (branch skip (branch (branch skip coal) (branch skip (branch skip coal)))))
  skip)))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch skip (branch
  (branch coal skip) skip)) skip) (branch (branch (branch coal skip) (branch (branch coal skip)
  skip)) (branch coal skip))) skip) (branch (branch (branch (branch (branch (branch skip coal)
  skip) skip) skip) skip) skip)) skip) (branch (branch (branch skip coal) (branch (branch (branch
  skip coal) (branch (branch (branch skip coal) (branch skip (branch coal skip))) (branch coal
  skip))) (branch coal skip))) (branch (branch (branch skip (branch (branch skip (branch (branch
  coal skip) skip)) skip)) skip) (branch (branch (branch skip (branch (branch (branch skip coal)
  skip) (branch skip coal))) skip) (branch (branch (branch skip coal) (branch (branch skip (branch
  skip coal)) (branch skip coal))) (branch coal skip)))))) (branch (branch (branch (branch (branch
  skip (branch skip (branch (branch (branch coal skip) skip) (branch skip coal)))) (branch (branch
  skip coal) (branch (branch skip coal) (branch (branch skip (branch coal skip)) (branch skip
  coal))))) (branch skip (branch skip (branch (branch skip (branch (branch skip coal) skip))
  skip)))) (branch (branch (branch skip (branch (branch (branch skip (branch skip coal)) (branch
  coal skip)) skip)) skip) (branch skip (branch (branch skip (branch (branch (branch coal skip)
  skip) skip)) skip)))) (branch (branch skip (branch skip (branch (branch (branch skip coal)
  (branch (branch (branch coal skip) skip) (branch coal skip))) (branch skip (branch skip (branch
  (branch skip coal) skip)))))) skip))) (branch (branch skip (branch skip (branch (branch (branch
  skip (branch skip (branch (branch skip (branch coal skip)) skip))) skip) (branch (branch skip
  (branch (branch (branch (branch coal skip) skip) (branch skip coal)) skip)) skip)))) (branch
  (branch (branch (branch skip (branch (branch (branch skip coal) (branch (branch skip (branch
  skip coal)) (branch skip coal))) (branch skip (branch skip (branch skip (branch coal skip))))))
  (branch (branch coal skip) (branch (branch (branch skip coal) (branch (branch coal skip) (branch
  (branch skip coal) skip))) (branch skip coal)))) (branch (branch skip (branch skip (branch
  (branch skip (branch (branch coal skip) skip)) skip))) (branch (branch skip (branch skip (branch
  (branch coal skip) (branch skip (branch skip coal))))) skip))) (branch (branch (branch (branch
  skip (branch skip (branch (branch (branch coal skip) skip) (branch coal skip)))) skip) (branch
  (branch skip (branch (branch (branch skip (branch coal skip)) skip) skip)) skip)) (branch skip
  (branch (branch (branch (branch (branch (branch skip coal) skip) skip) skip) skip) skip)))))))
  (branch (branch (branch (branch (branch skip (branch skip (branch (branch skip (branch (branch
  (branch (branch coal skip) skip) skip) skip)) skip))) skip) skip) (branch (branch (branch
  (branch (branch (branch (branch skip (branch (branch (branch coal skip) skip) (branch coal
  skip))) skip) skip) skip) (branch (branch (branch skip coal) (branch (branch (branch skip coal)
  (branch (branch (branch skip coal) skip) (branch coal skip))) (branch coal skip))) (branch skip
  (branch (branch (branch skip (branch skip (branch skip coal))) skip) (branch (branch (branch
  skip coal) (branch skip (branch skip coal))) (branch coal skip)))))) (branch (branch (branch
  (branch (branch skip (branch skip (branch skip (branch skip coal)))) (branch (branch skip coal)
  (branch (branch skip coal) (branch skip (branch skip coal))))) skip) (branch (branch (branch
  skip (branch (branch skip (branch coal skip)) skip)) skip) skip)) (branch (branch skip (branch
  skip (branch (branch (branch skip coal) (branch skip (branch coal skip))) skip))) skip)))
  (branch (branch skip (branch skip (branch skip (branch (branch skip (branch (branch skip (branch
  skip coal)) skip)) skip)))) (branch (branch (branch (branch skip (branch (branch (branch skip
  coal) (branch skip (branch skip coal))) skip)) (branch (branch coal skip) (branch (branch
  (branch skip coal) (branch (branch coal skip) skip)) (branch skip coal)))) (branch skip (branch
  (branch skip (branch skip (branch (branch coal skip) skip))) skip))) (branch (branch (branch
  (branch skip (branch skip (branch skip (branch coal skip)))) skip) skip) skip))))) skip))))

/-- Exact minimal `CertTrie` certifying `c_10^(3) >= 100 / 1024`. -/
def certTrieTriple10 : CertTrie :=
  (branch (branch (branch (branch skip (branch skip (branch (branch skip (branch skip (branch skip
  (branch coal skip)))) skip))) (branch (branch coal skip) (branch (branch skip coal) (branch
  (branch coal skip) (branch (branch skip coal) (branch (branch coal skip) (branch (branch skip
  coal) skip))))))) (branch (branch (branch (branch (branch (branch skip (branch (branch coal
  skip) skip)) skip) (branch (branch (branch skip coal) (branch skip (branch coal skip))) (branch
  coal skip))) skip) (branch (branch (branch skip (branch (branch (branch skip coal) skip) skip))
  skip) skip)) skip)) (branch (branch (branch (branch (branch (branch skip (branch (branch coal
  skip) (branch (branch coal skip) skip))) skip) (branch (branch (branch skip coal) (branch
  (branch (branch skip coal) skip) (branch coal skip))) (branch coal skip))) skip) skip) (branch
  (branch (branch (branch (branch (branch skip (branch (branch coal skip) skip)) skip) (branch
  (branch (branch skip coal) (branch skip (branch coal skip))) (branch coal skip))) skip) (branch
  (branch (branch skip (branch (branch (branch skip coal) skip) skip)) skip) skip)) skip)))

/-- Exact minimal `CertTrie` certifying `c_15^(3) >= 4516 / 32768`. -/
def certTrieTriple15 : CertTrie :=
  (branch (branch (branch (branch (branch skip (branch (branch (branch skip (branch (branch skip
  (branch skip (branch (branch (branch (branch coal skip) skip) skip) skip))) (branch (branch
  (branch (branch (branch skip coal) (branch (branch coal skip) skip)) skip) skip) skip))) skip)
  (branch (branch (branch skip (branch skip (branch skip (branch skip (branch (branch (branch skip
  coal) skip) (branch coal skip)))))) (branch (branch skip (branch (branch skip (branch skip
  (branch skip (branch coal skip)))) (branch (branch skip coal) (branch (branch skip coal) (branch
  skip (branch coal skip)))))) (branch (branch (branch (branch (branch skip coal) (branch (branch
  coal skip) skip)) (branch skip coal)) (branch skip coal)) (branch coal skip)))) (branch (branch
  skip (branch skip (branch (branch (branch (branch (branch skip coal) skip) (branch skip coal))
  (branch skip coal)) (branch skip (branch skip (branch skip (branch coal skip))))))) (branch skip
  (branch (branch skip (branch skip (branch (branch skip coal) (branch skip (branch skip coal)))))
  skip)))))) (branch (branch (branch skip (branch (branch skip (branch skip (branch (branch
  (branch (branch coal skip) (branch (branch skip coal) skip)) skip) skip))) (branch (branch
  (branch (branch (branch skip coal) (branch (branch coal skip) (branch (branch coal skip) skip)))
  (branch (branch skip (branch (branch coal skip) skip)) skip)) skip) (branch (branch skip (branch
  (branch (branch (branch skip coal) skip) skip) skip)) skip)))) skip) (branch (branch (branch
  skip (branch (branch (branch skip (branch (branch (branch skip (branch coal skip)) skip) skip))
  skip) (branch skip (branch (branch (branch skip (branch skip (branch skip coal))) skip) (branch
  (branch (branch skip coal) (branch skip (branch skip coal))) (branch coal skip)))))) (branch
  (branch (branch (branch (branch skip (branch skip (branch skip (branch skip coal)))) skip) skip)
  (branch (branch skip (branch skip (branch (branch skip (branch coal skip)) (branch coal skip))))
  (branch (branch skip coal) (branch (branch skip coal) (branch (branch (branch skip coal) skip)
  (branch coal skip)))))) (branch (branch (branch (branch (branch skip coal) (branch (branch coal
  skip) (branch (branch coal skip) skip))) (branch skip coal)) (branch skip coal)) (branch coal
  skip)))) (branch (branch (branch (branch (branch (branch skip (branch (branch (branch skip coal)
  skip) (branch skip coal))) skip) skip) (branch skip (branch skip (branch skip (branch (branch
  skip (branch skip coal)) skip))))) (branch (branch skip (branch (branch skip (branch skip
  (branch skip (branch coal skip)))) skip)) (branch (branch (branch (branch (branch skip coal)
  (branch (branch coal skip) skip)) (branch skip coal)) (branch skip coal)) (branch skip (branch
  skip (branch (branch skip (branch skip coal)) (branch coal skip))))))) (branch skip (branch
  (branch skip (branch (branch (branch (branch (branch skip coal) skip) skip) skip) (branch
  (branch skip coal) (branch (branch skip (branch skip coal)) (branch skip coal))))) skip))))))
  (branch (branch coal (branch (branch (branch (branch (branch (branch (branch skip (branch
  (branch (branch coal skip) skip) (branch coal skip))) skip) skip) skip) (branch (branch (branch
  skip coal) (branch (branch (branch skip coal) (branch (branch (branch skip coal) skip) (branch
  coal skip))) (branch coal skip))) (branch skip (branch (branch (branch skip (branch skip (branch
  skip coal))) skip) (branch (branch (branch skip coal) (branch skip (branch skip coal))) (branch
  coal skip)))))) skip) (branch (branch skip (branch skip (branch skip (branch (branch skip
  (branch (branch skip (branch skip coal)) skip)) skip)))) (branch (branch (branch (branch skip
  (branch (branch (branch skip coal) (branch skip (branch skip coal))) skip)) (branch (branch coal
  skip) (branch (branch (branch skip coal) (branch (branch coal skip) skip)) (branch skip coal))))
  (branch skip (branch skip (branch skip (branch skip (branch skip (branch coal skip)))))))
  (branch (branch (branch skip (branch skip (branch (branch (branch skip coal) skip) (branch skip
  coal)))) skip) (branch skip (branch (branch (branch skip (branch skip (branch skip coal))) skip)
  skip))))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch skip (branch
  (branch coal skip) skip)) skip) skip) skip) (branch (branch skip (branch (branch (branch (branch
  skip coal) skip) (branch skip coal)) skip)) (branch (branch coal skip) (branch (branch (branch
  skip (branch skip coal)) (branch skip coal)) (branch coal skip))))) skip) (branch (branch
  (branch (branch (branch skip (branch skip (branch (branch coal skip) skip))) (branch (branch
  (branch (branch skip coal) skip) (branch coal skip)) (branch coal skip))) skip) (branch skip
  (branch (branch (branch skip (branch (branch skip coal) skip)) skip) skip))) skip)) coal)
  (branch (branch coal (branch (branch skip (branch skip (branch (branch (branch (branch skip
  (branch coal skip)) skip) skip) (branch (branch skip coal) (branch (branch (branch skip coal)
  skip) (branch coal skip)))))) (branch (branch skip (branch (branch (branch (branch skip (branch
  skip coal)) (branch skip coal)) skip) skip)) skip))) (branch (branch (branch (branch skip
  (branch (branch skip (branch (branch skip (branch skip coal)) (branch skip coal))) skip))
  (branch skip (branch skip (branch (branch skip (branch skip (branch skip coal))) skip)))) coal)
  (branch (branch coal (branch (branch (branch (branch skip (branch (branch skip coal) skip))
  skip) skip) skip)) (branch (branch skip coal) (branch (branch coal skip) (branch (branch skip
  coal) (branch (branch coal skip) (branch (branch skip coal) (branch (branch coal skip)
  skip)))))))))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch
  skip (branch (branch coal skip) (branch (branch skip coal) skip))) skip) (branch (branch (branch
  coal skip) (branch (branch coal skip) (branch skip (branch skip coal)))) (branch coal skip)))
  (branch skip (branch (branch (branch (branch skip (branch coal skip)) skip) skip) skip)))
  (branch (branch coal skip) (branch (branch coal skip) (branch (branch (branch (branch (branch
  skip coal) skip) (branch skip coal)) (branch skip coal)) (branch coal skip))))) (branch (branch
  (branch skip (branch (branch (branch (branch skip (branch coal skip)) (branch coal skip))
  (branch skip coal)) (branch skip (branch skip (branch (branch coal skip) skip))))) (branch skip
  (branch skip (branch skip (branch (branch (branch skip coal) skip) skip))))) skip)) (branch
  (branch (branch (branch (branch (branch skip (branch (branch (branch coal skip) skip) skip))
  skip) skip) coal) (branch (branch (branch skip coal) (branch (branch (branch skip coal) (branch
  (branch (branch skip coal) skip) (branch coal skip))) (branch coal skip))) (branch coal skip)))
  (branch coal (branch (branch skip (branch skip (branch (branch (branch skip (branch skip coal))
  (branch skip coal)) skip))) (branch skip (branch (branch skip (branch skip (branch (branch skip
  coal) skip))) skip)))))) (branch (branch (branch skip (branch (branch skip (branch skip (branch
  (branch (branch (branch coal skip) skip) skip) skip))) (branch (branch (branch (branch (branch
  skip coal) (branch (branch coal skip) skip)) skip) skip) skip))) skip) (branch (branch (branch
  skip (branch skip (branch skip (branch skip (branch (branch (branch skip coal) skip) (branch
  coal skip)))))) (branch (branch skip (branch (branch skip (branch skip (branch skip (branch coal
  skip)))) (branch (branch skip coal) (branch (branch skip coal) (branch skip (branch coal
  skip)))))) (branch (branch (branch (branch (branch skip coal) (branch (branch coal skip) skip))
  (branch skip coal)) (branch skip coal)) (branch coal skip)))) (branch (branch (branch (branch
  (branch (branch skip (branch skip (branch skip coal))) skip) skip) skip) (branch skip (branch
  (branch (branch (branch (branch skip coal) skip) (branch skip coal)) (branch skip coal)) (branch
  skip (branch skip (branch skip (branch coal skip))))))) (branch skip (branch (branch skip
  (branch skip (branch (branch skip coal) (branch skip (branch skip coal))))) skip)))))) (branch
  (branch (branch (branch (branch (branch (branch (branch (branch skip (branch (branch coal skip)
  skip)) skip) (branch (branch (branch coal skip) (branch (branch coal skip) skip)) (branch coal
  skip))) skip) (branch (branch (branch (branch (branch (branch skip coal) skip) skip) skip) skip)
  skip)) skip) (branch (branch (branch skip coal) (branch (branch (branch skip coal) (branch
  (branch (branch skip coal) (branch skip (branch coal skip))) (branch coal skip))) (branch coal
  skip))) (branch (branch (branch skip (branch (branch skip (branch (branch coal skip) skip))
  skip)) skip) (branch (branch (branch skip (branch (branch (branch skip coal) skip) (branch skip
  coal))) skip) (branch (branch (branch skip coal) (branch (branch skip (branch skip coal))
  (branch skip coal))) (branch coal skip)))))) skip) (branch (branch skip (branch skip (branch
  (branch (branch skip (branch skip (branch (branch skip (branch coal skip)) skip))) skip) (branch
  (branch skip (branch (branch (branch (branch coal skip) skip) (branch skip coal)) skip))
  skip)))) (branch (branch (branch (branch skip (branch (branch (branch skip coal) (branch (branch
  skip (branch skip coal)) (branch skip coal))) (branch skip (branch skip (branch skip (branch
  coal skip)))))) (branch (branch coal skip) (branch (branch (branch skip coal) (branch (branch
  coal skip) (branch (branch skip coal) skip))) (branch skip coal)))) skip) (branch (branch skip
  (branch (branch skip (branch (branch (branch skip (branch coal skip)) skip) skip)) skip))
  skip))))) (branch (branch skip (branch (branch (branch (branch (branch (branch (branch skip
  (branch (branch (branch coal skip) skip) (branch coal skip))) skip) skip) skip) (branch (branch
  (branch skip coal) (branch (branch (branch skip coal) (branch (branch (branch skip coal) skip)
  (branch coal skip))) (branch coal skip))) (branch skip (branch (branch (branch skip (branch skip
  (branch skip coal))) skip) (branch (branch (branch skip coal) (branch skip (branch skip coal)))
  (branch coal skip)))))) (branch (branch (branch (branch (branch skip (branch skip (branch skip
  (branch skip coal)))) (branch (branch skip coal) (branch (branch skip coal) (branch skip (branch
  skip coal))))) skip) (branch (branch (branch skip (branch (branch skip (branch coal skip))
  skip)) skip) skip)) (branch (branch skip (branch skip (branch (branch (branch skip coal) (branch
  skip (branch coal skip))) skip))) skip))) (branch (branch skip (branch skip (branch skip (branch
  (branch skip (branch (branch skip (branch skip coal)) skip)) skip)))) (branch (branch (branch
  (branch skip (branch (branch (branch skip coal) (branch skip (branch skip coal))) skip)) (branch
  (branch coal skip) (branch (branch (branch skip coal) (branch (branch coal skip) skip)) (branch
  skip coal)))) (branch skip (branch (branch skip (branch skip (branch (branch coal skip) skip)))
  skip))) (branch (branch (branch (branch skip (branch skip (branch skip (branch coal skip))))
  skip) skip) skip))))) skip))) (branch (branch (branch (branch (branch (branch (branch (branch
  (branch (branch (branch (branch skip (branch skip (branch coal skip))) skip) (branch (branch
  coal skip) (branch (branch skip coal) (branch (branch skip coal) skip)))) skip) (branch (branch
  (branch coal skip) (branch (branch coal skip) (branch (branch (branch skip coal) skip) (branch
  skip coal)))) (branch coal skip))) (branch skip (branch (branch (branch (branch (branch skip
  (branch skip coal)) (branch coal skip)) skip) skip) skip))) (branch (branch coal (branch skip
  (branch skip (branch skip (branch (branch (branch skip coal) skip) skip))))) (branch (branch
  coal skip) (branch (branch (branch (branch (branch skip coal) (branch (branch coal skip) skip))
  (branch skip coal)) (branch skip coal)) (branch coal skip))))) (branch (branch (branch (branch
  skip (branch (branch skip (branch (branch skip (branch skip coal)) skip)) skip)) (branch (branch
  (branch (branch (branch (branch skip coal) skip) (branch coal skip)) (branch coal skip)) (branch
  skip coal)) (branch skip (branch skip (branch (branch coal skip) (branch (branch coal skip)
  skip)))))) (branch (branch skip (branch skip (branch skip (branch skip (branch (branch coal
  skip) skip))))) (branch skip (branch skip (branch (branch (branch skip coal) (branch skip
  (branch skip coal))) skip))))) (branch (branch (branch skip (branch skip (branch (branch skip
  (branch (branch coal skip) skip)) skip))) skip) skip))) (branch (branch (branch (branch (branch
  (branch skip (branch (branch (branch coal skip) (branch (branch coal skip) skip)) skip)) skip)
  (branch skip (branch (branch skip (branch skip (branch skip (branch coal skip)))) skip))) coal)
  (branch (branch (branch skip coal) (branch (branch (branch skip coal) (branch (branch (branch
  skip coal) (branch skip (branch coal skip))) (branch coal skip))) (branch coal skip))) (branch
  coal (branch (branch (branch skip (branch (branch (branch skip coal) skip) skip)) skip) skip))))
  (branch coal (branch (branch skip (branch skip (branch (branch (branch (branch (branch skip
  coal) skip) (branch skip coal)) (branch skip coal)) (branch skip (branch skip (branch skip
  (branch coal skip))))))) (branch skip (branch (branch skip (branch skip (branch (branch skip
  coal) (branch skip (branch skip coal))))) skip)))))) (branch (branch (branch skip (branch
  (branch skip (branch skip (branch (branch (branch (branch coal skip) (branch (branch skip coal)
  skip)) skip) skip))) (branch (branch (branch skip (branch (branch skip (branch (branch coal
  skip) skip)) skip)) skip) skip))) skip) (branch (branch skip (branch skip (branch (branch
  (branch skip (branch skip (branch (branch skip (branch coal skip)) skip))) skip) (branch (branch
  skip (branch (branch (branch (branch coal skip) skip) (branch skip coal)) skip)) skip))))
  (branch (branch (branch skip (branch skip (branch skip (branch skip (branch (branch skip (branch
  skip coal)) skip))))) (branch skip (branch skip (branch skip (branch skip (branch (branch skip
  (branch skip coal)) (branch coal skip))))))) skip)))) (branch (branch (branch (branch (branch
  (branch (branch (branch (branch skip (branch (branch coal skip) (branch (branch skip coal)
  skip))) skip) skip) skip) (branch (branch skip (branch (branch (branch (branch skip coal)
  (branch (branch skip coal) skip)) (branch skip coal)) (branch (branch (branch skip (branch coal
  skip)) skip) skip))) (branch (branch coal skip) (branch (branch (branch (branch (branch skip
  coal) skip) (branch skip coal)) (branch skip coal)) (branch coal skip))))) skip) (branch (branch
  (branch (branch (branch skip (branch skip (branch (branch coal skip) (branch skip (branch skip
  coal))))) (branch (branch (branch (branch skip coal) (branch skip (branch coal skip))) (branch
  coal skip)) (branch coal skip))) (branch (branch skip (branch (branch skip (branch (branch coal
  skip) skip)) skip)) skip)) (branch (branch skip (branch skip (branch (branch (branch skip
  (branch coal skip)) skip) skip))) (branch (branch (branch skip (branch (branch skip coal)
  (branch (branch coal skip) skip))) skip) skip))) (branch skip (branch skip (branch skip (branch
  (branch (branch (branch skip (branch coal skip)) skip) skip) skip)))))) (branch (branch (branch
  (branch (branch (branch (branch skip (branch (branch (branch coal skip) skip) (branch coal
  skip))) skip) skip) skip) (branch (branch (branch skip coal) (branch (branch (branch skip coal)
  (branch (branch (branch skip coal) skip) (branch coal skip))) (branch coal skip))) (branch skip
  (branch (branch (branch skip (branch skip (branch skip coal))) skip) (branch (branch (branch
  skip coal) (branch skip (branch skip coal))) (branch coal skip)))))) skip) (branch (branch skip
  (branch skip (branch skip (branch (branch skip (branch (branch skip (branch skip coal)) skip))
  skip)))) (branch (branch (branch (branch skip (branch (branch (branch skip coal) (branch skip
  (branch skip coal))) skip)) (branch (branch coal skip) (branch (branch (branch skip coal)
  (branch (branch coal skip) skip)) (branch skip coal)))) (branch skip (branch skip (branch skip
  (branch skip (branch skip (branch coal skip))))))) (branch (branch (branch skip (branch skip
  (branch (branch (branch skip coal) skip) (branch skip coal)))) skip) (branch skip (branch
  (branch (branch skip (branch skip (branch skip coal))) skip) skip))))))) (branch (branch (branch
  (branch (branch (branch (branch (branch (branch skip (branch (branch coal skip) skip)) skip)
  skip) skip) (branch (branch skip (branch (branch (branch (branch skip coal) skip) (branch skip
  coal)) skip)) (branch (branch coal skip) (branch (branch (branch skip (branch skip coal))
  (branch skip coal)) (branch coal skip))))) skip) (branch (branch (branch (branch (branch skip
  (branch skip (branch (branch coal skip) skip))) (branch (branch (branch (branch skip coal) skip)
  (branch coal skip)) (branch coal skip))) skip) (branch skip (branch (branch (branch skip (branch
  (branch skip coal) skip)) skip) skip))) skip)) (branch (branch skip (branch (branch skip (branch
  (branch skip (branch skip (branch (branch skip coal) skip))) skip)) (branch (branch (branch
  (branch (branch (branch skip coal) skip) (branch coal skip)) skip) skip) (branch (branch skip
  coal) (branch (branch (branch skip coal) (branch skip (branch skip coal))) (branch coal
  skip)))))) (branch (branch (branch skip (branch skip (branch (branch (branch (branch skip coal)
  skip) skip) skip))) (branch (branch (branch (branch (branch (branch skip coal) skip) (branch
  skip coal)) (branch skip coal)) (branch skip (branch skip (branch (branch skip coal) skip))))
  skip)) skip))) (branch (branch (branch (branch skip (branch (branch (branch (branch (branch skip
  (branch skip coal)) skip) skip) (branch (branch (branch (branch skip coal) skip) (branch skip
  coal)) (branch skip coal))) skip)) (branch skip (branch skip (branch (branch skip (branch
  (branch (branch skip coal) skip) (branch skip coal))) skip)))) (branch (branch skip (branch skip
  (branch (branch (branch (branch skip (branch coal skip)) skip) skip) (branch (branch skip coal)
  (branch (branch (branch skip coal) skip) (branch coal skip)))))) (branch (branch skip (branch
  (branch (branch (branch skip (branch skip coal)) (branch skip coal)) skip) skip)) skip)))
  (branch (branch (branch (branch skip (branch (branch skip (branch (branch skip (branch skip
  coal)) (branch skip coal))) skip)) (branch skip (branch skip (branch (branch skip (branch skip
  (branch skip coal))) skip)))) (branch (branch (branch (branch skip (branch (branch skip coal)
  (branch skip (branch skip coal)))) skip) skip) (branch skip (branch skip (branch (branch (branch
  skip (branch coal skip)) skip) skip))))) (branch (branch (branch (branch (branch (branch skip
  (branch skip (branch skip coal))) skip) skip) skip) (branch (branch (branch (branch skip (branch
  (branch skip coal) skip)) skip) skip) skip)) skip)))))) (branch (branch (branch (branch (branch
  (branch (branch (branch (branch (branch skip (branch (branch coal skip) (branch (branch skip
  coal) skip))) skip) (branch (branch (branch coal skip) (branch (branch coal skip) (branch skip
  (branch skip coal)))) (branch coal skip))) (branch skip (branch (branch (branch (branch skip
  (branch coal skip)) skip) skip) skip))) (branch (branch coal skip) (branch (branch coal skip)
  (branch (branch (branch (branch (branch skip coal) skip) (branch skip coal)) (branch skip coal))
  (branch coal skip))))) (branch (branch (branch skip (branch (branch (branch (branch skip (branch
  coal skip)) (branch coal skip)) (branch skip coal)) (branch skip (branch skip (branch (branch
  coal skip) skip))))) (branch skip (branch skip (branch skip (branch (branch (branch skip coal)
  skip) skip))))) skip)) (branch (branch (branch (branch (branch (branch skip (branch (branch
  (branch coal skip) skip) skip)) skip) skip) coal) (branch (branch (branch skip coal) (branch
  (branch (branch skip coal) (branch (branch (branch skip coal) skip) (branch coal skip))) (branch
  coal skip))) (branch coal skip))) (branch coal (branch (branch skip (branch skip (branch (branch
  (branch skip (branch skip coal)) (branch skip coal)) skip))) (branch skip (branch (branch skip
  (branch skip (branch (branch skip coal) skip))) skip)))))) (branch (branch (branch skip (branch
  (branch skip (branch skip (branch (branch (branch (branch coal skip) skip) skip) skip))) (branch
  (branch (branch (branch (branch skip coal) (branch (branch coal skip) skip)) skip) skip) skip)))
  skip) (branch (branch (branch skip (branch skip (branch skip (branch skip (branch (branch
  (branch skip coal) skip) (branch coal skip)))))) (branch (branch skip (branch (branch skip
  (branch skip (branch skip (branch coal skip)))) (branch (branch skip coal) (branch (branch skip
  coal) (branch skip (branch coal skip)))))) (branch (branch (branch (branch (branch skip coal)
  (branch (branch coal skip) skip)) (branch skip coal)) (branch skip coal)) (branch coal skip))))
  (branch (branch (branch (branch (branch (branch skip (branch skip (branch skip coal))) skip)
  skip) skip) (branch skip (branch (branch (branch (branch (branch skip coal) skip) (branch skip
  coal)) (branch skip coal)) (branch skip (branch skip (branch skip (branch coal skip)))))))
  (branch skip (branch (branch skip (branch skip (branch (branch skip coal) (branch skip (branch
  skip coal))))) skip)))))) (branch (branch (branch (branch (branch (branch (branch (branch
  (branch skip (branch (branch coal skip) skip)) skip) (branch (branch (branch coal skip) (branch
  (branch coal skip) skip)) (branch coal skip))) skip) (branch (branch (branch (branch (branch
  (branch skip coal) skip) skip) skip) skip) skip)) skip) (branch (branch (branch skip coal)
  (branch (branch (branch skip coal) (branch (branch (branch skip coal) (branch skip (branch coal
  skip))) (branch coal skip))) (branch coal skip))) (branch (branch (branch skip (branch (branch
  skip (branch (branch coal skip) skip)) skip)) skip) (branch (branch (branch skip (branch (branch
  (branch skip coal) skip) (branch skip coal))) skip) (branch (branch (branch skip coal) (branch
  (branch skip (branch skip coal)) (branch skip coal))) (branch coal skip)))))) (branch (branch
  (branch (branch (branch skip (branch skip (branch (branch (branch coal skip) skip) (branch skip
  coal)))) (branch (branch skip coal) (branch (branch skip coal) (branch (branch skip (branch coal
  skip)) (branch skip coal))))) (branch skip (branch skip (branch (branch skip (branch (branch
  skip coal) skip)) skip)))) (branch (branch (branch skip (branch (branch (branch skip (branch
  skip coal)) (branch coal skip)) skip)) skip) (branch skip (branch (branch skip (branch (branch
  (branch coal skip) skip) skip)) skip)))) (branch (branch skip (branch skip (branch (branch
  (branch skip coal) (branch (branch (branch coal skip) skip) (branch coal skip))) (branch skip
  (branch skip (branch (branch skip coal) skip)))))) skip))) (branch (branch skip (branch skip
  (branch (branch (branch skip (branch skip (branch (branch skip (branch coal skip)) skip))) skip)
  (branch (branch skip (branch (branch (branch (branch coal skip) skip) (branch skip coal)) skip))
  skip)))) (branch (branch (branch (branch skip (branch (branch (branch skip coal) (branch (branch
  skip (branch skip coal)) (branch skip coal))) (branch skip (branch skip (branch skip (branch
  coal skip)))))) (branch (branch coal skip) (branch (branch (branch skip coal) (branch (branch
  coal skip) (branch (branch skip coal) skip))) (branch skip coal)))) (branch (branch skip (branch
  skip (branch (branch skip (branch (branch coal skip) skip)) skip))) (branch (branch skip (branch
  skip (branch (branch coal skip) (branch skip (branch skip coal))))) skip))) (branch (branch
  (branch (branch skip (branch skip (branch (branch (branch coal skip) skip) (branch coal skip))))
  skip) (branch (branch skip (branch (branch (branch skip (branch coal skip)) skip) skip)) skip))
  (branch skip (branch (branch (branch (branch (branch (branch skip coal) skip) skip) skip) skip)
  skip))))))) (branch (branch skip (branch (branch (branch skip (branch (branch (branch skip
  (branch (branch (branch skip (branch coal skip)) skip) skip)) skip) (branch skip (branch (branch
  (branch skip (branch skip (branch skip coal))) skip) (branch (branch (branch skip coal) (branch
  skip (branch skip coal))) (branch coal skip)))))) (branch (branch (branch (branch (branch skip
  (branch skip (branch skip (branch skip coal)))) skip) skip) skip) (branch (branch skip (branch
  skip (branch (branch (branch skip coal) (branch skip (branch coal skip))) skip))) skip))) skip))
  skip))))

end CertTrieInstances

/-- Pure-kernel `rfl` verification of all four pair `CertTrie` certificates (`K = 3, 5, 10, 15`). -/
theorem certTriePair_valid_and_mass :
    (certTriePair3.checkPair 3 0 1 0 0 1 1 = true ∧ certTriePair3.mass 3 = 1) ∧
    (certTriePair5.checkPair 5 0 1 0 0 1 1 = true ∧ certTriePair5.mass 5 = 8) ∧
    (certTriePair10.checkPair 10 0 1 0 0 1 1 = true ∧ certTriePair10.mass 10 = 351) ∧
    (certTriePair15.checkPair 15 0 1 0 0 1 1 = true ∧ certTriePair15.mass 15 = 12450) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Pure-kernel `rfl` verification of both triple `CertTrie` certificates (`K = 10, 15`). -/
theorem certTrieTriple_valid_and_mass :
    (certTrieTriple10.checkTriple 10 0 1 0 0 1 1 0 1 2 = true ∧ certTrieTriple10.mass 10 = 100) ∧
    (certTrieTriple15.checkTriple 15 0 1 0 0 1 1 0 1 2 = true ∧ certTrieTriple15.mass 15 = 4516) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- 1-step unfolding lemmas so depth-3 splits expand in O(1) without reducing depth-12 calls. -/
private theorem exactCoalPairCount_step {rem o0 p0 b0 o1 p1 b1 : ℕ}
    (hne : (o0 == o1 && b0 == b1) = false) :
    exactCoalPairCount (rem + 1) o0 p0 b0 o1 p1 b1 =
      exactCoalPairCount rem (trieStep o0 p0 b0 0).1 (trieStep o0 p0 b0 0).2.1 (trieStep o0 p0 b0 0).2.2
        (trieStep o1 p1 b1 0).1 (trieStep o1 p1 b1 0).2.1 (trieStep o1 p1 b1 0).2.2 +
      exactCoalPairCount rem (trieStep o0 p0 b0 1).1 (trieStep o0 p0 b0 1).2.1 (trieStep o0 p0 b0 1).2.2
        (trieStep o1 p1 b1 1).1 (trieStep o1 p1 b1 1).2.1 (trieStep o1 p1 b1 1).2.2 := by
  conv_lhs => unfold exactCoalPairCount
  simp [hne]

private theorem exactCoalTripleCount_step {rem o0 p0 b0 o1 p1 b1 o2 p2 b2 : ℕ}
    (hne : (o0 == o1 && b0 == b1 && o0 == o2 && b0 == b2) = false) :
    exactCoalTripleCount (rem + 1) o0 p0 b0 o1 p1 b1 o2 p2 b2 =
      exactCoalTripleCount rem (trieStep o0 p0 b0 0).1 (trieStep o0 p0 b0 0).2.1 (trieStep o0 p0 b0 0).2.2
        (trieStep o1 p1 b1 0).1 (trieStep o1 p1 b1 0).2.1 (trieStep o1 p1 b1 0).2.2
        (trieStep o2 p2 b2 0).1 (trieStep o2 p2 b2 0).2.1 (trieStep o2 p2 b2 0).2.2 +
      exactCoalTripleCount rem (trieStep o0 p0 b0 1).1 (trieStep o0 p0 b0 1).2.1 (trieStep o0 p0 b0 1).2.2
        (trieStep o1 p1 b1 1).1 (trieStep o1 p1 b1 1).2.1 (trieStep o1 p1 b1 1).2.2
        (trieStep o2 p2 b2 1).1 (trieStep o2 p2 b2 1).2.1 (trieStep o2 p2 b2 1).2.2 := by
  conv_lhs => unfold exactCoalTripleCount
  simp [hne]

/-- Depth-3 expansion helpers so `exactCoalPairCount 15` and `exactCoalTripleCount 15` evaluate
via 8 fast depth-12 pure-kernel `rfl` sub-problems. -/
private theorem exactCoalPairCount_15_split :
    exactCoalPairCount 15 0 1 0 0 1 1 =
      ((exactCoalPairCount 12 0 1 0 2 9 2 + exactCoalPairCount 12 1 3 2 1 3 2) +
       (exactCoalPairCount 12 1 3 1 2 9 4 + exactCoalPairCount 12 2 9 8 3 27 26)) +
      ((exactCoalPairCount 12 2 9 2 1 3 1 + exactCoalPairCount 12 1 3 2 2 9 8) +
       (exactCoalPairCount 12 2 9 4 1 3 2 + exactCoalPairCount 12 3 27 26 0 1 1)) := by
  rw [exactCoalPairCount_step (rem := 14) rfl]
  simp only [trieStep, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv]
  rw [exactCoalPairCount_step (rem := 13) rfl, exactCoalPairCount_step (rem := 13) rfl]
  simp only [trieStep, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv]
  rw [exactCoalPairCount_step (rem := 12) rfl, exactCoalPairCount_step (rem := 12) rfl,
      exactCoalPairCount_step (rem := 12) rfl, exactCoalPairCount_step (rem := 12) rfl]
  simp only [trieStep, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv]

private theorem exactCoalPair15_b0 : exactCoalPairCount 12 0 1 0 2 9 2 = 329 := rfl
private theorem exactCoalPair15_b1 : exactCoalPairCount 12 1 3 2 1 3 2 = 4096 := rfl
private theorem exactCoalPair15_b2 : exactCoalPairCount 12 1 3 1 2 9 4 = 2197 := rfl
private theorem exactCoalPair15_b3 : exactCoalPairCount 12 2 9 8 3 27 26 = 2157 := rfl
private theorem exactCoalPair15_b4 : exactCoalPairCount 12 2 9 2 1 3 1 = 855 := rfl
private theorem exactCoalPair15_b5 : exactCoalPairCount 12 1 3 2 2 9 8 = 2157 := rfl
private theorem exactCoalPair15_b6 : exactCoalPairCount 12 2 9 4 1 3 2 = 583 := rfl
private theorem exactCoalPair15_b7 : exactCoalPairCount 12 3 27 26 0 1 1 = 76 := rfl

private theorem exactCoalTripleCount_15_split :
    exactCoalTripleCount 15 0 1 0 0 1 1 0 1 2 =
      ((exactCoalTripleCount 12 0 1 0 2 9 2 1 3 1 + exactCoalTripleCount 12 1 3 2 1 3 2 2 9 8) +
       (exactCoalTripleCount 12 1 3 1 2 9 4 1 3 2 + exactCoalTripleCount 12 2 9 8 3 27 26 0 1 1)) +
      ((exactCoalTripleCount 12 2 9 2 1 3 1 2 9 4 + exactCoalTripleCount 12 1 3 2 2 9 8 3 27 26) +
       (exactCoalTripleCount 12 2 9 4 1 3 2 1 3 2 + exactCoalTripleCount 12 3 27 26 0 1 1 2 9 11)) := by
  rw [exactCoalTripleCount_step (rem := 14) rfl]
  simp only [trieStep, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv]
  rw [exactCoalTripleCount_step (rem := 13) rfl, exactCoalTripleCount_step (rem := 13) rfl]
  simp only [trieStep, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv]
  rw [exactCoalTripleCount_step (rem := 12) rfl, exactCoalTripleCount_step (rem := 12) rfl,
      exactCoalTripleCount_step (rem := 12) rfl, exactCoalTripleCount_step (rem := 12) rfl]
  simp only [trieStep, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv]

private theorem exactCoalTriple15_b0 : exactCoalTripleCount 12 0 1 0 2 9 2 1 3 1 = 191 := rfl
private theorem exactCoalTriple15_b1 : exactCoalTripleCount 12 1 3 2 1 3 2 2 9 8 = 2157 := rfl
private theorem exactCoalTriple15_b2 : exactCoalTripleCount 12 1 3 1 2 9 4 1 3 2 = 544 := rfl
private theorem exactCoalTriple15_b3 : exactCoalTripleCount 12 2 9 8 3 27 26 0 1 1 = 75 := rfl
private theorem exactCoalTriple15_b4 : exactCoalTripleCount 12 2 9 2 1 3 1 2 9 4 = 733 := rfl
private theorem exactCoalTriple15_b5 : exactCoalTripleCount 12 1 3 2 2 9 8 3 27 26 = 220 := rfl
private theorem exactCoalTriple15_b6 : exactCoalTripleCount 12 2 9 4 1 3 2 1 3 2 = 583 := rfl
private theorem exactCoalTriple15_b7 : exactCoalTripleCount 12 3 27 26 0 1 1 2 9 11 = 13 := rfl

/-- Exact consecutive-pair coalescence counts at `K = 3, 5, 10, 15`:
`c_3^{(2)} = 1 / 8`, `c_5^{(2)} = 8 / 32 = 1 / 4`, `c_{10}^{(2)} = 351 / 1024 > 1 / 3`,
`c_{15}^{(2)} = 12450 / 32768 > 3 / 8`! -/
theorem coalTupleCount_pair_exact :
    coalTupleCount 3 2 = 1 ∧
    coalTupleCount 5 2 = 8 ∧
    coalTupleCount 10 2 = 351 ∧
    coalTupleCount 15 2 = 12450 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coalTupleCount_two_eq]; rfl
  · rw [coalTupleCount_two_eq]; rfl
  · rw [coalTupleCount_two_eq]; rfl
  · rw [coalTupleCount_two_eq, exactCoalPairCount_15_split,
      exactCoalPair15_b0, exactCoalPair15_b1, exactCoalPair15_b2, exactCoalPair15_b3,
      exactCoalPair15_b4, exactCoalPair15_b5, exactCoalPair15_b6, exactCoalPair15_b7]

/-- Exact consecutive-triple coalescence counts at `K = 10, 15`:
`c_{10}^{(3)} = 100 / 1024` and `c_{15}^{(3)} = 4516 / 32768 > 1 / 8`! -/
theorem coalTupleCount_triple_exact :
    coalTupleCount 10 3 = 100 ∧
    coalTupleCount 15 3 = 4516 := by
  refine ⟨?_, ?_⟩
  · rw [coalTupleCount_three_eq]; rfl
  · rw [coalTupleCount_three_eq, exactCoalTripleCount_15_split,
      exactCoalTriple15_b0, exactCoalTriple15_b1, exactCoalTriple15_b2, exactCoalTriple15_b3,
      exactCoalTriple15_b4, exactCoalTriple15_b5, exactCoalTriple15_b6, exactCoalTriple15_b7]

/-- Exact rational density forms (`c_3 = 1/8`, `c_5 = 1/4`, `c_{10}^{(2)} = 351/1024 > 1/3`,
`c_{15}^{(2)} = 12450/32768 > 3/8`, `c_{10}^{(3)} = 100/1024`, `c_{15}^{(3)} = 4516/32768 > 1/8`). -/
theorem coalTupleDensity_certified :
    (coalTupleCount 3 2 : ℝ) / (2 ^ 3 : ℝ) = 1 / 8 ∧
    (coalTupleCount 5 2 : ℝ) / (2 ^ 5 : ℝ) = 1 / 4 ∧
    (coalTupleCount 10 2 : ℝ) / (2 ^ 10 : ℝ) = 351 / 1024 ∧
    (1 / 3 : ℝ) < (coalTupleCount 10 2 : ℝ) / (2 ^ 10 : ℝ) ∧
    (coalTupleCount 15 2 : ℝ) / (2 ^ 15 : ℝ) = 12450 / 32768 ∧
    (3 / 8 : ℝ) < (coalTupleCount 15 2 : ℝ) / (2 ^ 15 : ℝ) ∧
    (coalTupleCount 10 3 : ℝ) / (2 ^ 10 : ℝ) = 100 / 1024 ∧
    (coalTupleCount 15 3 : ℝ) / (2 ^ 15 : ℝ) = 4516 / 32768 ∧
    (1 / 8 : ℝ) < (coalTupleCount 15 3 : ℝ) / (2 ^ 15 : ℝ) := by
  obtain ⟨h3, h5, h10, h15⟩ := coalTupleCount_pair_exact
  obtain ⟨ht10, ht15⟩ := coalTupleCount_triple_exact
  rw [h3, h5, h10, h15, ht10, ht15]
  norm_num

/-- General `lowerNatDensity` bridge from `coalTupleCount k L`:
the predicate `IsCoalescingTuple k L` has `lowerNatDensity ≥ (coalTupleCount k L : ℝ) / (2 ^ k : ℝ)`! -/
theorem lowerNatDensity_isCoalescingTuple_ge (k L : ℕ) :
    (coalTupleCount k L : ℝ) / (2 ^ k : ℝ) ≤
      lowerNatDensity (fun n : ℕ => IsCoalescingTuple k L n) := by
  have hM : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  set R : Finset ℕ := (Finset.range (2 ^ k)).filter (IsCoalescingTuple k L)
  have hR_lt : ∀ r ∈ R, r < 2 ^ k := fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hR_sat : ∀ m : ℕ, 1 ≤ m → ∀ r ∈ R, IsCoalescingTuple k L (2 ^ k * m + r) := by
    intro m _ r hr
    exact isCoalescingTuple_lift (Finset.mem_filter.mp hr).2 m
  have hge := lowerNatDensity_ge_of_mod_set hM R hR_lt 1 hR_sat
  simpa [R, coalTupleCount] using hge

/-- General `lowerNatDensity` bridge for identical `totalStoppingTime` across `L` consecutive integers:
all `n = 2^k * m + r` with `IsCoalescingTuple k L r` and `m ≥ 2^k` satisfy
`∀ j < L, totalStoppingTime (n + j) = totalStoppingTime n`! -/
theorem lowerNatDensity_totalStoppingTime_eq_tuple_ge (k L : ℕ) :
    (coalTupleCount k L : ℝ) / (2 ^ k : ℝ) ≤
      lowerNatDensity (fun n : ℕ => ∀ j < L, totalStoppingTime (n + j) = totalStoppingTime n) := by
  have hM : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  set R : Finset ℕ := (Finset.range (2 ^ k)).filter (IsCoalescingTuple k L)
  have hR_lt : ∀ r ∈ R, r < 2 ^ k := fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hR_sat : ∀ m : ℕ, 2 ^ k ≤ m → ∀ r ∈ R,
      ∀ j < L, totalStoppingTime (2 ^ k * m + r + j) = totalStoppingTime (2 ^ k * m + r) := by
    intro m hm r hr j hj
    have hcoal : IsCoalescingTuple k L r := (Finset.mem_filter.mp hr).2
    have hspec := isCoalescingTuple_collatz_and_stoppingTime hcoal m hj
    have ho_le : compOddCount k (2 ^ k * m + r) ≤ k := by
      have hrec : ∀ (t x : ℕ), compOddCount t x ≤ t := by
        intro t
        induction t with
        | zero => intro _; simp [compOddCount]
        | succ t ih =>
          intro x
          rw [compOddCount_succ_right]
          have := ih x
          split_ifs <;> omega
      exact hrec k (2 ^ k * m + r)
    have h2T : 2 ^ (k + compOddCount k (2 ^ k * m + r)) ≤ 2 ^ k * m + r := by
      calc 2 ^ (k + compOddCount k (2 ^ k * m + r))
          ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
        _ ≤ 2 ^ k * m := Nat.mul_le_mul_left (2 ^ k) hm
        _ ≤ 2 ^ k * m + r := Nat.le_add_right _ _
    exact hspec.2.2 h2T
  have hge := lowerNatDensity_ge_of_mod_set
    (P := fun n : ℕ => ∀ j < L, totalStoppingTime (n + j) = totalStoppingTime n) hM R hR_lt (2 ^ k) hR_sat
  simpa [R, coalTupleCount] using hge

/-- **Headline Pair-Coalescence Density Theorem (`[CF2]` / `[CE4]`)**:
Strictly more than `3 / 8` (`≥ 12450 / 32768`) of all consecutive integer pairs `(n, n + 1)`
strictly coalesce in `≤ 15` compressed steps with equal `compOddCount 15` and equal `totalStoppingTime`! -/
theorem lowerNatDensity_coalescingPair_gt_three_eighths :
    (3 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => IsCoalescingTuple 15 2 n) ∧
    (3 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => totalStoppingTime (n + 1) = totalStoppingTime n) := by
  have h1 := lowerNatDensity_isCoalescingTuple_ge 15 2
  have h2 := lowerNatDensity_totalStoppingTime_eq_tuple_ge 15 2
  have hmono : lowerNatDensity (fun n : ℕ => ∀ j < 2, totalStoppingTime (n + j) = totalStoppingTime n) ≤
      lowerNatDensity (fun n : ℕ => totalStoppingTime (n + 1) = totalStoppingTime n) :=
    lowerNatDensity_mono_imp fun _ h => h 1 (by omega)
  have hgt : (3 / 8 : ℝ) < (coalTupleCount 15 2 : ℝ) / (2 ^ 15 : ℝ) :=
    coalTupleDensity_certified.2.2.2.2.2.1
  exact ⟨lt_of_lt_of_le hgt h1, lt_of_lt_of_le hgt (le_trans h2 hmono)⟩

/-- **Headline Triple-Coalescence Density Theorem (`[CF2]`)**:
Strictly more than `1 / 8` (`≥ 4516 / 32768`) of all consecutive integer triples `(n, n + 1, n + 2)`
strictly coalesce in `≤ 15` compressed steps with equal `compOddCount 15` and equal `totalStoppingTime`! -/
theorem lowerNatDensity_coalescingTriple_gt_one_eighth :
    (1 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => IsCoalescingTuple 15 3 n) ∧
    (1 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => totalStoppingTime (n + 1) = totalStoppingTime n ∧
      totalStoppingTime (n + 2) = totalStoppingTime n) := by
  have h1 := lowerNatDensity_isCoalescingTuple_ge 15 3
  have h2 := lowerNatDensity_totalStoppingTime_eq_tuple_ge 15 3
  have hmono : lowerNatDensity (fun n : ℕ => ∀ j < 3, totalStoppingTime (n + j) = totalStoppingTime n) ≤
      lowerNatDensity (fun n : ℕ => totalStoppingTime (n + 1) = totalStoppingTime n ∧
        totalStoppingTime (n + 2) = totalStoppingTime n) :=
    lowerNatDensity_mono_imp fun _ h => ⟨h 1 (by omega), h 2 (by omega)⟩
  have hgt : (1 / 8 : ℝ) < (coalTupleCount 15 3 : ℝ) / (2 ^ 15 : ℝ) :=
    coalTupleDensity_certified.2.2.2.2.2.2.2.2
  exact ⟨lt_of_lt_of_le hgt h1, lt_of_lt_of_le hgt (le_trans h2 hmono)⟩

end CertTrieCoalescenceDensity

/-!
===============================================================================
PART 3: `D`-POWER SYMBOLIC MERGE GADGETS & INFINITE PROGRESSIONS UP TO `L = 53`
===============================================================================
-/

section DPowerSymbolicMergeGadgets

/-! ### 3.1 Fast Pure-Kernel Simulator & Direct Minimal `L`-Tuple Progressions (`L = 2..23`) -/

/-- Fast structural-recursion simulator returning `(o + compOddCount k n, compIter k n)`. -/
def fastCompSim : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, o, n => (o, n)
  | k + 1, o, n =>
    match n % 2 with
    | 0 => fastCompSim k o (n / 2)
    | _ => fastCompSim k (o + 1) ((3 * n + 1) / 2)

theorem fastCompSim_eq (k o n : ℕ) :
    fastCompSim k o n = (o + compOddCount k n, compIter k n) := by
  induction k generalizing o n with
  | zero => simp [fastCompSim, compOddCount, compIter]
  | succ k ih =>
    unfold fastCompSim
    rw [compOddCount, compIter_succ]
    rcases hm : n % 2 with _ | m
    · simp only
      rw [ih]
      have hstep : compStep n = n / 2 := by unfold compStep; simp [hm]
      simp [hstep]
    · simp only
      rw [ih]
      have hstep : compStep n = (3 * n + 1) / 2 := by unfold compStep; simp [hm]
      simp [hstep, add_assoc]

/-- Pure-kernel range checker verifying `∀ j < L, fastCompSim k 0 (r + j) == (o, y)`. -/
def checkTupleRange (k r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | L + 1, o, y =>
    let res := fastCompSim k 0 (r + L)
    (res.1 == o && res.2 == y) && checkTupleRange k r L o y

theorem checkTupleRange_sound {k r L o y : ℕ} (h : checkTupleRange k r L o y = true) :
    ∀ j < L, compOddCount k (r + j) = o ∧ compIter k (r + j) = y := by
  induction L with
  | zero => intro j hj; omega
  | succ L ih =>
    unfold checkTupleRange at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hoL, hyL⟩, hrest⟩ := h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjL
    · exact ih hrest j hlt
    · rw [hjL]
      have hsim := fastCompSim_eq k 0 (r + L)
      simp only [zero_add] at hsim
      rw [hsim] at hoL hyL
      exact ⟨hoL, hyL⟩

theorem isCoalescingTuple_of_checkTupleRange {k r L o y : ℕ} (hL : 1 ≤ L)
    (h : checkTupleRange k r L o y = true) :
    IsCoalescingTuple k L r ∧ compOddCount k r = o ∧ compIter k r = y := by
  have hall := checkTupleRange_sound h
  have h0 := hall 0 (by omega)
  simp only [add_zero] at h0
  refine ⟨fun j hj => ?_, h0.1, h0.2⟩
  have hj' := hall j hj
  exact ⟨hj'.1.trans h0.1.symm, hj'.2.trans h0.2.symm⟩

/-- **Certified Direct Infinite Progressions (`[CE3.1]`)**:
explicit infinite arithmetic progressions of `L` consecutive strictly coalescing integers for
`L ∈ {2, 3, 5, 6, 7, 9, 11, 12, 23}` (`∀ m j, j < L → compIter K (2^K m + r + j) = 3^o m + y`)! -/
theorem certified_direct_coalescing_progressions :
    (IsCoalescingTuple 3 2 4 ∧ compOddCount 3 4 = 1 ∧ compIter 3 4 = 2) ∧
    (IsCoalescingTuple 5 3 4 ∧ compOddCount 5 4 = 2 ∧ compIter 5 4 = 2) ∧
    (IsCoalescingTuple 8 5 98 ∧ compOddCount 8 98 = 3 ∧ compIter 8 98 = 11) ∧
    (IsCoalescingTuple 11 6 386 ∧ compOddCount 11 386 = 5 ∧ compIter 11 386 = 47) ∧
    (IsCoalescingTuple 13 7 3988 ∧ compOddCount 13 3988 = 5 ∧ compIter 13 3988 = 119) ∧
    (IsCoalescingTuple 15 9 1680 ∧ compOddCount 15 1680 = 6 ∧ compIter 15 1680 = 38) ∧
    (IsCoalescingTuple 16 11 10640 ∧ compOddCount 16 10640 = 6 ∧ compIter 16 10640 = 119) ∧
    (IsCoalescingTuple 17 12 7088 ∧ compOddCount 17 7088 = 7 ∧ compIter 17 7088 = 119) ∧
    (IsCoalescingTuple 20 23 614402 ∧ compOddCount 20 614402 = 8 ∧ compIter 20 614402 = 3845) :=
  ⟨isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide),
   isCoalescingTuple_of_checkTupleRange (by omega) (by decide)⟩

/-! ### 3.2 Exact `D`-Power Symbolic Merge-Gadget Engine (`D = 0, 1, 2, 3`) & Giant Lifts up to `L = 53` -/

/-- Pure-kernel checker for a `D`-power symbolic merge gadget `(D, S, x₀, o_add, y_out)`:
verifies `∀ c ≤ D, ∀ add ∈ {1, 2}, compOddCount S (3^c * x₀ + add) + c = o_add ∧
compIter S (3^c * x₀ + add) = y_out`. -/
def checkDPowerGadget (S x₀ o_add y_out : ℕ) : ℕ → Bool
  | 0 =>
    let r1 := fastCompSim S 0 (x₀ + 1)
    let r2 := fastCompSim S 0 (x₀ + 2)
    r1.1 == o_add && r1.2 == y_out && r2.1 == o_add && r2.2 == y_out
  | c + 1 =>
    let p := 3 ^ (c + 1) * x₀
    let r1 := fastCompSim S 0 (p + 1)
    let r2 := fastCompSim S 0 (p + 2)
    (r1.1 + (c + 1) == o_add && r1.2 == y_out && r2.1 + (c + 1) == o_add && r2.2 == y_out) &&
      checkDPowerGadget S x₀ o_add y_out c

/-- Soundness of `checkDPowerGadget`: every `c ≤ D` and `add ∈ {1, 2}` merges symbolically for ALL `t : ℕ`
to `compOddCount S (3^c * (2^S * t + x₀) + add) + c = o_add` and
`compIter S (3^c * (2^S * t + x₀) + add) = 3^o_add * t + y_out`! -/
theorem dPower_gadget_symbolic_merge {D S x₀ o_add y_out : ℕ}
    (hg : checkDPowerGadget S x₀ o_add y_out D = true) :
    ∀ c ≤ D, ∀ add : ℕ, add = 1 ∨ add = 2 → ∀ t : ℕ,
      compOddCount S (3 ^ c * (2 ^ S * t + x₀) + add) + c = o_add ∧
      compIter S (3 ^ c * (2 ^ S * t + x₀) + add) = 3 ^ o_add * t + y_out := by
  have hbase : ∀ c ≤ D, ∀ add : ℕ, add = 1 ∨ add = 2 →
      compOddCount S (3 ^ c * x₀ + add) + c = o_add ∧
      compIter S (3 ^ c * x₀ + add) = y_out := by
    induction D with
    | zero =>
      intro c hc add hadd
      have hc0 : c = 0 := by omega
      subst hc0
      unfold checkDPowerGadget at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      obtain ⟨⟨⟨ho1, hy1⟩, ho2⟩, hy2⟩ := hg
      have hs1 := fastCompSim_eq S 0 (x₀ + 1)
      have hs2 := fastCompSim_eq S 0 (x₀ + 2)
      simp only [zero_add] at hs1 hs2
      rw [hs1] at ho1 hy1
      rw [hs2] at ho2 hy2
      rcases hadd with rfl | rfl <;> simpa using And.intro (by assumption) (by assumption)
    | succ D ih =>
      unfold checkDPowerGadget at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      obtain ⟨⟨⟨⟨ho1, hy1⟩, ho2⟩, hy2⟩, hrest⟩ := hg
      intro c hc add hadd
      rcases Nat.lt_or_eq_of_le hc with hlt | rfl
      · exact ih hrest c (Nat.le_of_lt_succ hlt) add hadd
      · have hs1 := fastCompSim_eq S 0 (3 ^ (D + 1) * x₀ + 1)
        have hs2 := fastCompSim_eq S 0 (3 ^ (D + 1) * x₀ + 2)
        simp only [zero_add] at hs1 hs2
        rw [hs1] at ho1 hy1
        rw [hs2] at ho2 hy2
        rcases hadd with rfl | rfl
        · exact ⟨ho1, hy1⟩
        · exact ⟨ho2, hy2⟩
  intro c hc add hadd t
  obtain ⟨ho0, hy0⟩ := hbase c hc add hadd
  have hrew : 3 ^ c * (2 ^ S * t + x₀) + add = 2 ^ S * (3 ^ c * t) + (3 ^ c * x₀ + add) := by ring
  rw [hrew, compOddCount_add_two_pow_mul, compIter_add_two_pow_mul, hy0]
  refine ⟨ho0, ?_⟩
  have hpow : 3 ^ compOddCount S (3 ^ c * x₀ + add) * (3 ^ c * t) = 3 ^ o_add * t := by
    rw [← mul_assoc, ← pow_add, ho0]
  rw [hpow]

/-- Pure-kernel lift checker verifying that all `L` consecutive integers `a₀, …, a₀ + L - 1`
land in `{1, 2}` after `E` steps with odd count in `[c₀, c₀ + D]`. -/
def checkLiftRange (E a₀ c₀ D : ℕ) : ℕ → Bool
  | 0 => true
  | L + 1 =>
    let res := fastCompSim E 0 (a₀ + L)
    (c₀ ≤ res.1 && res.1 - c₀ ≤ D && (res.2 == 1 || res.2 == 2)) &&
      checkLiftRange E a₀ c₀ D L

theorem checkLiftRange_sound {E a₀ c₀ D L : ℕ} (h : checkLiftRange E a₀ c₀ D L = true) :
    ∀ j < L,
      c₀ ≤ compOddCount E (a₀ + j) ∧
      compOddCount E (a₀ + j) - c₀ ≤ D ∧
      (compIter E (a₀ + j) = 1 ∨ compIter E (a₀ + j) = 2) := by
  induction L with
  | zero => intro j hj; omega
  | succ L ih =>
    unfold checkLiftRange at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hlo, hhi⟩, hy⟩, hrest⟩ := h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjL
    · exact ih hrest j hlt
    · rw [hjL]
      have hs := fastCompSim_eq E 0 (a₀ + L)
      simp only [zero_add] at hs
      rw [hs] at hlo hhi hy
      exact ⟨hlo, hhi, hy⟩

/-- **Exact `D`-Power Symbolic Merge-Gadget Lifting Theorem (`[CE3.2]`)**:
Given a valid `D`-power gadget `(D, S, x₀, o_add, y_out)`, a valid `E`-step lift range
`[a₀, a₀ + L - 1]` landing in `{1, 2}` with odd counts in `[c₀, c₀ + D]`, and a base multiplier
`M₀` satisfying `M₀ * 3^c₀ ≡ x₀ (mod 2^S)`, setting `K := E + S`, `r := 2^E * M₀ + a₀`,
`q₀ := M₀ * 3^c₀ / 2^S`, ALL `L` consecutive integers in the infinite arithmetic progression
`2^K * m + r + j` (`j < L`, `m : ℕ`) strictly coalesce in `K` steps to the EXACT SAME value
`3^(c₀ + o_add) * m + (3^o_add * q₀ + y_out)` with EXACT SAME odd count `c₀ + o_add`! -/
theorem dPower_merge_gadget_lift {D S x₀ o_add y_out E a₀ L c₀ M₀ : ℕ} (hL : 1 ≤ L)
    (hg : checkDPowerGadget S x₀ o_add y_out D = true)
    (hl : checkLiftRange E a₀ c₀ D L = true)
    (hmod : M₀ * 3 ^ c₀ % 2 ^ S = x₀) :
    let K := E + S
    let r := 2 ^ E * M₀ + a₀
    let q₀ := M₀ * 3 ^ c₀ / 2 ^ S
    IsCoalescingTuple K L r ∧
    (∀ m : ℕ, ∀ j < L,
      compOddCount K (2 ^ K * m + r + j) = c₀ + o_add ∧
      compIter K (2 ^ K * m + r + j) = 3 ^ (c₀ + o_add) * m + (3 ^ o_add * q₀ + y_out)) := by
  intro K r q₀
  have hmerge := dPower_gadget_symbolic_merge hg
  have hlift := checkLiftRange_sound hl
  have hdiv_eq : M₀ * 3 ^ c₀ = 2 ^ S * q₀ + x₀ := by
    have := Nat.div_add_mod (M₀ * 3 ^ c₀) (2 ^ S)
    rw [hmod] at this
    exact this.symm
  have hmain : ∀ m : ℕ, ∀ j < L,
      compOddCount K (2 ^ K * m + r + j) = c₀ + o_add ∧
      compIter K (2 ^ K * m + r + j) = 3 ^ (c₀ + o_add) * m + (3 ^ o_add * q₀ + y_out) := by
    intro m j hj
    obtain ⟨hc_lo, hc_hi, hadd⟩ := hlift j hj
    set c := compOddCount E (a₀ + j) - c₀
    have hoc_eq : compOddCount E (a₀ + j) = c₀ + c := by omega
    set M := 2 ^ S * m + M₀
    have hN_eq : 2 ^ K * m + r + j = 2 ^ E * M + (a₀ + j) := by
      dsimp only [K, r, M]
      rw [pow_add]
      ring
    have hE_odd : compOddCount E (2 ^ K * m + r + j) = c₀ + c := by
      rw [hN_eq, compOddCount_add_two_pow_mul, hoc_eq]
    have hE_val : compIter E (2 ^ K * m + r + j) =
        3 ^ c * (2 ^ S * (3 ^ c₀ * m + q₀) + x₀) + compIter E (a₀ + j) := by
      rw [hN_eq, compIter_add_two_pow_mul, hoc_eq]
      have hM3 : 3 ^ c₀ * M = 2 ^ S * (3 ^ c₀ * m + q₀) + x₀ := by
        dsimp only [M]
        have : 3 ^ c₀ * (2 ^ S * m + M₀) = 2 ^ S * (3 ^ c₀ * m) + M₀ * 3 ^ c₀ := by ring
        rw [this, hdiv_eq]
        ring
      calc 3 ^ (c₀ + c) * M + compIter E (a₀ + j)
          = 3 ^ c * (3 ^ c₀ * M) + compIter E (a₀ + j) := by rw [pow_add]; ring
        _ = 3 ^ c * (2 ^ S * (3 ^ c₀ * m + q₀) + x₀) + compIter E (a₀ + j) := by rw [hM3]
    obtain ⟨hS_odd, hS_val⟩ := hmerge c hc_hi (compIter E (a₀ + j)) hadd (3 ^ c₀ * m + q₀)
    constructor
    · dsimp only [K]
      rw [compOddCount_add_right, hE_odd, hE_val]
      omega
    · have hiter_split : compIter K (2 ^ K * m + r + j) =
          compIter S (compIter E (2 ^ K * m + r + j)) := by
        rw [← compIter_add, show S + E = K by dsimp only [K]; omega]
      rw [hiter_split, hE_val, hS_val, pow_add]
      ring
  refine ⟨fun j hj => ?_, hmain⟩
  have h0 := hmain 0 0 (by omega)
  have hj' := hmain 0 j hj
  simp only [mul_zero, zero_add, add_zero] at h0 hj'
  exact ⟨hj'.1.trans h0.1.symm, hj'.2.trans h0.2.symm⟩

/-- All four certified `D`-power symbolic merge gadgets (`D = 0, 1, 2, 3`, `[CE3.2]`). -/
theorem certified_dPower_gadgets :
    checkDPowerGadget 4 1 2 2 0 = true ∧
    checkDPowerGadget 7 49 3 11 1 = true ∧
    checkDPowerGadget 11 315 5 38 2 = true ∧
    checkDPowerGadget 17 59001 8 2954 3 = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **Certified Giant Infinite Consecutive Coalescing Progressions (`L = 25, 27, 30, 34, 53`, `[CE3.2]`)**:
1. **`L = 25`** (`D = 1`, `K = 22`, `o = 9`, `r = 819202`),
2. **`L = 27`** (`D = 0`, `K = 54`, `o = 23`, `[100780..100806]`),
3. **`L = 30`** (`D = 1`, `K = 85`, `o = 40`, `[198658..198687]`),
4. **`L = 34`** (`D = 2`, `K = 89`, `o = 41`, `[180927..180960]`),
5. **`L = 53` Consecutive Integers** (`D = 3`, `K = 107`, `o = 51`, `[120833..120885]`, `M₀ = 31131`)! -/
theorem certified_giant_coalescing_progressions :
    IsCoalescingTuple 22 25 (2 ^ 15 * 25 + 2) ∧
    IsCoalescingTuple 54 27 (2 ^ 50 * 11 + 100780) ∧
    IsCoalescingTuple 85 30 (2 ^ 78 * 75 + 198658) ∧
    IsCoalescingTuple 89 34 (2 ^ 78 * 587 + 180927) ∧
    IsCoalescingTuple 107 53 (2 ^ 90 * 31131 + 120833) := by
  have h25 := dPower_merge_gadget_lift (D := 1) (S := 7) (x₀ := 49) (o_add := 3) (y_out := 11)
    (E := 15) (a₀ := 2) (L := 25) (c₀ := 6) (M₀ := 25) (by omega)
    certified_dPower_gadgets.2.1 (by decide) (by norm_num)
  have h27 := dPower_merge_gadget_lift (D := 0) (S := 4) (x₀ := 1) (o_add := 2) (y_out := 2)
    (E := 50) (a₀ := 100780) (L := 27) (c₀ := 21) (M₀ := 11) (by omega)
    certified_dPower_gadgets.1 (by decide) (by norm_num)
  have h30 := dPower_merge_gadget_lift (D := 1) (S := 7) (x₀ := 49) (o_add := 3) (y_out := 11)
    (E := 78) (a₀ := 198658) (L := 30) (c₀ := 37) (M₀ := 75) (by omega)
    certified_dPower_gadgets.2.1 (by decide) (by norm_num)
  have h34 := dPower_merge_gadget_lift (D := 2) (S := 11) (x₀ := 315) (o_add := 5) (y_out := 38)
    (E := 78) (a₀ := 180927) (L := 34) (c₀ := 36) (M₀ := 587) (by omega)
    certified_dPower_gadgets.2.2.1 (by decide) (by norm_num)
  have h53 := dPower_merge_gadget_lift (D := 3) (S := 17) (x₀ := 59001) (o_add := 8) (y_out := 2954)
    (E := 90) (a₀ := 120833) (L := 53) (c₀ := 43) (M₀ := 31131) (by omega)
    certified_dPower_gadgets.2.2.2 (by decide) (by norm_num)
  exact ⟨h25.1, h27.1, h30.1, h34.1, h53.1⟩

/-- Headline `L = 53` infinite progression with explicit affine output formula (`K = 107, o = 51`):
for EVERY `m : ℕ` and ALL `53` consecutive offsets `0 ≤ j < 53`,
`compOddCount 107 (2^107 * m + 2^90 * 31131 + 120833 + j) = 51` and all `53` values agree! -/
theorem certified_53_consecutive_coalescing_progression :
    let r53 := 2 ^ 90 * 31131 + 120833
    IsCoalescingTuple 107 53 r53 ∧
    (∀ m : ℕ, ∀ j < 53,
      compOddCount 107 (2 ^ 107 * m + r53 + j) = 51 ∧
      compIter 107 (2 ^ 107 * m + r53 + j) = compIter 107 (2 ^ 107 * m + r53)) := by
  intro r53
  have h53 := dPower_merge_gadget_lift (D := 3) (S := 17) (x₀ := 59001) (o_add := 8) (y_out := 2954)
    (E := 90) (a₀ := 120833) (L := 53) (c₀ := 43) (M₀ := 31131) (by omega)
    certified_dPower_gadgets.2.2.2 (by decide) (by norm_num)
  refine ⟨h53.1, fun m j hj => ?_⟩
  have h0 := h53.2 m 0 (by omega)
  have hj' := h53.2 m j hj
  simp only [add_zero] at h0
  exact ⟨hj'.1, hj'.2.trans h0.2.symm⟩

end DPowerSymbolicMergeGadgets

/-!
===============================================================================
PART 4: STARK ALGEBRAIC COALESCENCE DICHOTOMY (`3x ± 1` vs `5x ± 1` vs `7x ± 1`)
===============================================================================
We formalize the complete algebraic theory of consecutive-integer coalescence
for general compressed affine Collatz maps `T_{a,b}(x) = x/2` (even) or
`(a*x + b)/2` (odd) on `ℤ` (`[CF4]`):
1. **Theorem 1 (`+1 ↔ -1` Reflection Bijection)**:
   `coalPairCount a (-b) k = coalPairCount a b k` for ALL odd `a, b : ℤ` and
   ALL `k : ℕ` (in particular `coalPairCount a (-1) k = coalPairCount a 1 k`).
2. **Theorem 2 (Exact Mersenne `o = 1` Law)**:
   For odd `a ≥ 3`, `o = 1` consecutive coalescence exists for `a*x + 1` (and
   for `a*x - 1`) IFF `∃ s ≥ 2, a = 2^s - 1`, with explicit universal witness
   `2^(s+1) * m + 2^s` and `2^(s+1) * m + 2^s + 1` coalescing in `s + 1` steps
   to `(2^s - 1) * m + 2^(s - 1)` — launching `3x ± 1` at `k = 3` and `7x ± 1`
   at `k = 4`, while blocking `5x ± 1` (`5 ≠ 2^s - 1`).
3. **Theorem 3 (Complete Elementary `v_2` Obstruction for `5x ± 1`)**:
   - ZERO `o ∈ {0, 1, 2, 3}` consecutive coalescing pairs for `5x ± 1` across
     ALL horizons `k : ℕ` and ALL `r : ℤ`;
   - Exact zero count `coalPairCount 5 1 k = coalPairCount 5 (-1) k = 0` for
     ALL `1 ≤ k ≤ 10`, juxtaposed with `coalPairCount 3 1 3 = 1` and
     `coalPairCount 7 1 4 = 1`;
   - Exact global minimum `o = 4, k = 11` witness `(909, 910) mod 2048`
     (`625*m + 278`) for `5x + 1` and reflected `(1138, 1139) mod 2048`
     (`625*m + 347`) for `5x - 1`, with `coalPairCount 5 (±1) 11 = 1`.
-/

section GeneralAxPlusBCoalescenceDichotomy

/-- Compressed affine `a*x + b` step on `ℤ` (for odd `a, b : ℤ`). -/
def affCompStep (a b x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (a * x + b) / 2

/-- `k`-step iterate of the compressed affine `a*x + b` map on `ℤ`. -/
def affCompIter (a b : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => affCompIter a b k (affCompStep a b x)

/-- Number of odd steps during the first `k` compressed `a*x + b` steps from `x`. -/
def affCompOddCount (a b : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 0 then 0 else 1) + affCompOddCount a b k (affCompStep a b x)

/-- Strictly increasing list of step indices `0 ≤ i_0 < ⋯ < i_{o-1} < k` where the
compressed `a*x + b` trajectory from `x` visits an odd integer. -/
def affCompOddSteps (a b : ℤ) : ℕ → ℤ → List ℕ
  | 0, _ => []
  | k + 1, x =>
    let rest := (affCompOddSteps a b k (affCompStep a b x)).map (· + 1)
    if x % 2 = 0 then rest else 0 :: rest

/-- Weighted trajectory correction polynomial `∑_{t=0}^{o-1} a^{o-1-t} * 2^{i_t}`. -/
def evalCorrList (a : ℤ) : List ℕ → ℤ
  | [] => 0
  | i :: rest => a ^ rest.length * (2 : ℤ) ^ i + evalCorrList a rest

theorem affCompIter_succ_right (a b : ℤ) (k : ℕ) (x : ℤ) :
    affCompIter a b (k + 1) x = affCompStep a b (affCompIter a b k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (affCompStep a b x)

theorem affCompOddCount_succ_right (a b : ℤ) (k : ℕ) (x : ℤ) :
    affCompOddCount a b (k + 1) x =
      affCompOddCount a b k x + (if affCompIter a b k x % 2 = 0 then 0 else 1) := by
  induction k generalizing x with
  | zero => simp [affCompOddCount, affCompIter]
  | succ k ih =>
    change (if x % 2 = 0 then 0 else 1) + affCompOddCount a b (k + 1) (affCompStep a b x) =
      (if x % 2 = 0 then 0 else 1) + affCompOddCount a b k (affCompStep a b x) +
        (if affCompIter a b k (affCompStep a b x) % 2 = 0 then 0 else 1)
    rw [ih (affCompStep a b x)]
    omega

theorem affCompIter_add (a b : ℤ) (m n : ℕ) (x : ℤ) :
    affCompIter a b (m + n) x = affCompIter a b m (affCompIter a b n x) := by
  induction n generalizing x with
  | zero => simp [affCompIter]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    exact ih (affCompStep a b x)

theorem affCompOddCount_add (a b : ℤ) (m n : ℕ) (x : ℤ) :
    affCompOddCount a b (m + n) x =
      affCompOddCount a b n x + affCompOddCount a b m (affCompIter a b n x) := by
  induction n generalizing x with
  | zero => simp [affCompOddCount, affCompIter]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [affCompOddCount, affCompIter]
    rw [ih (affCompStep a b x)]
    omega

theorem affCompOddSteps_length (a b : ℤ) (k : ℕ) (x : ℤ) :
    (affCompOddSteps a b k x).length = affCompOddCount a b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [affCompOddSteps, affCompOddCount]
    by_cases hx : x % 2 = 0 <;> simp [hx, ih, add_comm]

theorem affCompOddSteps_pairwise (a b : ℤ) (k : ℕ) (x : ℤ) :
    (affCompOddSteps a b k x).Pairwise (· < ·) := by
  induction k generalizing x with
  | zero => simp [affCompOddSteps]
  | succ k ih =>
    simp only [affCompOddSteps]
    have hmap : ((affCompOddSteps a b k (affCompStep a b x)).map (· + 1)).Pairwise (· < ·) :=
      List.pairwise_map.mpr ((ih (affCompStep a b x)).imp fun huv => by omega)
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte]; exact hmap
    · simp only [hx, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hmap⟩
      rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
      omega

theorem evalCorrList_map_succ (a : ℤ) (L : List ℕ) :
    evalCorrList a (L.map (· + 1)) = 2 * evalCorrList a L := by
  induction L with
  | nil => simp [evalCorrList]
  | cons i rest ih =>
    simp only [List.map_cons, evalCorrList, List.length_map, ih, pow_succ']
    ring

/-- Fundamental exact affine trajectory identity for `a*x + b` (`a, b` odd):
`2^k * T_{a,b}^k(x) = a^{o(k, x)} * x + b * evalCorrList a (affCompOddSteps a b k x)`. -/
theorem two_pow_mul_affCompIter {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (k : ℕ) (x : ℤ) :
    (2 : ℤ) ^ k * affCompIter a b k x =
      a ^ (affCompOddCount a b k x) * x + b * evalCorrList a (affCompOddSteps a b k x) := by
  induction k generalizing x with
  | zero => simp [affCompIter, affCompOddCount, affCompOddSteps, evalCorrList]
  | succ k ih =>
    have hstep := ih (affCompStep a b x)
    simp only [affCompIter, affCompOddCount, affCompOddSteps]
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, zero_add]
      have h2x : 2 * affCompStep a b x = x := by
        unfold affCompStep; simp only [hx, ↓reduceIte]; omega
      calc (2 : ℤ) ^ (k + 1) * affCompIter a b k (affCompStep a b x)
          = 2 * ((2 : ℤ) ^ k * affCompIter a b k (affCompStep a b x)) := by rw [pow_succ']; ring
        _ = 2 * (a ^ affCompOddCount a b k (affCompStep a b x) * affCompStep a b x +
              b * evalCorrList a (affCompOddSteps a b k (affCompStep a b x))) := by rw [hstep]
        _ = a ^ affCompOddCount a b k (affCompStep a b x) * (2 * affCompStep a b x) +
              b * (2 * evalCorrList a (affCompOddSteps a b k (affCompStep a b x))) := by ring
        _ = a ^ affCompOddCount a b k (affCompStep a b x) * x +
              b * evalCorrList a ((affCompOddSteps a b k (affCompStep a b x)).map (· + 1)) := by
            rw [h2x, evalCorrList_map_succ]
    · simp only [hx, ↓reduceIte]
      have h2axb : 2 * affCompStep a b x = a * x + b := by
        unfold affCompStep; simp only [hx, ↓reduceIte]
        have hev : (a * x + b) % 2 = 0 := by
          have : x % 2 = 1 := by omega
          have hmul : (a * x) % 2 = 1 := by rw [Int.mul_emod, ha, this]; norm_num
          omega
        omega
      have hlen : ((affCompOddSteps a b k (affCompStep a b x)).map (· + 1)).length =
          affCompOddCount a b k (affCompStep a b x) := by
        rw [List.length_map, affCompOddSteps_length]
      calc (2 : ℤ) ^ (k + 1) * affCompIter a b k (affCompStep a b x)
          = 2 * ((2 : ℤ) ^ k * affCompIter a b k (affCompStep a b x)) := by rw [pow_succ']; ring
        _ = 2 * (a ^ affCompOddCount a b k (affCompStep a b x) * affCompStep a b x +
              b * evalCorrList a (affCompOddSteps a b k (affCompStep a b x))) := by rw [hstep]
        _ = a ^ affCompOddCount a b k (affCompStep a b x) * (2 * affCompStep a b x) +
              b * (2 * evalCorrList a (affCompOddSteps a b k (affCompStep a b x))) := by ring
        _ = a ^ affCompOddCount a b k (affCompStep a b x) * (a * x + b) +
              b * evalCorrList a ((affCompOddSteps a b k (affCompStep a b x)).map (· + 1)) := by
            rw [h2axb, evalCorrList_map_succ]
        _ = a ^ (1 + affCompOddCount a b k (affCompStep a b x)) * x +
              b * evalCorrList a (0 :: (affCompOddSteps a b k (affCompStep a b x)).map (· + 1)) := by
            simp only [evalCorrList, hlen, pow_zero, mul_one, pow_add, pow_one]
            ring

theorem affCompStep_add_two_mul (a b x m : ℤ) :
    affCompStep a b (x + 2 * m) = affCompStep a b x + (if x % 2 = 0 then 1 else a) * m := by
  unfold affCompStep
  have hmod : (x + 2 * m) % 2 = x % 2 := by omega
  rw [hmod]
  by_cases hx : x % 2 = 0
  · simp only [hx, ↓reduceIte, one_mul]; omega
  · simp only [hx, ↓reduceIte]
    have hrew : a * (x + 2 * m) + b = (a * x + b) + (a * m) * 2 := by ring
    rw [hrew, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]

theorem affCompOddCount_add_two_pow_mul (a b : ℤ) (k : ℕ) (x m : ℤ) :
    affCompOddCount a b k (x + (2 : ℤ) ^ k * m) = affCompOddCount a b k x := by
  induction k generalizing x m with
  | zero => simp [affCompOddCount]
  | succ k ih =>
    have hrew : x + (2 : ℤ) ^ (k + 1) * m = x + 2 * ((2 : ℤ) ^ k * m) := by rw [pow_succ']; ring
    rw [hrew]
    simp only [affCompOddCount]
    have hmod : (x + 2 * ((2 : ℤ) ^ k * m)) % 2 = x % 2 := by omega
    rw [hmod, affCompStep_add_two_mul]
    have hrew2 : affCompStep a b x + (if x % 2 = 0 then 1 else a) * ((2 : ℤ) ^ k * m) =
        affCompStep a b x + (2 : ℤ) ^ k * ((if x % 2 = 0 then 1 else a) * m) := by ring
    rw [hrew2, ih]

theorem affCompIter_add_two_pow_mul (a b : ℤ) (k : ℕ) (x m : ℤ) :
    affCompIter a b k (x + (2 : ℤ) ^ k * m) =
      affCompIter a b k x + a ^ (affCompOddCount a b k x) * m := by
  induction k generalizing x m with
  | zero => simp [affCompIter, affCompOddCount]
  | succ k ih =>
    have hrew : x + (2 : ℤ) ^ (k + 1) * m = x + 2 * ((2 : ℤ) ^ k * m) := by rw [pow_succ']; ring
    rw [hrew]
    simp only [affCompIter, affCompOddCount]
    rw [affCompStep_add_two_mul]
    have hrew2 : affCompStep a b x + (if x % 2 = 0 then 1 else a) * ((2 : ℤ) ^ k * m) =
        affCompStep a b x + (2 : ℤ) ^ k * ((if x % 2 = 0 then 1 else a) * m) := by ring
    rw [hrew2, ih]
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, one_mul, zero_add]
    · simp only [hx, ↓reduceIte, pow_add, pow_one]; ring

/-- Consecutive-integer `k`-step coalescence predicate for the compressed `a*x + b` map on `ℤ`. -/
def IsAffCoalescingPair (a b : ℤ) (k : ℕ) (r : ℤ) : Prop :=
  affCompOddCount a b k r = affCompOddCount a b k (r + 1) ∧
  affCompIter a b k r = affCompIter a b k (r + 1)

/-- Exact count of `k`-step consecutive coalescing residue classes mod `2^k` for `a*x + b`. -/
noncomputable def coalPairCount (a b : ℤ) (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (fun r : ℕ => IsAffCoalescingPair a b k (r : ℤ))).card

theorem isAffCoalescingPair_add_two_pow_mul (a b : ℤ) (k : ℕ) (r m : ℤ) :
    IsAffCoalescingPair a b k (r + (2 : ℤ) ^ k * m) ↔ IsAffCoalescingPair a b k r := by
  unfold IsAffCoalescingPair
  have h1 : r + (2 : ℤ) ^ k * m + 1 = (r + 1) + (2 : ℤ) ^ k * m := by ring
  rw [h1, affCompOddCount_add_two_pow_mul, affCompOddCount_add_two_pow_mul,
    affCompIter_add_two_pow_mul, affCompIter_add_two_pow_mul]
  constructor <;> rintro ⟨ho, hv⟩
  · rw [ho] at hv; exact ⟨ho, add_right_cancel hv⟩
  · rw [ho, hv]; exact ⟨rfl, rfl⟩

/-- Exact Diophantine difference equation satisfied by every `k`-step coalescing pair `(r, r + 1)`:
`b * (C(r) - C(r + 1)) = a^o`. -/
theorem evalCorrList_diff_of_isAffCoalescingPair {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    {k : ℕ} {r : ℤ} (h : IsAffCoalescingPair a b k r) :
    b * (evalCorrList a (affCompOddSteps a b k r) -
         evalCorrList a (affCompOddSteps a b k (r + 1))) =
      a ^ (affCompOddCount a b k r) := by
  have h1 := two_pow_mul_affCompIter ha hb k r
  have h2 := two_pow_mul_affCompIter ha hb k (r + 1)
  rw [← h.1, ← h.2] at h2
  linarith

/-! ### Theorem 1: Universal `+b ↔ -b` Reflection Symmetry (`coalPairCount a (-b) k = coalPairCount a b k`) -/

theorem affCompStep_neg_b_neg {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (x : ℤ) :
    affCompStep a (-b) (-x) = -affCompStep a b x := by
  unfold affCompStep
  have hmod : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
  by_cases hx : x % 2 = 0
  · have hnx : (-x) % 2 = 0 := hmod.mpr hx
    simp only [hx, hnx, ↓reduceIte]
    omega
  · have hnx : (-x) % 2 ≠ 0 := fun h => hx (hmod.mp h)
    simp only [hx, hnx, ↓reduceIte]
    have hev : (a * x + b) % 2 = 0 := by
      have : x % 2 = 1 := by omega
      have hmul : (a * x) % 2 = 1 := by rw [Int.mul_emod, ha, this]; norm_num
      omega
    have hneg : a * -x + -b = -(a * x + b) := by ring
    rw [hneg]
    omega

theorem affCompOddCount_neg_b_neg {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (k : ℕ) (x : ℤ) :
    affCompOddCount a (-b) k (-x) = affCompOddCount a b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [affCompOddCount]
    have hmod : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
    rw [affCompStep_neg_b_neg ha hb, ih]
    by_cases hx : x % 2 = 0
    · simp [hx, hmod.mpr hx]
    · simp [hx]

theorem affCompIter_neg_b_neg {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (k : ℕ) (x : ℤ) :
    affCompIter a (-b) k (-x) = -affCompIter a b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [affCompIter]
    rw [affCompStep_neg_b_neg ha hb, ih]

theorem isAffCoalescingPair_neg_b {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (k : ℕ) (r : ℤ) :
    IsAffCoalescingPair a (-b) k (-r - 1) ↔ IsAffCoalescingPair a b k r := by
  unfold IsAffCoalescingPair
  have h1 : -r - 1 = -(r + 1) := by ring
  have h2 : -r - 1 + 1 = -r := by ring
  rw [h2, h1, affCompOddCount_neg_b_neg ha hb, affCompOddCount_neg_b_neg ha hb,
    affCompIter_neg_b_neg ha hb, affCompIter_neg_b_neg ha hb, neg_inj, eq_comm,
    @eq_comm ℤ (affCompIter a b k (r + 1))]

/-- **Theorem 1 (Universal `+b ↔ -b` Reflection Bijection, `[CF4]`)**:
For EVERY odd `a, b : ℤ` and EVERY horizon `k : ℕ`, the involution `r ↦ 2^k - 1 - r` on
`Finset.range (2^k)` establishes an exact bijection between consecutive coalescing pairs of
`a*x + b` and `a*x - b`, yielding `coalPairCount a (-b) k = coalPairCount a b k`. -/
theorem coalPairCount_neg_b_eq {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (k : ℕ) :
    coalPairCount a (-b) k = coalPairCount a b k := by
  unfold coalPairCount
  refine Finset.card_bij (fun r _ => 2 ^ k - 1 - r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨by omega, ?_⟩
    have hcast : ((2 ^ k - 1 - r : ℕ) : ℤ) = -(r : ℤ) - 1 + (2 : ℤ) ^ k * 1 := by
      have hle : r + 1 ≤ 2 ^ k := by omega
      have hsub : 2 ^ k - 1 - r = 2 ^ k - (r + 1) := by omega
      rw [hsub, Nat.cast_sub hle]
      push_cast
      ring
    have hnegb : (-b) % 2 = 1 := by omega
    have hshift := (isAffCoalescingPair_add_two_pow_mul a b k (-(r : ℤ) - 1) 1).mpr
    have hneg : IsAffCoalescingPair a b k (-(r : ℤ) - 1) := by
      have hsub := isAffCoalescingPair_neg_b ha hnegb k (r : ℤ)
      rw [neg_neg] at hsub
      exact hsub.mpr hr.2
    rw [hcast]
    exact hshift hneg
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨2 ^ k - 1 - s, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hcast : ((2 ^ k - 1 - s : ℕ) : ℤ) = -(s : ℤ) - 1 + (2 : ℤ) ^ k * 1 := by
      have hle : s + 1 ≤ 2 ^ k := by omega
      have hsub : 2 ^ k - 1 - s = 2 ^ k - (s + 1) := by omega
      rw [hsub, Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast, isAffCoalescingPair_add_two_pow_mul, isAffCoalescingPair_neg_b ha hb]
    exact hs.2

/-- Immediate `+1 ↔ -1` specialization: for ALL odd `a : ℤ` and ALL `k : ℕ`,
`a*x + 1` and `a*x - 1` have the EXACT SAME number of `k`-step coalescing residue classes! -/
theorem coalPairCount_neg_one_eq_one {a : ℤ} (ha : a % 2 = 1) (k : ℕ) :
    coalPairCount a (-1) k = coalPairCount a 1 k :=
  coalPairCount_neg_b_eq ha (by norm_num) k

/-! ### Theorem 2: Exact Mersenne `o = 1` Characterization & Universal Witness -/

private theorem affCompIter_two_pow_mul_even (a b : ℤ) (t : ℕ) (y : ℤ) :
    affCompOddCount a b t ((2 : ℤ) ^ t * y) = 0 ∧
    affCompIter a b t ((2 : ℤ) ^ t * y) = y := by
  induction t with
  | zero => simp [affCompOddCount, affCompIter]
  | succ t ih =>
    have hmul : (2 : ℤ) ^ (t + 1) * y = 2 * ((2 : ℤ) ^ t * y) := by rw [pow_succ']; ring
    have hev : ((2 : ℤ) ^ (t + 1) * y) % 2 = 0 := by rw [hmul]; omega
    have hstep : affCompStep a b ((2 : ℤ) ^ (t + 1) * y) = (2 : ℤ) ^ t * y := by
      unfold affCompStep
      simp only [hev, ↓reduceIte]
      rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
    simp only [affCompOddCount, affCompIter, hev, ↓reduceIte, zero_add, hstep]
    exact ih

/-- **Explicit Universal Mersenne Coalescence Witness (`[CF4]`)**:
For EVERY `s ≥ 2`, setting `a = 2^s - 1`, ALL pairs `(2^(s+1) * m + 2^s, 2^(s+1) * m + 2^s + 1)`
(`m : ℤ`) strictly coalesce in `s + 1` compressed `a*x + 1` steps with odd count `o = 1` to the
EXACT value `(2^s - 1) * m + 2^(s - 1)`!
- `s = 2` (`a = 3`): `(8*m + 4, 8*m + 5)` coalesce in `3` steps to `3*m + 2`.
- `s = 3` (`a = 7`): `(16*m + 8, 16*m + 9)` coalesce in `4` steps to `7*m + 4`. -/
theorem mersenne_coalescence_explicit {s : ℕ} (hs : 2 ≤ s) :
    let a : ℤ := (2 : ℤ) ^ s - 1
    IsAffCoalescingPair a 1 (s + 1) ((2 : ℤ) ^ s) ∧
    (∀ m : ℤ,
      affCompOddCount a 1 (s + 1) ((2 : ℤ) ^ (s + 1) * m + (2 : ℤ) ^ s) = 1 ∧
      affCompOddCount a 1 (s + 1) ((2 : ℤ) ^ (s + 1) * m + (2 : ℤ) ^ s + 1) = 1 ∧
      affCompIter a 1 (s + 1) ((2 : ℤ) ^ (s + 1) * m + (2 : ℤ) ^ s) = a * m + (2 : ℤ) ^ (s - 1) ∧
      affCompIter a 1 (s + 1) ((2 : ℤ) ^ (s + 1) * m + (2 : ℤ) ^ s + 1) = a * m + (2 : ℤ) ^ (s - 1)) := by
  intro a
  have h2s_even : (2 : ℤ) ^ s % 2 = 0 := by
    have : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    omega
  -- Track 1: x = 2^s (s even steps -> 1, then 1 odd step -> 2^(s-1))
  have ht1_pre := affCompIter_two_pow_mul_even a 1 s 1
  simp only [mul_one] at ht1_pre
  have hstep1 : affCompStep a 1 1 = (2 : ℤ) ^ (s - 1) := by
    unfold affCompStep
    simp only [show (1 : ℤ) % 2 ≠ 0 by norm_num, ↓reduceIte, mul_one]
    have h2s : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    dsimp only [a]
    rw [show (2 : ℤ) ^ s - 1 + 1 = 2 * (2 : ℤ) ^ (s - 1) by omega]
    omega
  have ht1_odd : affCompOddCount a 1 (s + 1) ((2 : ℤ) ^ s) = 1 := by
    rw [affCompOddCount_succ_right, ht1_pre.1, ht1_pre.2]
    norm_num
  have ht1_val : affCompIter a 1 (s + 1) ((2 : ℤ) ^ s) = (2 : ℤ) ^ (s - 1) := by
    rw [affCompIter_succ_right, ht1_pre.2, hstep1]
  -- Track 2: x = 2^s + 1 (1 odd step -> 2^s * 2^(s-1), then s even steps -> 2^(s-1))
  have h2s1_odd : ((2 : ℤ) ^ s + 1) % 2 ≠ 0 := by omega
  have hstep2 : affCompStep a 1 ((2 : ℤ) ^ s + 1) = (2 : ℤ) ^ s * (2 : ℤ) ^ (s - 1) := by
    unfold affCompStep
    simp only [h2s1_odd, ↓reduceIte]
    have h2s : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have hprod : a * ((2 : ℤ) ^ s + 1) + 1 = 2 * ((2 : ℤ) ^ s * (2 : ℤ) ^ (s - 1)) := by
      dsimp only [a]
      calc ((2 : ℤ) ^ s - 1) * ((2 : ℤ) ^ s + 1) + 1
          = (2 : ℤ) ^ s * (2 : ℤ) ^ s := by ring
        _ = (2 : ℤ) ^ s * (2 * (2 : ℤ) ^ (s - 1)) := by conv_lhs => rhs; rw [h2s]
        _ = 2 * ((2 : ℤ) ^ s * (2 : ℤ) ^ (s - 1)) := by ring
    rw [hprod]
    omega
  have ht2_post := affCompIter_two_pow_mul_even a 1 s ((2 : ℤ) ^ (s - 1))
  have ht2_odd : affCompOddCount a 1 (s + 1) ((2 : ℤ) ^ s + 1) = 1 := by
    simp only [affCompOddCount, h2s1_odd, ↓reduceIte, hstep2, ht2_post.1]
  have ht2_val : affCompIter a 1 (s + 1) ((2 : ℤ) ^ s + 1) = (2 : ℤ) ^ (s - 1) := by
    simp only [affCompIter, hstep2, ht2_post.2]
  refine ⟨⟨ht1_odd.trans ht2_odd.symm, ht1_val.trans ht2_val.symm⟩, fun m => ?_⟩
  have hrew1 : (2 : ℤ) ^ (s + 1) * m + (2 : ℤ) ^ s = (2 : ℤ) ^ s + (2 : ℤ) ^ (s + 1) * m := by ring
  have hrew2 : (2 : ℤ) ^ s + (2 : ℤ) ^ (s + 1) * m + 1 =
      ((2 : ℤ) ^ s + 1) + (2 : ℤ) ^ (s + 1) * m := by ring
  rw [hrew1, hrew2, affCompOddCount_add_two_pow_mul,
    affCompOddCount_add_two_pow_mul,
    affCompIter_add_two_pow_mul,
    affCompIter_add_two_pow_mul,
    ht1_odd, ht2_odd, ht1_val, ht2_val, pow_one]
  exact ⟨rfl, rfl, by ring, by ring⟩

/-- **Theorem 2 (Exact Mersenne `o = 1` Coalescence Characterization, `[CF4]`)**:
For EVERY odd integer `a ≥ 3`:
`(∃ k r, IsAffCoalescingPair a 1 k r ∧ affCompOddCount a 1 k r = 1) ↔ ∃ s ≥ 2, a = 2^s - 1`
(and identically for `a*x - 1` by Theorem 1).
Consequently `3x ± 1` (`s = 2`) and `7x ± 1` (`s = 3`) enjoy immediate `o = 1` consecutive
coalescence, whereas `5x ± 1` (`5 ≠ 2^s - 1`) has ZERO `o = 1` coalescence at any horizon! -/
theorem mersenne_o_one_coalescence_iff {a : ℤ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) :
    (∃ k : ℕ, ∃ r : ℤ, IsAffCoalescingPair a 1 k r ∧ affCompOddCount a 1 k r = 1) ↔
    (∃ s : ℕ, 2 ≤ s ∧ a = (2 : ℤ) ^ s - 1) := by
  constructor
  · rintro ⟨k, r, hcoal, ho⟩
    have hdiff := evalCorrList_diff_of_isAffCoalescingPair ha_odd (by norm_num) hcoal
    rw [ho, pow_one, one_mul] at hdiff
    have hlen1 : (affCompOddSteps a 1 k r).length = 1 := by
      rw [affCompOddSteps_length, ho]
    have hlen2 : (affCompOddSteps a 1 k (r + 1)).length = 1 := by
      rw [affCompOddSteps_length, ← hcoal.1, ho]
    rcases hL1 : affCompOddSteps a 1 k r with _ | ⟨i, _ | ⟨_, _⟩⟩
    · simp [hL1] at hlen1
    · rcases hL2 : affCompOddSteps a 1 k (r + 1) with _ | ⟨j, _ | ⟨_, _⟩⟩
      · simp [hL2] at hlen2
      · rw [hL1, hL2] at hdiff
        simp only [evalCorrList, List.length_nil, pow_zero, one_mul, add_zero] at hdiff
        have hj0 : j = 0 := by
          by_contra hj
          have hj1 : 1 ≤ j := by omega
          have hi1 : 1 ≤ i := by
            by_contra hi
            have hi0 : i = 0 := by omega
            subst hi0
            have h2j : (1 : ℤ) ≤ (2 : ℤ) ^ j := by exact_mod_cast Nat.one_le_two_pow
            omega
          have hev_i : (2 : ℤ) ^ i % 2 = 0 := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
            omega
          have hev_j : (2 : ℤ) ^ j % 2 = 0 := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
            omega
          omega
        subst hj0
        simp only [pow_zero] at hdiff
        have hi2 : 2 ≤ i := by
          by_contra hi
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> norm_num at hdiff <;> omega
        exact ⟨i, hi2, hdiff.symm⟩
      · simp [hL2] at hlen2
    · simp [hL1] at hlen1
  · rintro ⟨s, hs, rfl⟩
    have hm := mersenne_coalescence_explicit hs
    have h0 := hm.2 0
    simp only [mul_zero, zero_add] at h0
    exact ⟨s + 1, (2 : ℤ) ^ s, hm.1, h0.1⟩

theorem mersenne_o_one_coalescence_neg_iff {a : ℤ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) :
    (∃ k : ℕ, ∃ r : ℤ, IsAffCoalescingPair a (-1) k r ∧ affCompOddCount a (-1) k r = 1) ↔
    (∃ s : ℕ, 2 ≤ s ∧ a = (2 : ℤ) ^ s - 1) := by
  rw [← mersenne_o_one_coalescence_iff ha3 ha_odd]
  constructor
  · rintro ⟨k, r, hcoal, ho⟩
    refine ⟨k, -r - 1, ?_, ?_⟩
    · have h := isAffCoalescingPair_neg_b ha_odd (by norm_num : (-1 : ℤ) % 2 = 1) k r
      rw [neg_neg] at h
      exact h.mpr hcoal
    · have hodd := affCompOddCount_neg_b_neg ha_odd (by norm_num : (1 : ℤ) % 2 = 1) k (-r - 1)
      have hrew : -(-r - 1) = r + 1 := by ring
      rw [hrew] at hodd
      rw [← hodd, ← hcoal.1, ho]
  · rintro ⟨k, r, hcoal, ho⟩
    refine ⟨k, -r - 1, (isAffCoalescingPair_neg_b ha_odd (by norm_num) k r).mpr hcoal, ?_⟩
    have hodd := affCompOddCount_neg_b_neg ha_odd (by norm_num : (1 : ℤ) % 2 = 1) k (r + 1)
    have hrew : -(r + 1) = -r - 1 := by ring
    rw [hrew] at hodd
    rw [hodd, ← hcoal.1, ho]

/-! ### Theorem 3: Complete Elementary `v_2` Obstruction for `5x ± 1` (`o ≤ 3` Impossible!) -/

private theorem two_pow_int_ge_of_ge {k n : ℕ} (h : k ≤ n) : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ n := by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) h

private theorem two_pow_int_pos (n : ℕ) : (1 : ℤ) ≤ (2 : ℤ) ^ n := by
  simpa using two_pow_int_ge_of_ge (Nat.zero_le n)

private theorem two_pow_int_dvd_two {n : ℕ} (h : 1 ≤ n) : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']

private theorem two_pow_int_dvd_four {n : ℕ} (h : 2 ≤ n) : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
  conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
  ring

private theorem two_pow_int_dvd_eight {n : ℕ} (h : 3 ≤ n) : (2 : ℤ) ^ n = 8 * (2 : ℤ) ^ (n - 3) := by
  conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
  ring

private theorem two_pow_int_dvd_sixteen {n : ℕ} (h : 4 ≤ n) :
    (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
  conv_lhs => rw [show n = (n - 4) + 4 by omega, pow_add]
  ring

private theorem two_pow_ne_small (n : ℕ) :
    (2 : ℤ) ^ n ≠ 6 ∧ (2 : ℤ) ^ n ≠ 12 ∧ (2 : ℤ) ^ n ≠ 22 ∧ (2 : ℤ) ^ n ≠ 44 ∧ (2 : ℤ) ^ n ≠ 48 := by
  by_cases h6 : 6 ≤ n
  · have hge : (64 : ℤ) ≤ (2 : ℤ) ^ n := by simpa using two_pow_int_ge_of_ge h6
    omega
  · interval_cases n <;> norm_num

private theorem two_pow_sub_two_pow_ne_five (a b : ℕ) : (2 : ℤ) ^ a - (2 : ℤ) ^ b ≠ 5 := by
  intro h
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [pow_zero] at h
    exact (two_pow_ne_small a).1 (by omega)
  · have h2b := two_pow_int_dvd_two hb
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have := two_pow_int_pos b; simp only [pow_zero] at h; omega
    · have h2a := two_pow_int_dvd_two ha; omega

private theorem two_pow_sub_two_pow_ne_40 (a b : ℕ) : (2 : ℤ) ^ a - (2 : ℤ) ^ b ≠ 40 := by
  intro h
  have hlt : b < a := by
    by_contra hle
    have := two_pow_int_ge_of_ge (show a ≤ b by omega)
    omega
  by_cases hb4 : 4 ≤ b
  · have h16b := two_pow_int_dvd_sixteen hb4
    have h16a := two_pow_int_dvd_sixteen (show 4 ≤ a by omega)
    omega
  · interval_cases b
    · have h2a := two_pow_int_dvd_two (show 1 ≤ a by omega); simp only [pow_zero] at h; omega
    · have h4a := two_pow_int_dvd_four (show 2 ≤ a by omega); norm_num at h; omega
    · norm_num at h; exact (two_pow_ne_small a).2.2.2.1 (by omega)
    · norm_num at h; exact (two_pow_ne_small a).2.2.2.2 (by omega)

/-- Exact `v_2` obstruction for `o = 2` on `5x + 1`:
`5*(2^a - 2^c) + (2^b - 2^d) ≠ 25` for ALL `0 ≤ a < b` and `0 ≤ c < d`. -/
theorem five_o2_dioph_impossible {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    5 * ((2 : ℤ) ^ a - (2 : ℤ) ^ c) + ((2 : ℤ) ^ b - (2 : ℤ) ^ d) ≠ 25 := by
  intro h
  have h2b := two_pow_int_dvd_two (show 1 ≤ b by omega)
  have h2d := two_pow_int_dvd_two (show 1 ≤ d by omega)
  have hpar : (a = 0 ∧ 1 ≤ c) ∨ (c = 0 ∧ 1 ≤ a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp only [pow_zero] at h; omega
      · exact Or.inl ⟨rfl, hc⟩
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact Or.inr ⟨rfl, ha⟩
      · have h2a := two_pow_int_dvd_two ha
        have h2c := two_pow_int_dvd_two hc
        omega
  rcases hpar with ⟨rfl, hc1⟩ | ⟨rfl, ha1⟩
  · -- Branch 1: a = 0, c ≥ 1 (so d ≥ 2)
    simp only [pow_zero] at h
    have h4d := two_pow_int_dvd_four (show 2 ≤ d by omega)
    rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
    · have := two_pow_int_pos c; have := two_pow_int_pos d; norm_num at h; omega
    · have h4b := two_pow_int_dvd_four hb2
      rcases (show c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with rfl | rfl | hc3
      · norm_num at h; omega
      · norm_num at h; exact two_pow_sub_two_pow_ne_40 b d (by omega)
      · have h8c := two_pow_int_dvd_eight hc3
        have h8d := two_pow_int_dvd_eight (show 3 ≤ d by omega)
        rcases (show b = 2 ∨ 3 ≤ b by omega) with rfl | hb3
        · have := two_pow_int_pos c; have := two_pow_int_pos d; norm_num at h; omega
        · have h8b := two_pow_int_dvd_eight hb3; omega
  · -- Branch 2: c = 0, a ≥ 1 (so b ≥ 2)
    simp only [pow_zero] at h
    have h4b := two_pow_int_dvd_four (show 2 ≤ b by omega)
    rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
    · rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
      · norm_num at h; exact (two_pow_ne_small b).2.2.1 (by omega)
      · have h4d := two_pow_int_dvd_four hd2
        norm_num at h
        exact two_pow_sub_two_pow_ne_five (b - 2) (d - 2) (by omega)
    · have h4a := two_pow_int_dvd_four ha2
      rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
      · norm_num at h
        rcases (show a = 2 ∨ 3 ≤ a by omega) with rfl | ha3
        · norm_num at h; exact (two_pow_ne_small b).2.1 (by omega)
        · have h8a : (8 : ℤ) ≤ (2 : ℤ) ^ a := by simpa using two_pow_int_ge_of_ge ha3
          have := two_pow_int_pos b
          omega
      · have h4d := two_pow_int_dvd_four hd2; omega

private theorem five_aux_A {x y z : ℕ} (hyz : y < z) :
    (2 : ℤ) ^ x - 5 * (2 : ℤ) ^ y - (2 : ℤ) ^ z ≠ 35 := by
  intro h
  have h2z := two_pow_int_dvd_two (show 1 ≤ z by omega)
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have := two_pow_int_pos y; have := two_pow_int_pos z; simp only [pow_zero] at h; omega
  · have h2x := two_pow_int_dvd_two hx
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [pow_zero] at h; exact two_pow_sub_two_pow_ne_40 x z (by omega)
    · have h2y := two_pow_int_dvd_two hy; omega

private theorem five_aux_B {b v w : ℕ} (hvw : v < w) :
    (2 : ℤ) ^ b - 5 * (2 : ℤ) ^ v - (2 : ℤ) ^ w ≠ 30 := by
  intro h
  rcases (show v = 0 ∨ v = 1 ∨ 2 ≤ v by omega) with rfl | rfl | hv2
  · simp only [pow_zero] at h
    have h2w := two_pow_int_dvd_two (show 1 ≤ w by omega)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have := two_pow_int_pos w; simp only [pow_zero] at h; omega
    · have h2b := two_pow_int_dvd_two hb; omega
  · norm_num at h; exact two_pow_sub_two_pow_ne_40 b w (by omega)
  · have h4v := two_pow_int_dvd_four hv2
    have h4w := two_pow_int_dvd_four (show 2 ≤ w by omega)
    rcases (show b = 0 ∨ b = 1 ∨ 2 ≤ b by omega) with rfl | rfl | hb2
    · have := two_pow_int_pos v; have := two_pow_int_pos w; simp only [pow_zero] at h; omega
    · have := two_pow_int_pos v; have := two_pow_int_pos w; norm_num at h; omega
    · have h4b := two_pow_int_dvd_four hb2; omega

private theorem five_aux_C {u v w z : ℕ} (huv : u < v) (hvw : v < w) :
    25 * (2 : ℤ) ^ u + 5 * (2 : ℤ) ^ v + (2 : ℤ) ^ w - (2 : ℤ) ^ z ≠ 5 := by
  intro h
  have h2v := two_pow_int_dvd_two (show 1 ≤ v by omega)
  have h2w := two_pow_int_dvd_two (show 1 ≤ w by omega)
  have hpar : (u = 0 ∧ 1 ≤ z) ∨ (z = 0 ∧ 1 ≤ u) := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rcases Nat.eq_zero_or_pos z with rfl | hz
      · simp only [pow_zero] at h; omega
      · exact Or.inl ⟨rfl, hz⟩
    · rcases Nat.eq_zero_or_pos z with rfl | hz
      · exact Or.inr ⟨rfl, hu⟩
      · have h2u := two_pow_int_dvd_two hu
        have h2z := two_pow_int_dvd_two hz
        omega
  rcases hpar with ⟨rfl, hz1⟩ | ⟨rfl, hu1⟩
  · simp only [pow_zero] at h
    rcases (show v = 1 ∨ v = 2 ∨ 3 ≤ v by omega) with rfl | rfl | hv3
    · have h4w := two_pow_int_dvd_four (show 2 ≤ w by omega)
      norm_num at h
      rcases (show z = 1 ∨ 2 ≤ z by omega) with rfl | hz2
      · have := two_pow_int_pos w; norm_num at h; omega
      · have h4z := two_pow_int_dvd_four hz2; omega
    · norm_num at h
      rcases (show w = 3 ∨ 4 ≤ w by omega) with rfl | hw4
      · norm_num at h; exact (two_pow_ne_small z).2.2.2.2 (by omega)
      · have h16w := two_pow_int_dvd_sixteen hw4
        rcases (show z ≤ 3 ∨ 4 ≤ z by omega) with hz3 | hz4
        · have hle : (2 : ℤ) ^ z ≤ 8 := by simpa using two_pow_int_ge_of_ge hz3
          have := two_pow_int_pos w
          omega
        · have h16z := two_pow_int_dvd_sixteen hz4; omega
    · have h8v := two_pow_int_dvd_eight hv3
      have h8w := two_pow_int_dvd_eight (show 3 ≤ w by omega)
      rcases (show z ≤ 2 ∨ 3 ≤ z by omega) with hz2 | hz3
      · have hle : (2 : ℤ) ^ z ≤ 4 := by simpa using two_pow_int_ge_of_ge hz2
        have := two_pow_int_pos v; have := two_pow_int_pos w
        omega
      · have h8z := two_pow_int_dvd_eight hz3; omega
  · simp only [pow_zero] at h
    have h2u : (2 : ℤ) ≤ (2 : ℤ) ^ u := by simpa using two_pow_int_ge_of_ge hu1
    have := two_pow_int_pos v; have := two_pow_int_pos w
    omega

private theorem five_aux_D {u v w z : ℕ} (huv : u < v) (hvw : v < w) :
    25 * (2 : ℤ) ^ u + 5 * (2 : ℤ) ^ v + (2 : ℤ) ^ w - (2 : ℤ) ^ z ≠ 40 := by
  have h10 : ∀ u v w z : ℕ, u < v → v < w →
      25 * (2 : ℤ) ^ u + 5 * (2 : ℤ) ^ v + (2 : ℤ) ^ w - (2 : ℤ) ^ z ≠ 10 := by
    intro u v w z huv hvw h
    have h2v := two_pow_int_dvd_two (show 1 ≤ v by omega)
    have h2w := two_pow_int_dvd_two (show 1 ≤ w by omega)
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rcases Nat.eq_zero_or_pos z with rfl | hz
      · have := two_pow_int_pos v; have := two_pow_int_pos w; simp only [pow_zero] at h; omega
      · have h2z := two_pow_int_dvd_two hz; simp only [pow_zero] at h; omega
    · have h2u := two_pow_int_dvd_two hu
      rcases Nat.eq_zero_or_pos z with rfl | hz
      · simp only [pow_zero] at h; omega
      · have h2z := two_pow_int_dvd_two hz
        exact five_aux_C (u := u - 1) (v := v - 1) (w := w - 1) (z := z - 1)
          (by omega) (by omega) (by omega)
  have h20 : ∀ u v w z : ℕ, u < v → v < w →
      25 * (2 : ℤ) ^ u + 5 * (2 : ℤ) ^ v + (2 : ℤ) ^ w - (2 : ℤ) ^ z ≠ 20 := by
    intro u v w z huv hvw h
    have h2v := two_pow_int_dvd_two (show 1 ≤ v by omega)
    have h2w := two_pow_int_dvd_two (show 1 ≤ w by omega)
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rcases Nat.eq_zero_or_pos z with rfl | hz
      · have := two_pow_int_pos v; have := two_pow_int_pos w; simp only [pow_zero] at h; omega
      · have h2z := two_pow_int_dvd_two hz; simp only [pow_zero] at h; omega
    · have h2u := two_pow_int_dvd_two hu
      rcases Nat.eq_zero_or_pos z with rfl | hz
      · simp only [pow_zero] at h; omega
      · have h2z := two_pow_int_dvd_two hz
        exact h10 (u - 1) (v - 1) (w - 1) (z - 1) (by omega) (by omega) (by omega)
  intro h
  have h2v := two_pow_int_dvd_two (show 1 ≤ v by omega)
  have h2w := two_pow_int_dvd_two (show 1 ≤ w by omega)
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp only [pow_zero] at h
      rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | hv2
      · norm_num at h; exact (two_pow_ne_small w).1 (by omega)
      · have h4v : (4 : ℤ) ≤ (2 : ℤ) ^ v := by simpa using two_pow_int_ge_of_ge hv2
        have := two_pow_int_pos w
        omega
    · have h2z := two_pow_int_dvd_two hz; simp only [pow_zero] at h; omega
  · have h2u := two_pow_int_dvd_two hu
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp only [pow_zero] at h; omega
    · have h2z := two_pow_int_dvd_two hz
      exact h20 (u - 1) (v - 1) (w - 1) (z - 1) (by omega) (by omega) (by omega)

private theorem five_o3_case3A_sub {a b u v w : ℕ} (hab : a < b) (huv : u < v) (hvw : v < w) :
    5 * (2 : ℤ) ^ a + (2 : ℤ) ^ b - 25 * (2 : ℤ) ^ u - 5 * (2 : ℤ) ^ v - (2 : ℤ) ^ w ≠ 25 := by
  intro heq4
  have h2b' := two_pow_int_dvd_two (show 1 ≤ b by omega)
  have h2v' := two_pow_int_dvd_two (show 1 ≤ v by omega)
  have h2w' := two_pow_int_dvd_two (show 1 ≤ w by omega)
  have hpar2 : (u = 0 ∧ 1 ≤ a) ∨ (a = 0 ∧ 1 ≤ u) := by
    rcases Nat.eq_zero_or_pos u with rfl | hu1
    · rcases Nat.eq_zero_or_pos a with rfl | ha1
      · simp only [pow_zero] at heq4; omega
      · exact Or.inl ⟨rfl, ha1⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha1
      · exact Or.inr ⟨rfl, hu1⟩
      · have h2u' := two_pow_int_dvd_two hu1
        have h2a' := two_pow_int_dvd_two ha1
        omega
  rcases hpar2 with ⟨rfl, ha1⟩ | ⟨rfl, hu1⟩
  · simp only [pow_zero] at heq4
    have h2a' := two_pow_int_dvd_two ha1
    exact five_o2_dioph_impossible (a := a - 1) (b := b - 1) (c := v - 1) (d := w - 1)
      (by omega) (by omega) (by omega)
  · simp only [pow_zero] at heq4
    rcases (show u = 1 ∨ 2 ≤ u by omega) with rfl | hu2
    · norm_num at heq4
      have h4v' := two_pow_int_dvd_four (show 2 ≤ v by omega)
      have h4w' := two_pow_int_dvd_four (show 2 ≤ w by omega)
      rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
      · norm_num at heq4
        have := two_pow_int_pos v; have := two_pow_int_pos w; omega
      · have h4b' := two_pow_int_dvd_four hb2; omega
    · have h4u' := two_pow_int_dvd_four hu2
      have h4v' := two_pow_int_dvd_four (show 2 ≤ v by omega)
      have h4w' := two_pow_int_dvd_four (show 2 ≤ w by omega)
      rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
      · norm_num at heq4
        have := two_pow_int_pos u; have := two_pow_int_pos v; have := two_pow_int_pos w; omega
      · have h4b' := two_pow_int_dvd_four hb2
        have heq5 : (2 : ℤ) ^ (b - 2) - 25 * (2 : ℤ) ^ (u - 2) -
            5 * (2 : ℤ) ^ (v - 2) - (2 : ℤ) ^ (w - 2) = 5 := by omega
        clear heq4 h2b' h2v' h2w' h4u' h4v' h4w' h4b'
        set b' := b - 2; set u' := u - 2; set v' := v - 2; set w' := w - 2
        have h2v'' := two_pow_int_dvd_two (show 1 ≤ v' by omega)
        have h2w'' := two_pow_int_dvd_two (show 1 ≤ w' by omega)
        rcases Nat.eq_zero_or_pos b' with hb'0 | hb'1
        · rw [hb'0, pow_zero] at heq5
          have := two_pow_int_pos u'; have := two_pow_int_pos v'; have := two_pow_int_pos w'
          omega
        · have h2b'' := two_pow_int_dvd_two hb'1
          rcases Nat.eq_zero_or_pos u' with hu'0 | hu'1
          · rw [hu'0, pow_zero] at heq5
            exact five_aux_B (b := b') (v := v') (w := w') (by omega) (by omega)
          · have h2u'' := two_pow_int_dvd_two hu'1; omega

/-- Exact `v_2` obstruction for `o = 3` on `5x + 1`:
`25*(2^i0 - 2^j0) + 5*(2^i1 - 2^j1) + (2^i2 - 2^j2) ≠ 125` for ALL strictly increasing
`i0 < i1 < i2` and `j0 < j1 < j2`! -/
theorem five_o3_dioph_impossible {i0 i1 i2 j0 j1 j2 : ℕ}
    (hi01 : i0 < i1) (hi12 : i1 < i2) (hj01 : j0 < j1) (hj12 : j1 < j2) :
    25 * ((2 : ℤ) ^ i0 - (2 : ℤ) ^ j0) + 5 * ((2 : ℤ) ^ i1 - (2 : ℤ) ^ j1) +
      ((2 : ℤ) ^ i2 - (2 : ℤ) ^ j2) ≠ 125 := by
  intro h
  have h2i1 := two_pow_int_dvd_two (show 1 ≤ i1 by omega)
  have h2i2 := two_pow_int_dvd_two (show 1 ≤ i2 by omega)
  have h2j1 := two_pow_int_dvd_two (show 1 ≤ j1 by omega)
  have h2j2 := two_pow_int_dvd_two (show 1 ≤ j2 by omega)
  have hpar : (i0 = 0 ∧ 1 ≤ j0) ∨ (j0 = 0 ∧ 1 ≤ i0) := by
    rcases Nat.eq_zero_or_pos i0 with rfl | hi0
    · rcases Nat.eq_zero_or_pos j0 with rfl | hj0
      · simp only [pow_zero] at h; omega
      · exact Or.inl ⟨rfl, hj0⟩
    · rcases Nat.eq_zero_or_pos j0 with rfl | hj0
      · exact Or.inr ⟨rfl, hi0⟩
      · have h2i0 := two_pow_int_dvd_two hi0
        have h2j0 := two_pow_int_dvd_two hj0
        omega
  clear h2i1 h2i2 h2j1 h2j2
  rcases hpar with ⟨rfl, hj01'⟩ | ⟨rfl, hi01'⟩
  · -- Case 3A: i0 = 0, j0 ≥ 1
    simp only [pow_zero] at h
    have h4i2 := two_pow_int_dvd_four (show 2 ≤ i2 by omega)
    have h4j1 := two_pow_int_dvd_four (show 2 ≤ j1 by omega)
    have h4j2 := two_pow_int_dvd_four (show 2 ≤ j2 by omega)
    rcases (show i1 = 1 ∨ 2 ≤ i1 by omega) with rfl | hi1_2
    · rcases (show j0 = 1 ∨ 2 ≤ j0 by omega) with rfl | hj0_2
      · norm_num at h
        exact five_aux_A (x := i2 - 2) (y := j1 - 2) (z := j2 - 2) (by omega) (by omega)
      · have h4j0 := two_pow_int_dvd_four hj0_2; norm_num at h; omega
    · have h4i1 := two_pow_int_dvd_four hi1_2
      rcases (show j0 = 1 ∨ 2 ≤ j0 by omega) with rfl | hj0_2
      · norm_num at h; omega
      · have h4j0 := two_pow_int_dvd_four hj0_2
        exact five_o3_case3A_sub (a := i1 - 2) (b := i2 - 2) (u := j0 - 2) (v := j1 - 2)
          (w := j2 - 2) (by omega) (by omega) (by omega) (by omega)
  · -- Case 3B: j0 = 0, i0 ≥ 1
    simp only [pow_zero] at h
    have h4i1 := two_pow_int_dvd_four (show 2 ≤ i1 by omega)
    have h4i2 := two_pow_int_dvd_four (show 2 ≤ i2 by omega)
    have h4j2 := two_pow_int_dvd_four (show 2 ≤ j2 by omega)
    rcases (show i0 = 1 ∨ 2 ≤ i0 by omega) with rfl | hi0_2
    · rcases (show j1 = 1 ∨ 2 ≤ j1 by omega) with rfl | hj1_2
      · norm_num at h; omega
      · have h4j1 := two_pow_int_dvd_four hj1_2
        norm_num at h
        exact five_o2_dioph_impossible (a := i1 - 2) (b := i2 - 2) (c := j1 - 2) (d := j2 - 2)
          (by omega) (by omega) (by omega)
    · have h4i0 := two_pow_int_dvd_four hi0_2
      rcases (show j1 = 1 ∨ 2 ≤ j1 by omega) with rfl | hj1_2
      · norm_num at h
        exact five_aux_D (u := i0 - 2) (v := i1 - 2) (w := i2 - 2) (z := j2 - 2)
          (by omega) (by omega) (by omega)
      · have h4j1 := two_pow_int_dvd_four hj1_2; omega

private theorem pairwise_lt_two {a b : ℕ} (h : ([a, b]).Pairwise (· < ·)) : a < b := by
  rw [List.pairwise_cons] at h
  exact h.1 b (by simp)

private theorem pairwise_lt_three {a b c : ℕ} (h : ([a, b, c]).Pairwise (· < ·)) :
    a < b ∧ b < c := by
  rw [List.pairwise_cons] at h
  exact ⟨h.1 b (by simp), pairwise_lt_two h.2⟩

/-- **Theorem 3a (Zero `o ≤ 3` Consecutive Coalescence for `5x ± 1`, `[CF4]`)**:
For EVERY `b ∈ {1, -1}`, EVERY horizon `k : ℕ`, and EVERY integer `r : ℤ`, any `k`-step
consecutive coalescing pair `(r, r + 1)` of `5x + b` MUST have AT LEAST `o ≥ 4` odd steps!
In particular, ZERO `o ∈ {0, 1, 2, 3}` coalescing pairs exist at ANY horizon `k`! -/
theorem five_x_pm_one_no_o_le_three {b : ℤ} (hb : b = 1 ∨ b = -1) {k : ℕ} {r : ℤ}
    (hcoal : IsAffCoalescingPair 5 b k r) :
    4 ≤ affCompOddCount 5 b k r := by
  have hplus : ∃ r' : ℤ, IsAffCoalescingPair 5 1 k r' ∧
      affCompOddCount 5 1 k r' = affCompOddCount 5 b k r := by
    rcases hb with rfl | rfl
    · exact ⟨r, hcoal, rfl⟩
    · refine ⟨-r - 1, ?_, ?_⟩
      · have h := isAffCoalescingPair_neg_b (by norm_num : (5 : ℤ) % 2 = 1)
          (by norm_num : (-1 : ℤ) % 2 = 1) k r
        rw [neg_neg] at h
        exact h.mpr hcoal
      · have hodd := affCompOddCount_neg_b_neg (by norm_num : (5 : ℤ) % 2 = 1)
          (by norm_num : (1 : ℤ) % 2 = 1) k (-r - 1)
        have hrew : -(-r - 1) = r + 1 := by ring
        rw [hrew] at hodd
        rw [← hodd, ← hcoal.1]
  rcases hplus with ⟨r', hcoal', hodd_eq⟩
  rw [← hodd_eq]
  set o := affCompOddCount 5 1 k r' with ho_def
  by_contra ho
  push Not at ho
  have hdiff := evalCorrList_diff_of_isAffCoalescingPair (by norm_num) (by norm_num) hcoal'
  rw [one_mul, ← ho_def] at hdiff
  have hlen1 : (affCompOddSteps 5 1 k r').length = o := affCompOddSteps_length 5 1 k r'
  have hlen2 : (affCompOddSteps 5 1 k (r' + 1)).length = o := by
    rw [affCompOddSteps_length, ← hcoal'.1]
  have hp1 : (affCompOddSteps 5 1 k r').Pairwise (· < ·) := affCompOddSteps_pairwise 5 1 k r'
  have hp2 : (affCompOddSteps 5 1 k (r' + 1)).Pairwise (· < ·) :=
    affCompOddSteps_pairwise 5 1 k (r' + 1)
  interval_cases o
  · rcases hL1 : affCompOddSteps 5 1 k r' with _ | ⟨_, _⟩
    · rcases hL2 : affCompOddSteps 5 1 k (r' + 1) with _ | ⟨_, _⟩
      · rw [hL1, hL2] at hdiff; simp [evalCorrList] at hdiff
      · simp [hL2] at hlen2
    · simp [hL1] at hlen1
  · rcases hL1 : affCompOddSteps 5 1 k r' with _ | ⟨i0, _ | ⟨_, _⟩⟩
    · simp [hL1] at hlen1
    · rcases hL2 : affCompOddSteps 5 1 k (r' + 1) with _ | ⟨j0, _ | ⟨_, _⟩⟩
      · simp [hL2] at hlen2
      · rw [hL1, hL2] at hdiff
        simp only [evalCorrList, List.length_nil, pow_zero, one_mul, add_zero, pow_one] at hdiff
        exact two_pow_sub_two_pow_ne_five i0 j0 hdiff
      · simp [hL2] at hlen2
    · simp [hL1] at hlen1
  · rcases hL1 : affCompOddSteps 5 1 k r' with _ | ⟨i0, _ | ⟨i1, _ | ⟨_, _⟩⟩⟩
    · simp [hL1] at hlen1
    · simp [hL1] at hlen1
    · rcases hL2 : affCompOddSteps 5 1 k (r' + 1) with _ | ⟨j0, _ | ⟨j1, _ | ⟨_, _⟩⟩⟩
      · simp [hL2] at hlen2
      · simp [hL2] at hlen2
      · rw [hL1] at hp1; rw [hL2] at hp2; rw [hL1, hL2] at hdiff
        have hlt1 := pairwise_lt_two hp1
        have hlt2 := pairwise_lt_two hp2
        simp only [evalCorrList, List.length_cons, List.length_nil, pow_zero, one_mul,
          add_zero] at hdiff
        norm_num at hdiff
        exact five_o2_dioph_impossible hlt1 hlt2 (by linarith)
      · simp [hL2] at hlen2
    · simp [hL1] at hlen1
  · rcases hL1 : affCompOddSteps 5 1 k r' with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨_, _⟩⟩⟩⟩
    · simp [hL1] at hlen1
    · simp [hL1] at hlen1
    · simp [hL1] at hlen1
    · rcases hL2 : affCompOddSteps 5 1 k (r' + 1) with _ | ⟨j0, _ | ⟨j1, _ | ⟨j2, _ | ⟨_, _⟩⟩⟩⟩
      · simp [hL2] at hlen2
      · simp [hL2] at hlen2
      · simp [hL2] at hlen2
      · rw [hL1] at hp1; rw [hL2] at hp2; rw [hL1, hL2] at hdiff
        have hlt1 := pairwise_lt_three hp1
        have hlt2 := pairwise_lt_three hp2
        simp only [evalCorrList, List.length_cons, List.length_nil, pow_zero, one_mul,
          add_zero] at hdiff
        norm_num at hdiff
        exact five_o3_dioph_impossible hlt1.1 hlt1.2 hlt2.1 hlt2.2 (by linarith)
      · simp [hL2] at hlen2
    · simp [hL1] at hlen1

/-! ### Exact Pure-Kernel Trie Counter for General `a*x + 1` & Certified Onset Counts (`k ≤ 11`) -/

/-- Pure-`ℕ` trie transition for compressed `a*x + 1` (odd `a : ℕ`). -/
def affTrieStepNat (a o p v bit : ℕ) : ℕ × ℕ × ℕ :=
  let v' := match bit with
    | 0 => v
    | _ => v + p
  match v' % 2 with
  | 0 => (o, p, v' / 2)
  | _ => (o + 1, a * p, (a * v' + 1) / 2)

/-- Exact structural-recursion trie counter for `coalPairCount (a : ℤ) 1 k` (pure `ℕ` kernel). -/
def exactAffCoalPairCountNat (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, o1, _, b1, o2, _, b2 => if o1 == o2 && b1 == b2 then 1 else 0
  | rem + 1, o1, p1, b1, o2, p2, b2 =>
    if o1 == o2 && b1 == b2 then 2 ^ (rem + 1)
    else
      let l1 := affTrieStepNat a o1 p1 b1 0
      let l2 := affTrieStepNat a o2 p2 b2 0
      let r1 := affTrieStepNat a o1 p1 b1 1
      let r2 := affTrieStepNat a o2 p2 b2 1
      exactAffCoalPairCountNat a rem l1.1 l1.2.1 l1.2.2 l2.1 l2.2.1 l2.2.2 +
      exactAffCoalPairCountNat a rem r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2

private theorem affCompStep_natCast (a x : ℕ) :
    affCompStep (a : ℤ) 1 (x : ℤ) =
      if x % 2 = 0 then ((x / 2 : ℕ) : ℤ) else (((a * x + 1) / 2 : ℕ) : ℤ) := by
  unfold affCompStep
  have hmod : ((x : ℤ) % 2 = 0) ↔ x % 2 = 0 := by omega
  by_cases hx : x % 2 = 0
  · simp only [hx, hmod.mpr hx, ↓reduceIte]; omega
  · simp only [hx, show ¬ ((x : ℤ) % 2 = 0) from fun h => hx (hmod.mp h), ↓reduceIte]
    have hcast : (a : ℤ) * (x : ℤ) + 1 = ((a * x + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    omega

private theorem affTrieStepNat_inv {a : ℕ} {d x o p b bit : ℕ}
    (ho : o = affCompOddCount (a : ℤ) 1 d (x : ℤ))
    (hp : p = a ^ o)
    (hb : (b : ℤ) = affCompIter (a : ℤ) 1 d (x : ℤ))
    (hbit : bit = 0 ∨ bit = 1) :
    let s := affTrieStepNat a o p b bit
    s.1 = affCompOddCount (a : ℤ) 1 (d + 1) ((x + 2 ^ d * bit : ℕ) : ℤ) ∧
    s.2.1 = a ^ s.1 ∧
    (s.2.2 : ℤ) = affCompIter (a : ℤ) 1 (d + 1) ((x + 2 ^ d * bit : ℕ) : ℤ) := by
  rcases hbit with rfl | rfl
  · simp only [mul_zero, add_zero]
    dsimp only [affTrieStepNat]
    rcases hvm : b % 2 with _ | n
    · simp only
      have hvmZ : affCompIter (a : ℤ) 1 d (x : ℤ) % 2 = 0 := by rw [← hb]; omega
      refine ⟨?_, hp, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, add_zero, ho]
      · rw [affCompIter_succ_right, ← hb, affCompStep_natCast]; simp only [hvm, ↓reduceIte]
    · simp only
      have hvmZ : affCompIter (a : ℤ) 1 d (x : ℤ) % 2 ≠ 0 := by rw [← hb]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, ho]
      · rw [hp, pow_succ']
      · rw [affCompIter_succ_right, ← hb, affCompStep_natCast]; simp only [hvm, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte]
  · simp only [mul_one]
    have hxZ : ((x + 2 ^ d : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * 1 := by push_cast; ring
    have hv_eq : ((b + p : ℕ) : ℤ) = affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) := by
      rw [hxZ, affCompIter_add_two_pow_mul, ← ho, ← hb, hp]
      push_cast; ring
    have hod_eq : o = affCompOddCount (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) := by
      rw [hxZ, affCompOddCount_add_two_pow_mul, ← ho]
    dsimp only [affTrieStepNat]
    rcases hvm : (b + p) % 2 with _ | n
    · simp only
      have hvmZ : affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) % 2 = 0 := by rw [← hv_eq]; omega
      refine ⟨?_, hp, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, add_zero, hod_eq]
      · rw [affCompIter_succ_right, ← hv_eq, affCompStep_natCast]; simp only [hvm, ↓reduceIte]
    · simp only
      have hvmZ : affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) % 2 ≠ 0 := by rw [← hv_eq]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, hod_eq]
      · rw [hp, pow_succ']
      · rw [affCompIter_succ_right, ← hv_eq, affCompStep_natCast]; simp only [hvm, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte]

private theorem exactAffCoalPairCountNat_eq {a : ℕ} :
    ∀ (rem d x o1 p1 b1 o2 p2 b2 : ℕ),
      o1 = affCompOddCount (a : ℤ) 1 d (x : ℤ) →
      p1 = a ^ o1 →
      (b1 : ℤ) = affCompIter (a : ℤ) 1 d (x : ℤ) →
      o2 = affCompOddCount (a : ℤ) 1 d ((x + 1 : ℕ) : ℤ) →
      p2 = a ^ o2 →
      (b2 : ℤ) = affCompIter (a : ℤ) 1 d ((x + 1 : ℕ) : ℤ) →
      exactAffCoalPairCountNat a rem o1 p1 b1 o2 p2 b2 =
        ((Finset.range (2 ^ rem)).filter
          (fun q => IsAffCoalescingPair (a : ℤ) 1 (d + rem) ((x + 2 ^ d * q : ℕ) : ℤ))).card := by
  intro rem
  induction rem with
  | zero =>
    intro d x o1 p1 b1 o2 p2 b2 ho1 _ hb1 ho2 _ hb2
    have hx1 : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by push_cast; ring
    rw [hx1] at ho2 hb2
    simp only [exactAffCoalPairCountNat, pow_zero, add_zero, Finset.range_one]
    have hiff : (o1 == o2 && b1 == b2) = true ↔ IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := by
      unfold IsAffCoalescingPair
      simp only [Bool.and_eq_true, beq_iff_eq]
      rw [ho1, ho2, show (b1 = b2 ↔ (b1 : ℤ) = (b2 : ℤ)) from Int.natCast_inj.symm, hb1, hb2]
    cases h : (o1 == o2 && b1 == b2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnc : ¬ IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := by
        intro hc; have := hiff.mpr hc; rw [h] at this; exact Bool.false_ne_true this
      simp [Finset.filter_singleton, hnc]
    · simp only [↓reduceIte]
      have hc : IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := hiff.mp h
      simp [Finset.filter_singleton, hc]
  | succ rem ih =>
    intro d x o1 p1 b1 o2 p2 b2 ho1 hp1 hb1 ho2 hp2 hb2
    unfold exactAffCoalPairCountNat
    cases heq : (o1 == o2 && b1 == b2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl1 := affTrieStepNat_inv ho1 hp1 hb1 (Or.inl rfl)
      have hl2 := affTrieStepNat_inv ho2 hp2 hb2 (Or.inl rfl)
      have hr1 := affTrieStepNat_inv ho1 hp1 hb1 (Or.inr rfl)
      have hr2 := affTrieStepNat_inv ho2 hp2 hb2 (Or.inr rfl)
      simp only [mul_zero, add_zero, mul_one] at hl1 hl2 hr1 hr2
      have hr2_rew : x + 1 + 2 ^ d = (x + 2 ^ d) + 1 := by ring
      rw [hr2_rew] at hr2
      have hih_l := ih (d + 1) x _ _ _ _ _ _ hl1.1 hl1.2.1 hl1.2.2 hl2.1 hl2.2.1 hl2.2.2
      have hih_r := ih (d + 1) (x + 2 ^ d) _ _ _ _ _ _ hr1.1 hr1.2.1 hr1.2.2 hr2.1 hr2.2.1 hr2.2.2
      rw [hih_l, hih_r, card_filter_range_two_pow_succ]
      congr 1
      · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
        have hstep : d + 1 + rem = d + (rem + 1) := by omega
        have hq : x + 2 ^ (d + 1) * q = x + 2 ^ d * (2 * q) := by rw [pow_succ]; ring
        rw [hstep, hq]
      · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
        have hstep : d + 1 + rem = d + (rem + 1) := by omega
        have hq : x + 2 ^ d + 2 ^ (d + 1) * q = x + 2 ^ d * (2 * q + 1) := by rw [pow_succ]; ring
        rw [hstep, hq]
    · simp only [↓reduceIte]
      have hx1 : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by push_cast; ring
      rw [hx1] at ho2 hb2
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hbase : IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := by
        refine ⟨by rw [← ho1, ← ho2, heq.1], ?_⟩
        have hb' : (b1 : ℤ) = (b2 : ℤ) := by exact_mod_cast heq.2
        rw [← hb1, hb', hb2]
      have hall : ∀ q ∈ Finset.range (2 ^ (rem + 1)),
          IsAffCoalescingPair (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q : ℕ) : ℤ) := by
        intro q _
        have hlift : IsAffCoalescingPair (a : ℤ) 1 d ((x + 2 ^ d * q : ℕ) : ℤ) := by
          have hrew : ((x + 2 ^ d * q : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by
            push_cast; ring
          rw [hrew, isAffCoalescingPair_add_two_pow_mul]
          exact hbase
        unfold IsAffCoalescingPair at hlift ⊢
        have hadd : d + (rem + 1) = (rem + 1) + d := by omega
        rw [hadd, affCompOddCount_add (a : ℤ) 1 (rem + 1) d,
          affCompOddCount_add (a : ℤ) 1 (rem + 1) d,
          affCompIter_add (a : ℤ) 1 (rem + 1) d,
          affCompIter_add (a : ℤ) 1 (rem + 1) d, hlift.1, hlift.2]
        exact ⟨rfl, rfl⟩
      rw [Finset.filter_true_of_mem hall, Finset.card_range]

theorem coalPairCount_eq_exactNat (a k : ℕ) :
    coalPairCount (a : ℤ) 1 k = exactAffCoalPairCountNat a k 0 1 0 0 1 1 := by
  have h := exactAffCoalPairCountNat_eq (a := a) k 0 0 0 1 0 0 1 1
    rfl (by simp) rfl rfl (by simp) rfl
  simpa [coalPairCount] using h.symm

/-- **Theorem 3b (Exact Coalescence Onset Counts & Zero `5x ± 1` Pairs for `1 ≤ k ≤ 10`, `[CF4]`)**:
1. `3x ± 1`: `0` pairs at `k = 1, 2`, launching at `k = 3` (`coalPairCount 3 (±1) 3 = 1`).
2. `7x ± 1`: `0` pairs at `k = 1, 2, 3`, launching at `k = 4` (`coalPairCount 7 (±1) 4 = 1`).
3. `5x ± 1`: **EXACTLY `0` pairs for ALL `1 ≤ k ≤ 10`**, launching only at `k = 11`
   (`coalPairCount 5 (±1) 11 = 1`)! -/
theorem five_x_pm_one_zero_pairs_le_ten :
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 → coalPairCount 5 1 k = 0 ∧ coalPairCount 5 (-1) k = 0) ∧
    (coalPairCount 5 1 11 = 1 ∧ coalPairCount 5 (-1) 11 = 1) ∧
    (coalPairCount 3 1 1 = 0 ∧ coalPairCount 3 1 2 = 0 ∧ coalPairCount 3 1 3 = 1 ∧
     coalPairCount 3 (-1) 3 = 1) ∧
    (coalPairCount 7 1 1 = 0 ∧ coalPairCount 7 1 2 = 0 ∧ coalPairCount 7 1 3 = 0 ∧
     coalPairCount 7 1 4 = 1 ∧ coalPairCount 7 (-1) 4 = 1) := by
  have h5_11 : coalPairCount 5 1 11 = 1 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h3_1 : coalPairCount 3 1 1 = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h3_2 : coalPairCount 3 1 2 = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h3_3 : coalPairCount 3 1 3 = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h7_1 : coalPairCount 7 1 1 = 0 := by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h7_2 : coalPairCount 7 1 2 = 0 := by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h7_3 : coalPairCount 7 1 3 = 0 := by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  have h7_4 : coalPairCount 7 1 4 = 1 := by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]; rfl
  refine ⟨fun k hk1 hk10 => ?_, ⟨h5_11, by rw [coalPairCount_neg_one_eq_one (by norm_num), h5_11]⟩,
    ⟨h3_1, h3_2, h3_3, by rw [coalPairCount_neg_one_eq_one (by norm_num), h3_3]⟩,
    ⟨h7_1, h7_2, h7_3, h7_4, by rw [coalPairCount_neg_one_eq_one (by norm_num), h7_4]⟩⟩
  rw [coalPairCount_neg_one_eq_one (by norm_num), and_self]
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, coalPairCount_eq_exactNat]
  interval_cases k <;> rfl

/-- **Theorem 3c (Certified Global Minimum `o = 4, k = 11` Witnesses for `5x ± 1`, `[CF4]`)**:
1. For `5x + 1`: EVERY pair `(2048*m + 909, 2048*m + 910)` (`m : ℤ`) strictly coalesces in `11`
   steps with `o = 4` odd steps to `625*m + 278`.
2. For `5x - 1`: EVERY reflected pair `(2048*m + 1138, 2048*m + 1139)` (`m : ℤ`) strictly
   coalesces in `11` steps with `o = 4` odd steps to `625*m + 347`. -/
theorem five_x_pm_one_min_witness_k11 :
    (IsAffCoalescingPair 5 1 11 909 ∧
      ∀ m : ℤ,
        affCompOddCount 5 1 11 (2048 * m + 909) = 4 ∧
        affCompOddCount 5 1 11 (2048 * m + 910) = 4 ∧
        affCompIter 5 1 11 (2048 * m + 909) = 625 * m + 278 ∧
        affCompIter 5 1 11 (2048 * m + 910) = 625 * m + 278) ∧
    (IsAffCoalescingPair 5 (-1) 11 1138 ∧
      ∀ m : ℤ,
        affCompOddCount 5 (-1) 11 (2048 * m + 1138) = 4 ∧
        affCompOddCount 5 (-1) 11 (2048 * m + 1139) = 4 ∧
        affCompIter 5 (-1) 11 (2048 * m + 1138) = 625 * m + 347 ∧
        affCompIter 5 (-1) 11 (2048 * m + 1139) = 625 * m + 347) := by
  have hp1 : affCompOddCount 5 1 11 909 = 4 := by decide
  have hp2 : affCompOddCount 5 1 11 910 = 4 := by decide
  have hp3 : affCompIter 5 1 11 909 = 278 := by decide
  have hp4 : affCompIter 5 1 11 910 = 278 := by decide
  have hm1 : affCompOddCount 5 (-1) 11 1138 = 4 := by decide
  have hm2 : affCompOddCount 5 (-1) 11 1139 = 4 := by decide
  have hm3 : affCompIter 5 (-1) 11 1138 = 347 := by decide
  have hm4 : affCompIter 5 (-1) 11 1139 = 347 := by decide
  constructor
  · refine ⟨⟨hp1.trans hp2.symm, hp3.trans hp4.symm⟩, fun m => ?_⟩
    have r1 : (2048 : ℤ) * m + 909 = 909 + (2 : ℤ) ^ 11 * m := by norm_num; ring
    have r2 : (2048 : ℤ) * m + 910 = 910 + (2 : ℤ) ^ 11 * m := by norm_num; ring
    rw [r1, r2, affCompOddCount_add_two_pow_mul, affCompOddCount_add_two_pow_mul,
      affCompIter_add_two_pow_mul, affCompIter_add_two_pow_mul, hp1, hp2, hp3, hp4]
    exact ⟨rfl, rfl, by ring, by ring⟩
  · refine ⟨⟨hm1.trans hm2.symm, hm3.trans hm4.symm⟩, fun m => ?_⟩
    have r1 : (2048 : ℤ) * m + 1138 = 1138 + (2 : ℤ) ^ 11 * m := by norm_num; ring
    have r2 : (2048 : ℤ) * m + 1139 = 1139 + (2 : ℤ) ^ 11 * m := by norm_num; ring
    rw [r1, r2, affCompOddCount_add_two_pow_mul, affCompOddCount_add_two_pow_mul,
      affCompIter_add_two_pow_mul, affCompIter_add_two_pow_mul, hm1, hm2, hm3, hm4]
    exact ⟨rfl, rfl, by ring, by ring⟩

end GeneralAxPlusBCoalescenceDichotomy

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterCapstone

/-- **Master Capstone Theorem (`consecutive_coalescence_and_phi_integrality_master`)**:
Unifies all four pillars of this module in a single unconditional statement:
1. **Exact `2`-Adic `Φ`-Integrality Reformulation**:
   - For ALL `n : ℤ`: `(0 < n ∧ ReachesOne n.toNat) ↔ ∃ m : ℤ, 3 * Phi n = m ∧ ¬ (3 : ℤ) ∣ m`.
   - The Collatz Conjecture is EQUIVALENT to `∀ n : ℕ, 0 < n → ∃ m : ℤ, 3 * Phi n = m`.
   - General period-`p` law: `(∃ m : ℤ, (2^p - 1) * Phi n = m) ↔ ∃ t, compIterInt (t + p) n = compIterInt t n`
     for ALL `n : ℤ` and `p ≥ 1`, certified at `p ∈ {1, 2, 3, 11}`.
2. **Pure-Kernel `CertTrie` Consecutive Coalescence Densities**:
   - Exact counts `c_{15}^{(2)} = 12450/32768 > 3/8` and `c_{15}^{(3)} = 4516/32768 > 1/8`,
     yielding unconditional lower natural densities `> 3/8` (pairs) and `> 1/8` (triples) for
     simultaneous coalescence AND equal `totalStoppingTime`.
3. **`D`-Power Symbolic Merge Gadgets up to `L = 53` Consecutive Integers**:
   - Certified infinite arithmetic progressions of `L ∈ {25, 27, 30, 34, 53}` consecutive coalescing
     integers, culminating in `L = 53` (`K = 107, o = 51`, `[120833..120885]`).
4. **Exact Algebraic `3x ± 1` vs `5x ± 1` vs `7x ± 1` Coalescence Dichotomy**:
   - Universal `+1 ↔ -1` symmetry (`coalPairCount a (-1) k = coalPairCount a 1 k`);
   - Exact Mersenne `o = 1` law (`a = 2^s - 1`, launching `3x ± 1` at `k = 3`, `7x ± 1` at `k = 4`);
   - Complete `v_2` obstruction for `5x ± 1`: ZERO `o ≤ 3` coalescence for ALL `k`, ZERO pairs for
     `1 ≤ k ≤ 10`, and exact minimum `o = 4, k = 11` witnesses `(909, 910)` & `(1138, 1139)`. -/
theorem consecutive_coalescence_and_phi_integrality_master :
    -- (1) Exact 2-adic Φ-integrality & general period-p law
    ((∀ n : ℤ, (0 < n ∧ ReachesOne n.toNat) ↔
        ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) ∧ ¬ (3 : ℤ) ∣ m) ∧
      (CollatzConjecture ↔
        ∀ n : ℕ, 0 < n → ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) ∧
      (∀ (n : ℤ) {p : ℕ}, 1 ≤ p →
        ((∃ m : ℤ, (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) ↔
         ∃ t : ℕ, compIterInt (t + p) n = compIterInt t n))) ∧
    -- (2) Pure-kernel CertTrie consecutive coalescence densities (> 3/8 pairs, > 1/8 triples)
    ((coalTupleCount 15 2 = 12450 ∧ coalTupleCount 15 3 = 4516) ∧
      ((3 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => IsCoalescingTuple 15 2 n) ∧
       (3 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => totalStoppingTime (n + 1) = totalStoppingTime n)) ∧
      ((1 / 8 : ℝ) < lowerNatDensity (fun n : ℕ => IsCoalescingTuple 15 3 n) ∧
       (1 / 8 : ℝ) < lowerNatDensity (fun n : ℕ =>
          totalStoppingTime (n + 1) = totalStoppingTime n ∧
          totalStoppingTime (n + 2) = totalStoppingTime n))) ∧
    -- (3) Certified D-power symbolic merge progressions up to L = 53
    (IsCoalescingTuple 22 25 (2 ^ 15 * 25 + 2) ∧
     IsCoalescingTuple 54 27 (2 ^ 50 * 11 + 100780) ∧
     IsCoalescingTuple 85 30 (2 ^ 78 * 75 + 198658) ∧
     IsCoalescingTuple 89 34 (2 ^ 78 * 587 + 180927) ∧
     IsCoalescingTuple 107 53 (2 ^ 90 * 31131 + 120833)) ∧
    -- (4) Exact algebraic 3x ± 1 vs 5x ± 1 vs 7x ± 1 dichotomy
    ((∀ a : ℤ, a % 2 = 1 → ∀ k : ℕ, coalPairCount a (-1) k = coalPairCount a 1 k) ∧
     (∀ a : ℤ, 3 ≤ a → a % 2 = 1 →
        ((∃ k : ℕ, ∃ r : ℤ, IsAffCoalescingPair a 1 k r ∧ affCompOddCount a 1 k r = 1) ↔
         ∃ s : ℕ, 2 ≤ s ∧ a = (2 : ℤ) ^ s - 1)) ∧
     (∀ b : ℤ, (b = 1 ∨ b = -1) → ∀ k : ℕ, ∀ r : ℤ,
        IsAffCoalescingPair 5 b k r → 4 ≤ affCompOddCount 5 b k r) ∧
     (∀ k : ℕ, 1 ≤ k → k ≤ 10 → coalPairCount 5 1 k = 0 ∧ coalPairCount 5 (-1) k = 0) ∧
     (coalPairCount 3 1 3 = 1 ∧ coalPairCount 7 1 4 = 1 ∧
      coalPairCount 5 1 11 = 1 ∧ coalPairCount 5 (-1) 11 = 1) ∧
     (IsAffCoalescingPair 5 1 11 909 ∧ IsAffCoalescingPair 5 (-1) 11 1138)) := by
  refine ⟨⟨pos_reachesOne_iff_three_mul_phi_int_not_dvd,
      collatzConjecture_iff_forall_three_mul_phi_int,
      fun n {_} hp => two_pow_sub_one_mul_Phi_int_iff hp n⟩,
    ⟨⟨coalTupleCount_pair_exact.2.2.2, coalTupleCount_triple_exact.2⟩,
      lowerNatDensity_coalescingPair_gt_three_eighths,
      lowerNatDensity_coalescingTriple_gt_one_eighth⟩,
    certified_giant_coalescing_progressions,
    ⟨fun _ ha k => coalPairCount_neg_one_eq_one ha k,
      fun _ ha3 ha_odd => mersenne_o_one_coalescence_iff ha3 ha_odd,
      fun _ hb _ _ h => five_x_pm_one_no_o_le_three hb h,
      five_x_pm_one_zero_pairs_le_ten.1,
      ⟨five_x_pm_one_zero_pairs_le_ten.2.2.1.2.2.1,
       five_x_pm_one_zero_pairs_le_ten.2.2.2.2.2.2.1,
       five_x_pm_one_zero_pairs_le_ten.2.1.1,
       five_x_pm_one_zero_pairs_le_ten.2.1.2⟩,
      ⟨five_x_pm_one_min_witness_k11.1.1, five_x_pm_one_min_witness_k11.2.1⟩⟩⟩

end MasterCapstone

end ConsecutiveCoalescenceAndPhiIntegrality

end
