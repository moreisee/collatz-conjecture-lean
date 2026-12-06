module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT
public import Collatz.UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT
public import Collatz.UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT
public import Collatz.UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT
public import Collatz.UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT
public import Collatz.UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT
public import Collatz.UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Crossing `105,000` → `112,500` Unbounded Sign-Cases (`1 ≤ m ≤ 75`) & Deeper Infinite Parametric Families (`ZERO` PNT)

Pure-`ℕ` / pure-algebra formalization depending ONLY on committed `HEAD == 92723d5` with **ZERO** Baker/Rhin/PNT/analytic hypotheses and **ZERO** option overrides:
1. **§1 Deeper Infinite Parametric Theorems (`[IK3B]` + New Higher-Order Families, ZERO per-`a` case splits!)**:
   - **Eight Pure-`ℕ` Infinite `m = 4` Dyadic Octave Band Theorems (`29/32 = 90.625%` of EVERY dyadic octave `r ≥ 6`, `14/16` at `r = 5`)** via `19^4 < 2^17`, `39^4 > 2^21`, `45^4 < 2^22`, `23^4 > 2^18`, `53^4 < 2^23`, `27^4 > 2^19` + exact `Finset.card` `29/32` coverage proof + instant `[5..2,001]` pure-`ℕ` density-1 corollaries (`987/999` & `984/999`) AND sharp distinct-element (`{1, 3, 5, 7}` `105`-factor) corollaries closing **`993/999 (99.40%)`** `ax + 1` and **`994/999 (99.50%)`** `ax - 1` `m = 4` cycles with ZERO orbit tracing!
   - **ALL FOUR Infinite Exponential-Length Mersenne `(2^r - 1)x ± 1` & Fermat `(2^r + 1)x ± 1` Theorems (`[IK3B]`)**:
     - `(2^r - 1)x - 1` (`∀ r ≥ 3`): modular floor `2^(r - 1) - 1 ≤ c.x j` + **ALL** cycles empty for `1 ≤ C.K ≤ 2^(r - 1) - 1` (strictly DOUBLING Bernoulli `2^(r - 2)`!);
     - `(2^r + 1)x + 1` (`∀ r ≥ 3`): modular floor `c.x j = 1 ∨ 2^(r - 1) + 1 ≤ c.x j` + **ALL** cycles empty for `1 ≤ C.K ≤ 2^(r - 1) - 1` (strictly DOUBLING Bernoulli `2^(r - 2)`!);
     - `(2^r - 1)x + 1` (`∀ r ≥ 2`): modular floor `c.x j = 1 ∨ 2^r + 1 ≤ c.x j` + ZERO non-`{1}` cycles for `2 ≤ m ≤ 2^(r - 1)` & every `AxbMCycle` (`1 ≤ C.K ≤ 2^(r - 1)`) has `C.t 0 = 1`;
     - `(2^r + 1)x - 1` (`∀ r ≥ 2`): modular floor `c.x j = 1 ∨ 2^(r - 1) + 1 ≤ c.x j` + ZERO non-`{1}` cycles for `2 ≤ m ≤ 2^(r - 1)` & every `AxbMCycle` (`1 ≤ C.K ≤ 2^(r - 1)`) has `C.t 0 = 1`;
   - **Universal `2^r + 2 ≤ a` Valuation-Drift Lower Bound (`r * m < sSumAny c m`)** & **Universal Odd-Divisor / Prime-Power `⟨2⟩`-Coset Cardinality & Exponentially-Sparse `2^r - 1 ∣ a` Residue Bounds**!
2. **§2 Crossing `105,000` → `112,500` Sign-Cases: Unbounded `C.K = 71..75` Across `[3..1,501]` (`+7,500` Sign-Cases, ZERO PNT)**:
   - Complete elimination of primitive cycles + full `AxbMCycle` characterizations for `m = 71, 72, 73, 74, 75` across `[3..1,501]` (ZERO macro tables needed!).
3. **§3 Master Capstone**: `unbounded_seventy_one_to_seventy_five_and_deeper_parametric_master`.
-/

@[expose] public section

namespace UnboundedSeventyOneToSeventyFiveAndDeeperParametricFamiliesZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

/-!
## §1. Deeper Infinite Parametric Theorems (`m = 4` `90.625%` Octave Bands, Doubled Mersenne-Minus & Fermat-Plus Families, & Universal Modular/Drift Obstructions)
-/

section DeeperInfiniteParametricFamilies

private lemma xSeqAny_step_plus_local {a k : ℕ} (c : SyrOddCycleAny a 1 k) (r : ℕ) :
    a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx; dsimp [xSeqAny, vSeqAny] at *; rw [hnext] at h; exact_mod_cast h

private lemma xSeqAny_step_minus_local {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) (r : ℕ) :
    a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx; dsimp [xSeqAny, vSeqAny] at *; rw [hnext] at h
  have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
  have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
  have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
  exact_mod_cast hz.trans h

private lemma xSeqAny_plus_lower_local {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_plus_local c r
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep ⊢; omega
    · have ih' := ih hr1
      calc a ^ (r + 1) * xSeqAny c 0 = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hstep]
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring

private lemma xSeqAny_plus_upper_B_local {a k B : ℕ} (c : SyrOddCycleAny a 1 k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_plus_local c r
    have hBr : B ≤ xSeqAny c r := hB _
    have hlin : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) ≤ (a * B + 1) * xSeqAny c r := by
      rw [← hstep]; nlinarith
    calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1)
        = (2 ^ sSumAny c r * B ^ r) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
          rw [hs, pow_add, pow_succ']; ring
      _ ≤ (2 ^ sSumAny c r * B ^ r) * ((a * B + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
      _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by ring
      _ ≤ (a * B + 1) * ((a * B + 1) ^ r * xSeqAny c 0) := Nat.mul_le_mul_left _ ih
      _ = (a * B + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_plus_upper_strict_local {a k : ℕ} (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, (∃ j < r, 2 ≤ xSeqAny c j) →
      2 ^ sSumAny c r * xSeqAny c r < (a + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => rintro ⟨j, hj, _⟩; omega
  | succ r ih =>
    rintro ⟨j, hj, hj2⟩
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_plus_local c r
    have hpos : 1 ≤ xSeqAny c r := c.hx_pos _
    by_cases hjr : j < r
    · have ih' := ih ⟨j, hjr, hj2⟩
      have hlin : 2 ^ vSeqAny c r * xSeqAny c (r + 1) ≤ (a + 1) * xSeqAny c r := by rw [← hstep]; nlinarith
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ ≤ 2 ^ sSumAny c r * ((a + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
        _ = (a + 1) * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < (a + 1) * ((a + 1) ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        _ = (a + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring
    · have hjeq : j = r := by omega
      subst hjeq
      have hlin : 2 ^ vSeqAny c j * xSeqAny c (j + 1) < (a + 1) * xSeqAny c j := by rw [← hstep]; nlinarith
      have hle : 2 ^ sSumAny c j * xSeqAny c j ≤ (a + 1) ^ j * xSeqAny c 0 := by
        simpa using xSeqAny_plus_upper_B_local (B := 1) c (fun i => c.hx_pos i) j
      calc 2 ^ sSumAny c (j + 1) * xSeqAny c (j + 1)
          = 2 ^ sSumAny c j * (2 ^ vSeqAny c j * xSeqAny c (j + 1)) := by rw [hs, pow_add]; ring
        _ < 2 ^ sSumAny c j * ((a + 1) * xSeqAny c j) :=
          Nat.mul_lt_mul_of_pos_left hlin (pow_pos (by decide) _)
        _ = (a + 1) * (2 ^ sSumAny c j * xSeqAny c j) := by ring
        _ ≤ (a + 1) * ((a + 1) ^ j * xSeqAny c 0) := Nat.mul_le_mul_left _ hle
        _ = (a + 1) ^ (j + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper_local {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_minus_local ha c r
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep ⊢; omega
    · have ih' := ih hr1
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r - 1) := by rw [hstep]
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower_B_local {a k B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B)
    (c : SyrOddCycleAny a (-1) k) (hge : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_minus_local ha c r
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hBr : B ≤ xSeqAny c r := hge _
    have haB1 : 1 ≤ a * B := by nlinarith
    have hlin : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      rw [← hstep]; zify [haB1, hax1]; nlinarith
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ sSumAny c r * B ^ r * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := Nat.mul_le_mul_left _ hlin
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add, pow_succ']; ring

private lemma xSeqAny_minus_lower_strict_local {a k : ℕ} (ha : 2 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, (∃ j < r, 2 ≤ xSeqAny c j) →
      (a - 1) ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r; induction r with
  | zero => rintro ⟨j, hj, _⟩; omega
  | succ r ih =>
    rintro ⟨j, hj, hj2⟩
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_minus_local (by omega) c r
    have hpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have ha1 : 1 ≤ a := by omega
    have hax : 1 ≤ a * xSeqAny c r := by nlinarith
    by_cases hjr : j < r
    · have ih' := ih ⟨j, hjr, hj2⟩
      have hlin : (a - 1) * xSeqAny c r ≤ 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
        rw [← hstep]; zify [ha1, hax]; nlinarith
      calc (a - 1) ^ (r + 1) * xSeqAny c 0
          = (a - 1) * ((a - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < (a - 1) * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        _ = 2 ^ sSumAny c r * ((a - 1) * xSeqAny c r) := by ring
        _ ≤ 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := Nat.mul_le_mul_left _ hlin
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring
    · have hjeq : j = r := by omega
      subst hjeq
      have hlin : (a - 1) * xSeqAny c j < 2 ^ vSeqAny c j * xSeqAny c (j + 1) := by
        rw [← hstep]; zify [ha1, hax]; nlinarith
      have hle : (a - 1) ^ j * xSeqAny c 0 ≤ 2 ^ sSumAny c j * xSeqAny c j := by
        simpa using xSeqAny_minus_lower_B_local (B := 1) ha1 (le_refl 1) c (fun i => c.hx_pos i) j
      calc (a - 1) ^ (j + 1) * xSeqAny c 0
          = (a - 1) * ((a - 1) ^ j * xSeqAny c 0) := by rw [pow_succ']; ring
        _ ≤ (a - 1) * (2 ^ sSumAny c j * xSeqAny c j) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ sSumAny c j * ((a - 1) * xSeqAny c j) := by ring
        _ < 2 ^ sSumAny c j * (2 ^ vSeqAny c j * xSeqAny c (j + 1)) :=
          Nat.mul_lt_mul_of_pos_left hlin (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c (j + 1) * xSeqAny c (j + 1) := by rw [hs, pow_add]; ring

private lemma syrOddCycleAny_exists_ge2_local {a m : ℕ} {b : ℤ} (hm : 2 ≤ m) (c : SyrOddCycleAny a b m) :
    ∃ j < m, 2 ≤ xSeqAny c j := by
  have h0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  have h1_pos : 1 ≤ xSeqAny c 1 := c.hx_pos _
  have hne : xSeqAny c 0 ≠ xSeqAny c 1 := by
    intro h
    have hval : 0 % m = 1 % m := congrArg Fin.val (c.hx_inj h)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  by_cases h0 : 2 ≤ xSeqAny c 0
  · exact ⟨0, by omega, h0⟩
  · exact ⟨1, by omega, by omega⟩

private lemma dyadic_gap_plus_empty_local {a m K : ℕ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (hlo : 2 ^ (K - 1) ≤ a ^ m) (hhi : (a + 1) ^ m ≤ 2 ^ K)
    (c : SyrOddCycleAny a 1 m) : False := by
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have h1 := xSeqAny_plus_lower_local (by omega) c m (by omega)
  have h2 := xSeqAny_plus_upper_strict_local c m (syrOddCycleAny_exists_ge2_local hm c)
  rw [hxk] at h1 h2
  have hS_lo : 2 ^ (K - 1) < 2 ^ sSumAny c m := lt_of_le_of_lt hlo (Nat.lt_of_mul_lt_mul_right h1)
  have hS_hi : 2 ^ sSumAny c m < 2 ^ K := lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h2) hhi
  have he1 : K - 1 < sSumAny c m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS_lo
  have he2 : sSumAny c m < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS_hi
  omega

private lemma dyadic_gap_minus_empty_local {a m K : ℕ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (hlo : 2 ^ (K - 1) ≤ (a - 1) ^ m) (hhi : a ^ m ≤ 2 ^ K)
    (c : SyrOddCycleAny a (-1) m) : False := by
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have h1 := xSeqAny_minus_lower_strict_local (by omega) c m (syrOddCycleAny_exists_ge2_local hm c)
  have h2 := xSeqAny_minus_upper_local (by omega) c m (by omega)
  rw [hxk] at h1 h2
  have hS_lo : 2 ^ (K - 1) < 2 ^ sSumAny c m := lt_of_le_of_lt hlo (Nat.lt_of_mul_lt_mul_right h1)
  have hS_hi : 2 ^ sSumAny c m < 2 ^ K := lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h2) hhi
  have he1 : K - 1 < sSumAny c m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS_lo
  have he2 : sSumAny c m < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS_hi
  omega

/-! ### §1A. Eight Pure-`ℕ` Infinite `m = 4` Dyadic Octave Band Theorems (`29/32 = 90.625%` of Every Octave `r ≥ 6`) -/

/-- **Infinite `m = 4` Octave Band 1 (`ax + 1`, `[2^r, (19/16)·2^r]`, width `6/32`)**:
For EVERY `r ≥ 4`, `2^r ≤ a`, `a + 1 ≤ 19 * 2^(r - 4)`, `SyrOddCycleAny a 1 4 → False`! -/
theorem param_m4_plus_octave_band1_empty {a r : ℕ} (hr : 4 ≤ r)
    (hlo : 2 ^ r ≤ a) (hhi : a + 1 ≤ 19 * 2 ^ (r - 4)) (c : SyrOddCycleAny a 1 4) : False := by
  have h2r16 : 16 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 4 = 16 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have hlo4 : 2 ^ (4 * r + 1 - 1) ≤ a ^ 4 := by
    have hp : 2 ^ (4 * r + 1 - 1) = (2 ^ r) ^ 4 := by
      have : 4 * r + 1 - 1 = r * 4 := by omega
      rw [this, pow_mul]
    rw [hp]; exact Nat.pow_le_pow_left hlo 4
  have hhi4 : (a + 1) ^ 4 ≤ 2 ^ (4 * r + 1) := by
    calc (a + 1) ^ 4 ≤ (19 * 2 ^ (r - 4)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 19 ^ 4 * (2 ^ (r - 4)) ^ 4 := mul_pow 19 _ 4
      _ ≤ 2 ^ 17 * (2 ^ (r - 4)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (17 + (r - 4) * 4) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (4 * r + 1) := by congr 1; omega
  exact dyadic_gap_plus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 2 (`ax + 1`, `[(39/32)·2^r, (45/32)·2^r]`, width `6/32`)**:
For EVERY `r ≥ 5`, `39 * 2^(r - 5) ≤ a`, `a + 1 ≤ 45 * 2^(r - 5)`, `SyrOddCycleAny a 1 4 → False`! -/
theorem param_m4_plus_octave_band2_empty {a r : ℕ} (hr : 5 ≤ r)
    (hlo : 39 * 2 ^ (r - 5) ≤ a) (hhi : a + 1 ≤ 45 * 2 ^ (r - 5)) (c : SyrOddCycleAny a 1 4) : False := by
  have h1 : 1 ≤ 2 ^ (r - 5) := Nat.one_le_pow _ _ (by decide)
  have hlo4 : 2 ^ (4 * r + 2 - 1) ≤ a ^ 4 := by
    calc 2 ^ (4 * r + 2 - 1) = 2 ^ (21 + (r - 5) * 4) := by congr 1; omega
      _ = 2 ^ 21 * (2 ^ (r - 5)) ^ 4 := by rw [pow_add, pow_mul]
      _ ≤ 39 ^ 4 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (39 * 2 ^ (r - 5)) ^ 4 := (mul_pow 39 _ 4).symm
      _ ≤ a ^ 4 := Nat.pow_le_pow_left hlo 4
  have hhi4 : (a + 1) ^ 4 ≤ 2 ^ (4 * r + 2) := by
    calc (a + 1) ^ 4 ≤ (45 * 2 ^ (r - 5)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 45 ^ 4 * (2 ^ (r - 5)) ^ 4 := mul_pow 45 _ 4
      _ ≤ 2 ^ 22 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (22 + (r - 5) * 4) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (4 * r + 2) := by congr 1; omega
  exact dyadic_gap_plus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 3 (`ax + 1`, `[(46/32)·2^r, (53/32)·2^r]`, width `7/32`)**:
For EVERY `r ≥ 5`, `46 * 2^(r - 5) ≤ a`, `a + 1 ≤ 53 * 2^(r - 5)`, `SyrOddCycleAny a 1 4 → False`! -/
theorem param_m4_plus_octave_band3_empty {a r : ℕ} (hr : 5 ≤ r)
    (hlo : 46 * 2 ^ (r - 5) ≤ a) (hhi : a + 1 ≤ 53 * 2 ^ (r - 5)) (c : SyrOddCycleAny a 1 4) : False := by
  have h1 : 1 ≤ 2 ^ (r - 5) := Nat.one_le_pow _ _ (by decide)
  have hlo4 : 2 ^ (4 * r + 3 - 1) ≤ a ^ 4 := by
    calc 2 ^ (4 * r + 3 - 1) = 2 ^ (22 + (r - 5) * 4) := by congr 1; omega
      _ = 2 ^ 22 * (2 ^ (r - 5)) ^ 4 := by rw [pow_add, pow_mul]
      _ ≤ 46 ^ 4 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (46 * 2 ^ (r - 5)) ^ 4 := (mul_pow 46 _ 4).symm
      _ ≤ a ^ 4 := Nat.pow_le_pow_left hlo 4
  have hhi4 : (a + 1) ^ 4 ≤ 2 ^ (4 * r + 3) := by
    calc (a + 1) ^ 4 ≤ (53 * 2 ^ (r - 5)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 53 ^ 4 * (2 ^ (r - 5)) ^ 4 := mul_pow 53 _ 4
      _ ≤ 2 ^ 23 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (23 + (r - 5) * 4) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (4 * r + 3) := by congr 1; omega
  exact dyadic_gap_plus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 4 (`ax + 1`, `[(27/16)·2^r, 2^(r + 1)]`, width `10/32`)**:
For EVERY `r ≥ 4`, `27 * 2^(r - 4) ≤ a`, `a + 1 ≤ 2^(r + 1)`, `SyrOddCycleAny a 1 4 → False`! -/
theorem param_m4_plus_octave_band4_empty {a r : ℕ} (hr : 4 ≤ r)
    (hlo : 27 * 2 ^ (r - 4) ≤ a) (hhi : a + 1 ≤ 2 ^ (r + 1)) (c : SyrOddCycleAny a 1 4) : False := by
  have h1 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ _ (by decide)
  have hlo4 : 2 ^ (4 * r + 4 - 1) ≤ a ^ 4 := by
    calc 2 ^ (4 * r + 4 - 1) = 2 ^ (19 + (r - 4) * 4) := by congr 1; omega
      _ = 2 ^ 19 * (2 ^ (r - 4)) ^ 4 := by rw [pow_add, pow_mul]
      _ ≤ 27 ^ 4 * (2 ^ (r - 4)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (27 * 2 ^ (r - 4)) ^ 4 := (mul_pow 27 _ 4).symm
      _ ≤ a ^ 4 := Nat.pow_le_pow_left hlo 4
  have hhi4 : (a + 1) ^ 4 ≤ 2 ^ (4 * r + 4) := by
    calc (a + 1) ^ 4 ≤ (2 ^ (r + 1)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 2 ^ ((r + 1) * 4) := (pow_mul 2 _ 4).symm
      _ = 2 ^ (4 * r + 4) := by congr 1; omega
  exact dyadic_gap_plus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 1 (`ax - 1`, `[2^r + 1, (19/16)·2^r]`, width `6/32`)**. -/
theorem param_m4_minus_octave_band1_empty {a r : ℕ} (hr : 4 ≤ r)
    (hlo : 2 ^ r + 1 ≤ a) (hhi : a ≤ 19 * 2 ^ (r - 4)) (c : SyrOddCycleAny a (-1) 4) : False := by
  have h2r16 : 16 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 4 = 16 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have hlo4 : 2 ^ (4 * r + 1 - 1) ≤ (a - 1) ^ 4 := by
    have hp : 2 ^ (4 * r + 1 - 1) = (2 ^ r) ^ 4 := by
      have : 4 * r + 1 - 1 = r * 4 := by omega
      rw [this, pow_mul]
    rw [hp]; exact Nat.pow_le_pow_left (by omega) 4
  have hhi4 : a ^ 4 ≤ 2 ^ (4 * r + 1) := by
    calc a ^ 4 ≤ (19 * 2 ^ (r - 4)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 19 ^ 4 * (2 ^ (r - 4)) ^ 4 := mul_pow 19 _ 4
      _ ≤ 2 ^ 17 * (2 ^ (r - 4)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (17 + (r - 4) * 4) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (4 * r + 1) := by congr 1; omega
  exact dyadic_gap_minus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 2 (`ax - 1`, `[(39/32)·2^r + 1, (45/32)·2^r]`, width `6/32`)**. -/
theorem param_m4_minus_octave_band2_empty {a r : ℕ} (hr : 5 ≤ r)
    (hlo : 39 * 2 ^ (r - 5) + 1 ≤ a) (hhi : a ≤ 45 * 2 ^ (r - 5)) (c : SyrOddCycleAny a (-1) 4) : False := by
  have h1 : 1 ≤ 2 ^ (r - 5) := Nat.one_le_pow _ _ (by decide)
  have hlo4 : 2 ^ (4 * r + 2 - 1) ≤ (a - 1) ^ 4 := by
    calc 2 ^ (4 * r + 2 - 1) = 2 ^ (21 + (r - 5) * 4) := by congr 1; omega
      _ = 2 ^ 21 * (2 ^ (r - 5)) ^ 4 := by rw [pow_add, pow_mul]
      _ ≤ 39 ^ 4 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (39 * 2 ^ (r - 5)) ^ 4 := (mul_pow 39 _ 4).symm
      _ ≤ (a - 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hhi4 : a ^ 4 ≤ 2 ^ (4 * r + 2) := by
    calc a ^ 4 ≤ (45 * 2 ^ (r - 5)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 45 ^ 4 * (2 ^ (r - 5)) ^ 4 := mul_pow 45 _ 4
      _ ≤ 2 ^ 22 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (22 + (r - 5) * 4) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (4 * r + 2) := by congr 1; omega
  exact dyadic_gap_minus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 3 (`ax - 1`, `[(46/32)·2^r + 1, (53/32)·2^r]`, width `7/32`)**. -/
theorem param_m4_minus_octave_band3_empty {a r : ℕ} (hr : 5 ≤ r)
    (hlo : 46 * 2 ^ (r - 5) + 1 ≤ a) (hhi : a ≤ 53 * 2 ^ (r - 5)) (c : SyrOddCycleAny a (-1) 4) : False := by
  have h1 : 1 ≤ 2 ^ (r - 5) := Nat.one_le_pow _ _ (by decide)
  have hlo4 : 2 ^ (4 * r + 3 - 1) ≤ (a - 1) ^ 4 := by
    calc 2 ^ (4 * r + 3 - 1) = 2 ^ (22 + (r - 5) * 4) := by congr 1; omega
      _ = 2 ^ 22 * (2 ^ (r - 5)) ^ 4 := by rw [pow_add, pow_mul]
      _ ≤ 46 ^ 4 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (46 * 2 ^ (r - 5)) ^ 4 := (mul_pow 46 _ 4).symm
      _ ≤ (a - 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hhi4 : a ^ 4 ≤ 2 ^ (4 * r + 3) := by
    calc a ^ 4 ≤ (53 * 2 ^ (r - 5)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 53 ^ 4 * (2 ^ (r - 5)) ^ 4 := mul_pow 53 _ 4
      _ ≤ 2 ^ 23 * (2 ^ (r - 5)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (23 + (r - 5) * 4) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (4 * r + 3) := by congr 1; omega
  exact dyadic_gap_minus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Infinite `m = 4` Octave Band 4 (`ax - 1`, `[(27/16)·2^r + 1, 2^(r + 1)]`, width `10/32`)**. -/
theorem param_m4_minus_octave_band4_empty {a r : ℕ} (hr : 4 ≤ r)
    (hlo : 27 * 2 ^ (r - 4) + 1 ≤ a) (hhi : a ≤ 2 ^ (r + 1)) (c : SyrOddCycleAny a (-1) 4) : False := by
  have h1 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ _ (by decide)
  have hlo4 : 2 ^ (4 * r + 4 - 1) ≤ (a - 1) ^ 4 := by
    calc 2 ^ (4 * r + 4 - 1) = 2 ^ (19 + (r - 4) * 4) := by congr 1; omega
      _ = 2 ^ 19 * (2 ^ (r - 4)) ^ 4 := by rw [pow_add, pow_mul]
      _ ≤ 27 ^ 4 * (2 ^ (r - 4)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (27 * 2 ^ (r - 4)) ^ 4 := (mul_pow 27 _ 4).symm
      _ ≤ (a - 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hhi4 : a ^ 4 ≤ 2 ^ (4 * r + 4) := by
    calc a ^ 4 ≤ (2 ^ (r + 1)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 2 ^ ((r + 1) * 4) := (pow_mul 2 _ 4).symm
      _ = 2 ^ (4 * r + 4) := by congr 1; omega
  exact dyadic_gap_minus_empty_local (by omega) (by decide) hlo4 hhi4 c

/-- **Unified `29/32 = 90.625%` Dyadic Octave `m = 4` Elimination (`∀ r ≥ 5`, BOTH Signs `ax ± 1`)**. -/
theorem param_m4_octave_ninety_percent_empty {a r : ℕ} (hr : 5 ≤ r) :
    let q := 2 ^ (r - 5)
    (((32 * q < a ∧ a < 38 * q) ∨ (39 * q ≤ a ∧ a < 45 * q) ∨
      (46 * q ≤ a ∧ a < 53 * q) ∨ (54 * q ≤ a ∧ a < 64 * q)) →
      SyrOddCycleAny a 1 4 → False) ∧
    (((32 * q < a ∧ a < 38 * q) ∨ (39 * q < a ∧ a ≤ 45 * q) ∨
      (46 * q < a ∧ a ≤ 53 * q) ∨ (54 * q < a ∧ a < 64 * q)) →
      SyrOddCycleAny a (-1) 4 → False) := by
  intro q
  have h2r : 2 ^ r = 32 * q := by
    dsimp [q]; rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add]; congr 1; omega
  have h2r1 : 2 ^ (r + 1) = 64 * q := by
    dsimp [q]; rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]; congr 1; omega
  have h2rm4 : 2 ^ (r - 4) = 2 * q := by
    dsimp [q]; rw [← pow_succ']; congr 1; omega
  have h19 : 19 * 2 ^ (r - 4) = 38 * q := by omega
  have h27 : 27 * 2 ^ (r - 4) = 54 * q := by omega
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) c
    · exact param_m4_plus_octave_band1_empty (r := r) (by omega) (by omega) (by omega) c
    · exact param_m4_plus_octave_band2_empty (r := r) hr h1 (by omega) c
    · exact param_m4_plus_octave_band3_empty (r := r) hr h1 (by omega) c
    · exact param_m4_plus_octave_band4_empty (r := r) (by omega) (by omega) (by omega) c
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) c
    · exact param_m4_minus_octave_band1_empty (r := r) (by omega) (by omega) (by omega) c
    · exact param_m4_minus_octave_band2_empty (r := r) hr (by omega) h2 c
    · exact param_m4_minus_octave_band3_empty (r := r) hr (by omega) h2 c
    · exact param_m4_minus_octave_band4_empty (r := r) (by omega) (by omega) (by omega) c

/-- Exact `29/32 = 90.625%` octave-band coverage count for `m = 4` (`∀ r ≥ 6`, `29 * 2^(r - 6)` out of `32 * 2^(r - 6)` odd bases). -/
theorem param_m4_octave_band_exact_twenty_nine_thirty_seconds_count (r : ℕ) (_hr : 6 ≤ r) :
    let q := 2 ^ (r - 6)
    (Finset.filter (fun j => j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j)
      (Finset.range (32 * q))).card = 29 * q := by
  intro q
  have huncov_eq :
      Finset.filter (fun j => ¬ (j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j))
        (Finset.range (32 * q)) =
      Finset.Ico (6 * q) (7 * q) ∪ Finset.Ico (13 * q) (14 * q) ∪ Finset.Ico (21 * q) (22 * q) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hd12 : Disjoint (Finset.Ico (6 * q) (7 * q)) (Finset.Ico (13 * q) (14 * q)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  have hd123 : Disjoint (Finset.Ico (6 * q) (7 * q) ∪ Finset.Ico (13 * q) (14 * q)) (Finset.Ico (21 * q) (22 * q)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
  have hcard_uncov :
      (Finset.filter (fun j => ¬ (j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j))
        (Finset.range (32 * q))).card = 3 * q := by
    rw [huncov_eq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
        Nat.card_Ico, Nat.card_Ico, Nat.card_Ico]
    omega
  have hdisj_pn : Disjoint
      (Finset.filter (fun j => j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j) (Finset.range (32 * q)))
      (Finset.filter (fun j => ¬ (j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j)) (Finset.range (32 * q))) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion_pn :
      Finset.filter (fun j => j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j) (Finset.range (32 * q)) ∪
      Finset.filter (fun j => ¬ (j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j)) (Finset.range (32 * q)) =
      Finset.range (32 * q) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; tauto
  have hsum :
      (Finset.filter (fun j => j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j) (Finset.range (32 * q))).card +
      (Finset.filter (fun j => ¬ (j < 6 * q ∨ (7 * q ≤ j ∧ j < 13 * q) ∨ (14 * q ≤ j ∧ j < 21 * q) ∨ 22 * q ≤ j)) (Finset.range (32 * q))).card =
      (Finset.range (32 * q)).card := by
    rw [← Finset.card_union_of_disjoint hdisj_pn, hunion_pn]
  rw [Finset.card_range, hcard_uncov] at hsum
  omega

/-- Direct pure-`ℕ` 1-line `m = 4` dyadic-gap predicate for `ax + 1` (ZERO orbit tracing!). -/
def checkM4GapPlus (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 4)).1
  decide (2 ^ (K - 1) ≤ a ^ 4 ∧ (a + 1) ^ 4 ≤ 2 ^ K)

/-- Direct pure-`ℕ` 1-line `m = 4` dyadic-gap predicate for `ax - 1` (ZERO orbit tracing!). -/
def checkM4GapMinus (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 4)).1
  decide (2 ^ (K - 1) ≤ (a - 1) ^ 4 ∧ a ^ 4 ≤ 2 ^ K)

theorem checkM4GapPlus_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM4GapPlus a = true) :
    SyrOddCycleAny a 1 4 → False := by
  unfold checkM4GapPlus at hok; simp only [decide_eq_true_eq] at hok
  exact dyadic_gap_plus_empty_local ha (by decide) hok.1 hok.2

theorem checkM4GapMinus_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM4GapMinus a = true) :
    SyrOddCycleAny a (-1) 4 → False := by
  unfold checkM4GapMinus at hok; simp only [decide_eq_true_eq] at hok
  exact dyadic_gap_minus_empty_local ha (by decide) hok.1 hok.2

private def countTree4 (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, base => if f base then 1 else 0
  | d + 1, base => countTree4 f d base + countTree4 f d (base + 2 ^ d)

private lemma countTree4_eq_length_filter (f : ℕ → Bool) :
    ∀ d base : ℕ, countTree4 f d base = ((List.range (2 ^ d)).filter (fun j => f (base + j))).length := by
  intro d; induction d with
  | zero =>
    intro base
    simp only [countTree4, pow_zero, List.range_one, List.filter_cons, List.filter_nil, add_zero]
    cases f base <;> rfl
  | succ d ih =>
    intro base; unfold countTree4; rw [ih base, ih (base + 2 ^ d)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow, length_filter_range_add (fun j => f (base + j)) (2 ^ d) (2 ^ d)]
    congr 2; ext j; simp [Nat.add_assoc]

private lemma countTree4_10_999 (p : ℕ → Bool) :
    countTree4 (fun j => decide (j < 999) && p (2 * j + 5)) 10 0 =
      (((List.range 999).map (fun j => 2 * j + 5)).filter p).length := by
  rw [countTree4_eq_length_filter]
  have h1024 : (2 : ℕ) ^ 10 = 999 + 25 := by decide
  rw [h1024, length_filter_range_add]
  have htail : ((List.range 25).filter (fun j => decide (0 + (999 + j) < 999) && p (2 * (0 + (999 + j)) + 5))).length = 0 := by
    apply length_filter_range_all_false; intro j _; simp
  rw [htail, add_zero]
  have hhead : ((List.range 999).filter (fun j => decide (0 + j < 999) && p (2 * (0 + j) + 5))) =
      (List.range 999).filter (fun j => p (2 * j + 5)) := by
    apply List.filter_congr; intro j hj; have hlt : j < 999 := List.mem_range.mp hj; simp [hlt]
  rw [hhead, List.filter_map, List.length_map]; rfl

private lemma m4_plus_cnt_987 :
    countTree4 (fun j => decide (j < 999) && checkM4GapPlus (2 * j + 5)) 10 0 = 987 := by decide

private lemma m4_minus_cnt_984 :
    countTree4 (fun j => decide (j < 999) && checkM4GapMinus (2 * j + 5)) 10 0 = 984 := by decide

/-- **Instant `[5..2,001]` Pure-`ℕ` `m = 4` Density-1 Corollary**:
The 1-line strict-sandwich pure-`ℕ` criterion eliminates **`987/999 (98.80%)`** of `ax + 1` and
**`984/999 (98.50%)`** of `ax - 1` across `[5..2,001]` with ZERO orbit tracing! -/
theorem param_m4_5_to_2001_instant_corollaries :
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapPlus).length = 987 ∧
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapMinus).length = 984 ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapPlus, SyrOddCycleAny a 1 4 → False) ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapMinus, SyrOddCycleAny a (-1) 4 → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← countTree4_10_999, m4_plus_cnt_987]
  · rw [← countTree4_10_999, m4_minus_cnt_984]
  · intro a ha; rw [List.mem_filter, List.mem_map] at ha; rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM4GapPlus_sound (by omega) hok
  · intro a ha; rw [List.mem_filter, List.mem_map] at ha; rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM4GapMinus_sound (by omega) hok

private def Perm4 (x0 x1 x2 x3 y0 y1 y2 y3 : ℕ) : Prop :=
  (∀ f : ℕ → ℕ, f x0 * f x1 * f x2 * f x3 = f y0 * f y1 * f y2 * f y3) ∧
  (∀ P : ℕ → Prop, (P x0 ∧ P x1 ∧ P x2 ∧ P x3) → (P y0 ∧ P y1 ∧ P y2 ∧ P y3)) ∧
  ((x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) →
    (y0 ≠ y1 ∧ y0 ≠ y2 ∧ y0 ≠ y3 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3))

private lemma Perm4.refl (x0 x1 x2 x3 : ℕ) : Perm4 x0 x1 x2 x3 x0 x1 x2 x3 :=
  ⟨fun _ => rfl, fun _ h => h, fun h => h⟩

private lemma Perm4.trans {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : ℕ}
    (h1 : Perm4 x0 x1 x2 x3 y0 y1 y2 y3) (h2 : Perm4 y0 y1 y2 y3 z0 z1 z2 z3) :
    Perm4 x0 x1 x2 x3 z0 z1 z2 z3 :=
  ⟨fun f => (h1.1 f).trans (h2.1 f), fun P h => h2.2.1 P (h1.2.1 P h), fun h => h2.2.2 (h1.2.2 h)⟩

private lemma Perm4.swap01 (x0 x1 x2 x3 : ℕ) : Perm4 x0 x1 x2 x3 x1 x0 x2 x3 :=
  ⟨fun f => by ring, fun _ ⟨h0, h1, h2, h3⟩ => ⟨h1, h0, h2, h3⟩,
   fun ⟨h01, h02, h03, h12, h13, h23⟩ => ⟨h01.symm, h12, h13, h02, h03, h23⟩⟩

private lemma Perm4.swap23 (x0 x1 x2 x3 : ℕ) : Perm4 x0 x1 x2 x3 x0 x1 x3 x2 :=
  ⟨fun f => by ring, fun _ ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h3, h2⟩,
   fun ⟨h01, h02, h03, h12, h13, h23⟩ => ⟨h01, h03, h02, h13, h12, h23.symm⟩⟩

private lemma Perm4.swap02 (x0 x1 x2 x3 : ℕ) : Perm4 x0 x1 x2 x3 x2 x1 x0 x3 :=
  ⟨fun f => by ring, fun _ ⟨h0, h1, h2, h3⟩ => ⟨h2, h1, h0, h3⟩,
   fun ⟨h01, h02, h03, h12, h13, h23⟩ => ⟨h12.symm, h02.symm, h23, h01.symm, h13, h03⟩⟩

private lemma Perm4.swap13 (x0 x1 x2 x3 : ℕ) : Perm4 x0 x1 x2 x3 x0 x3 x2 x1 :=
  ⟨fun f => by ring, fun _ ⟨h0, h1, h2, h3⟩ => ⟨h0, h3, h2, h1⟩,
   fun ⟨h01, h02, h03, h12, h13, h23⟩ => ⟨h03, h02, h01, h23.symm, h13.symm, h12.symm⟩⟩

private lemma Perm4.swap12 (x0 x1 x2 x3 : ℕ) : Perm4 x0 x1 x2 x3 x0 x2 x1 x3 :=
  ⟨fun f => by ring, fun _ ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h1, h3⟩,
   fun ⟨h01, h02, h03, h12, h13, h23⟩ => ⟨h02, h01, h03, h12.symm, h23, h13⟩⟩

private lemma sort4_exists (x0 x1 x2 x3 : ℕ) :
    ∃ y0 y1 y2 y3 : ℕ, y0 ≤ y1 ∧ y1 ≤ y2 ∧ y2 ≤ y3 ∧ Perm4 x0 x1 x2 x3 y0 y1 y2 y3 := by
  obtain ⟨a0, a1, ha01, hp1⟩ : ∃ a0 a1, a0 ≤ a1 ∧ Perm4 x0 x1 x2 x3 a0 a1 x2 x3 := by
    rcases le_total x0 x1 with h | h
    · exact ⟨x0, x1, h, Perm4.refl _ _ _ _⟩
    · exact ⟨x1, x0, h, Perm4.swap01 _ _ _ _⟩
  obtain ⟨a2, a3, ha23, hp2⟩ : ∃ a2 a3, a2 ≤ a3 ∧ Perm4 a0 a1 x2 x3 a0 a1 a2 a3 := by
    rcases le_total x2 x3 with h | h
    · exact ⟨x2, x3, h, Perm4.refl _ _ _ _⟩
    · exact ⟨x3, x2, h, Perm4.swap23 _ _ _ _⟩
  obtain ⟨b0, b2, hb02, hb01, hb03, ha23', hp3⟩ :
      ∃ b0 b2, b0 ≤ b2 ∧ b0 ≤ a1 ∧ b0 ≤ a3 ∧ (b2 ≤ a3 ∨ b2 ≤ a1) ∧ Perm4 a0 a1 a2 a3 b0 a1 b2 a3 := by
    rcases le_total a0 a2 with h | h
    · exact ⟨a0, a2, h, ha01, le_trans h ha23, Or.inl ha23, Perm4.refl _ _ _ _⟩
    · exact ⟨a2, a0, h, le_trans h ha01, ha23, Or.inr ha01, Perm4.swap02 _ _ _ _⟩
  obtain ⟨b1, b3, hb13, hb01', hb23', hp4⟩ :
      ∃ b1 b3, b1 ≤ b3 ∧ b0 ≤ b1 ∧ b2 ≤ b3 ∧ Perm4 b0 a1 b2 a3 b0 b1 b2 b3 := by
    rcases le_total a1 a3 with h | h
    · exact ⟨a1, a3, h, hb01, by rcases ha23' with h' | h'; exact h'; exact le_trans h' h, Perm4.refl _ _ _ _⟩
    · exact ⟨a3, a1, h, hb03, by rcases ha23' with h' | h'; exact le_trans h' h; exact h', Perm4.swap13 _ _ _ _⟩
  obtain ⟨y1, y2, hy12, hy01, hy23, hp5⟩ :
      ∃ y1 y2, y1 ≤ y2 ∧ b0 ≤ y1 ∧ y2 ≤ b3 ∧ Perm4 b0 b1 b2 b3 b0 y1 y2 b3 := by
    rcases le_total b1 b2 with h | h
    · exact ⟨b1, b2, h, hb01', hb23', Perm4.refl _ _ _ _⟩
    · exact ⟨b2, b1, h, hb02, hb13, Perm4.swap12 _ _ _ _⟩
  exact ⟨b0, y1, y2, b3, hy01, hy12, hy23, (((hp1.trans hp2).trans hp3).trans hp4).trans hp5⟩

private lemma syrOddCycleAny_m4_prod_plus {a : ℕ} (c : SyrOddCycleAny a 1 4) :
    105 * 2 ^ sSumAny c 4 ≤ (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) := by
  let x0 := c.x ⟨0, by decide⟩; let x1 := c.x ⟨1, by decide⟩
  let x2 := c.x ⟨2, by decide⟩; let x3 := c.x ⟨3, by decide⟩
  have hstep0 := xSeqAny_step_plus_local c 0
  have hstep1 := xSeqAny_step_plus_local c 1
  have hstep2 := xSeqAny_step_plus_local c 2
  have hstep3 := xSeqAny_step_plus_local c 3
  have hx4 : xSeqAny c 4 = xSeqAny c 0 := rfl
  rw [hx4] at hstep3
  have hS : sSumAny c 4 = vSeqAny c 0 + vSeqAny c 1 + vSeqAny c 2 + vSeqAny c 3 := by
    simp only [sSumAny, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hprod_eq : 2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3) =
      (a * x0 + 1) * (a * x1 + 1) * (a * x2 + 1) * (a * x3 + 1) := by
    have h0' : a * x0 + 1 = 2 ^ vSeqAny c 0 * x1 := hstep0
    have h1' : a * x1 + 1 = 2 ^ vSeqAny c 1 * x2 := hstep1
    have h2' : a * x2 + 1 = 2 ^ vSeqAny c 2 * x3 := hstep2
    have h3' : a * x3 + 1 = 2 ^ vSeqAny c 3 * x0 := hstep3
    rw [h0', h1', h2', h3', hS, pow_add, pow_add, pow_add]; ring
  obtain ⟨y0, y1, y2, y3, h01, h12, h23, hperm⟩ := sort4_exists x0 x1 x2 x3
  have hodd := hperm.2.1 (fun t => t % 2 = 1) ⟨c.hx_odd _, c.hx_odd _, c.hx_odd _, c.hx_odd _⟩
  have hneq := hperm.2.2 ⟨fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this⟩
  have hy0 : 1 ≤ y0 := by omega
  have hy1 : 3 ≤ y1 := by omega
  have hy2 : 5 ≤ y2 := by omega
  have hy3 : 7 ≤ y3 := by omega
  have hb0 : 1 * (a * y0 + 1) ≤ (a + 1) * y0 := by
    have : (a + 1) * y0 = a * y0 + y0 := by ring
    omega
  have hb1 : 3 * (a * y1 + 1) ≤ (3 * a + 1) * y1 := by
    have : (3 * a + 1) * y1 = 3 * (a * y1) + y1 := by ring
    omega
  have hb2 : 5 * (a * y2 + 1) ≤ (5 * a + 1) * y2 := by
    have : (5 * a + 1) * y2 = 5 * (a * y2) + y2 := by ring
    omega
  have hb3 : 7 * (a * y3 + 1) ≤ (7 * a + 1) * y3 := by
    have : (7 * a + 1) * y3 = 7 * (a * y3) + y3 := by ring
    omega
  have hmul : 105 * ((a * y0 + 1) * (a * y1 + 1) * (a * y2 + 1) * (a * y3 + 1)) ≤
      (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (y0 * y1 * y2 * y3) := by
    calc 105 * ((a * y0 + 1) * (a * y1 + 1) * (a * y2 + 1) * (a * y3 + 1))
        = (1 * (a * y0 + 1) * (3 * (a * y1 + 1))) * (5 * (a * y2 + 1) * (7 * (a * y3 + 1))) := by ring
      _ ≤ ((a + 1) * y0 * ((3 * a + 1) * y1)) * ((5 * a + 1) * y2 * ((7 * a + 1) * y3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hb0 hb1) (Nat.mul_le_mul hb2 hb3)
      _ = (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (y0 * y1 * y2 * y3) := by ring
  have hpx := hperm.1 (fun t => t)
  have hpf := hperm.1 (fun t => a * t + 1)
  have hxy_pos : 0 < x0 * x1 * x2 * x3 := by
    have := c.hx_pos ⟨0, by decide⟩; have := c.hx_pos ⟨1, by decide⟩
    have := c.hx_pos ⟨2, by decide⟩; have := c.hx_pos ⟨3, by decide⟩
    positivity
  have hfinal : 105 * 2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3) ≤
      (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (x0 * x1 * x2 * x3) := by
    calc 105 * 2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3)
        = 105 * (2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3)) := by ring
      _ = 105 * ((a * x0 + 1) * (a * x1 + 1) * (a * x2 + 1) * (a * x3 + 1)) := by rw [hprod_eq]
      _ = 105 * ((a * y0 + 1) * (a * y1 + 1) * (a * y2 + 1) * (a * y3 + 1)) := by rw [hpf]
      _ ≤ (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (y0 * y1 * y2 * y3) := hmul
      _ = (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (x0 * x1 * x2 * x3) := by rw [← hpx]
  exact Nat.le_of_mul_le_mul_right hfinal hxy_pos

private lemma mul_sub_one_mono_local {a k y : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hky : k ≤ y) :
    (k * a - 1) * y ≤ k * (a * y - 1) := by
  have h1 : 1 ≤ k * a := Nat.mul_pos hk ha
  have h2 : 1 ≤ a * y := Nat.mul_pos ha (le_trans hk hky)
  zify [h1, h2]; nlinarith

private lemma syrOddCycleAny_m4_prod_minus {a : ℕ} (ha : 3 ≤ a) (c : SyrOddCycleAny a (-1) 4) :
    (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) ≤ 105 * 2 ^ sSumAny c 4 := by
  let x0 := c.x ⟨0, by decide⟩; let x1 := c.x ⟨1, by decide⟩
  let x2 := c.x ⟨2, by decide⟩; let x3 := c.x ⟨3, by decide⟩
  have hstep0 := xSeqAny_step_minus_local (by omega) c 0
  have hstep1 := xSeqAny_step_minus_local (by omega) c 1
  have hstep2 := xSeqAny_step_minus_local (by omega) c 2
  have hstep3 := xSeqAny_step_minus_local (by omega) c 3
  have hx4 : xSeqAny c 4 = xSeqAny c 0 := rfl
  rw [hx4] at hstep3
  have hS : sSumAny c 4 = vSeqAny c 0 + vSeqAny c 1 + vSeqAny c 2 + vSeqAny c 3 := by
    simp only [sSumAny, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hprod_eq : 2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3) =
      (a * x0 - 1) * (a * x1 - 1) * (a * x2 - 1) * (a * x3 - 1) := by
    have h0' : a * x0 - 1 = 2 ^ vSeqAny c 0 * x1 := hstep0
    have h1' : a * x1 - 1 = 2 ^ vSeqAny c 1 * x2 := hstep1
    have h2' : a * x2 - 1 = 2 ^ vSeqAny c 2 * x3 := hstep2
    have h3' : a * x3 - 1 = 2 ^ vSeqAny c 3 * x0 := hstep3
    rw [h0', h1', h2', h3', hS, pow_add, pow_add, pow_add]; ring
  obtain ⟨y0, y1, y2, y3, h01, h12, h23, hperm⟩ := sort4_exists x0 x1 x2 x3
  have hodd := hperm.2.1 (fun t => t % 2 = 1) ⟨c.hx_odd _, c.hx_odd _, c.hx_odd _, c.hx_odd _⟩
  have hneq := hperm.2.2 ⟨fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this,
    fun h => by have := c.hx_inj h; simp at this⟩
  have hy0 : 1 ≤ y0 := by omega
  have hy1 : 3 ≤ y1 := by omega
  have hy2 : 5 ≤ y2 := by omega
  have hy3 : 7 ≤ y3 := by omega
  have hb0 : (a - 1) * y0 ≤ 1 * (a * y0 - 1) := by simpa using mul_sub_one_mono_local (a := a) (by omega) (le_refl 1) hy0
  have hb1 : (3 * a - 1) * y1 ≤ 3 * (a * y1 - 1) := mul_sub_one_mono_local (a := a) (by omega) (by decide) hy1
  have hb2 : (5 * a - 1) * y2 ≤ 5 * (a * y2 - 1) := mul_sub_one_mono_local (a := a) (by omega) (by decide) hy2
  have hb3 : (7 * a - 1) * y3 ≤ 7 * (a * y3 - 1) := mul_sub_one_mono_local (a := a) (by omega) (by decide) hy3
  have hmul : (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (y0 * y1 * y2 * y3) ≤
      105 * ((a * y0 - 1) * (a * y1 - 1) * (a * y2 - 1) * (a * y3 - 1)) := by
    calc (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (y0 * y1 * y2 * y3)
        = ((a - 1) * y0 * ((3 * a - 1) * y1)) * ((5 * a - 1) * y2 * ((7 * a - 1) * y3)) := by ring
      _ ≤ (1 * (a * y0 - 1) * (3 * (a * y1 - 1))) * (5 * (a * y2 - 1) * (7 * (a * y3 - 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul hb0 hb1) (Nat.mul_le_mul hb2 hb3)
      _ = 105 * ((a * y0 - 1) * (a * y1 - 1) * (a * y2 - 1) * (a * y3 - 1)) := by ring
  have hpx := hperm.1 (fun t => t)
  have hpf := hperm.1 (fun t => a * t - 1)
  have hxy_pos : 0 < x0 * x1 * x2 * x3 := by
    have := c.hx_pos ⟨0, by decide⟩; have := c.hx_pos ⟨1, by decide⟩
    have := c.hx_pos ⟨2, by decide⟩; have := c.hx_pos ⟨3, by decide⟩
    positivity
  have hfinal : (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (x0 * x1 * x2 * x3) ≤
      105 * 2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3) := by
    calc (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (x0 * x1 * x2 * x3)
        = (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (y0 * y1 * y2 * y3) := by rw [hpx]
      _ ≤ 105 * ((a * y0 - 1) * (a * y1 - 1) * (a * y2 - 1) * (a * y3 - 1)) := hmul
      _ = 105 * ((a * x0 - 1) * (a * x1 - 1) * (a * x2 - 1) * (a * x3 - 1)) := by rw [← hpf]
      _ = 105 * (2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3)) := by rw [← hprod_eq]
      _ = 105 * 2 ^ sSumAny c 4 * (x0 * x1 * x2 * x3) := by ring
  exact Nat.le_of_mul_le_mul_right hfinal hxy_pos

/-- **Sharp Distinct-Element (`{1, 3, 5, 7}`) Pure-`ℕ` `m = 4` `ax + 1` Exclusion (`[IK3B]`)**:
If `2^(K - 1) ≤ a^4` and `(a+1)(3a+1)(5a+1)(7a+1) < 105 * 2^K`, then `ax + 1` has ZERO `4`-cycles! -/
theorem param_m4_distinct_105_plus_empty {a K : ℕ} (ha : 3 ≤ a) (hK : 1 ≤ K)
    (hlo : 2 ^ (K - 1) ≤ a ^ 4) (hhi : (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) < 105 * 2 ^ K)
    (c : SyrOddCycleAny a 1 4) : False := by
  have hlow := xSeqAny_plus_lower_local (by omega) c 4 (by decide)
  have hxk : xSeqAny c 4 = xSeqAny c 0 := rfl
  rw [hxk] at hlow
  have haS : a ^ 4 < 2 ^ sSumAny c 4 := Nat.lt_of_mul_lt_mul_right hlow
  have hK_le_S : K ≤ sSumAny c 4 := by
    have hlt : 2 ^ (K - 1) < 2 ^ sSumAny c 4 := lt_of_le_of_lt hlo haS
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h2K : 2 ^ K ≤ 2 ^ sSumAny c 4 := Nat.pow_le_pow_right (by decide) hK_le_S
  have hprod := syrOddCycleAny_m4_prod_plus c
  have h105 : 105 * 2 ^ K ≤ 105 * 2 ^ sSumAny c 4 := Nat.mul_le_mul_left 105 h2K
  omega

/-- **Sharp Distinct-Element (`{1, 3, 5, 7}`) Pure-`ℕ` `m = 4` `ax - 1` Exclusion (`[IK3B]`)**:
If `105 * 2^(K - 1) < (a-1)(3a-1)(5a-1)(7a-1)` and `a^4 ≤ 2^K`, then `ax - 1` has ZERO `4`-cycles! -/
theorem param_m4_distinct_105_minus_empty {a K : ℕ} (ha : 3 ≤ a) (hK : 1 ≤ K)
    (hlo : 105 * 2 ^ (K - 1) < (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1)) (hhi : a ^ 4 ≤ 2 ^ K)
    (c : SyrOddCycleAny a (-1) 4) : False := by
  have hup := xSeqAny_minus_upper_local (by omega) c 4 (by decide)
  have hxk : xSeqAny c 4 = xSeqAny c 0 := rfl
  rw [hxk] at hup
  have hSa : 2 ^ sSumAny c 4 < a ^ 4 := Nat.lt_of_mul_lt_mul_right hup
  have hS_le : sSumAny c 4 ≤ K - 1 := by
    have hlt : 2 ^ sSumAny c 4 < 2 ^ K := lt_of_lt_of_le hSa hhi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h2S : 2 ^ sSumAny c 4 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) hS_le
  have hprod := syrOddCycleAny_m4_prod_minus ha c
  have h105 : 105 * 2 ^ sSumAny c 4 ≤ 105 * 2 ^ (K - 1) := Nat.mul_le_mul_left 105 h2S
  omega

/-- Sharp `105`-factor distinct-element pure-`ℕ` `m = 4` `ax + 1` predicate (`[IK3B]`). -/
def checkM4GapPlus105 (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 4)).1
  decide (1 ≤ K ∧ 2 ^ (K - 1) ≤ a ^ 4 ∧ (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) < 105 * 2 ^ K)

/-- Sharp `105`-factor distinct-element pure-`ℕ` `m = 4` `ax - 1` predicate (`[IK3B]`). -/
def checkM4GapMinus105 (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 4)).1
  decide (1 ≤ K ∧ 105 * 2 ^ (K - 1) < (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) ∧ a ^ 4 ≤ 2 ^ K)

theorem checkM4GapPlus105_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM4GapPlus105 a = true) :
    SyrOddCycleAny a 1 4 → False := by
  unfold checkM4GapPlus105 at hok; simp only [decide_eq_true_eq] at hok
  exact param_m4_distinct_105_plus_empty ha hok.1 hok.2.1 hok.2.2

theorem checkM4GapMinus105_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM4GapMinus105 a = true) :
    SyrOddCycleAny a (-1) 4 → False := by
  unfold checkM4GapMinus105 at hok; simp only [decide_eq_true_eq] at hok
  exact param_m4_distinct_105_minus_empty ha hok.1 hok.2.1 hok.2.2

private lemma m4_plus105_cnt_993 :
    countTree4 (fun j => decide (j < 999) && checkM4GapPlus105 (2 * j + 5)) 10 0 = 993 := by decide

private lemma m4_minus105_cnt_994 :
    countTree4 (fun j => decide (j < 999) && checkM4GapMinus105 (2 * j + 5)) 10 0 = 994 := by decide

/-- **Sharp `[IK3B]` `[5..2,001]` Distinct-Element (`105`-Factor) `m = 4` Corollary (`99.40%` & `99.50%`)**:
The 1-line distinct-element pure-`ℕ` criterion kills **`993/999 (99.40%)`** of `ax + 1` and
**`994/999 (99.50%)`** of `ax - 1` across `[5..2,001]` with ZERO orbit tracing! -/
theorem param_m4_5_to_2001_distinct_105_corollaries :
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapPlus105).length = 993 ∧
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapMinus105).length = 994 ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapPlus105, SyrOddCycleAny a 1 4 → False) ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapMinus105, SyrOddCycleAny a (-1) 4 → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← countTree4_10_999, m4_plus105_cnt_993]
  · rw [← countTree4_10_999, m4_minus105_cnt_994]
  · intro a ha; rw [List.mem_filter, List.mem_map] at ha; rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM4GapPlus105_sound (by omega) hok
  · intro a ha; rw [List.mem_filter, List.mem_map] at ha; rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM4GapMinus105_sound (by omega) hok

/-! ### §1B. Universal Odd-Divisor / Prime-Power Coset Bounds & Higher-Order Mersenne-Minus / Fermat-Plus Families -/

private def prevIdxLocal {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma nextIdx_prevIdxLocal {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    nextIdx hm (prevIdxLocal hm j) = j := by
  ext; dsimp [nextIdx, prevIdxLocal]; rw [Nat.mod_add_mod]
  have h1 : j.1 + m - 1 + 1 = j.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma isOfFinOrder_two_zmod_local {d : ℕ} (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) :
    IsOfFinOrder (2 : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd_odd)
  obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime 2 d).mpr hcop
  have hu2 : (u : ZMod d) = 2 := by simpa using hu_eq
  rw [← hu2]
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  rcases hfin with ⟨n, hn, hpow⟩
  exact ⟨n, hn, by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]⟩

/-- **Universal Odd-Divisor / Prime-Power Sharp `ord_d(2)` Coset Bound (`∀ odd d ≥ 3, d ∣ a`)**:
Every cycle element `c.x j` is coprime to `d` and lies in AT MOST `orderOf (2 : ZMod d)` residue classes mod `d`:
`∃ t < orderOf (2 : ZMod d), (c.x j : ZMod d) = (b : ZMod d) * (2 : ZMod d) ^ t`! -/
theorem param_odd_divisor_sharp_ord_coset_bound {a d m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) (hda : d ∣ a)
    (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) (j : Fin m) :
    Nat.Coprime (c.x j) d ∧
    ∃ t < orderOf (2 : ZMod d), (c.x j : ZMod d) = (b : ZMod d) * (2 : ZMod d) ^ t := by
  have hcop := Nat.Coprime.coprime_dvd_right hda (syrOddCycleAny_gcd_eq_one ha hb c j)
  have ha0 : (a : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff a d).mpr hda
  let i := prevIdxLocal c.hk j
  have hs := c.hstep i
  rw [nextIdx_prevIdxLocal c.hk j] at hs
  have hcast := congrArg (Int.cast (R := ZMod d)) hs
  push_cast at hcast
  rw [ha0, zero_mul, zero_add] at hcast
  have hfin := isOfFinOrder_two_zmod_local hd3 hd_odd
  have hr_pos : 0 < orderOf (2 : ZMod d) := hfin.orderOf_pos
  let r := orderOf (2 : ZMod d)
  let e := c.v i
  let t := (r - e % r) % r
  refine ⟨hcop, t, Nat.mod_lt _ hr_pos, ?_⟩
  have hpow_t : (2 : ZMod d) ^ t = (2 : ZMod d) ^ (r - e % r) := by
    have hdiv := Nat.div_add_mod (r - e % r) r
    conv_rhs => rw [← hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hsum : e + (r - e % r) = (e / r + 1) * r := by
    have hdiv := Nat.div_add_mod e r
    have hlt : e % r < r := Nat.mod_lt e hr_pos
    have hmul : (e / r + 1) * r = r * (e / r) + r := by ring
    omega
  have h2et : (2 : ZMod d) ^ (e + (r - e % r)) = 1 := by
    rw [hsum, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  calc (c.x j : ZMod d) = 1 * (c.x j : ZMod d) := (one_mul _).symm
    _ = (2 : ZMod d) ^ (e + (r - e % r)) * (c.x j : ZMod d) := by rw [h2et]
    _ = (2 : ZMod d) ^ (r - e % r) * ((2 : ZMod d) ^ e * (c.x j : ZMod d)) := by rw [pow_add]; ring
    _ = (2 : ZMod d) ^ (r - e % r) * (b : ZMod d) := by rw [← hcast]
    _ = (b : ZMod d) * (2 : ZMod d) ^ t := by rw [hpow_t, mul_comm]

/-- **Universal Exponentially-Sparse Mersenne-Divisor Residue Theorem (`∀ r ≥ 2, (2^r - 1) ∣ a`)**:
Whenever `(2^r - 1) ∣ a`, EVERY cycle element lies in AT MOST `r` residue classes modulo `2^r - 1`
(density `r / (2^r - 1) → 0` exponentially!). -/
theorem param_mersenne_divisor_sparse_residues {a r m : ℕ} {b : ℤ}
    (hr : 2 ≤ r) (ha : 3 ≤ a) (hda : (2 ^ r - 1) ∣ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b m) (j : Fin m) :
    ∃ u < r, (c.x j : ZMod (2 ^ r - 1)) = (b : ZMod (2 ^ r - 1)) * (2 : ZMod (2 ^ r - 1)) ^ u := by
  let d := 2 ^ r - 1
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have hd3 : 3 ≤ d := by omega
  have hd_odd : d % 2 = 1 := by
    have h2ev : 2 ^ r % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [pow_succ']; exact Nat.mul_mod_right 2 _
    omega
  obtain ⟨_, t, _, ht⟩ := param_odd_divisor_sharp_ord_coset_bound ha hd3 hd_odd hda hb c j
  have h2r_one : (2 : ZMod d) ^ r = 1 := by
    have hpow : (2 ^ r : ℕ) = d + 1 := by omega
    have hcast : ((2 ^ r : ℕ) : ZMod d) = ((d + 1 : ℕ) : ZMod d) := by rw [hpow]
    simpa [ZMod.natCast_self] using hcast
  refine ⟨t % r, Nat.mod_lt t (by omega), ?_⟩
  rw [ht]
  congr 1
  have hdiv := Nat.div_add_mod t r
  conv_lhs => rw [← hdiv, pow_add, pow_mul, h2r_one, one_pow, one_mul]

/-- **Infinite Higher-Order Mersenne-Minus Modular Floor Theorem (`∀ r ≥ 3, (2^r - 1) ∣ a`)**:
For EVERY odd multiple `a` of `2^r - 1` (`r ≥ 3`), EVERY element of ANY `ax - 1` cycle (of ANY length `m ≥ 1`!)
satisfies the exact exponential lower bound **`2^(r - 1) - 1 ≤ c.x j`**! -/
theorem param_mersenne_div_minus_floor {a r m : ℕ}
    (hr : 3 ≤ r) (ha : 3 ≤ a) (hda : (2 ^ r - 1) ∣ a)
    (c : SyrOddCycleAny a (-1) m) (j : Fin m) :
    2 ^ (r - 1) - 1 ≤ c.x j := by
  let d := 2 ^ r - 1
  have h2r8 : 8 ≤ 2 ^ r := by
    have h3 : (2 : ℕ) ^ 3 = 8 := by decide
    rw [← h3]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  obtain ⟨u, hu_lt, hu_eq⟩ := param_mersenne_divisor_sparse_residues (by omega) ha hda (Or.inr rfl) c j
  have h2u_le : 2 ^ u ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2u_lt_d : 2 ^ u < d := by omega
  have h2u_pos : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
  have hneg_eq : ((d - 2 ^ u : ℕ) : ZMod d) = -((2 : ZMod d) ^ u) := by
    have hsum : ((d - 2 ^ u : ℕ) : ZMod d) + ((2 ^ u : ℕ) : ZMod d) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    have h' := eq_neg_of_add_eq_zero_left hsum
    simpa using h'
  have hz_eq : ((c.x j : ℕ) : ZMod d) = ((d - 2 ^ u : ℕ) : ZMod d) := by
    rw [hu_eq, Int.cast_neg, Int.cast_one, neg_one_mul, hneg_eq]
  have hmod_eq : c.x j % d = d - 2 ^ u := by
    have hd_pos : 0 < d := by omega
    have hme := (ZMod.natCast_eq_natCast_iff (c.x j) (d - 2 ^ u) d).mp hz_eq
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.sub_lt hd_pos h2u_pos)] at hme
    exact hme
  by_cases hu0 : u = 0
  · subst hu0
    have hmod_ev : (c.x j % d) % 2 = 0 := by rw [hmod_eq, pow_zero]; omega
    have hx_odd : c.x j % 2 = 1 := c.hx_odd j
    have hdiv := Nat.div_add_mod (c.x j) d
    rcases Nat.eq_zero_or_pos (c.x j / d) with hz0 | hdiv_pos
    · rw [hz0, mul_zero, zero_add] at hdiv; omega
    · have hge_d : d ≤ d * (c.x j / d) := Nat.le_mul_of_pos_right d hdiv_pos
      omega
  · have hle_x : c.x j % d ≤ c.x j := Nat.mod_le _ _
    omega

/-- **Doubled Infinite Mersenne-Minus Empty Theorem (`(2^r - 1)x - 1`, `∀ r ≥ 3, ∀ 1 ≤ C.K ≤ 2^(r - 1) - 1`)**:
Combining the exponential modular floor `c.x j ≥ 2^(r - 1) - 1` with `bernoulli_half_lt_pow` rules out
**ALL** cycles (neither primitive NOR non-primitive `AxbMCycle`, not even `{1}`) for ALL `1 ≤ C.K ≤ 2^(r - 1) - 1`
— strictly DOUBLING the pure-Bernoulli range `2^(r - 2)`! -/
theorem param_mersenne_minus_doubled_empty (r : ℕ) (hr : 3 ≤ r) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (r - 1) - 1 → SyrOddCycleAny (2 ^ r - 1) (-1) m → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r - 1) (-1) l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) - 1 → False) := by
  have h2r8 : 8 ≤ 2 ^ r := by
    have h3 : (2 : ℕ) ^ 3 = 8 := by decide
    rw [← h3]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  have ha3 : 3 ≤ 2 ^ r - 1 := by omega
  have ha_odd : (2 ^ r - 1) % 2 = 1 := by omega
  have hsyr : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (r - 1) - 1 → SyrOddCycleAny (2 ^ r - 1) (-1) m → False := by
    intro m hm1 hm_le c
    let a := 2 ^ r - 1
    let B := 2 ^ (r - 1) - 1
    have hB3 : 3 ≤ B := by omega
    have hge : ∀ j : Fin m, B ≤ c.x j := fun j =>
      param_mersenne_div_minus_floor hr ha3 (dvd_refl a) c j
    have hup := xSeqAny_minus_upper_local (by omega) c m hm1
    have hlow := xSeqAny_minus_lower_B_local (by omega) (by omega) c hge m
    have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
    have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
    rw [hxk] at hup hlow
    let S := sSumAny c m
    have hS_lt : 2 ^ S < a ^ m := Nat.lt_of_mul_lt_mul_right hup
    have hS_ge : (a * B - 1) ^ m ≤ 2 ^ S * B ^ m := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_lt_rm : S < r * m := by
      have hpow : 2 ^ S < 2 ^ (r * m) := by
        calc 2 ^ S < a ^ m := hS_lt
          _ < (2 ^ r) ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
          _ = 2 ^ (r * m) := (pow_mul 2 r m).symm
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    let u := 2 ^ r * B
    let δ := B + 1
    have hsub_eq : u - δ = a * B - 1 := by
      dsimp [u, δ, a]
      have h1 : (2 ^ r - 1) * B = 2 ^ r * B - B := by rw [Nat.sub_mul, one_mul]
      omega
    have h2mδ : 2 * m * δ = m * 2 ^ r := by
      have hδ_eq : δ = 2 ^ (r - 1) := by dsimp [δ, B]; omega
      rw [hδ_eq, hsplit]; ring
    have hcond : 2 * m * δ < u ∨ (2 ≤ m ∧ 1 ≤ δ ∧ 2 * m * δ ≤ u) := by
      by_cases hm2 : 2 ≤ m
      · right; refine ⟨hm2, by omega, ?_⟩
        rw [h2mδ]; dsimp [u]; rw [mul_comm (2 ^ r) B]
        exact Nat.mul_le_mul_right (2 ^ r) hm_le
      · left
        have hm_eq1 : m = 1 := by omega
        rw [h2mδ, hm_eq1, one_mul]; dsimp [u]
        have hltB : 1 < B := by omega
        calc 2 ^ r = 2 ^ r * 1 := (mul_one _).symm
          _ < 2 ^ r * B := Nat.mul_lt_mul_of_pos_left hltB (by omega)
    have hbern := bernoulli_half_lt_pow hm1 hcond
    rw [hsub_eq] at hbern
    have hrm_lt_S1 : 2 ^ (r * m) * B ^ m < 2 ^ (S + 1) * B ^ m := by
      calc 2 ^ (r * m) * B ^ m = (2 ^ r) ^ m * B ^ m := by rw [pow_mul]
        _ = u ^ m := (mul_pow (2 ^ r) B m).symm
        _ < 2 * (a * B - 1) ^ m := hbern
        _ ≤ 2 * (2 ^ S * B ^ m) := Nat.mul_le_mul_left 2 hS_ge
        _ = 2 ^ (S + 1) * B ^ m := by rw [pow_succ']; ring
    have hrm_lt : r * m < S + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hrm_lt_S1)
    omega
  refine ⟨hsyr, ?_⟩
  intro l C hK1 hKle
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inr rfl) C
  exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hKle) c

/-- **Infinite Higher-Order Fermat-Plus Modular Floor Theorem (`∀ r ≥ 2, (2^r + 1) ∣ a`)**:
For EVERY odd multiple `a` of `2^r + 1` (`r ≥ 2`), EVERY element of ANY `ax + 1` cycle (of ANY length `m ≥ 1`!)
satisfies **`c.x j = 1 ∨ 2^(r - 1) + 1 ≤ c.x j`** (sharp at `r = 2, a = 5`, where `{1, 3}` attains `1` and `3`!). -/
theorem param_fermat_div_plus_floor {a r m : ℕ}
    (hr : 2 ≤ r) (ha : 3 ≤ a) (hda : (2 ^ r + 1) ∣ a)
    (c : SyrOddCycleAny a 1 m) (j : Fin m) :
    c.x j = 1 ∨ 2 ^ (r - 1) + 1 ≤ c.x j := by
  let d := 2 ^ r + 1
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  have hd3 : 3 ≤ d := by omega
  have hd_odd : d % 2 = 1 := by omega
  obtain ⟨_, t, _, ht⟩ := param_odd_divisor_sharp_ord_coset_bound ha hd3 hd_odd hda (Or.inl rfl) c j
  have h2r_neg : (2 : ZMod d) ^ r = -1 := by
    have hsum : ((2 ^ r : ℕ) : ZMod d) + 1 = 0 := by
      have hcast : ((2 ^ r + 1 : ℕ) : ZMod d) = 0 := ZMod.natCast_self d
      simpa only [Nat.cast_add, Nat.cast_one] using hcast
    have h' := eq_neg_of_add_eq_zero_left hsum
    simpa using h'
  have h2r2_one : (2 : ZMod d) ^ (2 * r) = 1 := by
    rw [mul_comm, pow_mul, h2r_neg]; norm_num
  let u := t % (2 * r)
  have hu_lt : u < 2 * r := Nat.mod_lt t (by omega)
  have hxu : ((c.x j : ℕ) : ZMod d) = (2 : ZMod d) ^ u := by
    rw [ht, Int.cast_one, one_mul]
    have hdiv := Nat.div_add_mod t (2 * r)
    conv_lhs => rw [← hdiv, pow_add, pow_mul, h2r2_one, one_pow, one_mul]
  by_cases hu0 : u = 0
  · rw [hu0, pow_zero] at hxu
    have hmod1 : c.x j % d = 1 := by
      have h1 : ((c.x j : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by simpa using hxu
      have hme := (ZMod.natCast_eq_natCast_iff (c.x j) 1 d).mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < d by omega)] at hme
      exact hme
    have hdiv := Nat.div_add_mod (c.x j) d
    rcases Nat.eq_zero_or_pos (c.x j / d) with hq0 | hqpos
    · left; rw [hq0, mul_zero, zero_add, hmod1] at hdiv; exact hdiv.symm
    · right
      have hge_d : d ≤ d * (c.x j / d) := Nat.le_mul_of_pos_right d hqpos
      omega
  · by_cases hur : u ≤ r
    · have h2u_le : 2 ^ u ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hur
      have h2u_lt_d : 2 ^ u < d := by omega
      have hmod2u : c.x j % d = 2 ^ u := by
        have h1 : ((c.x j : ℕ) : ZMod d) = ((2 ^ u : ℕ) : ZMod d) := by simpa using hxu
        have hme := (ZMod.natCast_eq_natCast_iff (c.x j) (2 ^ u) d).mp h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt h2u_lt_d] at hme
        exact hme
      have h2u_ev : 2 ^ u % 2 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
        rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
      have hx_odd : c.x j % 2 = 1 := c.hx_odd j
      have hdiv := Nat.div_add_mod (c.x j) d
      rcases Nat.eq_zero_or_pos (c.x j / d) with hz0 | hq1
      · rw [hz0, mul_zero, zero_add, hmod2u] at hdiv; omega
      · have hge_d : d ≤ d * (c.x j / d) := Nat.le_mul_of_pos_right d hq1
        right; omega
    · let w := u - r
      have hw1 : 1 ≤ w := by omega
      have hw_lt : w < r := by omega
      have h2w_le : 2 ^ w ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2w_pos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      have hxu_neg : ((c.x j : ℕ) : ZMod d) = ((d - 2 ^ w : ℕ) : ZMod d) := by
        have hu_split : u = r + w := by omega
        have hneg_w : ((d - 2 ^ w : ℕ) : ZMod d) = -((2 : ZMod d) ^ w) := by
          have hsum : ((d - 2 ^ w : ℕ) : ZMod d) + ((2 ^ w : ℕ) : ZMod d) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
          simpa using eq_neg_of_add_eq_zero_left hsum
        rw [hxu, hu_split, pow_add, h2r_neg, neg_one_mul, hneg_w]
      have hmod_eq : c.x j % d = d - 2 ^ w := by
        have hd_pos : 0 < d := by omega
        have hme := (ZMod.natCast_eq_natCast_iff (c.x j) (d - 2 ^ w) d).mp hxu_neg
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.sub_lt hd_pos h2w_pos)] at hme
        exact hme
      have hle_x : c.x j % d ≤ c.x j := Nat.mod_le _ _
      right; omega

private lemma xSeqAny_plus_upper_one_exc {a k B : ℕ} (c : SyrOddCycleAny a 1 k)
    (hge : ∀ r : ℕ, 1 ≤ r → r < k → B ≤ xSeqAny c r) :
    ∀ r : ℕ, 1 ≤ r → r ≤ k →
      2 ^ sSumAny c r * B ^ (r - 1) * xSeqAny c r ≤ (a + 1) * (a * B + 1) ^ (r - 1) * xSeqAny c 0 := by
  intro r hr1 hrk
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1'
    · obtain rfl : r = 0 := h0.symm
      change 2 ^ sSumAny c 1 * B ^ 0 * xSeqAny c 1 ≤ (a + 1) * (a * B + 1) ^ 0 * xSeqAny c 0
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      have hstep := xSeqAny_step_plus_local c 0
      have hx0 : 1 ≤ xSeqAny c 0 := c.hx_pos _
      have hstep1 : a * xSeqAny c 0 + 1 = 2 ^ vSeqAny c 0 * xSeqAny c 1 := hstep
      nlinarith
    · have ih' := ih hr1' (by omega)
      have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
      have hstep := xSeqAny_step_plus_local c r
      have hBr : B ≤ xSeqAny c r := hge r hr1' (by omega)
      have hlin : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) ≤ (a * B + 1) * xSeqAny c r := by
        rw [← hstep]; nlinarith
      have hr_sub : r - 1 + 1 = r := by omega
      calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1 - 1) * xSeqAny c (r + 1)
          = (2 ^ sSumAny c r * B ^ (r - 1)) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
            rw [hs, pow_add, show r + 1 - 1 = r - 1 + 1 by omega, pow_succ']; ring
        _ ≤ (2 ^ sSumAny c r * B ^ (r - 1)) * ((a * B + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
        _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ (r - 1) * xSeqAny c r) := by ring
        _ ≤ (a * B + 1) * ((a + 1) * (a * B + 1) ^ (r - 1) * xSeqAny c 0) := Nat.mul_le_mul_left _ ih'
        _ = (a + 1) * (a * B + 1) ^ (r + 1 - 1) * xSeqAny c 0 := by
            rw [show r + 1 - 1 = r - 1 + 1 by omega, pow_succ']; ring

/-- **Doubled Infinite Fermat-Plus Empty Theorem (`(2^r + 1)x + 1`, `∀ r ≥ 3, ∀ 1 ≤ C.K ≤ 2^(r - 1) - 1`)**:
Combining the Fermat-plus modular floor `c.x j = 1 ∨ c.x j ≥ 2^(r - 1) + 1` with `bernoulli_lower_nat` rules out
**ALL** cycles (neither primitive NOR non-primitive `AxbMCycle`, not even `{1}`) for ALL `1 ≤ C.K ≤ 2^(r - 1) - 1`
— strictly DOUBLING the pure-Bernoulli range `2^(r - 2)`! -/
theorem param_fermat_plus_doubled_empty (r : ℕ) (hr : 3 ≤ r) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (r - 1) - 1 → SyrOddCycleAny (2 ^ r + 1) 1 m → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r + 1) 1 l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) - 1 → False) := by
  have h2r8 : 8 ≤ 2 ^ r := by
    have h3 : (2 : ℕ) ^ 3 = 8 := by decide
    rw [← h3]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  have ha3 : 3 ≤ 2 ^ r + 1 := by omega
  have ha_odd : (2 ^ r + 1) % 2 = 1 := by omega
  have hsyr : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (r - 1) - 1 → SyrOddCycleAny (2 ^ r + 1) 1 m → False := by
    intro m hm1 hm_le c
    by_cases hm1_eq : m = 1
    · subst hm1_eq
      have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
      exact param_k1_dyadic_empty (r := r) ha3 (Or.inl rfl) (by omega)
        (by exact_mod_cast (show (2 ^ r + 1) + 1 < 2 ^ (r + 1) by omega)) c
    · have hm2 : 2 ≤ m := by omega
      let a := 2 ^ r + 1
      let B := 2 ^ (r - 1) + 1
      -- Shift cycle so that if 1 appears, it is at index 0; otherwise keep index 0
      obtain ⟨i₀, hi₀_rest⟩ : ∃ i₀ : Fin m, ∀ j : Fin m, j ≠ i₀ → B ≤ c.x j := by
        by_cases h1 : ∃ i₀ : Fin m, c.x i₀ = 1
        · rcases h1 with ⟨i₀, hi₀⟩
          refine ⟨i₀, fun j hj => ?_⟩
          rcases param_fermat_div_plus_floor (by omega) ha3 (dvd_refl a) c j with hj1 | hjB
          · exact False.elim (hj (c.hx_inj (hj1.trans hi₀.symm)))
          · exact hjB
        · refine ⟨⟨0, c.hk⟩, fun j _ => ?_⟩
          rcases param_fermat_div_plus_floor (by omega) ha3 (dvd_refl a) c j with hj1 | hjB
          · exact False.elim (h1 ⟨j, hj1⟩)
          · exact hjB
      let c' : SyrOddCycleAny a 1 m :=
        { hk := c.hk
          x := fun j => c.x (shiftIdx c.hk i₀ j.1)
          v := fun j => c.v (shiftIdx c.hk i₀ j.1)
          hx_pos := fun j => c.hx_pos _
          hx_odd := fun j => c.hx_odd _
          hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
          hv_pos := fun j => c.hv_pos _
          hstep := fun j => by
            have hnext : shiftIdx c.hk i₀ (nextIdx c.hk j).1 = nextIdx c.hk (shiftIdx c.hk i₀ j.1) := by
              ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
            rw [hnext]; exact c.hstep _ }
      have hge_rest : ∀ j : ℕ, 1 ≤ j → j < m → B ≤ xSeqAny c' j := by
        intro j hj1 hjm
        dsimp [xSeqAny, c']
        apply hi₀_rest
        intro heq
        have hval : (i₀.1 + j % m) % m = i₀.1 := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt hjm] at hval
        have hi0_lt : i₀.1 < m := i₀.2
        by_cases hsum : i₀.1 + j < m
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · have hsub : (i₀.1 + j) % m = i₀.1 + j - m := by
            have hlt2 : i₀.1 + j - m < m := by omega
            have h1 : i₀.1 + j = (i₀.1 + j - m) + m := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hsub] at hval; omega
      have hlow := xSeqAny_plus_lower_local (by omega) c' m hm1
      have hup := xSeqAny_plus_upper_one_exc c' hge_rest m hm1 (le_refl m)
      have hxk : xSeqAny c' m = xSeqAny c' 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
      have hx0_pos : 1 ≤ xSeqAny c' 0 := c'.hx_pos _
      rw [hxk] at hlow hup
      let S := sSumAny c' m
      have hS_gt : a ^ m < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
      have hS_le : 2 ^ S * B ^ (m - 1) ≤ (a + 1) * (a * B + 1) ^ (m - 1) :=
        Nat.le_of_mul_le_mul_right hup hx0_pos
      have hrm_lt_S : r * m < S := by
        have hpow : 2 ^ (r * m) < 2 ^ S := by
          calc 2 ^ (r * m) = (2 ^ r) ^ m := pow_mul 2 r m
            _ < a ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
            _ < 2 ^ S := hS_gt
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
      -- Prove (a + 1) * (a * B + 1)^(m - 1) < 2 * 2^(r * m) * B^(m - 1) via bernoulli_lower_nat
      let N := 2 ^ r * B
      let δ := B + 1
      let u := N + δ
      have haB1 : a * B + 1 = u := by dsimp [a, u, N, δ]; ring
      have hsub_u : u - δ = N := Nat.add_sub_cancel N δ
      have hm1_pos : 1 ≤ m - 1 := by omega
      have hm1_le : m - 1 ≤ 2 ^ (r - 1) - 2 := by omega
      have hmd_le_u : (m - 1) * δ ≤ u := by
        have h1 : (m - 1) * δ ≤ (2 ^ (r - 1) - 2) * δ := Nat.mul_le_mul_right δ hm1_le
        have h2 : (2 ^ (r - 1) - 2) * δ ≤ u := by
          have h2_le : 2 ≤ 2 ^ (r - 1) := by omega
          have h4 : 4 ≤ 2 ^ (r - 1) := by omega
          dsimp [u, N, δ, B]
          rw [hsplit]
          zify [h2_le]
          have ht : (4 : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast h4
          nlinarith
        exact le_trans h1 h2
      have hbern := bernoulli_lower_nat u δ (m - 1) hm1_pos hmd_le_u
      rw [hsub_u] at hbern
      have hcoeff_lt : (a + 1) * u < 2 * 2 ^ r * (u - (m - 1) * δ) := by
        have h1 : (m - 1) * δ ≤ (2 ^ (r - 1) - 2) * δ := Nat.mul_le_mul_right δ hm1_le
        have h2 : (a + 1) * u < 2 * 2 ^ r * (u - (2 ^ (r - 1) - 2) * δ) := by
          have h2_le : 2 ≤ 2 ^ (r - 1) := by omega
          have h4 : 4 ≤ 2 ^ (r - 1) := by omega
          have hsub_ok : (2 ^ (r - 1) - 2) * δ ≤ u := by
            dsimp [u, N, δ, B]; rw [hsplit]; zify [h2_le]
            have ht : (4 : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast h4
            nlinarith
          dsimp [a, u, N, δ, B] at hsub_ok ⊢
          rw [hsplit] at hsub_ok ⊢
          zify [hsub_ok, h2_le]
          have ht : (4 : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast h4
          nlinarith [sq_nonneg ((2 : ℤ) ^ (r - 1))]
        have hmono : u - (2 ^ (r - 1) - 2) * δ ≤ u - (m - 1) * δ := Nat.sub_le_sub_left h1 u
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ hmono)
      have hu_pos : 0 < u ^ (m - 2) := pow_pos (by dsimp [u, δ]; omega) (m - 2)
      have hu_split : u ^ (m - 1) = u * u ^ (m - 2) := by
        obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
        rw [hk, pow_succ']; congr 2; omega
      have hbound : (a + 1) * u ^ (m - 1) < 2 * 2 ^ r * N ^ (m - 1) := by
        calc (a + 1) * u ^ (m - 1) = ((a + 1) * u) * u ^ (m - 2) := by rw [hu_split]; ring
          _ < (2 * 2 ^ r * (u - (m - 1) * δ)) * u ^ (m - 2) := Nat.mul_lt_mul_of_pos_right hcoeff_lt hu_pos
          _ = 2 * 2 ^ r * ((u - (m - 1) * δ) * u ^ (m - 2)) := by ring
          _ ≤ 2 * 2 ^ r * N ^ (m - 1) := Nat.mul_le_mul_left _ (by rwa [show m - 1 - 1 = m - 2 by omega] at hbern)
      have hS_lt_rm1 : 2 ^ S * B ^ (m - 1) < 2 ^ (r * m + 1) * B ^ (m - 1) := by
        calc 2 ^ S * B ^ (m - 1) ≤ (a + 1) * (a * B + 1) ^ (m - 1) := hS_le
          _ = (a + 1) * u ^ (m - 1) := by rw [haB1]
          _ < 2 * 2 ^ r * N ^ (m - 1) := hbound
          _ = 2 * (2 ^ r * (2 ^ r) ^ (m - 1)) * B ^ (m - 1) := by dsimp [N]; rw [mul_pow]; ring
          _ = 2 * (2 ^ r) ^ m * B ^ (m - 1) := by
              rw [← pow_succ', show m - 1 + 1 = m by omega]
          _ = 2 ^ (r * m + 1) * B ^ (m - 1) := by rw [← pow_mul, ← pow_succ']
      have hS_lt' : S < r * m + 1 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hS_lt_rm1)
      omega
  refine ⟨hsyr, ?_⟩
  intro l C hK1 hKle
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inl rfl) C
  exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hKle) c

/-- **Infinite Higher-Order Mersenne-Plus Modular Floor Theorem (`∀ r ≥ 2, (2^r - 1) ∣ a`, `[IK3B]`)**:
For EVERY odd multiple `a` of `2^r - 1` (`r ≥ 2`), EVERY element of ANY `ax + 1` cycle satisfies
**`c.x j = 1 ∨ 2^r + 1 ≤ c.x j`** (sharp at `r = 2, a = 3`!). -/
theorem param_mersenne_div_plus_floor {a r m : ℕ}
    (hr : 2 ≤ r) (ha : 3 ≤ a) (hda : (2 ^ r - 1) ∣ a)
    (c : SyrOddCycleAny a 1 m) (j : Fin m) :
    c.x j = 1 ∨ 2 ^ r + 1 ≤ c.x j := by
  let d := 2 ^ r - 1
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  obtain ⟨u, hu_lt, hu_eq⟩ := param_mersenne_divisor_sparse_residues hr ha hda (Or.inl rfl) c j
  have h2u_le : 2 ^ u ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2u_lt_d : 2 ^ u < d := by omega
  have hmod_eq : c.x j % d = 2 ^ u := by
    have h1 : ((c.x j : ℕ) : ZMod d) = ((2 ^ u : ℕ) : ZMod d) := by simpa using hu_eq
    have hme := (ZMod.natCast_eq_natCast_iff (c.x j) (2 ^ u) d).mp h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt h2u_lt_d] at hme
    exact hme
  have hx_odd : c.x j % 2 = 1 := c.hx_odd j
  have hdiv := Nat.div_add_mod (c.x j) d
  by_cases hu0 : u = 0
  · rw [hu0, pow_zero] at hmod_eq
    rcases Nat.eq_zero_or_pos (c.x j / d) with hq0 | hq1
    · left; rw [hq0, mul_zero, zero_add, hmod_eq] at hdiv; exact hdiv.symm
    · by_cases hq1_eq : c.x j / d = 1
      · exfalso
        rw [hq1_eq, mul_one, hmod_eq] at hdiv
        have h2r_ev : 2 ^ r % 2 = 0 := by omega
        omega
      · right
        have hge : 2 * d ≤ d * (c.x j / d) := by
          rw [mul_comm d]; exact Nat.mul_le_mul_right d (by omega)
        omega
  · have h2u_ev : 2 ^ u % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
      rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
    have h2u_ge2 : 2 ≤ 2 ^ u := by
      obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
      rw [hk, pow_succ']; have := Nat.one_le_pow k 2 (by decide); omega
    rcases Nat.eq_zero_or_pos (c.x j / d) with hq0 | hq1
    · rw [hq0, mul_zero, zero_add, hmod_eq] at hdiv; omega
    · right
      have hge_d : d ≤ d * (c.x j / d) := Nat.le_mul_of_pos_right d hq1
      omega

/-- **Infinite Exponential-Length Mersenne-Plus Non-`{1}` Exclusion (`(2^r - 1)x + 1`, `∀ r ≥ 2, ∀ 2 ≤ m ≤ 2^(r - 1)`, `[IK3B]`)**:
For EVERY `r ≥ 2`, `(2^r - 1)x + 1` has ZERO primitive cycles of length `2 ≤ m ≤ 2^(r - 1)`, and EVERY
`AxbMCycle (2^r - 1) 1 l` with `1 ≤ C.K ≤ 2^(r - 1)` is the `{1}`-cycle (`C.t ⟨0, C.hm⟩ = 1`)! -/
theorem param_mersenne_plus_exp_non_trivial_empty (r : ℕ) (hr : 2 ≤ r) :
    (∀ m : ℕ, 2 ≤ m → m ≤ 2 ^ (r - 1) → SyrOddCycleAny (2 ^ r - 1) 1 m → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r - 1) 1 l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) → C.t ⟨0, C.hm⟩ = 1) := by
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  have ha3 : 3 ≤ 2 ^ r - 1 := by omega
  have ha_odd : (2 ^ r - 1) % 2 = 1 := by omega
  have hsyr : ∀ m : ℕ, 2 ≤ m → m ≤ 2 ^ (r - 1) → SyrOddCycleAny (2 ^ r - 1) 1 m → False := by
    intro m hm2 hm_le c
    let a := 2 ^ r - 1
    let B := 2 ^ r + 1
    have hno1 : ∀ j : Fin m, c.x j ≠ 1 := by
      intro j hj1
      have hst := c.hstep j
      rw [hj1] at hst
      have hnat : 2 ^ c.v j * c.x (nextIdx c.hk j) = 2 ^ r := by
        have h1 : 1 ≤ 2 ^ r := by omega
        have hz : ((2 ^ r - 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + 1 = ((2 ^ r : ℕ) : ℤ) := by
          zify [h1]; ring
        exact_mod_cast (hst.symm.trans hz)
      have hdvd2 : c.x (nextIdx c.hk j) ∣ 2 ^ r := ⟨2 ^ c.v j, by linarith⟩
      have hcop2 : Nat.Coprime (c.x (nextIdx c.hk j)) (2 ^ r) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (c.hx_odd _))).pow_right r
      have hnext1 : c.x (nextIdx c.hk j) = 1 :=
        Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd2))
      have heq_idx : nextIdx c.hk j = j := c.hx_inj (hnext1.trans hj1.symm)
      have hval : (j.1 + 1) % m = j.1 := congrArg Fin.val heq_idx
      have hj_lt : j.1 < m := j.2
      by_cases hj_last : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hj_last] at hval; omega
      · have hj_eq : j.1 + 1 = m := by omega
        rw [hj_eq, Nat.mod_self] at hval; omega
    have hge : ∀ j : Fin m, B ≤ c.x j := fun j =>
      (param_mersenne_div_plus_floor hr ha3 (dvd_refl a) c j).resolve_left (hno1 j)
    have hlow := xSeqAny_plus_lower_local (by omega) c m (by omega)
    have hup := xSeqAny_plus_upper_B_local c hge m
    have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
    have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
    rw [hxk] at hlow hup
    let S := sSumAny c m
    have hS_gt : a ^ m < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hS_le : 2 ^ S * B ^ m ≤ (a * B + 1) ^ m := Nat.le_of_mul_le_mul_right hup hx0_pos
    have haB1 : a * B + 1 = 2 ^ r * 2 ^ r := by
      dsimp [a, B]
      have h1 : 1 ≤ 2 ^ r := by omega
      zify [h1]; ring
    have hS_lt_rm : S < r * m := by
      have hlt_pow : 2 ^ S * B ^ m < 2 ^ (r * m) * B ^ m := by
        calc 2 ^ S * B ^ m ≤ (a * B + 1) ^ m := hS_le
          _ = (2 ^ r * 2 ^ r) ^ m := by rw [haB1]
          _ = (2 ^ r) ^ m * (2 ^ r) ^ m := mul_pow _ _ _
          _ < (2 ^ r) ^ m * B ^ m :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) (pow_pos (by omega) m)
          _ = 2 ^ (r * m) * B ^ m := by rw [pow_mul]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hlt_pow)
    have hbern := bernoulli_half_lt_pow (u := 2 ^ r) (d := 1) (m := m) (by omega)
      (Or.inr ⟨hm2, le_refl 1, by omega⟩)
    have hrm_lt : r * m < S + 1 := by
      have hpow : 2 ^ (r * m) < 2 ^ (S + 1) := by
        calc 2 ^ (r * m) = (2 ^ r) ^ m := pow_mul 2 r m
          _ < 2 * (2 ^ r - 1) ^ m := hbern
          _ < 2 * 2 ^ S := Nat.mul_lt_mul_of_pos_left hS_gt (by decide)
          _ = 2 ^ (S + 1) := (pow_succ' 2 S).symm
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  refine ⟨hsyr, ?_⟩
  intro l C hK1 hKle
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inl rfl) C
  by_cases h1 : K_min = 1
  · subst h1; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 (Or.inl rfl) c).1
  · exact False.elim (hsyr K_min (by omega) (le_trans (Nat.le_of_dvd (by omega) hdvd) hKle) c)

/-- **Infinite Higher-Order Fermat-Minus Modular Floor Theorem (`∀ r ≥ 2, (2^r + 1) ∣ a`, `[IK3B]`)**:
For EVERY odd multiple `a` of `2^r + 1` (`r ≥ 2`), EVERY element of ANY `ax - 1` cycle satisfies
**`c.x j = 1 ∨ 2^(r - 1) + 1 ≤ c.x j`**! -/
theorem param_fermat_div_minus_floor {a r m : ℕ}
    (hr : 2 ≤ r) (ha : 3 ≤ a) (hda : (2 ^ r + 1) ∣ a)
    (c : SyrOddCycleAny a (-1) m) (j : Fin m) :
    c.x j = 1 ∨ 2 ^ (r - 1) + 1 ≤ c.x j := by
  let d := 2 ^ r + 1
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  have hd3 : 3 ≤ d := by omega
  have hd_odd : d % 2 = 1 := by omega
  obtain ⟨_, t, _, ht⟩ := param_odd_divisor_sharp_ord_coset_bound ha hd3 hd_odd hda (Or.inr rfl) c j
  have h2r_neg : (2 : ZMod d) ^ r = -1 := by
    have hsum : ((2 ^ r : ℕ) : ZMod d) + 1 = 0 := by
      have hcast : ((2 ^ r + 1 : ℕ) : ZMod d) = 0 := ZMod.natCast_self d
      simpa only [Nat.cast_add, Nat.cast_one] using hcast
    have h' := eq_neg_of_add_eq_zero_left hsum
    simpa using h'
  have h2r2_one : (2 : ZMod d) ^ (2 * r) = 1 := by
    rw [mul_comm, pow_mul, h2r_neg]; norm_num
  let u := (t + r) % (2 * r)
  have hu_lt : u < 2 * r := Nat.mod_lt (t + r) (by omega)
  have hxu : ((c.x j : ℕ) : ZMod d) = (2 : ZMod d) ^ u := by
    rw [ht, Int.cast_neg, Int.cast_one, ← h2r_neg, mul_comm ((2 : ZMod d) ^ r), ← pow_add]
    have hdiv := Nat.div_add_mod (t + r) (2 * r)
    conv_lhs => rw [← hdiv, pow_add, pow_mul, h2r2_one, one_pow, one_mul]
  by_cases hu0 : u = 0
  · rw [hu0, pow_zero] at hxu
    have hmod1 : c.x j % d = 1 := by
      have h1 : ((c.x j : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by simpa using hxu
      have hme := (ZMod.natCast_eq_natCast_iff (c.x j) 1 d).mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < d by omega)] at hme
      exact hme
    have hdiv := Nat.div_add_mod (c.x j) d
    rcases Nat.eq_zero_or_pos (c.x j / d) with hq0 | hqpos
    · left; rw [hq0, mul_zero, zero_add, hmod1] at hdiv; exact hdiv.symm
    · right
      have hge_d : d ≤ d * (c.x j / d) := Nat.le_mul_of_pos_right d hqpos
      omega
  · by_cases hur : u ≤ r
    · have h2u_le : 2 ^ u ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hur
      have h2u_lt_d : 2 ^ u < d := by omega
      have hmod2u : c.x j % d = 2 ^ u := by
        have h1 : ((c.x j : ℕ) : ZMod d) = ((2 ^ u : ℕ) : ZMod d) := by simpa using hxu
        have hme := (ZMod.natCast_eq_natCast_iff (c.x j) (2 ^ u) d).mp h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt h2u_lt_d] at hme
        exact hme
      have h2u_ev : 2 ^ u % 2 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
        rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
      have hx_odd : c.x j % 2 = 1 := c.hx_odd j
      have hdiv := Nat.div_add_mod (c.x j) d
      rcases Nat.eq_zero_or_pos (c.x j / d) with hz0 | hq1
      · rw [hz0, mul_zero, zero_add, hmod2u] at hdiv; omega
      · have hge_d : d ≤ d * (c.x j / d) := Nat.le_mul_of_pos_right d hq1
        right; omega
    · let w := u - r
      have hw1 : 1 ≤ w := by omega
      have hw_lt : w < r := by omega
      have h2w_le : 2 ^ w ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2w_pos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      have hxu_neg : ((c.x j : ℕ) : ZMod d) = ((d - 2 ^ w : ℕ) : ZMod d) := by
        have hu_split : u = r + w := by omega
        have hneg_w : ((d - 2 ^ w : ℕ) : ZMod d) = -((2 : ZMod d) ^ w) := by
          have hsum : ((d - 2 ^ w : ℕ) : ZMod d) + ((2 ^ w : ℕ) : ZMod d) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
          simpa using eq_neg_of_add_eq_zero_left hsum
        rw [hxu, hu_split, pow_add, h2r_neg, neg_one_mul, hneg_w]
      have hmod_eq : c.x j % d = d - 2 ^ w := by
        have hd_pos : 0 < d := by omega
        have hme := (ZMod.natCast_eq_natCast_iff (c.x j) (d - 2 ^ w) d).mp hxu_neg
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.sub_lt hd_pos h2w_pos)] at hme
        exact hme
      have hle_x : c.x j % d ≤ c.x j := Nat.mod_le _ _
      right; omega

/-- **Infinite Exponential-Length Fermat-Minus Non-`{1}` Exclusion (`(2^r + 1)x - 1`, `∀ r ≥ 2, ∀ 2 ≤ m ≤ 2^(r - 1)`, `[IK3B]`)**:
For EVERY `r ≥ 2`, `(2^r + 1)x - 1` has ZERO primitive cycles of length `2 ≤ m ≤ 2^(r - 1)`, and EVERY
`AxbMCycle (2^r + 1) (-1) l` with `1 ≤ C.K ≤ 2^(r - 1)` is the `{1}`-cycle (`C.t ⟨0, C.hm⟩ = 1`)! -/
theorem param_fermat_minus_exp_non_trivial_empty (r : ℕ) (hr : 2 ≤ r) :
    (∀ m : ℕ, 2 ≤ m → m ≤ 2 ^ (r - 1) → SyrOddCycleAny (2 ^ r + 1) (-1) m → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r + 1) (-1) l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) → C.t ⟨0, C.hm⟩ = 1) := by
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ']; simp
  have ha3 : 3 ≤ 2 ^ r + 1 := by omega
  have ha_odd : (2 ^ r + 1) % 2 = 1 := by omega
  have hsyr : ∀ m : ℕ, 2 ≤ m → m ≤ 2 ^ (r - 1) → SyrOddCycleAny (2 ^ r + 1) (-1) m → False := by
    intro m hm2 hm_le c
    let a := 2 ^ r + 1
    let B := 2 ^ (r - 1) + 1
    have hno1 : ∀ j : Fin m, c.x j ≠ 1 := by
      intro j hj1
      have hst := c.hstep j
      rw [hj1] at hst
      have hnat : 2 ^ c.v j * c.x (nextIdx c.hk j) = 2 ^ r := by
        have hz : ((2 ^ r + 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + (-1 : ℤ) = ((2 ^ r : ℕ) : ℤ) := by
          push_cast; ring
        exact_mod_cast (hst.symm.trans hz)
      have hdvd2 : c.x (nextIdx c.hk j) ∣ 2 ^ r := ⟨2 ^ c.v j, by linarith⟩
      have hcop2 : Nat.Coprime (c.x (nextIdx c.hk j)) (2 ^ r) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (c.hx_odd _))).pow_right r
      have hnext1 : c.x (nextIdx c.hk j) = 1 :=
        Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd2))
      have heq_idx : nextIdx c.hk j = j := c.hx_inj (hnext1.trans hj1.symm)
      have hval : (j.1 + 1) % m = j.1 := congrArg Fin.val heq_idx
      have hj_lt : j.1 < m := j.2
      by_cases hj_last : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hj_last] at hval; omega
      · have hj_eq : j.1 + 1 = m := by omega
        rw [hj_eq, Nat.mod_self] at hval; omega
    have hge : ∀ j : Fin m, B ≤ c.x j := fun j =>
      (param_fermat_div_minus_floor hr ha3 (dvd_refl a) c j).resolve_left (hno1 j)
    have hup := xSeqAny_minus_upper_local (by omega) c m (by omega)
    have hlow := xSeqAny_minus_lower_B_local (by omega) (by omega) c hge m
    have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
    have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
    rw [hxk] at hup hlow
    let S := sSumAny c m
    have hS_lt : 2 ^ S < a ^ m := Nat.lt_of_mul_lt_mul_right hup
    have hS_ge : (a * B - 1) ^ m ≤ 2 ^ S * B ^ m := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hrm_lt_S : r * m < S := by
      have haB_gt : 2 ^ r * B < a * B - 1 := by
        dsimp [a, B]
        have hB2 : 2 ≤ 2 ^ (r - 1) + 1 := by omega
        have h1 : (2 ^ r + 1) * (2 ^ (r - 1) + 1) = 2 ^ r * (2 ^ (r - 1) + 1) + (2 ^ (r - 1) + 1) := by ring
        omega
      have hpow : 2 ^ (r * m) * B ^ m < 2 ^ S * B ^ m := by
        calc 2 ^ (r * m) * B ^ m = (2 ^ r) ^ m * B ^ m := by rw [pow_mul]
          _ = (2 ^ r * B) ^ m := (mul_pow (2 ^ r) B m).symm
          _ < (a * B - 1) ^ m := Nat.pow_lt_pow_left haB_gt (by omega)
          _ ≤ 2 ^ S * B ^ m := hS_ge
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hpow)
    have hbern := bernoulli_lower_nat a 1 m (by omega) (by dsimp [a]; omega)
    have hsub1 : a - 1 = 2 ^ r := Nat.add_sub_cancel (2 ^ r) 1
    rw [hsub1, mul_one] at hbern
    have h2u : a < 2 * (a - m) := by dsimp [a]; omega
    have ha_split : a ^ m = a * a ^ (m - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, pow_succ', Nat.add_sub_cancel]
    have hS_lt_rm1 : S < r * m + 1 := by
      have hpow : 2 ^ S < 2 ^ (r * m + 1) := by
        calc 2 ^ S < a ^ m := hS_lt
          _ = a * a ^ (m - 1) := ha_split
          _ < (2 * (a - m)) * a ^ (m - 1) :=
              Nat.mul_lt_mul_of_pos_right h2u (pow_pos (by omega) (m - 1))
          _ = 2 * ((a - m) * a ^ (m - 1)) := by ring
          _ ≤ 2 * (2 ^ r) ^ m := Nat.mul_le_mul_left 2 hbern
          _ = 2 ^ (r * m + 1) := by rw [← pow_mul, ← pow_succ']
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  refine ⟨hsyr, ?_⟩
  intro l C hK1 hKle
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inr rfl) C
  by_cases h1 : K_min = 1
  · subst h1; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 (Or.inr rfl) c).1
  · exact False.elim (hsyr K_min (by omega) (le_trans (Nat.le_of_dvd (by omega) hdvd) hKle) c)

/-- **Universal Dyadic Valuation-Drift Theorem (`∀ r ≥ 1, ∀ a ≥ 2^r + 2, ∀ b ∈ {±1}, ∀ m ≥ 1`)**:
Whenever `2^r + 2 ≤ a`, EVERY primitive `m`-cycle of `ax ± 1` obeys `r * m < sSumAny c m`
(unconditionally generalizing the `9 * k < orbVal c k` drift barrier to EVERY dyadic scale `r`!). -/
theorem param_cycle_sSum_gt_rm {a r m : ℕ} {b : ℤ}
    (hr : 1 ≤ r) (ha : 2 ^ r + 2 ≤ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) :
    r * m < sSumAny c m := by
  have h2r2 : 2 ≤ 2 ^ r := by
    have h1 : (2 : ℕ) ^ 1 = 2 := by decide
    rw [← h1]; exact Nat.pow_le_pow_right (by decide) hr
  have hm1 : 1 ≤ m := c.hk
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  have hpow_lt : 2 ^ (r * m) < 2 ^ sSumAny c m := by
    rcases hb with rfl | rfl
    · have hlow := xSeqAny_plus_lower_local (by omega) c m hm1
      rw [hxk] at hlow
      have h1 : a ^ m < 2 ^ sSumAny c m := Nat.lt_of_mul_lt_mul_right hlow
      calc 2 ^ (r * m) = (2 ^ r) ^ m := pow_mul 2 r m
        _ < a ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
        _ < 2 ^ sSumAny c m := h1
    · have hlow := xSeqAny_minus_lower_B_local (B := 1) (by omega) (le_refl 1) c (fun i => c.hx_pos i) m
      rw [hxk] at hlow
      have h1 : (a - 1) ^ m ≤ 2 ^ sSumAny c m := by simpa using Nat.le_of_mul_le_mul_right hlow hx0_pos
      calc 2 ^ (r * m) = (2 ^ r) ^ m := pow_mul 2 r m
        _ < (a - 1) ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ 2 ^ sSumAny c m := h1
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt

end DeeperInfiniteParametricFamilies

/-!
## §2. Crossing `105,000` → `112,500` Sign-Cases: Unbounded `C.K = 71..75` Across `[3..1,501]` (`+7,500` Sign-Cases, ZERO PNT)
-/

section MilestoneK71To75Censuses

private def ValidPowChain4096 : ℕ → List (ℕ × ℕ) → Prop
  | top, [] => top = 1
  | top, (s, q) :: rest => q = 2 ^ s ∧ top = 2 * s ∧ ValidPowChain4096 s rest

private lemma pow2PairsAux_valid4096 : ∀ d step p acc,
    p = 2 ^ step → ValidPowChain4096 step acc →
    ValidPowChain4096 (2 ^ d * step) (pow2PairsAux d step p acc) := by
  intro d; induction d with
  | zero => intro step p acc _ hacc; simpa [pow2PairsAux] using hacc
  | succ d ih =>
    intro step p acc hp hacc; unfold pow2PairsAux
    have hmul : p * p = 2 ^ (2 * step) := by rw [hp, ← pow_add]; congr 1; omega
    have hres := ih (2 * step) (p * p) ((step, p) :: acc) hmul ⟨hp, rfl, hacc⟩
    rwa [show 2 ^ d * (2 * step) = 2 ^ (d + 1) * step by rw [pow_succ']; ring] at hres

private lemma pow2Step_spec4096 {n K step : ℕ} (hle : 2 ^ K ≤ n) (hlt : n < 2 ^ (K + 2 * step)) :
    let res := pow2Step n K (2 ^ K) step (2 ^ step)
    res.2 = 2 ^ res.1 ∧ res.2 ≤ n ∧ n < res.2 * 2 ^ step := by
  unfold pow2Step; dsimp only
  have hmul : 2 ^ K * 2 ^ step = 2 ^ (K + step) := (pow_add 2 K step).symm
  split_ifs with h
  · have hle' := Nat.le_of_ble_eq_true h
    have hmul2 : 2 ^ (K + 2 * step) = 2 ^ (K + step) * 2 ^ step := by rw [← pow_add]; congr 1; omega
    refine ⟨hmul, hle', ?_⟩; rw [hmul, ← hmul2]; exact hlt
  · have hlt' : n < 2 ^ K * 2 ^ step := by
      by_contra hge; exact h (Nat.ble_eq_true_of_le (by omega))
    exact ⟨rfl, hle, hlt'⟩

private lemma pow2Loop_spec4096 (n : ℕ) : ∀ (ps : List (ℕ × ℕ)) (top K : ℕ),
    ValidPowChain4096 top ps → 2 ^ K ≤ n → n < 2 ^ (K + top) →
    let res := pow2Loop n K (2 ^ K) ps
    res.2 = 2 ^ res.1 ∧ n < res.2 ∧ res.2 / 2 ≤ n ∧ 1 ≤ res.1 := by
  intro ps; induction ps with
  | nil =>
    intro top K hval hle hlt; change top = 1 at hval; subst hval
    unfold pow2Loop; dsimp only
    refine ⟨(pow_succ' 2 K).symm, by rwa [← pow_succ'], by rw [Nat.mul_div_right _ (by decide)]; exact hle, by omega⟩
  | cons sq rest ih =>
    rcases sq with ⟨s, q⟩; intro top K hval hle hlt; rcases hval with ⟨rfl, rfl, hrest⟩
    unfold pow2Loop; dsimp only
    have hstep := pow2Step_spec4096 hle hlt
    rcases hp : pow2Step n K (2 ^ K) s (2 ^ s) with ⟨K', p'⟩
    rw [hp] at hstep; dsimp only at hstep ⊢
    obtain ⟨hp', hle', hlt'⟩ := hstep; rw [hp']
    have hle2 : 2 ^ K' ≤ n := by rwa [← hp']
    have hlt2 : n < 2 ^ (K' + s) := by
      have hmul : 2 ^ K' * 2 ^ s = 2 ^ (K' + s) := (pow_add 2 K' s).symm
      rwa [← hmul, ← hp']
    exact ih s K' hrest hle2 hlt2

private def ceilLog2Fast4096 (n : ℕ) : ℕ × ℕ :=
  pow2Loop n 0 1 (pow2PairsAux 12 1 2 [])

private lemma ceilLog2Fast4096_spec {n : ℕ} (hn1 : 1 ≤ n)
    (hn4096 : n < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2) :
    let res := ceilLog2Fast4096 n
    res.2 = 2 ^ res.1 ∧ n < res.2 ∧ res.2 / 2 ≤ n ∧ 1 ≤ res.1 := by
  have h0 : 2 ^ 0 ≤ n := by simpa using hn1
  have h4096 : n < 2 ^ (0 + 2 ^ 12 * 1) := by
    have hpow : ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 = 2 ^ (0 + 2 ^ 12 * 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1
    rwa [← hpow]
  unfold ceilLog2Fast4096
  exact pow2Loop_spec4096 n (pow2PairsAux 12 1 2 []) (2 ^ 12 * 1) 0
    (pow2PairsAux_valid4096 12 1 2 [] rfl rfl) h0 h4096

private def checkBmin4096 (a : ℕ) (isPlus : Bool) (B k : ℕ) : Bool :=
  let pa := fastPowR a 10 k
  let cl := ceilLog2Fast4096 pa
  let Bk := fastPowR B 10 k
  if isPlus then decide (fastPowR (a * B + 1) 10 k < cl.2 * Bk)
  else decide (cl.2 / 2 * Bk < fastPowR (a * B - 1) 10 k)

private lemma syrOddCycleAny_min_lt_4096 {a B k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hk10 : k < 2 ^ 10) (hpa : a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hchk : checkBmin4096 a (decide (b = 1)) B k = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by by_contra hc; exact hnone ⟨i, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hpa1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hf := ceilLog2Fast4096_spec hpa1 hpa
  have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  unfold checkBmin4096 at hchk; dsimp only at hchk
  rw [fastPowR_eq a 10 k hk10, fastPowR_eq B 10 k hk10,
      fastPowR_eq (a * B + 1) 10 k hk10, fastPowR_eq (a * B - 1) 10 k hk10] at hchk
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hlow := xSeqAny_plus_lower_local ha1 c k hk1
    have hup := xSeqAny_plus_upper_B_local c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2Fast4096 (a ^ k)).1 ≤ S := by
      by_contra hlt_SK
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2Fast4096 (a ^ k)).1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv_eq : (ceilLog2Fast4096 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast4096 (a ^ k)).1 - 1) := by
        obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast4096 (a ^ k)).1 = K' + 1 := ⟨(ceilLog2Fast4096 (a ^ k)).1 - 1, by omega⟩
        rw [hf.1, hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
      omega
    have hpow_le2 : (ceilLog2Fast4096 (a ^ k)).2 ≤ 2 ^ S := by rw [hf.1]; exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2Fast4096 (a ^ k)).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hup := xSeqAny_minus_upper_local ha1 c k hk1
    have hlow := xSeqAny_minus_lower_B_local ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2Fast4096 (a ^ k)).1 - 1 := by
      by_contra hgt
      have hpow_ge : 2 ^ (ceilLog2Fast4096 (a ^ k)).1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← hf.1] at hpow_ge; omega
    have hdiv_eq : (ceilLog2Fast4096 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast4096 (a ^ k)).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast4096 (a ^ k)).1 = K' + 1 := ⟨(ceilLog2Fast4096 (a ^ k)).1 - 1, by omega⟩
      rw [hf.1, hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2Fast4096 (a ^ k)).2 / 2 := by rw [hdiv_eq]; exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2Fast4096 (a ^ k)).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

private lemma pow1501_lt_4096 (a k : ℕ) (ha : a ≤ 1501) (hk : k ≤ 75) :
    a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
  have h1 : a ^ k ≤ 1501 ^ 75 := le_trans (Nat.pow_le_pow_left ha k) (Nat.pow_le_pow_right (by decide) hk)
  have h2_11 : (1501 : ℕ) < 2 ^ 11 := by decide
  have h165 : (2 ^ 11 : ℕ) ^ 15 = 2 ^ 165 := by rw [← pow_mul]
  have hle1 : (2 : ℕ) ^ 165 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
  have hle2 : (2 ^ 256 : ℕ) ^ 5 ≤ (2 ^ 256 : ℕ) ^ 16 :=
    Nat.pow_le_pow_right (Nat.one_le_pow 256 2 (by decide)) (by decide)
  have h16 : (2 ^ 256 : ℕ) ^ 16 = ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
  have h2 : (1501 : ℕ) ^ 75 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
    calc (1501 : ℕ) ^ 75 < (2 ^ 11) ^ 75 := Nat.pow_lt_pow_left h2_11 (by decide)
      _ = ((2 ^ 11) ^ 15) ^ 5 := (pow_mul (2 ^ 11) 15 5).symm
      _ = (2 ^ 165) ^ 5 := by rw [h165]
      _ ≤ (2 ^ 256) ^ 5 := Nat.pow_le_pow_left hle1 5
      _ ≤ (2 ^ 256) ^ 16 := hle2
      _ = ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := h16
  exact lt_of_le_of_lt h1 h2

private def walkChunkStep (a : ℕ) (isPlus : Bool) (x₀ k : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, step, cur => some (step, cur)
  | rem + 1, step, cur =>
    if Nat.ble cur x₀ then
      if Nat.beq step k && Nat.beq cur x₀ then none
      else some (k + 1, cur)
    else if Nat.beq step k then some (k + 1, cur)
    else walkChunkStep a isPlus x₀ k rem (step + 1) (syrStep2 a isPlus cur)

private def walkExactKBlocks (a : ℕ) (isPlus : Bool) (x₀ k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | blks + 1, step, cur =>
    match walkChunkStep a isPlus x₀ k 16 step cur with
    | none => false
    | some (step', cur') =>
      if Nat.ble (k + 1) step' then true
      else walkExactKBlocks a isPlus x₀ k blks step' cur'

private def directExactKChunk (a : ℕ) (isPlus : Bool) (x₀ k : ℕ) : Bool :=
  walkExactKBlocks a isPlus x₀ k (k / 16 + 2) 1 (syrStep2 a isPlus x₀)

private lemma walkChunkStep_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (c' : SyrOddCycleAny a b k)
    (hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r) :
    let x₀ := c'.x ⟨0, c'.hk⟩
    ∀ rem step step' cur' : ℕ,
      1 ≤ step → step ≤ k →
      walkChunkStep a (decide (b = 1)) x₀ k rem step ((syrStep2 a (decide (b = 1)))^[step] x₀) = some (step', cur') →
      1 ≤ step' ∧ step' ≤ k ∧ cur' = (syrStep2 a (decide (b = 1)))^[step'] x₀ := by
  intro x₀ rem
  have horb : ∀ s : ℕ, (syrStep2 a (decide (b = 1)))^[s] x₀ = c'.x ⟨s % k, Nat.mod_lt _ c'.hk⟩ := by
    intro s; induction s with
    | zero => simp [x₀]
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih]
      have hs := syrOddCycleAny_step_syrStep2 ha hb c' ⟨s % k, Nat.mod_lt _ c'.hk⟩
      have hnx : nextIdx c'.hk ⟨s % k, Nat.mod_lt _ c'.hk⟩ = ⟨(s + 1) % k, Nat.mod_lt _ c'.hk⟩ := by
        ext; exact Nat.mod_add_mod s k 1
      rwa [hnx] at hs
  induction rem with
  | zero =>
    intro step step' cur' hs1 hsk h
    simp only [walkChunkStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hs1, hsk, rfl⟩
  | succ rem ih =>
    intro step step' cur' hs1 hsk h; unfold walkChunkStep at h
    by_cases hble : Nat.ble ((syrStep2 a (decide (b = 1)))^[step] x₀) x₀ = true
    · simp only [hble, ↓reduceIte] at h
      have hle : (syrStep2 a (decide (b = 1)))^[step] x₀ ≤ x₀ := Nat.le_of_ble_eq_true hble
      by_cases hsk_eq : step = k
      · subst hsk_eq
        have hx_eq : (syrStep2 a (decide (b = 1)))^[step] x₀ = x₀ := by
          rw [horb]; congr 1; ext; exact Nat.mod_self step
        have hcond : (Nat.beq step step && Nat.beq ((syrStep2 a (decide (b = 1)))^[step] x₀) x₀) = true := by
          rw [hx_eq, Nat.beq_refl, Nat.beq_refl]; rfl
        simp only [hcond, ↓reduceIte] at h; cases h
      · have hlt : x₀ < (syrStep2 a (decide (b = 1)))^[step] x₀ := by
          rw [horb]
          have hne0 : (⟨step % k, Nat.mod_lt _ c'.hk⟩ : Fin k).1 ≠ 0 := by
            change step % k ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hmin_lt _ hne0
        omega
    · have hble_f : Nat.ble ((syrStep2 a (decide (b = 1)))^[step] x₀) x₀ = false := Bool.eq_false_iff.mpr hble
      simp only [hble_f, Bool.false_eq_true, ↓reduceIte] at h
      have hgt : x₀ < (syrStep2 a (decide (b = 1)))^[step] x₀ := by
        by_contra hle; exact hble (Nat.ble_eq_true_of_le (by omega))
      by_cases hsk_eq : step = k
      · subst hsk_eq
        have hx_eq : (syrStep2 a (decide (b = 1)))^[step] x₀ = x₀ := by
          rw [horb]; congr 1; ext; exact Nat.mod_self step
        omega
      · have hbeq_f : Nat.beq step k = false := by
          cases hb0 : Nat.beq step k
          · rfl
          · exact False.elim (hsk_eq (Nat.eq_of_beq_eq_true hb0))
        simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte] at h
        have hnext_it : syrStep2 a (decide (b = 1)) ((syrStep2 a (decide (b = 1)))^[step] x₀) =
            (syrStep2 a (decide (b = 1)))^[step + 1] x₀ := (Function.iterate_succ_apply' _ _ _).symm
        rw [hnext_it] at h
        exact ih (step + 1) step' cur' (by omega) (by omega) h

private lemma walkExactKBlocks_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (c' : SyrOddCycleAny a b k)
    (hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r) :
    let x₀ := c'.x ⟨0, c'.hk⟩
    ∀ blks step : ℕ, 1 ≤ step → step ≤ k →
      walkExactKBlocks a (decide (b = 1)) x₀ k blks step ((syrStep2 a (decide (b = 1)))^[step] x₀) = true →
      False := by
  intro x₀ blks; induction blks with
  | zero => intro step _ _ h; simp [walkExactKBlocks] at h
  | succ blks ih =>
    intro step hs1 hsk h; unfold walkExactKBlocks at h
    cases hres : walkChunkStep a (decide (b = 1)) x₀ k 16 step ((syrStep2 a (decide (b = 1)))^[step] x₀) with
    | none => rw [hres] at h; cases h
    | some p =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hp1, hpk, hcur⟩ := walkChunkStep_sound ha hb c' hmin_lt 16 step p.1 p.2 hs1 hsk hres
      have hble_f : Nat.ble (k + 1) p.1 = false := by
        cases hb0 : Nat.ble (k + 1) p.1
        · rfl
        · have := Nat.le_of_ble_eq_true hb0; omega
      simp only [hble_f, Bool.false_eq_true, ↓reduceIte] at h
      rw [hcur] at h; exact ih p.1 hp1 hpk h

private lemma directExactKChunk_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (c' : SyrOddCycleAny a b k)
    (hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r)
    (hchk : directExactKChunk a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) k = true) : False := by
  unfold directExactKChunk at hchk
  have h1 : syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) =
      (syrStep2 a (decide (b = 1)))^[1] (c'.x ⟨0, c'.hk⟩) := rfl
  rw [h1] at hchk
  exact walkExactKBlocks_sound ha hb c' hmin_lt (k / 16 + 2) 1 (le_refl 1) c'.hk hchk

private def checkFixedKSignChunk (a : ℕ) (isPlus : Bool) (k dOdd : ℕ) : Bool :=
  if checkBminFast a isPlus 1 k then true
  else
    let B := findBminBin a isPlus k 10 1 512
    decide (1 ≤ B) && decide (B ≤ 2 * 2 ^ dOdd) && checkBminFast a isPlus B k &&
      allTree (fun i =>
        let x₀ := 2 * i + 1
        if x₀ < B then
          if Nat.gcd x₀ a != 1 then true else directExactKChunk a isPlus x₀ k
        else true) dOdd 0

private lemma checkFixedKSignChunk_sound {a k dOdd : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk15 : k < 2 ^ 15)
    (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hchk : checkFixedKSignChunk a (decide (b = 1)) k dOdd = true)
    (c : SyrOddCycleAny a b k) : False := by
  unfold checkFixedKSignChunk at hchk
  by_cases h1 : checkBminFast a (decide (b = 1)) 1 k = true
  · obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast ha hb (le_refl 1) hk1 hk15 hpa h1 c
    have hpos := c.hx_pos i_lt; omega
  · have hnot1 : checkBminFast a (decide (b = 1)) 1 k = false := Bool.eq_false_iff.mpr h1
    rw [hnot1] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hB1, hBcov⟩, hBmin⟩, htree⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
    have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
    let c' : SyrOddCycleAny a b k :=
      { hk := c.hk
        x := fun r => c.x (shiftIdx c.hk i₀ r.1)
        v := fun r => c.v (shiftIdx c.hk i₀ r.1)
        hx_pos := fun r => c.hx_pos _
        hx_odd := fun r => c.hx_odd _
        hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
        hv_pos := fun r => c.hv_pos _
        hstep := fun r => by
          have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 = nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
            ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
          rw [hnext]; exact c.hstep _ }
    have hx0_eq : c'.x ⟨0, c'.hk⟩ = c.x i₀ := by dsimp [c']; rw [shiftIdx_zero]
    have hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r := by
      intro r hr0
      have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
      have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
      have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
      omega
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast ha hb hB1 hk1 hk15 hpa hBmin c
    have hx0_lt : c.x i₀ < findBminBin a (decide (b = 1)) k 10 1 512 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
    have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
    let idx := (c.x i₀ - 1) / 2
    have hidx_lt : idx < 2 ^ dOdd := by omega
    have hleaf := allTree_sound _ dOdd 0 htree idx hidx_lt
    have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
    rw [hx0_build] at hleaf; simp only [hx0_lt, ↓reduceIte] at hleaf; rw [← hx0_eq] at hleaf
    have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
    have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
    simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
    exact directExactKChunk_sound ha hb c' hmin_lt hleaf

private def checkFixedKSign4096Fast (a : ℕ) (isPlus : Bool) (k : ℕ) : Bool :=
  if checkBmin4096 a isPlus 1 k then true
  else if checkBmin4096 a isPlus 2 k then directExactKChunk a isPlus 1 k
  else if checkBmin4096 a isPlus 4 k then directExactKChunk a isPlus 1 k && directExactKChunk a isPlus 3 k
  else
    checkBmin4096 a isPlus 16 k &&
      allTree (fun i =>
        let x₀ := 2 * i + 1
        if Nat.gcd x₀ a != 1 then true else directExactKChunk a isPlus x₀ k) 3 0

private lemma checkFixedKSign4096Fast_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk10 : k < 2 ^ 10)
    (hpa : a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hchk : checkFixedKSign4096Fast a (decide (b = 1)) k = true)
    (c : SyrOddCycleAny a b k) : False := by
  unfold checkFixedKSign4096Fast at hchk
  by_cases h1 : checkBmin4096 a (decide (b = 1)) 1 k = true
  · obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (le_refl 1) hk1 hk10 hpa h1 c
    have hpos := c.hx_pos i_lt; omega
  · have hnot1 : checkBmin4096 a (decide (b = 1)) 1 k = false := Bool.eq_false_iff.mpr h1
    rw [hnot1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
    have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
    let c' : SyrOddCycleAny a b k :=
      { hk := c.hk
        x := fun r => c.x (shiftIdx c.hk i₀ r.1)
        v := fun r => c.v (shiftIdx c.hk i₀ r.1)
        hx_pos := fun r => c.hx_pos _
        hx_odd := fun r => c.hx_odd _
        hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
        hv_pos := fun r => c.hv_pos _
        hstep := fun r => by
          have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 = nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
            ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
          rw [hnext]; exact c.hstep _ }
    have hx0_eq : c'.x ⟨0, c'.hk⟩ = c.x i₀ := by dsimp [c']; rw [shiftIdx_zero]
    have hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r := by
      intro r hr0
      have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
      have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
      have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
      omega
    have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
    have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
    by_cases h2 : checkBmin4096 a (decide (b = 1)) 2 k = true
    · simp only [h2, ↓reduceIte] at hchk
      obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (by decide) hk1 hk10 hpa h2 c
      have hx0_lt : c.x i₀ < 2 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
      have hx0_1 : c'.x ⟨0, c'.hk⟩ = 1 := by omega
      rw [← hx0_1] at hchk; exact directExactKChunk_sound ha hb c' hmin_lt hchk
    · have hnot2 : checkBmin4096 a (decide (b = 1)) 2 k = false := Bool.eq_false_iff.mpr h2
      rw [hnot2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases h4 : checkBmin4096 a (decide (b = 1)) 4 k = true
      · simp only [h4, ↓reduceIte, Bool.and_eq_true] at hchk
        obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (by decide) hk1 hk10 hpa h4 c
        have hx0_lt : c.x i₀ < 4 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
        have h13 : c'.x ⟨0, c'.hk⟩ = 1 ∨ c'.x ⟨0, c'.hk⟩ = 3 := by omega
        rcases h13 with h13 | h13
        · exact directExactKChunk_sound ha hb c' hmin_lt (by rw [h13]; exact hchk.1)
        · exact directExactKChunk_sound ha hb c' hmin_lt (by rw [h13]; exact hchk.2)
      · have hnot4 : checkBmin4096 a (decide (b = 1)) 4 k = false := Bool.eq_false_iff.mpr h4
        rw [hnot4] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (by decide) hk1 hk10 hpa hchk.1 c
        have hx0_lt : c.x i₀ < 16 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
        let idx := (c.x i₀ - 1) / 2
        have hidx_lt : idx < 2 ^ 3 := by omega
        have hleaf := allTree_sound _ 3 0 hchk.2 idx hidx_lt
        have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
        rw [hx0_build, ← hx0_eq] at hleaf
        have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
        have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
        simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
        exact directExactKChunk_sound ha hb c' hmin_lt hleaf

private lemma checkExactK512_B_empty {a K B dOdd : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ K) (hk15 : K < 2 ^ 15)
    (hB1 : 1 ≤ B) (hBcov : B ≤ 2 * 2 ^ dOdd)
    (hpa : a ^ K < (2 ^ 256) ^ 2)
    (hBmin : checkBminFast a (decide (b = 1)) B K = true)
    (htree : allTree (fun i =>
      let x₀ := 2 * i + 1
      if x₀ < B then (if Nat.gcd x₀ a != 1 then true else directExactKChunk a (decide (b = 1)) x₀ K) else true) dOdd 0 = true)
    (c : SyrOddCycleAny a b K) : False := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin K, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  let c' : SyrOddCycleAny a b K :=
    { hk := c.hk
      x := fun r => c.x (shiftIdx c.hk i₀ r.1)
      v := fun r => c.v (shiftIdx c.hk i₀ r.1)
      hx_pos := fun r => c.hx_pos _
      hx_odd := fun r => c.hx_odd _
      hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
      hv_pos := fun r => c.hv_pos _
      hstep := fun r => by
        have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 = nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
          ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        rw [hnext]; exact c.hstep _ }
  have hx0_eq : c'.x ⟨0, c'.hk⟩ = c.x i₀ := by dsimp [c']; rw [shiftIdx_zero]
  have hmin_lt : ∀ r : Fin K, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r := by
    intro r hr0
    have h0r : (⟨0, c.hk⟩ : Fin K) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast ha hb hB1 hk1 hk15 hpa hBmin c
  have hx0_lt : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
  let idx := (c.x i₀ - 1) / 2
  have hidx_lt : idx < 2 ^ dOdd := by omega
  have hleaf := allTree_sound _ dOdd 0 htree idx hidx_lt
  have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
  rw [hx0_build] at hleaf; simp only [hx0_lt, ↓reduceIte] at hleaf; rw [← hx0_eq] at hleaf
  have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
  have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
  simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
  exact directExactKChunk_sound ha hb c' hmin_lt hleaf

private lemma checkExactK4096_B_empty {a K B dOdd : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ K) (hk10 : K < 2 ^ 10)
    (hB1 : 1 ≤ B) (hBcov : B ≤ 2 * 2 ^ dOdd)
    (hpa : a ^ K < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hBmin : checkBmin4096 a (decide (b = 1)) B K = true)
    (htree : allTree (fun i =>
      let x₀ := 2 * i + 1
      if x₀ < B then (if Nat.gcd x₀ a != 1 then true else directExactKChunk a (decide (b = 1)) x₀ K) else true) dOdd 0 = true)
    (c : SyrOddCycleAny a b K) : False := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin K, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  let c' : SyrOddCycleAny a b K :=
    { hk := c.hk
      x := fun r => c.x (shiftIdx c.hk i₀ r.1)
      v := fun r => c.v (shiftIdx c.hk i₀ r.1)
      hx_pos := fun r => c.hx_pos _
      hx_odd := fun r => c.hx_odd _
      hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
      hv_pos := fun r => c.hv_pos _
      hstep := fun r => by
        have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 = nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
          ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        rw [hnext]; exact c.hstep _ }
  have hx0_eq : c'.x ⟨0, c'.hk⟩ = c.x i₀ := by dsimp [c']; rw [shiftIdx_zero]
  have hmin_lt : ∀ r : Fin K, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r := by
    intro r hr0
    have h0r : (⟨0, c.hk⟩ : Fin K) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb hB1 hk1 hk10 hpa hBmin c
  have hx0_lt : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
  let idx := (c.x i₀ - 1) / 2
  have hidx_lt : idx < 2 ^ dOdd := by omega
  have hleaf := allTree_sound _ dOdd 0 htree idx hidx_lt
  have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
  rw [hx0_build] at hleaf; simp only [hx0_lt, ↓reduceIte] at hleaf; rw [← hx0_eq] at hleaf
  have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
  have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
  simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
  exact directExactKChunk_sound ha hb c' hmin_lt hleaf

/-! ### Unbounded `C.K = 71` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK71_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 147 then checkFixedKSignChunk a true 71 7 && checkFixedKSignChunk a false 71 7 else true

private lemma k71_lo_s0 : allTree checkK71_lo 4 0 = true := by decide
private lemma k71_lo_s1 : allTree checkK71_lo 4 16 = true := by decide
private lemma k71_lo_s2 : allTree checkK71_lo 4 32 = true := by decide
private lemma k71_lo_s3 : allTree checkK71_lo 4 48 = true := by decide
private lemma k71_lo_s4 : allTree checkK71_lo 4 64 = true := by decide
private lemma k71_lo_s5 : allTree checkK71_lo 4 80 = true := by decide
private lemma k71_lo_s6 : allTree checkK71_lo 4 96 = true := by decide
private lemma k71_lo_s7 : allTree checkK71_lo 4 112 = true := by decide
private lemma k71_lo_all_ok : allTree checkK71_lo 7 0 = true := by
  have q_4_0 := allTree_succ_intro k71_lo_s0 k71_lo_s1
  have q_4_2 := allTree_succ_intro k71_lo_s2 k71_lo_s3
  have q_4_4 := allTree_succ_intro k71_lo_s4 k71_lo_s5
  have q_4_6 := allTree_succ_intro k71_lo_s6 k71_lo_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0

private lemma unbounded_seventyOne_odd_step_3_to_147_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 147 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 71 → False := by
  have hpow : (147 : ℕ) ^ 71 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  have hpa : a ^ 71 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 71) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK71_lo 7 0 k71_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK71_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 71 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK71_hi (j : ℕ) : Bool :=
  let a := 2 * j + 149
  if a ≤ 1501 then ((a == 191 || a == 251 || a == 261 || a == 285 || a == 405 || a == 409 || a == 413 || a == 507 || a == 517 || a == 559 || a == 1129 || a == 1257) || checkFixedKSign4096Fast a true 71) && ((a == 165 || a == 175 || a == 219 || a == 371 || a == 451 || a == 587 || a == 673 || a == 693 || a == 859) || checkFixedKSign4096Fast a false 71) else true

private lemma k71_hi_s0 : allTree checkK71_hi 5 0 = true := by decide
private lemma k71_hi_s1 : allTree checkK71_hi 5 32 = true := by decide
private lemma k71_hi_s2 : allTree checkK71_hi 5 64 = true := by decide
private lemma k71_hi_s3 : allTree checkK71_hi 5 96 = true := by decide
private lemma k71_hi_s4 : allTree checkK71_hi 5 128 = true := by decide
private lemma k71_hi_s5 : allTree checkK71_hi 5 160 = true := by decide
private lemma k71_hi_s6 : allTree checkK71_hi 5 192 = true := by decide
private lemma k71_hi_s7 : allTree checkK71_hi 5 224 = true := by decide
private lemma k71_hi_s8 : allTree checkK71_hi 5 256 = true := by decide
private lemma k71_hi_s9 : allTree checkK71_hi 5 288 = true := by decide
private lemma k71_hi_s10 : allTree checkK71_hi 5 320 = true := by decide
private lemma k71_hi_s11 : allTree checkK71_hi 5 352 = true := by decide
private lemma k71_hi_s12 : allTree checkK71_hi 5 384 = true := by decide
private lemma k71_hi_s13 : allTree checkK71_hi 5 416 = true := by decide
private lemma k71_hi_s14 : allTree checkK71_hi 5 448 = true := by decide
private lemma k71_hi_s15 : allTree checkK71_hi 5 480 = true := by decide
private lemma k71_hi_s16 : allTree checkK71_hi 5 512 = true := by decide
private lemma k71_hi_s17 : allTree checkK71_hi 5 544 = true := by decide
private lemma k71_hi_s18 : allTree checkK71_hi 5 576 = true := by decide
private lemma k71_hi_s19 : allTree checkK71_hi 5 608 = true := by decide
private lemma k71_hi_s20 : allTree checkK71_hi 5 640 = true := by decide
private lemma k71_hi_s21 : allTree checkK71_hi 5 672 = true := by decide
private lemma k71_hi_s22 : allTree checkK71_hi 5 704 = true := by decide
private lemma k71_hi_s23 : allTree checkK71_hi 5 736 = true := by decide
private lemma k71_hi_s24 : allTree checkK71_hi 5 768 = true := by decide
private lemma k71_hi_s25 : allTree checkK71_hi 5 800 = true := by decide
private lemma k71_hi_s26 : allTree checkK71_hi 5 832 = true := by decide
private lemma k71_hi_s27 : allTree checkK71_hi 5 864 = true := by decide
private lemma k71_hi_s28 : allTree checkK71_hi 5 896 = true := by decide
private lemma k71_hi_s29 : allTree checkK71_hi 5 928 = true := by decide
private lemma k71_hi_s30 : allTree checkK71_hi 5 960 = true := by decide
private lemma k71_hi_s31 : allTree checkK71_hi 5 992 = true := by decide
private lemma k71_hi_all_ok : allTree checkK71_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k71_hi_s0 k71_hi_s1
  have q_5_2 := allTree_succ_intro k71_hi_s2 k71_hi_s3
  have q_5_4 := allTree_succ_intro k71_hi_s4 k71_hi_s5
  have q_5_6 := allTree_succ_intro k71_hi_s6 k71_hi_s7
  have q_5_8 := allTree_succ_intro k71_hi_s8 k71_hi_s9
  have q_5_10 := allTree_succ_intro k71_hi_s10 k71_hi_s11
  have q_5_12 := allTree_succ_intro k71_hi_s12 k71_hi_s13
  have q_5_14 := allTree_succ_intro k71_hi_s14 k71_hi_s15
  have q_5_16 := allTree_succ_intro k71_hi_s16 k71_hi_s17
  have q_5_18 := allTree_succ_intro k71_hi_s18 k71_hi_s19
  have q_5_20 := allTree_succ_intro k71_hi_s20 k71_hi_s21
  have q_5_22 := allTree_succ_intro k71_hi_s22 k71_hi_s23
  have q_5_24 := allTree_succ_intro k71_hi_s24 k71_hi_s25
  have q_5_26 := allTree_succ_intro k71_hi_s26 k71_hi_s27
  have q_5_28 := allTree_succ_intro k71_hi_s28 k71_hi_s29
  have q_5_30 := allTree_succ_intro k71_hi_s30 k71_hi_s31
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_6_8 := allTree_succ_intro q_5_16 q_5_18
  have q_6_10 := allTree_succ_intro q_5_20 q_5_22
  have q_6_12 := allTree_succ_intro q_5_24 q_5_26
  have q_6_14 := allTree_succ_intro q_5_28 q_5_30
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  exact q_9_0

private def chk_k71_165m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 70 then (if Nat.gcd x₀ 165 != 1 then true else directExactKChunk 165 false x₀ 71) else true
private lemma chk_k71_165m_s0 : allTree chk_k71_165m 5 0 = true := by decide
private lemma chk_k71_165m_s1 : allTree chk_k71_165m 5 32 = true := by decide
private lemma chk_k71_165m_all_ok : allTree chk_k71_165m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k71_165m_s0 chk_k71_165m_s1
  exact q_5_0
private lemma exc_k71_165m_empty : SyrOddCycleAny 165 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 165) (K := 71) (B := 70) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 165 71 (by decide) (by decide)) (by decide) chk_k71_165m_all_ok c

private def chk_k71_175m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 175 != 1 then true else directExactKChunk 175 false x₀ 71) else true
private lemma chk_k71_175m_all_ok : allTree chk_k71_175m 4 0 = true := by decide
private lemma exc_k71_175m_empty : SyrOddCycleAny 175 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 175) (K := 71) (B := 17) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 175 71 (by decide) (by decide)) (by decide) chk_k71_175m_all_ok c

private def chk_k71_191p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 211 then (if Nat.gcd x₀ 191 != 1 then true else directExactKChunk 191 true x₀ 71) else true
private lemma chk_k71_191p_s0 : allTree chk_k71_191p 5 0 = true := by decide
private lemma chk_k71_191p_s1 : allTree chk_k71_191p 5 32 = true := by decide
private lemma chk_k71_191p_s2 : allTree chk_k71_191p 5 64 = true := by decide
private lemma chk_k71_191p_s3 : allTree chk_k71_191p 5 96 = true := by decide
private lemma chk_k71_191p_all_ok : allTree chk_k71_191p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k71_191p_s0 chk_k71_191p_s1
  have q_5_2 := allTree_succ_intro chk_k71_191p_s2 chk_k71_191p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k71_191p_empty : SyrOddCycleAny 191 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 191) (K := 71) (B := 211) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 191 71 (by decide) (by decide)) (by decide) chk_k71_191p_all_ok c

private def chk_k71_219m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 48 then (if Nat.gcd x₀ 219 != 1 then true else directExactKChunk 219 false x₀ 71) else true
private lemma chk_k71_219m_all_ok : allTree chk_k71_219m 5 0 = true := by decide
private lemma exc_k71_219m_empty : SyrOddCycleAny 219 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 219) (K := 71) (B := 48) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 219 71 (by decide) (by decide)) (by decide) chk_k71_219m_all_ok c

private def chk_k71_251p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then (if Nat.gcd x₀ 251 != 1 then true else directExactKChunk 251 true x₀ 71) else true
private lemma chk_k71_251p_all_ok : allTree chk_k71_251p 4 0 = true := by decide
private lemma exc_k71_251p_empty : SyrOddCycleAny 251 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 251) (K := 71) (B := 20) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 251 71 (by decide) (by decide)) (by decide) chk_k71_251p_all_ok c

private def chk_k71_261p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 22 then (if Nat.gcd x₀ 261 != 1 then true else directExactKChunk 261 true x₀ 71) else true
private lemma chk_k71_261p_all_ok : allTree chk_k71_261p 4 0 = true := by decide
private lemma exc_k71_261p_empty : SyrOddCycleAny 261 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 261) (K := 71) (B := 22) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 261 71 (by decide) (by decide)) (by decide) chk_k71_261p_all_ok c

private def chk_k71_285p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 46 then (if Nat.gcd x₀ 285 != 1 then true else directExactKChunk 285 true x₀ 71) else true
private lemma chk_k71_285p_all_ok : allTree chk_k71_285p 5 0 = true := by decide
private lemma exc_k71_285p_empty : SyrOddCycleAny 285 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 285) (K := 71) (B := 46) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 285 71 (by decide) (by decide)) (by decide) chk_k71_285p_all_ok c

private def chk_k71_371m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 61 then (if Nat.gcd x₀ 371 != 1 then true else directExactKChunk 371 false x₀ 71) else true
private lemma chk_k71_371m_all_ok : allTree chk_k71_371m 5 0 = true := by decide
private lemma exc_k71_371m_empty : SyrOddCycleAny 371 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 371) (K := 71) (B := 61) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 371 71 (by decide) (by decide)) (by decide) chk_k71_371m_all_ok c

private def chk_k71_405p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 405 != 1 then true else directExactKChunk 405 true x₀ 71) else true
private lemma chk_k71_405p_all_ok : allTree chk_k71_405p 4 0 = true := by decide
private lemma exc_k71_405p_empty : SyrOddCycleAny 405 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 405) (K := 71) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 405 71 (by decide) (by decide)) (by decide) chk_k71_405p_all_ok c

private def chk_k71_409p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 36 then (if Nat.gcd x₀ 409 != 1 then true else directExactKChunk 409 true x₀ 71) else true
private lemma chk_k71_409p_all_ok : allTree chk_k71_409p 5 0 = true := by decide
private lemma exc_k71_409p_empty : SyrOddCycleAny 409 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 409) (K := 71) (B := 36) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 409 71 (by decide) (by decide)) (by decide) chk_k71_409p_all_ok c

private def chk_k71_413p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 25 then (if Nat.gcd x₀ 413 != 1 then true else directExactKChunk 413 true x₀ 71) else true
private lemma chk_k71_413p_all_ok : allTree chk_k71_413p 4 0 = true := by decide
private lemma exc_k71_413p_empty : SyrOddCycleAny 413 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 413) (K := 71) (B := 25) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 413 71 (by decide) (by decide)) (by decide) chk_k71_413p_all_ok c

private def chk_k71_451m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 39 then (if Nat.gcd x₀ 451 != 1 then true else directExactKChunk 451 false x₀ 71) else true
private lemma chk_k71_451m_all_ok : allTree chk_k71_451m 5 0 = true := by decide
private lemma exc_k71_451m_empty : SyrOddCycleAny 451 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 451) (K := 71) (B := 39) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 451 71 (by decide) (by decide)) (by decide) chk_k71_451m_all_ok c

private def chk_k71_507p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 39 then (if Nat.gcd x₀ 507 != 1 then true else directExactKChunk 507 true x₀ 71) else true
private lemma chk_k71_507p_all_ok : allTree chk_k71_507p 5 0 = true := by decide
private lemma exc_k71_507p_empty : SyrOddCycleAny 507 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 507) (K := 71) (B := 39) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 507 71 (by decide) (by decide)) (by decide) chk_k71_507p_all_ok c

private def chk_k71_517p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 44 then (if Nat.gcd x₀ 517 != 1 then true else directExactKChunk 517 true x₀ 71) else true
private lemma chk_k71_517p_all_ok : allTree chk_k71_517p 5 0 = true := by decide
private lemma exc_k71_517p_empty : SyrOddCycleAny 517 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 517) (K := 71) (B := 44) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 517 71 (by decide) (by decide)) (by decide) chk_k71_517p_all_ok c

private def chk_k71_559p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 47 then (if Nat.gcd x₀ 559 != 1 then true else directExactKChunk 559 true x₀ 71) else true
private lemma chk_k71_559p_all_ok : allTree chk_k71_559p 5 0 = true := by decide
private lemma exc_k71_559p_empty : SyrOddCycleAny 559 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 559) (K := 71) (B := 47) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 559 71 (by decide) (by decide)) (by decide) chk_k71_559p_all_ok c

private def chk_k71_587m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 74 then (if Nat.gcd x₀ 587 != 1 then true else directExactKChunk 587 false x₀ 71) else true
private lemma chk_k71_587m_s0 : allTree chk_k71_587m 5 0 = true := by decide
private lemma chk_k71_587m_s1 : allTree chk_k71_587m 5 32 = true := by decide
private lemma chk_k71_587m_all_ok : allTree chk_k71_587m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k71_587m_s0 chk_k71_587m_s1
  exact q_5_0
private lemma exc_k71_587m_empty : SyrOddCycleAny 587 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 587) (K := 71) (B := 74) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 587 71 (by decide) (by decide)) (by decide) chk_k71_587m_all_ok c

private def chk_k71_673m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 23 then (if Nat.gcd x₀ 673 != 1 then true else directExactKChunk 673 false x₀ 71) else true
private lemma chk_k71_673m_all_ok : allTree chk_k71_673m 4 0 = true := by decide
private lemma exc_k71_673m_empty : SyrOddCycleAny 673 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 673) (K := 71) (B := 23) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 673 71 (by decide) (by decide)) (by decide) chk_k71_673m_all_ok c

private def chk_k71_693m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 23 then (if Nat.gcd x₀ 693 != 1 then true else directExactKChunk 693 false x₀ 71) else true
private lemma chk_k71_693m_all_ok : allTree chk_k71_693m 4 0 = true := by decide
private lemma exc_k71_693m_empty : SyrOddCycleAny 693 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 693) (K := 71) (B := 23) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 693 71 (by decide) (by decide)) (by decide) chk_k71_693m_all_ok c

private def chk_k71_859m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 48 then (if Nat.gcd x₀ 859 != 1 then true else directExactKChunk 859 false x₀ 71) else true
private lemma chk_k71_859m_all_ok : allTree chk_k71_859m 5 0 = true := by decide
private lemma exc_k71_859m_empty : SyrOddCycleAny 859 (-1) 71 → False := fun c =>
  checkExactK4096_B_empty (a := 859) (K := 71) (B := 48) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 859 71 (by decide) (by decide)) (by decide) chk_k71_859m_all_ok c

private def chk_k71_1129p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 84 then (if Nat.gcd x₀ 1129 != 1 then true else directExactKChunk 1129 true x₀ 71) else true
private lemma chk_k71_1129p_s0 : allTree chk_k71_1129p 5 0 = true := by decide
private lemma chk_k71_1129p_s1 : allTree chk_k71_1129p 5 32 = true := by decide
private lemma chk_k71_1129p_all_ok : allTree chk_k71_1129p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k71_1129p_s0 chk_k71_1129p_s1
  exact q_5_0
private lemma exc_k71_1129p_empty : SyrOddCycleAny 1129 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 1129) (K := 71) (B := 84) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1129 71 (by decide) (by decide)) (by decide) chk_k71_1129p_all_ok c

private def chk_k71_1257p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 201 then (if Nat.gcd x₀ 1257 != 1 then true else directExactKChunk 1257 true x₀ 71) else true
private lemma chk_k71_1257p_s0 : allTree chk_k71_1257p 5 0 = true := by decide
private lemma chk_k71_1257p_s1 : allTree chk_k71_1257p 5 32 = true := by decide
private lemma chk_k71_1257p_s2 : allTree chk_k71_1257p 5 64 = true := by decide
private lemma chk_k71_1257p_s3 : allTree chk_k71_1257p 5 96 = true := by decide
private lemma chk_k71_1257p_all_ok : allTree chk_k71_1257p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k71_1257p_s0 chk_k71_1257p_s1
  have q_5_2 := allTree_succ_intro chk_k71_1257p_s2 chk_k71_1257p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k71_1257p_empty : SyrOddCycleAny 1257 1 71 → False := fun c =>
  checkExactK4096_B_empty (a := 1257) (K := 71) (B := 201) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1257 71 (by decide) (by decide)) (by decide) chk_k71_1257p_all_ok c

private lemma unbounded_seventyOne_odd_step_149_to_1501_complete :
    ∀ a : ℕ, 149 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 71 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 165 ∧ b = (-1)
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k71_165m_empty c
  by_cases hhi1 : a = 175 ∧ b = (-1)
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k71_175m_empty c
  by_cases hhi2 : a = 191 ∧ b = 1
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k71_191p_empty c
  by_cases hhi3 : a = 219 ∧ b = (-1)
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k71_219m_empty c
  by_cases hhi4 : a = 251 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k71_251p_empty c
  by_cases hhi5 : a = 261 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k71_261p_empty c
  by_cases hhi6 : a = 285 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k71_285p_empty c
  by_cases hhi7 : a = 371 ∧ b = (-1)
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k71_371m_empty c
  by_cases hhi8 : a = 405 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k71_405p_empty c
  by_cases hhi9 : a = 409 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k71_409p_empty c
  by_cases hhi10 : a = 413 ∧ b = 1
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k71_413p_empty c
  by_cases hhi11 : a = 451 ∧ b = (-1)
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k71_451m_empty c
  by_cases hhi12 : a = 507 ∧ b = 1
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k71_507p_empty c
  by_cases hhi13 : a = 517 ∧ b = 1
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k71_517p_empty c
  by_cases hhi14 : a = 559 ∧ b = 1
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k71_559p_empty c
  by_cases hhi15 : a = 587 ∧ b = (-1)
  · rcases hhi15 with ⟨rfl, rfl⟩; exact exc_k71_587m_empty c
  by_cases hhi16 : a = 673 ∧ b = (-1)
  · rcases hhi16 with ⟨rfl, rfl⟩; exact exc_k71_673m_empty c
  by_cases hhi17 : a = 693 ∧ b = (-1)
  · rcases hhi17 with ⟨rfl, rfl⟩; exact exc_k71_693m_empty c
  by_cases hhi18 : a = 859 ∧ b = (-1)
  · rcases hhi18 with ⟨rfl, rfl⟩; exact exc_k71_859m_empty c
  by_cases hhi19 : a = 1129 ∧ b = 1
  · rcases hhi19 with ⟨rfl, rfl⟩; exact exc_k71_1129p_empty c
  by_cases hhi20 : a = 1257 ∧ b = 1
  · rcases hhi20 with ⟨rfl, rfl⟩; exact exc_k71_1257p_empty c
  have hpa : a ^ 71 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 71 ha_hi (by decide)
  let j := (a - 149) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 149 = a := by omega
  have hp := allTree_sound checkK71_hi 10 0 k71_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK71_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 71 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · exact False.elim (hhi19 ⟨h, rfl⟩)
      · exact False.elim (hhi20 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi15 ⟨h, rfl⟩)
      · exact False.elim (hhi16 ⟨h, rfl⟩)
      · exact False.elim (hhi17 ⟨h, rfl⟩)
      · exact False.elim (hhi18 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 71` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyOne_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 71 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 147
  · exact unbounded_seventyOne_odd_step_3_to_147_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyOne_odd_step_149_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 72` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK72_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 137 then checkFixedKSignChunk a true 72 7 && ((a == 3 || a == 83) || checkFixedKSignChunk a false 72 7) else true

private lemma k72_lo_s0 : allTree checkK72_lo 4 0 = true := by decide
private lemma k72_lo_s1 : allTree checkK72_lo 4 16 = true := by decide
private lemma k72_lo_s2 : allTree checkK72_lo 4 32 = true := by decide
private lemma k72_lo_s3 : allTree checkK72_lo 4 48 = true := by decide
private lemma k72_lo_s4 : allTree checkK72_lo 4 64 = true := by decide
private lemma k72_lo_s5 : allTree checkK72_lo 4 80 = true := by decide
private lemma k72_lo_s6 : allTree checkK72_lo 4 96 = true := by decide
private lemma k72_lo_s7 : allTree checkK72_lo 4 112 = true := by decide
private lemma k72_lo_all_ok : allTree checkK72_lo 7 0 = true := by
  have q_4_0 := allTree_succ_intro k72_lo_s0 k72_lo_s1
  have q_4_2 := allTree_succ_intro k72_lo_s2 k72_lo_s3
  have q_4_4 := allTree_succ_intro k72_lo_s4 k72_lo_s5
  have q_4_6 := allTree_succ_intro k72_lo_s6 k72_lo_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0

private def chk_k72_3m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 296 then (if Nat.gcd x₀ 3 != 1 then true else directExactKChunk 3 false x₀ 72) else true
private lemma chk_k72_3m_s0 : allTree chk_k72_3m 5 0 = true := by decide
private lemma chk_k72_3m_s1 : allTree chk_k72_3m 5 32 = true := by decide
private lemma chk_k72_3m_s2 : allTree chk_k72_3m 5 64 = true := by decide
private lemma chk_k72_3m_s3 : allTree chk_k72_3m 5 96 = true := by decide
private lemma chk_k72_3m_s4 : allTree chk_k72_3m 5 128 = true := by decide
private lemma chk_k72_3m_s5 : allTree chk_k72_3m 5 160 = true := by decide
private lemma chk_k72_3m_s6 : allTree chk_k72_3m 5 192 = true := by decide
private lemma chk_k72_3m_s7 : allTree chk_k72_3m 5 224 = true := by decide
private lemma chk_k72_3m_all_ok : allTree chk_k72_3m 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k72_3m_s0 chk_k72_3m_s1
  have q_5_2 := allTree_succ_intro chk_k72_3m_s2 chk_k72_3m_s3
  have q_5_4 := allTree_succ_intro chk_k72_3m_s4 chk_k72_3m_s5
  have q_5_6 := allTree_succ_intro chk_k72_3m_s6 chk_k72_3m_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma exc_k72_3m_empty : SyrOddCycleAny 3 (-1) 72 → False := fun c =>
  checkExactK512_B_empty (a := 3) (K := 72) (B := 296) (dOdd := 8) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) chk_k72_3m_all_ok c

private lemma unbounded_seventyTwo_odd_step_3_to_137_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 137 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 72 → False := by
  have hpow : (137 : ℕ) ^ 72 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 3 ∧ b = (-1)
  · rcases hlo0 with ⟨rfl, rfl⟩; exact exc_k72_3m_empty c
  by_cases hlo1 : a = 83 ∧ b = (-1)
  · rcases hlo1 with ⟨rfl, rfl⟩; exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.eightyThree_x_pm_one_le_250_empty (-1) (Or.inr rfl) |>.1 72 (by decide) (by decide) c
  have hpa : a ^ 72 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 72) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK72_lo 7 0 k72_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK72_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 72 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp2
      rcases hp2 with hbad | hok
      · exfalso
        rcases hbad with h0 | h1
        · exact hlo0 ⟨h0, rfl⟩
        · exact hlo1 ⟨h1, rfl⟩
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK72_hi (j : ℕ) : Bool :=
  let a := 2 * j + 139
  if a ≤ 1501 then ((a == 181 || a == 237 || a == 345 || a == 391 || a == 465 || a == 527 || a == 603 || a == 939) || checkFixedKSign4096Fast a true 72) && ((a == 261 || a == 517 || a == 553 || a == 805) || checkFixedKSign4096Fast a false 72) else true

private lemma k72_hi_s0 : allTree checkK72_hi 5 0 = true := by decide
private lemma k72_hi_s1 : allTree checkK72_hi 5 32 = true := by decide
private lemma k72_hi_s2 : allTree checkK72_hi 5 64 = true := by decide
private lemma k72_hi_s3 : allTree checkK72_hi 5 96 = true := by decide
private lemma k72_hi_s4 : allTree checkK72_hi 5 128 = true := by decide
private lemma k72_hi_s5 : allTree checkK72_hi 5 160 = true := by decide
private lemma k72_hi_s6 : allTree checkK72_hi 5 192 = true := by decide
private lemma k72_hi_s7 : allTree checkK72_hi 5 224 = true := by decide
private lemma k72_hi_s8 : allTree checkK72_hi 5 256 = true := by decide
private lemma k72_hi_s9 : allTree checkK72_hi 5 288 = true := by decide
private lemma k72_hi_s10 : allTree checkK72_hi 5 320 = true := by decide
private lemma k72_hi_s11 : allTree checkK72_hi 5 352 = true := by decide
private lemma k72_hi_s12 : allTree checkK72_hi 5 384 = true := by decide
private lemma k72_hi_s13 : allTree checkK72_hi 5 416 = true := by decide
private lemma k72_hi_s14 : allTree checkK72_hi 5 448 = true := by decide
private lemma k72_hi_s15 : allTree checkK72_hi 5 480 = true := by decide
private lemma k72_hi_s16 : allTree checkK72_hi 5 512 = true := by decide
private lemma k72_hi_s17 : allTree checkK72_hi 5 544 = true := by decide
private lemma k72_hi_s18 : allTree checkK72_hi 5 576 = true := by decide
private lemma k72_hi_s19 : allTree checkK72_hi 5 608 = true := by decide
private lemma k72_hi_s20 : allTree checkK72_hi 5 640 = true := by decide
private lemma k72_hi_s21 : allTree checkK72_hi 5 672 = true := by decide
private lemma k72_hi_s22 : allTree checkK72_hi 5 704 = true := by decide
private lemma k72_hi_s23 : allTree checkK72_hi 5 736 = true := by decide
private lemma k72_hi_s24 : allTree checkK72_hi 5 768 = true := by decide
private lemma k72_hi_s25 : allTree checkK72_hi 5 800 = true := by decide
private lemma k72_hi_s26 : allTree checkK72_hi 5 832 = true := by decide
private lemma k72_hi_s27 : allTree checkK72_hi 5 864 = true := by decide
private lemma k72_hi_s28 : allTree checkK72_hi 5 896 = true := by decide
private lemma k72_hi_s29 : allTree checkK72_hi 5 928 = true := by decide
private lemma k72_hi_s30 : allTree checkK72_hi 5 960 = true := by decide
private lemma k72_hi_s31 : allTree checkK72_hi 5 992 = true := by decide
private lemma k72_hi_all_ok : allTree checkK72_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k72_hi_s0 k72_hi_s1
  have q_5_2 := allTree_succ_intro k72_hi_s2 k72_hi_s3
  have q_5_4 := allTree_succ_intro k72_hi_s4 k72_hi_s5
  have q_5_6 := allTree_succ_intro k72_hi_s6 k72_hi_s7
  have q_5_8 := allTree_succ_intro k72_hi_s8 k72_hi_s9
  have q_5_10 := allTree_succ_intro k72_hi_s10 k72_hi_s11
  have q_5_12 := allTree_succ_intro k72_hi_s12 k72_hi_s13
  have q_5_14 := allTree_succ_intro k72_hi_s14 k72_hi_s15
  have q_5_16 := allTree_succ_intro k72_hi_s16 k72_hi_s17
  have q_5_18 := allTree_succ_intro k72_hi_s18 k72_hi_s19
  have q_5_20 := allTree_succ_intro k72_hi_s20 k72_hi_s21
  have q_5_22 := allTree_succ_intro k72_hi_s22 k72_hi_s23
  have q_5_24 := allTree_succ_intro k72_hi_s24 k72_hi_s25
  have q_5_26 := allTree_succ_intro k72_hi_s26 k72_hi_s27
  have q_5_28 := allTree_succ_intro k72_hi_s28 k72_hi_s29
  have q_5_30 := allTree_succ_intro k72_hi_s30 k72_hi_s31
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_6_8 := allTree_succ_intro q_5_16 q_5_18
  have q_6_10 := allTree_succ_intro q_5_20 q_5_22
  have q_6_12 := allTree_succ_intro q_5_24 q_5_26
  have q_6_14 := allTree_succ_intro q_5_28 q_5_30
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  exact q_9_0

private def chk_k72_181p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 181 != 1 then true else directExactKChunk 181 true x₀ 72) else true
private lemma chk_k72_181p_all_ok : allTree chk_k72_181p 5 0 = true := by decide
private lemma exc_k72_181p_empty : SyrOddCycleAny 181 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 181) (K := 72) (B := 52) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 181 72 (by decide) (by decide)) (by decide) chk_k72_181p_all_ok c

private def chk_k72_237p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 42 then (if Nat.gcd x₀ 237 != 1 then true else directExactKChunk 237 true x₀ 72) else true
private lemma chk_k72_237p_all_ok : allTree chk_k72_237p 5 0 = true := by decide
private lemma exc_k72_237p_empty : SyrOddCycleAny 237 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 237) (K := 72) (B := 42) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 237 72 (by decide) (by decide)) (by decide) chk_k72_237p_all_ok c

private def chk_k72_261m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 44 then (if Nat.gcd x₀ 261 != 1 then true else directExactKChunk 261 false x₀ 72) else true
private lemma chk_k72_261m_all_ok : allTree chk_k72_261m 5 0 = true := by decide
private lemma exc_k72_261m_empty : SyrOddCycleAny 261 (-1) 72 → False := fun c =>
  checkExactK4096_B_empty (a := 261) (K := 72) (B := 44) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 261 72 (by decide) (by decide)) (by decide) chk_k72_261m_all_ok c

private def chk_k72_345p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 41 then (if Nat.gcd x₀ 345 != 1 then true else directExactKChunk 345 true x₀ 72) else true
private lemma chk_k72_345p_all_ok : allTree chk_k72_345p 5 0 = true := by decide
private lemma exc_k72_345p_empty : SyrOddCycleAny 345 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 345) (K := 72) (B := 41) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 345 72 (by decide) (by decide)) (by decide) chk_k72_345p_all_ok c

private def chk_k72_391p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 43 then (if Nat.gcd x₀ 391 != 1 then true else directExactKChunk 391 true x₀ 72) else true
private lemma chk_k72_391p_all_ok : allTree chk_k72_391p 5 0 = true := by decide
private lemma exc_k72_391p_empty : SyrOddCycleAny 391 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 391) (K := 72) (B := 43) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 391 72 (by decide) (by decide)) (by decide) chk_k72_391p_all_ok c

private def chk_k72_465p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 129 then (if Nat.gcd x₀ 465 != 1 then true else directExactKChunk 465 true x₀ 72) else true
private lemma chk_k72_465p_s0 : allTree chk_k72_465p 5 0 = true := by decide
private lemma chk_k72_465p_s1 : allTree chk_k72_465p 5 32 = true := by decide
private lemma chk_k72_465p_s2 : allTree chk_k72_465p 5 64 = true := by decide
private lemma chk_k72_465p_s3 : allTree chk_k72_465p 5 96 = true := by decide
private lemma chk_k72_465p_all_ok : allTree chk_k72_465p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k72_465p_s0 chk_k72_465p_s1
  have q_5_2 := allTree_succ_intro chk_k72_465p_s2 chk_k72_465p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k72_465p_empty : SyrOddCycleAny 465 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 465) (K := 72) (B := 129) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 465 72 (by decide) (by decide)) (by decide) chk_k72_465p_all_ok c

private def chk_k72_517m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 22 then (if Nat.gcd x₀ 517 != 1 then true else directExactKChunk 517 false x₀ 72) else true
private lemma chk_k72_517m_all_ok : allTree chk_k72_517m 4 0 = true := by decide
private lemma exc_k72_517m_empty : SyrOddCycleAny 517 (-1) 72 → False := fun c =>
  checkExactK4096_B_empty (a := 517) (K := 72) (B := 22) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 517 72 (by decide) (by decide)) (by decide) chk_k72_517m_all_ok c

private def chk_k72_553m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 107 then (if Nat.gcd x₀ 553 != 1 then true else directExactKChunk 553 false x₀ 72) else true
private lemma chk_k72_553m_s0 : allTree chk_k72_553m 5 0 = true := by decide
private lemma chk_k72_553m_s1 : allTree chk_k72_553m 5 32 = true := by decide
private lemma chk_k72_553m_all_ok : allTree chk_k72_553m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k72_553m_s0 chk_k72_553m_s1
  exact q_5_0
private lemma exc_k72_553m_empty : SyrOddCycleAny 553 (-1) 72 → False := fun c =>
  checkExactK4096_B_empty (a := 553) (K := 72) (B := 107) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 553 72 (by decide) (by decide)) (by decide) chk_k72_553m_all_ok c

private def chk_k72_603p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 25 then (if Nat.gcd x₀ 603 != 1 then true else directExactKChunk 603 true x₀ 72) else true
private lemma chk_k72_603p_all_ok : allTree chk_k72_603p 4 0 = true := by decide
private lemma exc_k72_603p_empty : SyrOddCycleAny 603 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 603) (K := 72) (B := 25) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 603 72 (by decide) (by decide)) (by decide) chk_k72_603p_all_ok c

private def chk_k72_805m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 27 then (if Nat.gcd x₀ 805 != 1 then true else directExactKChunk 805 false x₀ 72) else true
private lemma chk_k72_805m_all_ok : allTree chk_k72_805m 4 0 = true := by decide
private lemma exc_k72_805m_empty : SyrOddCycleAny 805 (-1) 72 → False := fun c =>
  checkExactK4096_B_empty (a := 805) (K := 72) (B := 27) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 805 72 (by decide) (by decide)) (by decide) chk_k72_805m_all_ok c

private def chk_k72_939p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 83 then (if Nat.gcd x₀ 939 != 1 then true else directExactKChunk 939 true x₀ 72) else true
private lemma chk_k72_939p_s0 : allTree chk_k72_939p 5 0 = true := by decide
private lemma chk_k72_939p_s1 : allTree chk_k72_939p 5 32 = true := by decide
private lemma chk_k72_939p_all_ok : allTree chk_k72_939p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k72_939p_s0 chk_k72_939p_s1
  exact q_5_0
private lemma exc_k72_939p_empty : SyrOddCycleAny 939 1 72 → False := fun c =>
  checkExactK4096_B_empty (a := 939) (K := 72) (B := 83) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 939 72 (by decide) (by decide)) (by decide) chk_k72_939p_all_ok c

private lemma unbounded_seventyTwo_odd_step_139_to_1501_complete :
    ∀ a : ℕ, 139 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 72 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 181 ∧ b = 1
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k72_181p_empty c
  by_cases hhi1 : a = 237 ∧ b = 1
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k72_237p_empty c
  by_cases hhi2 : a = 261 ∧ b = (-1)
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k72_261m_empty c
  by_cases hhi3 : a = 345 ∧ b = 1
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k72_345p_empty c
  by_cases hhi4 : a = 391 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k72_391p_empty c
  by_cases hhi5 : a = 465 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k72_465p_empty c
  by_cases hhi6 : a = 517 ∧ b = (-1)
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k72_517m_empty c
  by_cases hhi7 : a = 527 ∧ b = 1
  · rcases hhi7 with ⟨rfl, rfl⟩; exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.fiveHundredTwentySeven_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 72 (by decide) (by decide) c
  by_cases hhi8 : a = 553 ∧ b = (-1)
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k72_553m_empty c
  by_cases hhi9 : a = 603 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k72_603p_empty c
  by_cases hhi10 : a = 805 ∧ b = (-1)
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k72_805m_empty c
  by_cases hhi11 : a = 939 ∧ b = 1
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k72_939p_empty c
  have hpa : a ^ 72 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 72 ha_hi (by decide)
  let j := (a - 139) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 139 = a := by omega
  have hp := allTree_sound checkK72_hi 10 0 k72_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK72_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 72 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | hok
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 72` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyTwo_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 72 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 137
  · exact unbounded_seventyTwo_odd_step_3_to_137_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyTwo_odd_step_139_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 73` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK73_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 129 then checkFixedKSignChunk a true 73 7 && ((a == 25) || checkFixedKSignChunk a false 73 7) else true

private lemma k73_lo_s0 : allTree checkK73_lo 4 0 = true := by decide
private lemma k73_lo_s1 : allTree checkK73_lo 4 16 = true := by decide
private lemma k73_lo_s2 : allTree checkK73_lo 4 32 = true := by decide
private lemma k73_lo_s3 : allTree checkK73_lo 4 48 = true := by decide
private lemma k73_lo_all_ok : allTree checkK73_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k73_lo_s0 k73_lo_s1
  have q_4_2 := allTree_succ_intro k73_lo_s2 k73_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private lemma unbounded_seventyThree_odd_step_3_to_129_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 129 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 73 → False := by
  have hpow : (129 : ℕ) ^ 73 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 25 ∧ b = (-1)
  · rcases hlo0 with ⟨rfl, rfl⟩; exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) (-1) (Or.inr rfl) |>.1 73 (by decide) (by decide) c
  have hpa : a ^ 73 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 73) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK73_lo 6 0 k73_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK73_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 73 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp2
      rcases hp2 with hbad | hok
      · exfalso
        exact hlo0 ⟨hbad, rfl⟩
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK73_hi (j : ℕ) : Bool :=
  let a := 2 * j + 131
  if a ≤ 1501 then ((a == 149 || a == 235 || a == 271 || a == 643 || a == 1455) || checkFixedKSign4096Fast a true 73) && ((a == 133 || a == 167 || a == 563 || a == 625 || a == 631 || a == 637 || a == 785 || a == 831 || a == 855 || a == 1483) || checkFixedKSign4096Fast a false 73) else true

private lemma k73_hi_s0 : allTree checkK73_hi 5 0 = true := by decide
private lemma k73_hi_s1 : allTree checkK73_hi 5 32 = true := by decide
private lemma k73_hi_s2 : allTree checkK73_hi 5 64 = true := by decide
private lemma k73_hi_s3 : allTree checkK73_hi 5 96 = true := by decide
private lemma k73_hi_s4 : allTree checkK73_hi 5 128 = true := by decide
private lemma k73_hi_s5 : allTree checkK73_hi 5 160 = true := by decide
private lemma k73_hi_s6 : allTree checkK73_hi 5 192 = true := by decide
private lemma k73_hi_s7 : allTree checkK73_hi 5 224 = true := by decide
private lemma k73_hi_s8 : allTree checkK73_hi 5 256 = true := by decide
private lemma k73_hi_s9 : allTree checkK73_hi 5 288 = true := by decide
private lemma k73_hi_s10 : allTree checkK73_hi 5 320 = true := by decide
private lemma k73_hi_s11 : allTree checkK73_hi 5 352 = true := by decide
private lemma k73_hi_s12 : allTree checkK73_hi 5 384 = true := by decide
private lemma k73_hi_s13 : allTree checkK73_hi 5 416 = true := by decide
private lemma k73_hi_s14 : allTree checkK73_hi 5 448 = true := by decide
private lemma k73_hi_s15 : allTree checkK73_hi 5 480 = true := by decide
private lemma k73_hi_s16 : allTree checkK73_hi 5 512 = true := by decide
private lemma k73_hi_s17 : allTree checkK73_hi 5 544 = true := by decide
private lemma k73_hi_s18 : allTree checkK73_hi 5 576 = true := by decide
private lemma k73_hi_s19 : allTree checkK73_hi 5 608 = true := by decide
private lemma k73_hi_s20 : allTree checkK73_hi 5 640 = true := by decide
private lemma k73_hi_s21 : allTree checkK73_hi 5 672 = true := by decide
private lemma k73_hi_s22 : allTree checkK73_hi 5 704 = true := by decide
private lemma k73_hi_s23 : allTree checkK73_hi 5 736 = true := by decide
private lemma k73_hi_s24 : allTree checkK73_hi 5 768 = true := by decide
private lemma k73_hi_s25 : allTree checkK73_hi 5 800 = true := by decide
private lemma k73_hi_s26 : allTree checkK73_hi 5 832 = true := by decide
private lemma k73_hi_s27 : allTree checkK73_hi 5 864 = true := by decide
private lemma k73_hi_s28 : allTree checkK73_hi 5 896 = true := by decide
private lemma k73_hi_s29 : allTree checkK73_hi 5 928 = true := by decide
private lemma k73_hi_s30 : allTree checkK73_hi 5 960 = true := by decide
private lemma k73_hi_s31 : allTree checkK73_hi 5 992 = true := by decide
private lemma k73_hi_all_ok : allTree checkK73_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k73_hi_s0 k73_hi_s1
  have q_5_2 := allTree_succ_intro k73_hi_s2 k73_hi_s3
  have q_5_4 := allTree_succ_intro k73_hi_s4 k73_hi_s5
  have q_5_6 := allTree_succ_intro k73_hi_s6 k73_hi_s7
  have q_5_8 := allTree_succ_intro k73_hi_s8 k73_hi_s9
  have q_5_10 := allTree_succ_intro k73_hi_s10 k73_hi_s11
  have q_5_12 := allTree_succ_intro k73_hi_s12 k73_hi_s13
  have q_5_14 := allTree_succ_intro k73_hi_s14 k73_hi_s15
  have q_5_16 := allTree_succ_intro k73_hi_s16 k73_hi_s17
  have q_5_18 := allTree_succ_intro k73_hi_s18 k73_hi_s19
  have q_5_20 := allTree_succ_intro k73_hi_s20 k73_hi_s21
  have q_5_22 := allTree_succ_intro k73_hi_s22 k73_hi_s23
  have q_5_24 := allTree_succ_intro k73_hi_s24 k73_hi_s25
  have q_5_26 := allTree_succ_intro k73_hi_s26 k73_hi_s27
  have q_5_28 := allTree_succ_intro k73_hi_s28 k73_hi_s29
  have q_5_30 := allTree_succ_intro k73_hi_s30 k73_hi_s31
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_6_8 := allTree_succ_intro q_5_16 q_5_18
  have q_6_10 := allTree_succ_intro q_5_20 q_5_22
  have q_6_12 := allTree_succ_intro q_5_24 q_5_26
  have q_6_14 := allTree_succ_intro q_5_28 q_5_30
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  exact q_9_0

private def chk_k73_133m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 23 then (if Nat.gcd x₀ 133 != 1 then true else directExactKChunk 133 false x₀ 73) else true
private lemma chk_k73_133m_all_ok : allTree chk_k73_133m 4 0 = true := by decide
private lemma exc_k73_133m_empty : SyrOddCycleAny 133 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 133) (K := 73) (B := 23) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 133 73 (by decide) (by decide)) (by decide) chk_k73_133m_all_ok c

private def chk_k73_167m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 61 then (if Nat.gcd x₀ 167 != 1 then true else directExactKChunk 167 false x₀ 73) else true
private lemma chk_k73_167m_all_ok : allTree chk_k73_167m 5 0 = true := by decide
private lemma exc_k73_167m_empty : SyrOddCycleAny 167 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 167) (K := 73) (B := 61) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 167 73 (by decide) (by decide)) (by decide) chk_k73_167m_all_ok c

private def chk_k73_235p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 32 then (if Nat.gcd x₀ 235 != 1 then true else directExactKChunk 235 true x₀ 73) else true
private lemma chk_k73_235p_all_ok : allTree chk_k73_235p 4 0 = true := by decide
private lemma exc_k73_235p_empty : SyrOddCycleAny 235 1 73 → False := fun c =>
  checkExactK4096_B_empty (a := 235) (K := 73) (B := 32) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 235 73 (by decide) (by decide)) (by decide) chk_k73_235p_all_ok c

private def chk_k73_271p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 125 then (if Nat.gcd x₀ 271 != 1 then true else directExactKChunk 271 true x₀ 73) else true
private lemma chk_k73_271p_s0 : allTree chk_k73_271p 5 0 = true := by decide
private lemma chk_k73_271p_s1 : allTree chk_k73_271p 5 32 = true := by decide
private lemma chk_k73_271p_all_ok : allTree chk_k73_271p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k73_271p_s0 chk_k73_271p_s1
  exact q_5_0
private lemma exc_k73_271p_empty : SyrOddCycleAny 271 1 73 → False := fun c =>
  checkExactK4096_B_empty (a := 271) (K := 73) (B := 125) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 271 73 (by decide) (by decide)) (by decide) chk_k73_271p_all_ok c

private def chk_k73_625m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 57 then (if Nat.gcd x₀ 625 != 1 then true else directExactKChunk 625 false x₀ 73) else true
private lemma chk_k73_625m_all_ok : allTree chk_k73_625m 5 0 = true := by decide
private lemma exc_k73_625m_empty : SyrOddCycleAny 625 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 625) (K := 73) (B := 57) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 625 73 (by decide) (by decide)) (by decide) chk_k73_625m_all_ok c

private def chk_k73_631m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 631 != 1 then true else directExactKChunk 631 false x₀ 73) else true
private lemma chk_k73_631m_all_ok : allTree chk_k73_631m 4 0 = true := by decide
private lemma exc_k73_631m_empty : SyrOddCycleAny 631 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 631) (K := 73) (B := 19) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 631 73 (by decide) (by decide)) (by decide) chk_k73_631m_all_ok c

private def chk_k73_637m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 28 then (if Nat.gcd x₀ 637 != 1 then true else directExactKChunk 637 false x₀ 73) else true
private lemma chk_k73_637m_all_ok : allTree chk_k73_637m 4 0 = true := by decide
private lemma exc_k73_637m_empty : SyrOddCycleAny 637 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 637) (K := 73) (B := 28) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 637 73 (by decide) (by decide)) (by decide) chk_k73_637m_all_ok c

private def chk_k73_643p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 25 then (if Nat.gcd x₀ 643 != 1 then true else directExactKChunk 643 true x₀ 73) else true
private lemma chk_k73_643p_all_ok : allTree chk_k73_643p 4 0 = true := by decide
private lemma exc_k73_643p_empty : SyrOddCycleAny 643 1 73 → False := fun c =>
  checkExactK4096_B_empty (a := 643) (K := 73) (B := 25) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 643 73 (by decide) (by decide)) (by decide) chk_k73_643p_all_ok c

private def chk_k73_785m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 785 != 1 then true else directExactKChunk 785 false x₀ 73) else true
private lemma chk_k73_785m_all_ok : allTree chk_k73_785m 4 0 = true := by decide
private lemma exc_k73_785m_empty : SyrOddCycleAny 785 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 785) (K := 73) (B := 17) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 785 73 (by decide) (by decide)) (by decide) chk_k73_785m_all_ok c

private def chk_k73_831m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 24 then (if Nat.gcd x₀ 831 != 1 then true else directExactKChunk 831 false x₀ 73) else true
private lemma chk_k73_831m_all_ok : allTree chk_k73_831m 4 0 = true := by decide
private lemma exc_k73_831m_empty : SyrOddCycleAny 831 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 831) (K := 73) (B := 24) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 831 73 (by decide) (by decide)) (by decide) chk_k73_831m_all_ok c

private def chk_k73_855m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 31 then (if Nat.gcd x₀ 855 != 1 then true else directExactKChunk 855 false x₀ 73) else true
private lemma chk_k73_855m_all_ok : allTree chk_k73_855m 4 0 = true := by decide
private lemma exc_k73_855m_empty : SyrOddCycleAny 855 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 855) (K := 73) (B := 31) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 855 73 (by decide) (by decide)) (by decide) chk_k73_855m_all_ok c

private def chk_k73_1455p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 22 then (if Nat.gcd x₀ 1455 != 1 then true else directExactKChunk 1455 true x₀ 73) else true
private lemma chk_k73_1455p_all_ok : allTree chk_k73_1455p 4 0 = true := by decide
private lemma exc_k73_1455p_empty : SyrOddCycleAny 1455 1 73 → False := fun c =>
  checkExactK4096_B_empty (a := 1455) (K := 73) (B := 22) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1455 73 (by decide) (by decide)) (by decide) chk_k73_1455p_all_ok c

private def chk_k73_1483m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 18 then (if Nat.gcd x₀ 1483 != 1 then true else directExactKChunk 1483 false x₀ 73) else true
private lemma chk_k73_1483m_all_ok : allTree chk_k73_1483m 4 0 = true := by decide
private lemma exc_k73_1483m_empty : SyrOddCycleAny 1483 (-1) 73 → False := fun c =>
  checkExactK4096_B_empty (a := 1483) (K := 73) (B := 18) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1483 73 (by decide) (by decide)) (by decide) chk_k73_1483m_all_ok c

private lemma unbounded_seventyThree_odd_step_131_to_1501_complete :
    ∀ a : ℕ, 131 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 73 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 133 ∧ b = (-1)
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k73_133m_empty c
  by_cases hhi1 : a = 149 ∧ b = 1
  · rcases hhi1 with ⟨rfl, rfl⟩; exact UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.oneHundredFortyNine_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 73 (by decide) (by decide) c
  by_cases hhi2 : a = 167 ∧ b = (-1)
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k73_167m_empty c
  by_cases hhi3 : a = 235 ∧ b = 1
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k73_235p_empty c
  by_cases hhi4 : a = 271 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k73_271p_empty c
  by_cases hhi5 : a = 563 ∧ b = (-1)
  · rcases hhi5 with ⟨rfl, rfl⟩; exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.fiveHundredSixtyThree_x_pm_one_le_250_empty (-1) (Or.inr rfl) |>.1 73 (by decide) (by decide) c
  by_cases hhi6 : a = 625 ∧ b = (-1)
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k73_625m_empty c
  by_cases hhi7 : a = 631 ∧ b = (-1)
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k73_631m_empty c
  by_cases hhi8 : a = 637 ∧ b = (-1)
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k73_637m_empty c
  by_cases hhi9 : a = 643 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k73_643p_empty c
  by_cases hhi10 : a = 785 ∧ b = (-1)
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k73_785m_empty c
  by_cases hhi11 : a = 831 ∧ b = (-1)
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k73_831m_empty c
  by_cases hhi12 : a = 855 ∧ b = (-1)
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k73_855m_empty c
  by_cases hhi13 : a = 1455 ∧ b = 1
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k73_1455p_empty c
  by_cases hhi14 : a = 1483 ∧ b = (-1)
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k73_1483m_empty c
  have hpa : a ^ 73 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 73 ha_hi (by decide)
  let j := (a - 131) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 131 = a := by omega
  have hp := allTree_sound checkK73_hi 10 0 k73_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK73_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 73 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | hok
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 73` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyThree_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 73 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 129
  · exact unbounded_seventyThree_odd_step_3_to_129_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyThree_odd_step_131_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 74` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK74_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 121 then ((a == 11) || checkFixedKSignChunk a true 74 7) && checkFixedKSignChunk a false 74 7 else true

private lemma k74_lo_s0 : allTree checkK74_lo 4 0 = true := by decide
private lemma k74_lo_s1 : allTree checkK74_lo 4 16 = true := by decide
private lemma k74_lo_s2 : allTree checkK74_lo 4 32 = true := by decide
private lemma k74_lo_s3 : allTree checkK74_lo 4 48 = true := by decide
private lemma k74_lo_all_ok : allTree checkK74_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k74_lo_s0 k74_lo_s1
  have q_4_2 := allTree_succ_intro k74_lo_s2 k74_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private lemma unbounded_seventyFour_odd_step_3_to_121_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 121 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 74 → False := by
  have hpow : (121 : ℕ) ^ 74 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 11 ∧ b = 1
  · rcases hlo0 with ⟨rfl, rfl⟩; exact eleven_x_pm_one_le_100_complete.1 74 (by decide) (by decide) c
  have hpa : a ^ 74 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 74) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK74_lo 6 0 k74_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK74_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 74 7 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hp1
      rcases hp1 with hbad | hok
      · exfalso
        exact hlo0 ⟨hbad, rfl⟩
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK74_hi (j : ℕ) : Bool :=
  let a := 2 * j + 123
  if a ≤ 1501 then ((a == 181 || a == 303 || a == 339 || a == 475 || a == 557 || a == 857 || a == 959 || a == 1369) || checkFixedKSign4096Fast a true 74) && ((a == 197 || a == 383 || a == 691 || a == 1005 || a == 1235) || checkFixedKSign4096Fast a false 74) else true

private lemma k74_hi_s0 : allTree checkK74_hi 5 0 = true := by decide
private lemma k74_hi_s1 : allTree checkK74_hi 5 32 = true := by decide
private lemma k74_hi_s2 : allTree checkK74_hi 5 64 = true := by decide
private lemma k74_hi_s3 : allTree checkK74_hi 5 96 = true := by decide
private lemma k74_hi_s4 : allTree checkK74_hi 5 128 = true := by decide
private lemma k74_hi_s5 : allTree checkK74_hi 5 160 = true := by decide
private lemma k74_hi_s6 : allTree checkK74_hi 5 192 = true := by decide
private lemma k74_hi_s7 : allTree checkK74_hi 5 224 = true := by decide
private lemma k74_hi_s8 : allTree checkK74_hi 5 256 = true := by decide
private lemma k74_hi_s9 : allTree checkK74_hi 5 288 = true := by decide
private lemma k74_hi_s10 : allTree checkK74_hi 5 320 = true := by decide
private lemma k74_hi_s11 : allTree checkK74_hi 5 352 = true := by decide
private lemma k74_hi_s12 : allTree checkK74_hi 5 384 = true := by decide
private lemma k74_hi_s13 : allTree checkK74_hi 5 416 = true := by decide
private lemma k74_hi_s14 : allTree checkK74_hi 5 448 = true := by decide
private lemma k74_hi_s15 : allTree checkK74_hi 5 480 = true := by decide
private lemma k74_hi_s16 : allTree checkK74_hi 5 512 = true := by decide
private lemma k74_hi_s17 : allTree checkK74_hi 5 544 = true := by decide
private lemma k74_hi_s18 : allTree checkK74_hi 5 576 = true := by decide
private lemma k74_hi_s19 : allTree checkK74_hi 5 608 = true := by decide
private lemma k74_hi_s20 : allTree checkK74_hi 5 640 = true := by decide
private lemma k74_hi_s21 : allTree checkK74_hi 5 672 = true := by decide
private lemma k74_hi_s22 : allTree checkK74_hi 5 704 = true := by decide
private lemma k74_hi_s23 : allTree checkK74_hi 5 736 = true := by decide
private lemma k74_hi_s24 : allTree checkK74_hi 5 768 = true := by decide
private lemma k74_hi_s25 : allTree checkK74_hi 5 800 = true := by decide
private lemma k74_hi_s26 : allTree checkK74_hi 5 832 = true := by decide
private lemma k74_hi_s27 : allTree checkK74_hi 5 864 = true := by decide
private lemma k74_hi_s28 : allTree checkK74_hi 5 896 = true := by decide
private lemma k74_hi_s29 : allTree checkK74_hi 5 928 = true := by decide
private lemma k74_hi_s30 : allTree checkK74_hi 5 960 = true := by decide
private lemma k74_hi_s31 : allTree checkK74_hi 5 992 = true := by decide
private lemma k74_hi_all_ok : allTree checkK74_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k74_hi_s0 k74_hi_s1
  have q_5_2 := allTree_succ_intro k74_hi_s2 k74_hi_s3
  have q_5_4 := allTree_succ_intro k74_hi_s4 k74_hi_s5
  have q_5_6 := allTree_succ_intro k74_hi_s6 k74_hi_s7
  have q_5_8 := allTree_succ_intro k74_hi_s8 k74_hi_s9
  have q_5_10 := allTree_succ_intro k74_hi_s10 k74_hi_s11
  have q_5_12 := allTree_succ_intro k74_hi_s12 k74_hi_s13
  have q_5_14 := allTree_succ_intro k74_hi_s14 k74_hi_s15
  have q_5_16 := allTree_succ_intro k74_hi_s16 k74_hi_s17
  have q_5_18 := allTree_succ_intro k74_hi_s18 k74_hi_s19
  have q_5_20 := allTree_succ_intro k74_hi_s20 k74_hi_s21
  have q_5_22 := allTree_succ_intro k74_hi_s22 k74_hi_s23
  have q_5_24 := allTree_succ_intro k74_hi_s24 k74_hi_s25
  have q_5_26 := allTree_succ_intro k74_hi_s26 k74_hi_s27
  have q_5_28 := allTree_succ_intro k74_hi_s28 k74_hi_s29
  have q_5_30 := allTree_succ_intro k74_hi_s30 k74_hi_s31
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_6_8 := allTree_succ_intro q_5_16 q_5_18
  have q_6_10 := allTree_succ_intro q_5_20 q_5_22
  have q_6_12 := allTree_succ_intro q_5_24 q_5_26
  have q_6_14 := allTree_succ_intro q_5_28 q_5_30
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  exact q_9_0

private def chk_k74_181p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 181 != 1 then true else directExactKChunk 181 true x₀ 74) else true
private lemma chk_k74_181p_all_ok : allTree chk_k74_181p 5 0 = true := by decide
private lemma exc_k74_181p_empty : SyrOddCycleAny 181 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 181) (K := 74) (B := 52) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 181 74 (by decide) (by decide)) (by decide) chk_k74_181p_all_ok c

private def chk_k74_197m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 18 then (if Nat.gcd x₀ 197 != 1 then true else directExactKChunk 197 false x₀ 74) else true
private lemma chk_k74_197m_all_ok : allTree chk_k74_197m 4 0 = true := by decide
private lemma exc_k74_197m_empty : SyrOddCycleAny 197 (-1) 74 → False := fun c =>
  checkExactK4096_B_empty (a := 197) (K := 74) (B := 18) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 197 74 (by decide) (by decide)) (by decide) chk_k74_197m_all_ok c

private def chk_k74_303p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 69 then (if Nat.gcd x₀ 303 != 1 then true else directExactKChunk 303 true x₀ 74) else true
private lemma chk_k74_303p_s0 : allTree chk_k74_303p 5 0 = true := by decide
private lemma chk_k74_303p_s1 : allTree chk_k74_303p 5 32 = true := by decide
private lemma chk_k74_303p_all_ok : allTree chk_k74_303p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k74_303p_s0 chk_k74_303p_s1
  exact q_5_0
private lemma exc_k74_303p_empty : SyrOddCycleAny 303 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 303) (K := 74) (B := 69) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 303 74 (by decide) (by decide)) (by decide) chk_k74_303p_all_ok c

private def chk_k74_339p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 339 != 1 then true else directExactKChunk 339 true x₀ 74) else true
private lemma chk_k74_339p_all_ok : allTree chk_k74_339p 4 0 = true := by decide
private lemma exc_k74_339p_empty : SyrOddCycleAny 339 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 339) (K := 74) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 339 74 (by decide) (by decide)) (by decide) chk_k74_339p_all_ok c

private def chk_k74_383m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 32 then (if Nat.gcd x₀ 383 != 1 then true else directExactKChunk 383 false x₀ 74) else true
private lemma chk_k74_383m_all_ok : allTree chk_k74_383m 4 0 = true := by decide
private lemma exc_k74_383m_empty : SyrOddCycleAny 383 (-1) 74 → False := fun c =>
  checkExactK4096_B_empty (a := 383) (K := 74) (B := 32) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 383 74 (by decide) (by decide)) (by decide) chk_k74_383m_all_ok c

private def chk_k74_475p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 29 then (if Nat.gcd x₀ 475 != 1 then true else directExactKChunk 475 true x₀ 74) else true
private lemma chk_k74_475p_all_ok : allTree chk_k74_475p 4 0 = true := by decide
private lemma exc_k74_475p_empty : SyrOddCycleAny 475 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 475) (K := 74) (B := 29) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 475 74 (by decide) (by decide)) (by decide) chk_k74_475p_all_ok c

private def chk_k74_557p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 557 != 1 then true else directExactKChunk 557 true x₀ 74) else true
private lemma chk_k74_557p_all_ok : allTree chk_k74_557p 4 0 = true := by decide
private lemma exc_k74_557p_empty : SyrOddCycleAny 557 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 557) (K := 74) (B := 30) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 557 74 (by decide) (by decide)) (by decide) chk_k74_557p_all_ok c

private def chk_k74_691m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then (if Nat.gcd x₀ 691 != 1 then true else directExactKChunk 691 false x₀ 74) else true
private lemma chk_k74_691m_all_ok : allTree chk_k74_691m 4 0 = true := by decide
private lemma exc_k74_691m_empty : SyrOddCycleAny 691 (-1) 74 → False := fun c =>
  checkExactK4096_B_empty (a := 691) (K := 74) (B := 20) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 691 74 (by decide) (by decide)) (by decide) chk_k74_691m_all_ok c

private def chk_k74_857p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 857 != 1 then true else directExactKChunk 857 true x₀ 74) else true
private lemma chk_k74_857p_all_ok : allTree chk_k74_857p 4 0 = true := by decide
private lemma exc_k74_857p_empty : SyrOddCycleAny 857 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 857) (K := 74) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 857 74 (by decide) (by decide)) (by decide) chk_k74_857p_all_ok c

private def chk_k74_959p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 82 then (if Nat.gcd x₀ 959 != 1 then true else directExactKChunk 959 true x₀ 74) else true
private lemma chk_k74_959p_s0 : allTree chk_k74_959p 5 0 = true := by decide
private lemma chk_k74_959p_s1 : allTree chk_k74_959p 5 32 = true := by decide
private lemma chk_k74_959p_all_ok : allTree chk_k74_959p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k74_959p_s0 chk_k74_959p_s1
  exact q_5_0
private lemma exc_k74_959p_empty : SyrOddCycleAny 959 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 959) (K := 74) (B := 82) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 959 74 (by decide) (by decide)) (by decide) chk_k74_959p_all_ok c

private def chk_k74_1005m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 211 then (if Nat.gcd x₀ 1005 != 1 then true else directExactKChunk 1005 false x₀ 74) else true
private lemma chk_k74_1005m_s0 : allTree chk_k74_1005m 5 0 = true := by decide
private lemma chk_k74_1005m_s1 : allTree chk_k74_1005m 5 32 = true := by decide
private lemma chk_k74_1005m_s2 : allTree chk_k74_1005m 5 64 = true := by decide
private lemma chk_k74_1005m_s3 : allTree chk_k74_1005m 5 96 = true := by decide
private lemma chk_k74_1005m_all_ok : allTree chk_k74_1005m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k74_1005m_s0 chk_k74_1005m_s1
  have q_5_2 := allTree_succ_intro chk_k74_1005m_s2 chk_k74_1005m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k74_1005m_empty : SyrOddCycleAny 1005 (-1) 74 → False := fun c =>
  checkExactK4096_B_empty (a := 1005) (K := 74) (B := 211) (dOdd := 7) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1005 74 (by decide) (by decide)) (by decide) chk_k74_1005m_all_ok c

private def chk_k74_1235m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 47 then (if Nat.gcd x₀ 1235 != 1 then true else directExactKChunk 1235 false x₀ 74) else true
private lemma chk_k74_1235m_all_ok : allTree chk_k74_1235m 5 0 = true := by decide
private lemma exc_k74_1235m_empty : SyrOddCycleAny 1235 (-1) 74 → False := fun c =>
  checkExactK4096_B_empty (a := 1235) (K := 74) (B := 47) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1235 74 (by decide) (by decide)) (by decide) chk_k74_1235m_all_ok c

private def chk_k74_1369p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 87 then (if Nat.gcd x₀ 1369 != 1 then true else directExactKChunk 1369 true x₀ 74) else true
private lemma chk_k74_1369p_s0 : allTree chk_k74_1369p 5 0 = true := by decide
private lemma chk_k74_1369p_s1 : allTree chk_k74_1369p 5 32 = true := by decide
private lemma chk_k74_1369p_all_ok : allTree chk_k74_1369p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k74_1369p_s0 chk_k74_1369p_s1
  exact q_5_0
private lemma exc_k74_1369p_empty : SyrOddCycleAny 1369 1 74 → False := fun c =>
  checkExactK4096_B_empty (a := 1369) (K := 74) (B := 87) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1369 74 (by decide) (by decide)) (by decide) chk_k74_1369p_all_ok c

private lemma unbounded_seventyFour_odd_step_123_to_1501_complete :
    ∀ a : ℕ, 123 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 74 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 181 ∧ b = 1
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k74_181p_empty c
  by_cases hhi1 : a = 197 ∧ b = (-1)
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k74_197m_empty c
  by_cases hhi2 : a = 303 ∧ b = 1
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k74_303p_empty c
  by_cases hhi3 : a = 339 ∧ b = 1
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k74_339p_empty c
  by_cases hhi4 : a = 383 ∧ b = (-1)
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k74_383m_empty c
  by_cases hhi5 : a = 475 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k74_475p_empty c
  by_cases hhi6 : a = 557 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k74_557p_empty c
  by_cases hhi7 : a = 691 ∧ b = (-1)
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k74_691m_empty c
  by_cases hhi8 : a = 857 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k74_857p_empty c
  by_cases hhi9 : a = 959 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k74_959p_empty c
  by_cases hhi10 : a = 1005 ∧ b = (-1)
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k74_1005m_empty c
  by_cases hhi11 : a = 1235 ∧ b = (-1)
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k74_1235m_empty c
  by_cases hhi12 : a = 1369 ∧ b = 1
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k74_1369p_empty c
  have hpa : a ^ 74 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 74 ha_hi (by decide)
  let j := (a - 123) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 123 = a := by omega
  have hp := allTree_sound checkK74_hi 10 0 k74_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK74_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 74 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | hok
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 74` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyFour_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 74 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 121
  · exact unbounded_seventyFour_odd_step_3_to_121_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyFour_odd_step_123_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 75` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK75_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 113 then ((a == 3) || checkFixedKSignChunk a true 75 7) && ((a == 15) || checkFixedKSignChunk a false 75 7) else true

private lemma k75_lo_s0 : allTree checkK75_lo 4 0 = true := by decide
private lemma k75_lo_s1 : allTree checkK75_lo 4 16 = true := by decide
private lemma k75_lo_s2 : allTree checkK75_lo 4 32 = true := by decide
private lemma k75_lo_s3 : allTree checkK75_lo 4 48 = true := by decide
private lemma k75_lo_all_ok : allTree checkK75_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k75_lo_s0 k75_lo_s1
  have q_4_2 := allTree_succ_intro k75_lo_s2 k75_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private def chk_k75_3p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 283 then (if Nat.gcd x₀ 3 != 1 then true else directExactKChunk 3 true x₀ 75) else true
private lemma chk_k75_3p_s0 : allTree chk_k75_3p 5 0 = true := by decide
private lemma chk_k75_3p_s1 : allTree chk_k75_3p 5 32 = true := by decide
private lemma chk_k75_3p_s2 : allTree chk_k75_3p 5 64 = true := by decide
private lemma chk_k75_3p_s3 : allTree chk_k75_3p 5 96 = true := by decide
private lemma chk_k75_3p_s4 : allTree chk_k75_3p 5 128 = true := by decide
private lemma chk_k75_3p_s5 : allTree chk_k75_3p 5 160 = true := by decide
private lemma chk_k75_3p_s6 : allTree chk_k75_3p 5 192 = true := by decide
private lemma chk_k75_3p_s7 : allTree chk_k75_3p 5 224 = true := by decide
private lemma chk_k75_3p_all_ok : allTree chk_k75_3p 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k75_3p_s0 chk_k75_3p_s1
  have q_5_2 := allTree_succ_intro chk_k75_3p_s2 chk_k75_3p_s3
  have q_5_4 := allTree_succ_intro chk_k75_3p_s4 chk_k75_3p_s5
  have q_5_6 := allTree_succ_intro chk_k75_3p_s6 chk_k75_3p_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma exc_k75_3p_empty : SyrOddCycleAny 3 1 75 → False := fun c =>
  checkExactK512_B_empty (a := 3) (K := 75) (B := 283) (dOdd := 8) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) chk_k75_3p_all_ok c

private lemma unbounded_seventyFive_odd_step_3_to_113_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 113 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 75 → False := by
  have hpow : (113 : ℕ) ^ 75 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 3 ∧ b = 1
  · rcases hlo0 with ⟨rfl, rfl⟩; exact exc_k75_3p_empty c
  by_cases hlo1 : a = 15 ∧ b = (-1)
  · rcases hlo1 with ⟨rfl, rfl⟩; exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_seventyFive_odd_step_5_to_31_complete 15 (by decide) (by decide) (by decide) (-1) (Or.inr rfl) c
  have hpa : a ^ 75 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 75) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK75_lo 6 0 k75_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK75_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 75 7 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hp1
      rcases hp1 with hbad | hok
      · exfalso
        exact hlo0 ⟨hbad, rfl⟩
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp2
      rcases hp2 with hbad | hok
      · exfalso
        exact hlo1 ⟨hbad, rfl⟩
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK75_hi (j : ℕ) : Bool :=
  let a := 2 * j + 115
  if a ≤ 1501 then ((a == 143 || a == 147 || a == 227 || a == 357 || a == 701 || a == 741 || a == 925 || a == 951) || checkFixedKSign4096Fast a true 75) && ((a == 187 || a == 207 || a == 249) || checkFixedKSign4096Fast a false 75) else true

private lemma k75_hi_s0 : allTree checkK75_hi 5 0 = true := by decide
private lemma k75_hi_s1 : allTree checkK75_hi 5 32 = true := by decide
private lemma k75_hi_s2 : allTree checkK75_hi 5 64 = true := by decide
private lemma k75_hi_s3 : allTree checkK75_hi 5 96 = true := by decide
private lemma k75_hi_s4 : allTree checkK75_hi 5 128 = true := by decide
private lemma k75_hi_s5 : allTree checkK75_hi 5 160 = true := by decide
private lemma k75_hi_s6 : allTree checkK75_hi 5 192 = true := by decide
private lemma k75_hi_s7 : allTree checkK75_hi 5 224 = true := by decide
private lemma k75_hi_s8 : allTree checkK75_hi 5 256 = true := by decide
private lemma k75_hi_s9 : allTree checkK75_hi 5 288 = true := by decide
private lemma k75_hi_s10 : allTree checkK75_hi 5 320 = true := by decide
private lemma k75_hi_s11 : allTree checkK75_hi 5 352 = true := by decide
private lemma k75_hi_s12 : allTree checkK75_hi 5 384 = true := by decide
private lemma k75_hi_s13 : allTree checkK75_hi 5 416 = true := by decide
private lemma k75_hi_s14 : allTree checkK75_hi 5 448 = true := by decide
private lemma k75_hi_s15 : allTree checkK75_hi 5 480 = true := by decide
private lemma k75_hi_s16 : allTree checkK75_hi 5 512 = true := by decide
private lemma k75_hi_s17 : allTree checkK75_hi 5 544 = true := by decide
private lemma k75_hi_s18 : allTree checkK75_hi 5 576 = true := by decide
private lemma k75_hi_s19 : allTree checkK75_hi 5 608 = true := by decide
private lemma k75_hi_s20 : allTree checkK75_hi 5 640 = true := by decide
private lemma k75_hi_s21 : allTree checkK75_hi 5 672 = true := by decide
private lemma k75_hi_s22 : allTree checkK75_hi 5 704 = true := by decide
private lemma k75_hi_s23 : allTree checkK75_hi 5 736 = true := by decide
private lemma k75_hi_s24 : allTree checkK75_hi 5 768 = true := by decide
private lemma k75_hi_s25 : allTree checkK75_hi 5 800 = true := by decide
private lemma k75_hi_s26 : allTree checkK75_hi 5 832 = true := by decide
private lemma k75_hi_s27 : allTree checkK75_hi 5 864 = true := by decide
private lemma k75_hi_s28 : allTree checkK75_hi 5 896 = true := by decide
private lemma k75_hi_s29 : allTree checkK75_hi 5 928 = true := by decide
private lemma k75_hi_s30 : allTree checkK75_hi 5 960 = true := by decide
private lemma k75_hi_s31 : allTree checkK75_hi 5 992 = true := by decide
private lemma k75_hi_all_ok : allTree checkK75_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k75_hi_s0 k75_hi_s1
  have q_5_2 := allTree_succ_intro k75_hi_s2 k75_hi_s3
  have q_5_4 := allTree_succ_intro k75_hi_s4 k75_hi_s5
  have q_5_6 := allTree_succ_intro k75_hi_s6 k75_hi_s7
  have q_5_8 := allTree_succ_intro k75_hi_s8 k75_hi_s9
  have q_5_10 := allTree_succ_intro k75_hi_s10 k75_hi_s11
  have q_5_12 := allTree_succ_intro k75_hi_s12 k75_hi_s13
  have q_5_14 := allTree_succ_intro k75_hi_s14 k75_hi_s15
  have q_5_16 := allTree_succ_intro k75_hi_s16 k75_hi_s17
  have q_5_18 := allTree_succ_intro k75_hi_s18 k75_hi_s19
  have q_5_20 := allTree_succ_intro k75_hi_s20 k75_hi_s21
  have q_5_22 := allTree_succ_intro k75_hi_s22 k75_hi_s23
  have q_5_24 := allTree_succ_intro k75_hi_s24 k75_hi_s25
  have q_5_26 := allTree_succ_intro k75_hi_s26 k75_hi_s27
  have q_5_28 := allTree_succ_intro k75_hi_s28 k75_hi_s29
  have q_5_30 := allTree_succ_intro k75_hi_s30 k75_hi_s31
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_6_8 := allTree_succ_intro q_5_16 q_5_18
  have q_6_10 := allTree_succ_intro q_5_20 q_5_22
  have q_6_12 := allTree_succ_intro q_5_24 q_5_26
  have q_6_14 := allTree_succ_intro q_5_28 q_5_30
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  exact q_9_0

private def chk_k75_143p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 79 then (if Nat.gcd x₀ 143 != 1 then true else directExactKChunk 143 true x₀ 75) else true
private lemma chk_k75_143p_s0 : allTree chk_k75_143p 5 0 = true := by decide
private lemma chk_k75_143p_s1 : allTree chk_k75_143p 5 32 = true := by decide
private lemma chk_k75_143p_all_ok : allTree chk_k75_143p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k75_143p_s0 chk_k75_143p_s1
  exact q_5_0
private lemma exc_k75_143p_empty : SyrOddCycleAny 143 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 143) (K := 75) (B := 79) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 143 75 (by decide) (by decide)) (by decide) chk_k75_143p_all_ok c

private def chk_k75_147p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 147 != 1 then true else directExactKChunk 147 true x₀ 75) else true
private lemma chk_k75_147p_all_ok : allTree chk_k75_147p 4 0 = true := by decide
private lemma exc_k75_147p_empty : SyrOddCycleAny 147 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 147) (K := 75) (B := 30) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 147 75 (by decide) (by decide)) (by decide) chk_k75_147p_all_ok c

private def chk_k75_187m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 34 then (if Nat.gcd x₀ 187 != 1 then true else directExactKChunk 187 false x₀ 75) else true
private lemma chk_k75_187m_all_ok : allTree chk_k75_187m 5 0 = true := by decide
private lemma exc_k75_187m_empty : SyrOddCycleAny 187 (-1) 75 → False := fun c =>
  checkExactK4096_B_empty (a := 187) (K := 75) (B := 34) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 187 75 (by decide) (by decide)) (by decide) chk_k75_187m_all_ok c

private def chk_k75_207m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 46 then (if Nat.gcd x₀ 207 != 1 then true else directExactKChunk 207 false x₀ 75) else true
private lemma chk_k75_207m_all_ok : allTree chk_k75_207m 5 0 = true := by decide
private lemma exc_k75_207m_empty : SyrOddCycleAny 207 (-1) 75 → False := fun c =>
  checkExactK4096_B_empty (a := 207) (K := 75) (B := 46) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 207 75 (by decide) (by decide)) (by decide) chk_k75_207m_all_ok c

private def chk_k75_227p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 54 then (if Nat.gcd x₀ 227 != 1 then true else directExactKChunk 227 true x₀ 75) else true
private lemma chk_k75_227p_all_ok : allTree chk_k75_227p 5 0 = true := by decide
private lemma exc_k75_227p_empty : SyrOddCycleAny 227 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 227) (K := 75) (B := 54) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 227 75 (by decide) (by decide)) (by decide) chk_k75_227p_all_ok c

private def chk_k75_357p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 357 != 1 then true else directExactKChunk 357 true x₀ 75) else true
private lemma chk_k75_357p_all_ok : allTree chk_k75_357p 4 0 = true := by decide
private lemma exc_k75_357p_empty : SyrOddCycleAny 357 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 357) (K := 75) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 357 75 (by decide) (by decide)) (by decide) chk_k75_357p_all_ok c

private def chk_k75_701p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 33 then (if Nat.gcd x₀ 701 != 1 then true else directExactKChunk 701 true x₀ 75) else true
private lemma chk_k75_701p_all_ok : allTree chk_k75_701p 5 0 = true := by decide
private lemma exc_k75_701p_empty : SyrOddCycleAny 701 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 701) (K := 75) (B := 33) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 701 75 (by decide) (by decide)) (by decide) chk_k75_701p_all_ok c

private def chk_k75_741p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 541 then (if Nat.gcd x₀ 741 != 1 then true else directExactKChunk 741 true x₀ 75) else true
private lemma chk_k75_741p_s0 : allTree chk_k75_741p 5 0 = true := by decide
private lemma chk_k75_741p_s1 : allTree chk_k75_741p 5 32 = true := by decide
private lemma chk_k75_741p_s2 : allTree chk_k75_741p 5 64 = true := by decide
private lemma chk_k75_741p_s3 : allTree chk_k75_741p 5 96 = true := by decide
private lemma chk_k75_741p_s4 : allTree chk_k75_741p 5 128 = true := by decide
private lemma chk_k75_741p_s5 : allTree chk_k75_741p 5 160 = true := by decide
private lemma chk_k75_741p_s6 : allTree chk_k75_741p 5 192 = true := by decide
private lemma chk_k75_741p_s7 : allTree chk_k75_741p 5 224 = true := by decide
private lemma chk_k75_741p_s8 : allTree chk_k75_741p 5 256 = true := by decide
private lemma chk_k75_741p_s9 : allTree chk_k75_741p 5 288 = true := by decide
private lemma chk_k75_741p_s10 : allTree chk_k75_741p 5 320 = true := by decide
private lemma chk_k75_741p_s11 : allTree chk_k75_741p 5 352 = true := by decide
private lemma chk_k75_741p_s12 : allTree chk_k75_741p 5 384 = true := by decide
private lemma chk_k75_741p_s13 : allTree chk_k75_741p 5 416 = true := by decide
private lemma chk_k75_741p_s14 : allTree chk_k75_741p 5 448 = true := by decide
private lemma chk_k75_741p_s15 : allTree chk_k75_741p 5 480 = true := by decide
private lemma chk_k75_741p_all_ok : allTree chk_k75_741p 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k75_741p_s0 chk_k75_741p_s1
  have q_5_2 := allTree_succ_intro chk_k75_741p_s2 chk_k75_741p_s3
  have q_5_4 := allTree_succ_intro chk_k75_741p_s4 chk_k75_741p_s5
  have q_5_6 := allTree_succ_intro chk_k75_741p_s6 chk_k75_741p_s7
  have q_5_8 := allTree_succ_intro chk_k75_741p_s8 chk_k75_741p_s9
  have q_5_10 := allTree_succ_intro chk_k75_741p_s10 chk_k75_741p_s11
  have q_5_12 := allTree_succ_intro chk_k75_741p_s12 chk_k75_741p_s13
  have q_5_14 := allTree_succ_intro chk_k75_741p_s14 chk_k75_741p_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma exc_k75_741p_empty : SyrOddCycleAny 741 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 741) (K := 75) (B := 541) (dOdd := 9) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 741 75 (by decide) (by decide)) (by decide) chk_k75_741p_all_ok c

private def chk_k75_925p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 66 then (if Nat.gcd x₀ 925 != 1 then true else directExactKChunk 925 true x₀ 75) else true
private lemma chk_k75_925p_s0 : allTree chk_k75_925p 5 0 = true := by decide
private lemma chk_k75_925p_s1 : allTree chk_k75_925p 5 32 = true := by decide
private lemma chk_k75_925p_all_ok : allTree chk_k75_925p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k75_925p_s0 chk_k75_925p_s1
  exact q_5_0
private lemma exc_k75_925p_empty : SyrOddCycleAny 925 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 925) (K := 75) (B := 66) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 925 75 (by decide) (by decide)) (by decide) chk_k75_925p_all_ok c

private def chk_k75_951p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 48 then (if Nat.gcd x₀ 951 != 1 then true else directExactKChunk 951 true x₀ 75) else true
private lemma chk_k75_951p_all_ok : allTree chk_k75_951p 5 0 = true := by decide
private lemma exc_k75_951p_empty : SyrOddCycleAny 951 1 75 → False := fun c =>
  checkExactK4096_B_empty (a := 951) (K := 75) (B := 48) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 951 75 (by decide) (by decide)) (by decide) chk_k75_951p_all_ok c

private lemma unbounded_seventyFive_odd_step_115_to_1501_complete :
    ∀ a : ℕ, 115 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 75 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 143 ∧ b = 1
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k75_143p_empty c
  by_cases hhi1 : a = 147 ∧ b = 1
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k75_147p_empty c
  by_cases hhi2 : a = 187 ∧ b = (-1)
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k75_187m_empty c
  by_cases hhi3 : a = 207 ∧ b = (-1)
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k75_207m_empty c
  by_cases hhi4 : a = 227 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k75_227p_empty c
  by_cases hhi5 : a = 249 ∧ b = (-1)
  · rcases hhi5 with ⟨rfl, rfl⟩; exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.twoHundredFortyNine_x_pm_one_le_250_empty (-1) (Or.inr rfl) |>.1 75 (by decide) (by decide) c
  by_cases hhi6 : a = 357 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k75_357p_empty c
  by_cases hhi7 : a = 701 ∧ b = 1
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k75_701p_empty c
  by_cases hhi8 : a = 741 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k75_741p_empty c
  by_cases hhi9 : a = 925 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k75_925p_empty c
  by_cases hhi10 : a = 951 ∧ b = 1
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k75_951p_empty c
  have hpa : a ^ 75 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 75 ha_hi (by decide)
  let j := (a - 115) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 115 = a := by omega
  have hp := allTree_sound checkK75_hi 10 0 k75_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK75_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 75 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | hok
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 75` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyFive_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 75 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 113
  · exact unbounded_seventyFive_odd_step_3_to_113_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyFive_odd_step_115_to_1501_complete a (by omega) ha1501 ha_odd b hb c


private lemma k2_pair_local {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    {u v : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v := by
  fin_cases i₀
  · left; exact h0
  · right; have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; exact h1

private lemma k3_mem_6 {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 13) (h1 : x (nextIdx hk i₀) = 33) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 83) :
    x ⟨0, hk⟩ ∈ [13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_mem_6_2 {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 17) (h1 : x (nextIdx hk i₀) = 43) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 27) :
    x ⟨0, hk⟩ ∈ [13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_mem_8 {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 13) (h1 : x (nextIdx hk i₀) = 33) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 83) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_mem_8_2 {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 17) (h1 : x (nextIdx hk i₀) = 43) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 27) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

/-- Complete `AxbMCycle a b m` (`C.K = 71`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventyOne_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 71 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 71 → C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyOne_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 71 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 71 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · exact False.elim (unbounded_seventyOne_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 72`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventyTwo_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 72 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 72 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyTwo_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 72 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 4 ∨ K_min = 6 ∨ K_min = 8 ∨
        K_min = 9 ∨ K_min = 12 ∨ K_min = 18 ∨ K_min = 24 ∨ K_min = 36 ∨ K_min = 72 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a ha3 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, i₀, h5, h7⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h5 h7
      · right; left; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h1 h3 with h | h <;> (rw [← hc0, h]; simp)
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h27 h611 with h | h <;> rw [← hc0] <;>
          [exact Or.inl h; exact Or.inr (Or.inl h)]
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h35 h99 with h | h <;> rw [← hc0] <;>
          [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
    · right; right; left
      obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_8 c.hk i₀ h1 h2 h3; exact k3_mem_8_2 c.hk i₀ h1 h2 h3]
    · exact False.elim (unbounded_four_odd_step_3_to_2501_complete a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_six_odd_step_3_to_10001_complete
        a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_eight_odd_step_3_to_2501_complete a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_nine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twelve_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.unbounded_eighteen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT.unbounded_twentyFour_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtySix_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventyTwo_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 73`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventyThree_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 73 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 73 → C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyThree_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 73 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 73 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · exact False.elim (unbounded_seventyThree_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 74`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventyFour_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 74 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 74 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyFour_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 74 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 37 ∨ K_min = 74 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a ha3 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, i₀, h5, h7⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h5 h7
      · right; left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h1 h3
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h27 h611 with h | h <;> rw [← hc0] <;>
          [exact Or.inl h; exact Or.inr (Or.inl h)]
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h35 h99 with h | h <;> rw [← hc0] <;>
          [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
    · exact False.elim (UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtySeven_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventyFour_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 75`) characterization across `[3..1,501]` (`1,500` Sign-Cases, Closing `112,500` Cases!). -/
theorem unbounded_seventyFive_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 75 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 75 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyFive_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 75 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 5 ∨ K_min = 15 ∨ K_min = 25 ∨ K_min = 75 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_6 c.hk i₀ h1 h2 h3; exact k3_mem_6_2 c.hk i₀ h1 h2 h3]
    · exact False.elim (unbounded_five_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_fifteen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT.unbounded_twentyFive_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventyFive_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

end MilestoneK71To75Censuses

/-!
## §3. Master Capstone Theorem (`unbounded_seventy_one_to_seventy_five_and_deeper_parametric_master`)
-/

section Wave2AMaster

/-- **Master Capstone (`112,500` Cumulative Sign-Cases `1 ≤ m ≤ 75 [3..1,501]` + Infinite `m = 4` `90.625%` Octave Bands & `105`-Factor `99.4%/99.5%` + ALL FOUR Infinite Exponential-Length Mersenne/Fermat Families `[IK3B]`, ZERO PNT)**:
Unifies:
1. All `8` Pure-`ℕ` Infinite `m = 4` Dyadic Octave Band Theorems (`29/32 = 90.625%` of EVERY octave `r ≥ 6`) + instant `[5..2,001]` `987/999` & `984/999` AND sharp distinct-element (`105`-factor) **`993/999 (99.40%)` & `994/999 (99.50%)`** density-1 corollaries;
2. **ALL FOUR** infinite exponential-length Mersenne & Fermat families (`[IK3B]`):
   - `(2^r - 1)x - 1` (`∀ r ≥ 3, 1 ≤ C.K ≤ 2^(r - 1) - 1 → False`, doubling Bernoulli `2^(r - 2)`),
   - `(2^r + 1)x + 1` (`∀ r ≥ 3, 1 ≤ C.K ≤ 2^(r - 1) - 1 → False`, doubling Bernoulli `2^(r - 2)`),
   - `(2^r - 1)x + 1` (`∀ r ≥ 2, 1 ≤ C.K ≤ 2^(r - 1) → C.t 0 = 1`),
   - `(2^r + 1)x - 1` (`∀ r ≥ 2, 1 ≤ C.K ≤ 2^(r - 1) → C.t 0 = 1`);
3. Unbounded `C.K = 71, 72, 73, 74, 75` across `[3..1,501]` (`+7,500` sign-cases → crossing `112,500` cumulative sign-cases!). -/
theorem unbounded_seventy_one_to_seventy_five_and_deeper_parametric_master :
    (∀ a r : ℕ, 5 ≤ r →
      let q := 2 ^ (r - 5)
      (((32 * q < a ∧ a < 38 * q) ∨ (39 * q ≤ a ∧ a < 45 * q) ∨
        (46 * q ≤ a ∧ a < 53 * q) ∨ (54 * q ≤ a ∧ a < 64 * q)) →
        SyrOddCycleAny a 1 4 → False) ∧
      (((32 * q < a ∧ a < 38 * q) ∨ (39 * q < a ∧ a ≤ 45 * q) ∨
        (46 * q < a ∧ a ≤ 53 * q) ∨ (54 * q < a ∧ a < 64 * q)) →
        SyrOddCycleAny a (-1) 4 → False)) ∧
    ((((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapPlus105).length = 993 ∧
     (((List.range 999).map (fun j => 2 * j + 5)).filter checkM4GapMinus105).length = 994) ∧
    (∀ r : ℕ, 3 ≤ r → ∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r - 1) (-1) l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) - 1 → False) ∧
    (∀ r : ℕ, 3 ≤ r → ∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r + 1) 1 l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) - 1 → False) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r - 1) 1 l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ l : ℕ, ∀ C : AxbMCycle (2 ^ r + 1) (-1) l, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 71 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 72 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 73 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 74 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 75 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) :=
  ⟨fun _ _ hr => param_m4_octave_ninety_percent_empty hr,
   ⟨param_m4_5_to_2001_distinct_105_corollaries.1, param_m4_5_to_2001_distinct_105_corollaries.2.1⟩,
   fun r hr => (param_mersenne_minus_doubled_empty r hr).2,
   fun r hr => (param_fermat_plus_doubled_empty r hr).2,
   fun r hr => (param_mersenne_plus_exp_non_trivial_empty r hr).2,
   fun r hr => (param_fermat_minus_exp_non_trivial_empty r hr).2,
   unbounded_seventyOne_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventyTwo_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventyThree_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventyFour_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventyFive_odd_step_axbMCycle_3_to_1501.2⟩

end Wave2AMaster

end UnboundedSeventyOneToSeventyFiveAndDeeperParametricFamiliesZeroPNT

end
