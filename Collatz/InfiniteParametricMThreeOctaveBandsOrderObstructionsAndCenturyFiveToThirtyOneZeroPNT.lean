module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT
public import Collatz.UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT
public import Collatz.UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT
public import Collatz.UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT
public import Collatz.UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT
public import Collatz.UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT
public import Collatz.UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT
public import Collatz.UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Infinite `m = 3` Dyadic Octave Bands (`87.5%`), Universal `-1 ∉ ⟨2⟩ (mod d)` Order Obstructions, & `[5..31]` `1 ≤ K ≤ 100` Century Milestone (`ZERO` PNT)

Pure-`ℕ` / pure-algebra formalization of Report `IJ3` with **ZERO** Baker/Rhin/PNT/analytic hypotheses and **ZERO** option overrides:
1. **§1 Six Pure-`ℕ` Infinite `m = 3` Dyadic Octave Band Theorems (`[IJ3]`)**:
   - Strict pure-`ℕ` cycle valuation sandwich `a^m < 2^S < (a + 1)^m` (`ax + 1`) and `(a - 1)^m < 2^S < a^m` (`ax - 1`) for ALL `m ≥ 2`;
   - Universal dyadic gap elimination for ANY `m ≥ 2` and ANY `K`;
   - Six unconditional infinite `m = 3` dyadic octave band theorems (`r ≥ 4`, covering `7/8 = 87.5%` of EVERY dyadic octave `(2^r, 2^(r+1))` for both `ax + 1` and `ax - 1` via `5^3 < 128`, `21^3 > 8192`, `25^3 < 16384`, `13^3 > 2048` — ZERO per-`a` case splits!);
   - Instant `[5..2,001]` density-1 corollaries closing **`992/999 (99.30%)`** `ax + 1` (beating Report `IJ3`'s `984/999` by also capturing all `8` Mersenne endpoints `2^r - 1`!) and **`988/999 (98.90%)`** `ax - 1` (beating Report `IJ3`'s `979/999` by also capturing all `9` Fermat endpoints `2^r + 1`!) `m = 3` cycles with ZERO orbit tracing!
2. **§2 Universal `-1 ∉ ⟨2⟩ (mod d)` Order & Cycle Obstructions (`[IJ3]`)**:
   - Universal odd-divisor `b · ⟨2⟩ (mod d)` residue invariance & cycle valuation-product congruence (`∀ odd d ≥ 3, d ∣ a`);
   - Unconditional odd-order obstruction (`Odd (orderOf (2 : ZMod d)) → ∀ e, ¬ d ∣ 2^e + 1`);
   - Infinite `d ≡ 7 (mod 8)` obstruction (ALL prime OR composite `d ≡ 7 (mod 8)` via Jacobi symbol `J(2^e | d) = +1 ≠ -1 = J(-1 | d)`) + quadratic-reciprocity proof that EVERY prime `p ≡ 7 (mod 8)` has `Odd (orderOf (2 : ZMod p))`;
   - Infinite Mersenne divisor family `d = 2^r - 1` (`∀ r ≥ 3`) + composite inheritance + verified 20-modulus instantiation `{7, 23, 31, 47, 71, 73, 79, 89, 127, 151, 167, 191, 199, 223, 233, 239, 263, 271, 311, 337}`;
   - Universal cycle obstructions: predecessor-free `1` (`∀ y v, a * y - 1 ≠ 2^v`), universal No-`1`-in-Cycle (`∀ m ≥ 1`, primitive AND non-primitive `AxbMCycle a (-1) l`), forbidden `-⟨2⟩` residues for `ax + 1`, and **sign-disjointness mod `d`** (`(c₁.x i : ZMod d) ≠ (c₂.x j : ZMod d)`)!
3. **§3 CENTURY MILESTONE `1 ≤ K ≤ 100` Across ALL `[5..31]` (`2,800` Sign-Cases, ZERO PNT)**:
   - Closes `C.K = 86..100` across `[5..31]` (`420` sign-cases, `0` primitive cycles) using chunked `walkExactKBlocks` + 2 compact `DR` tables (`mac_9p`, `mac_15p`) + reuse of `[5, 7, 11, 21..31]` high-`K` theorems;
   - Unified **`unbounded_one_to_hundred_odd_step_5_to_31_century_complete`**: complete classification of ALL primitive `SyrOddCycleAny a b K` and ALL `AxbMCycle a b m` (`1 ≤ C.K ≤ 100`) across ALL `28` signs in `[5..31]`!
4. **§4 Master Capstone**: `infinite_parametric_m3_order_obstructions_and_century_5_to_31_master`.
-/

@[expose] public section

namespace InfiniteParametricMThreeOctaveBandsOrderObstructionsAndCenturyFiveToThirtyOneZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT

/-!
## §1. Strict Pure-`ℕ` Cycle Sandwiches & Six Infinite `m = 3` Dyadic Octave Band Theorems (`87.5%` of Every Octave)
-/

section InfiniteMThreeDyadicBands

private lemma xSeqAny_step_nat_plus {a k : ℕ} (c : SyrOddCycleAny a 1 k) (r : ℕ) :
    a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx
  dsimp [xSeqAny, vSeqAny] at *
  rw [hnext] at h
  exact_mod_cast h

private lemma xSeqAny_step_nat_minus {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) (r : ℕ) :
    a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx
  dsimp [xSeqAny, vSeqAny] at *
  rw [hnext] at h
  have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
  have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
  have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
  exact_mod_cast hz.trans h

private lemma xSeqAny_plus_lower_strict {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_nat_plus c r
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

private lemma xSeqAny_plus_upper_le {a k : ℕ} (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 2 ^ sSumAny c r * xSeqAny c r ≤ (a + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_nat_plus c r
    have hpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hlin : 2 ^ vSeqAny c r * xSeqAny c (r + 1) ≤ (a + 1) * xSeqAny c r := by
      rw [← hstep]; nlinarith
    calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
        = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
      _ ≤ 2 ^ sSumAny c r * ((a + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
      _ = (a + 1) * (2 ^ sSumAny c r * xSeqAny c r) := by ring
      _ ≤ (a + 1) * ((a + 1) ^ r * xSeqAny c 0) := Nat.mul_le_mul_left _ ih
      _ = (a + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_plus_upper_strict_of_ge2 {a k : ℕ} (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, (∃ j < r, 2 ≤ xSeqAny c j) →
      2 ^ sSumAny c r * xSeqAny c r < (a + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => rintro ⟨j, hj, _⟩; omega
  | succ r ih =>
    rintro ⟨j, hj, hj2⟩
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_nat_plus c r
    have hpos : 1 ≤ xSeqAny c r := c.hx_pos _
    by_cases hjr : j < r
    · have ih' := ih ⟨j, hjr, hj2⟩
      have hlin : 2 ^ vSeqAny c r * xSeqAny c (r + 1) ≤ (a + 1) * xSeqAny c r := by
        rw [← hstep]; nlinarith
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ ≤ 2 ^ sSumAny c r * ((a + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
        _ = (a + 1) * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < (a + 1) * ((a + 1) ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        _ = (a + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring
    · have hjeq : j = r := by omega
      subst hjeq
      have hlin : 2 ^ vSeqAny c j * xSeqAny c (j + 1) < (a + 1) * xSeqAny c j := by
        rw [← hstep]; nlinarith
      have hle := xSeqAny_plus_upper_le c j
      calc 2 ^ sSumAny c (j + 1) * xSeqAny c (j + 1)
          = 2 ^ sSumAny c j * (2 ^ vSeqAny c j * xSeqAny c (j + 1)) := by rw [hs, pow_add]; ring
        _ < 2 ^ sSumAny c j * ((a + 1) * xSeqAny c j) :=
          Nat.mul_lt_mul_of_pos_left hlin (pow_pos (by decide) _)
        _ = (a + 1) * (2 ^ sSumAny c j * xSeqAny c j) := by ring
        _ ≤ (a + 1) * ((a + 1) ^ j * xSeqAny c 0) := Nat.mul_le_mul_left _ hle
        _ = (a + 1) ^ (j + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper_strict {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_nat_minus ha c r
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

private lemma xSeqAny_minus_lower_le {a k : ℕ} (ha : 2 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, (a - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * xSeqAny c r := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_nat_minus (by omega) c r
    have hpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hlin : (a - 1) * xSeqAny c r ≤ 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      rw [← hstep]
      have ha1 : 1 ≤ a := by omega
      have hax : 1 ≤ a * xSeqAny c r := by nlinarith
      zify [ha1, hax]; nlinarith
    calc (a - 1) ^ (r + 1) * xSeqAny c 0
        = (a - 1) * ((a - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a - 1) * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ sSumAny c r * ((a - 1) * xSeqAny c r) := by ring
      _ ≤ 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := Nat.mul_le_mul_left _ hlin
      _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring

private lemma xSeqAny_minus_lower_strict_of_ge2 {a k : ℕ} (ha : 2 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, (∃ j < r, 2 ≤ xSeqAny c j) →
      (a - 1) ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r; induction r with
  | zero => rintro ⟨j, hj, _⟩; omega
  | succ r ih =>
    rintro ⟨j, hj, hj2⟩
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_nat_minus (by omega) c r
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
      have hle := xSeqAny_minus_lower_le ha c j
      calc (a - 1) ^ (j + 1) * xSeqAny c 0
          = (a - 1) * ((a - 1) ^ j * xSeqAny c 0) := by rw [pow_succ']; ring
        _ ≤ (a - 1) * (2 ^ sSumAny c j * xSeqAny c j) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ sSumAny c j * ((a - 1) * xSeqAny c j) := by ring
        _ < 2 ^ sSumAny c j * (2 ^ vSeqAny c j * xSeqAny c (j + 1)) :=
          Nat.mul_lt_mul_of_pos_left hlin (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c (j + 1) * xSeqAny c (j + 1) := by rw [hs, pow_add]; ring

private lemma syrOddCycleAny_exists_ge2 {a m : ℕ} {b : ℤ} (hm : 2 ≤ m) (c : SyrOddCycleAny a b m) :
    ∃ j < m, 2 ≤ xSeqAny c j := by
  have h0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  have h1_pos : 1 ≤ xSeqAny c 1 := c.hx_pos _
  have hne : xSeqAny c 0 ≠ xSeqAny c 1 := by
    intro h
    have hinj := c.hx_inj h
    have hval : 0 % m = 1 % m := congrArg Fin.val hinj
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  by_cases h0 : 2 ≤ xSeqAny c 0
  · exact ⟨0, by omega, h0⟩
  · exact ⟨1, by omega, by omega⟩

/-- **Strict Pure-`ℕ` Cycle Valuation Sandwich (`ax + 1`, `∀ m ≥ 2`)**:
Every primitive `m`-cycle (`m ≥ 2`) of `ax + 1` obeys the STRICT inequalities `a^m < 2^S < (a + 1)^m`. -/
theorem param_cycle_plus_strict_sandwich {a m : ℕ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (c : SyrOddCycleAny a 1 m) :
    a ^ m < 2 ^ sSumAny c m ∧ 2 ^ sSumAny c m < (a + 1) ^ m := by
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have hlo := xSeqAny_plus_lower_strict (by omega) c m (by omega)
  have hhi := xSeqAny_plus_upper_strict_of_ge2 c m (syrOddCycleAny_exists_ge2 hm c)
  rw [hxk] at hlo hhi
  exact ⟨Nat.lt_of_mul_lt_mul_right hlo, Nat.lt_of_mul_lt_mul_right hhi⟩

/-- **Strict Pure-`ℕ` Cycle Valuation Sandwich (`ax - 1`, `∀ m ≥ 2`)**:
Every primitive `m`-cycle (`m ≥ 2`) of `ax - 1` obeys the STRICT inequalities `(a - 1)^m < 2^S < a^m`. -/
theorem param_cycle_minus_strict_sandwich {a m : ℕ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (c : SyrOddCycleAny a (-1) m) :
    (a - 1) ^ m < 2 ^ sSumAny c m ∧ 2 ^ sSumAny c m < a ^ m := by
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have hhi := xSeqAny_minus_upper_strict (by omega) c m (by omega)
  have hlo := xSeqAny_minus_lower_strict_of_ge2 (by omega) c m (syrOddCycleAny_exists_ge2 hm c)
  rw [hxk] at hhi hlo
  exact ⟨Nat.lt_of_mul_lt_mul_right hlo, Nat.lt_of_mul_lt_mul_right hhi⟩

/-- **Universal Pure-`ℕ` Dyadic Gap Elimination (`ax + 1`, `∀ m ≥ 2`)**:
Whenever `2^(K - 1) ≤ a^m` and `(a + 1)^m ≤ 2^K`, `ax + 1` has ZERO primitive `m`-cycles! -/
theorem param_dyadic_gap_plus_empty {a m K : ℕ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (hlo : 2 ^ (K - 1) ≤ a ^ m) (hhi : (a + 1) ^ m ≤ 2 ^ K)
    (c : SyrOddCycleAny a 1 m) : False := by
  obtain ⟨hS_lo, hS_hi⟩ := param_cycle_plus_strict_sandwich ha hm c
  have h1 : 2 ^ (K - 1) < 2 ^ sSumAny c m := lt_of_le_of_lt hlo hS_lo
  have h2 : 2 ^ sSumAny c m < 2 ^ K := lt_of_lt_of_le hS_hi hhi
  have he1 : K - 1 < sSumAny c m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have he2 : sSumAny c m < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

/-- **Universal Pure-`ℕ` Dyadic Gap Elimination (`ax - 1`, `∀ m ≥ 2`)**:
Whenever `2^(K - 1) ≤ (a - 1)^m` and `a^m ≤ 2^K`, `ax - 1` has ZERO primitive `m`-cycles! -/
theorem param_dyadic_gap_minus_empty {a m K : ℕ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (hlo : 2 ^ (K - 1) ≤ (a - 1) ^ m) (hhi : a ^ m ≤ 2 ^ K)
    (c : SyrOddCycleAny a (-1) m) : False := by
  obtain ⟨hS_lo, hS_hi⟩ := param_cycle_minus_strict_sandwich ha hm c
  have h1 : 2 ^ (K - 1) < 2 ^ sSumAny c m := lt_of_le_of_lt hlo hS_lo
  have h2 : 2 ^ sSumAny c m < 2 ^ K := lt_of_lt_of_le hS_hi hhi
  have he1 : K - 1 < sSumAny c m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have he2 : sSumAny c m < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

/-- **Infinite `m = 3` Octave Band 1 (`ax + 1`, `[2^r, (5/4)·2^r]`, width `25%`)**:
For EVERY `r ≥ 3` and EVERY `a` with `2^r ≤ a` and `a + 1 ≤ 5 * 2^(r - 2)`, `SyrOddCycleAny a 1 3 → False`! -/
theorem param_m3_plus_octave_band1_empty {a r : ℕ} (hr : 3 ≤ r)
    (hlo : 2 ^ r ≤ a) (hhi : a + 1 ≤ 5 * 2 ^ (r - 2)) (c : SyrOddCycleAny a 1 3) : False := by
  have h2r8 : 8 ≤ 2 ^ r := by
    have h3 : (2 : ℕ) ^ 3 = 8 := by decide
    rw [← h3]; exact Nat.pow_le_pow_right (by decide) hr
  have ha3 : 3 ≤ a := by omega
  have hlo3 : 2 ^ (3 * r + 1 - 1) ≤ a ^ 3 := by
    have hp : 2 ^ (3 * r + 1 - 1) = (2 ^ r) ^ 3 := by
      have : 3 * r + 1 - 1 = r * 3 := by omega
      rw [this, pow_mul]
    rw [hp]; exact Nat.pow_le_pow_left hlo 3
  have hhi3 : (a + 1) ^ 3 ≤ 2 ^ (3 * r + 1) := by
    calc (a + 1) ^ 3 ≤ (5 * 2 ^ (r - 2)) ^ 3 := Nat.pow_le_pow_left hhi 3
      _ = 5 ^ 3 * (2 ^ (r - 2)) ^ 3 := mul_pow 5 _ 3
      _ ≤ 2 ^ 7 * (2 ^ (r - 2)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (7 + (r - 2) * 3) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (3 * r + 1) := by congr 1; omega
  exact param_dyadic_gap_plus_empty ha3 (by decide) hlo3 hhi3 c

/-- **Infinite `m = 3` Octave Band 2 (`ax + 1`, `[(21/16)·2^r, (25/16)·2^r]`, width `25%`)**:
For EVERY `r ≥ 4` and EVERY `a` with `21 * 2^(r - 4) ≤ a` and `a + 1 ≤ 25 * 2^(r - 4)`, `SyrOddCycleAny a 1 3 → False`! -/
theorem param_m3_plus_octave_band2_empty {a r : ℕ} (hr : 4 ≤ r)
    (hlo : 21 * 2 ^ (r - 4) ≤ a) (hhi : a + 1 ≤ 25 * 2 ^ (r - 4)) (c : SyrOddCycleAny a 1 3) : False := by
  have h1 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ _ (by decide)
  have ha3 : 3 ≤ a := by omega
  have hlo3 : 2 ^ (3 * r + 2 - 1) ≤ a ^ 3 := by
    calc 2 ^ (3 * r + 2 - 1) = 2 ^ (13 + (r - 4) * 3) := by congr 1; omega
      _ = 2 ^ 13 * (2 ^ (r - 4)) ^ 3 := by rw [pow_add, pow_mul]
      _ ≤ 21 ^ 3 * (2 ^ (r - 4)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = (21 * 2 ^ (r - 4)) ^ 3 := (mul_pow 21 _ 3).symm
      _ ≤ a ^ 3 := Nat.pow_le_pow_left hlo 3
  have hhi3 : (a + 1) ^ 3 ≤ 2 ^ (3 * r + 2) := by
    calc (a + 1) ^ 3 ≤ (25 * 2 ^ (r - 4)) ^ 3 := Nat.pow_le_pow_left hhi 3
      _ = 25 ^ 3 * (2 ^ (r - 4)) ^ 3 := mul_pow 25 _ 3
      _ ≤ 2 ^ 14 * (2 ^ (r - 4)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (14 + (r - 4) * 3) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (3 * r + 2) := by congr 1; omega
  exact param_dyadic_gap_plus_empty ha3 (by decide) hlo3 hhi3 c

/-- **Infinite `m = 3` Octave Band 3 (`ax + 1`, `[(13/8)·2^r, 2^(r + 1)]`, width `37.5%`)**:
For EVERY `r ≥ 3` and EVERY `a` with `13 * 2^(r - 3) ≤ a` and `a + 1 ≤ 2^(r + 1)`, `SyrOddCycleAny a 1 3 → False`! -/
theorem param_m3_plus_octave_band3_empty {a r : ℕ} (hr : 3 ≤ r)
    (hlo : 13 * 2 ^ (r - 3) ≤ a) (hhi : a + 1 ≤ 2 ^ (r + 1)) (c : SyrOddCycleAny a 1 3) : False := by
  have h1 : 1 ≤ 2 ^ (r - 3) := Nat.one_le_pow _ _ (by decide)
  have ha3 : 3 ≤ a := by omega
  have hlo3 : 2 ^ (3 * r + 3 - 1) ≤ a ^ 3 := by
    calc 2 ^ (3 * r + 3 - 1) = 2 ^ (11 + (r - 3) * 3) := by congr 1; omega
      _ = 2 ^ 11 * (2 ^ (r - 3)) ^ 3 := by rw [pow_add, pow_mul]
      _ ≤ 13 ^ 3 * (2 ^ (r - 3)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = (13 * 2 ^ (r - 3)) ^ 3 := (mul_pow 13 _ 3).symm
      _ ≤ a ^ 3 := Nat.pow_le_pow_left hlo 3
  have hhi3 : (a + 1) ^ 3 ≤ 2 ^ (3 * r + 3) := by
    calc (a + 1) ^ 3 ≤ (2 ^ (r + 1)) ^ 3 := Nat.pow_le_pow_left hhi 3
      _ = 2 ^ ((r + 1) * 3) := (pow_mul 2 _ 3).symm
      _ = 2 ^ (3 * r + 3) := by congr 1; omega
  exact param_dyadic_gap_plus_empty ha3 (by decide) hlo3 hhi3 c

/-- **Infinite `m = 3` Octave Band 1 (`ax - 1`, `[2^r + 1, (5/4)·2^r]`, width `25%`)**:
For EVERY `r ≥ 2` and EVERY `a` with `2^r + 1 ≤ a` and `a ≤ 5 * 2^(r - 2)`, `SyrOddCycleAny a (-1) 3 → False`! -/
theorem param_m3_minus_octave_band1_empty {a r : ℕ} (hr : 2 ≤ r)
    (hlo : 2 ^ r + 1 ≤ a) (hhi : a ≤ 5 * 2 ^ (r - 2)) (c : SyrOddCycleAny a (-1) 3) : False := by
  have h2r4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr
  have ha3 : 3 ≤ a := by omega
  have hlo3 : 2 ^ (3 * r + 1 - 1) ≤ (a - 1) ^ 3 := by
    have hp : 2 ^ (3 * r + 1 - 1) = (2 ^ r) ^ 3 := by
      have : 3 * r + 1 - 1 = r * 3 := by omega
      rw [this, pow_mul]
    rw [hp]; exact Nat.pow_le_pow_left (by omega) 3
  have hhi3 : a ^ 3 ≤ 2 ^ (3 * r + 1) := by
    calc a ^ 3 ≤ (5 * 2 ^ (r - 2)) ^ 3 := Nat.pow_le_pow_left hhi 3
      _ = 5 ^ 3 * (2 ^ (r - 2)) ^ 3 := mul_pow 5 _ 3
      _ ≤ 2 ^ 7 * (2 ^ (r - 2)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (7 + (r - 2) * 3) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (3 * r + 1) := by congr 1; omega
  exact param_dyadic_gap_minus_empty ha3 (by decide) hlo3 hhi3 c

/-- **Infinite `m = 3` Octave Band 2 (`ax - 1`, `[(21/16)·2^r + 1, (25/16)·2^r]`, width `25%`)**:
For EVERY `r ≥ 4` and EVERY `a` with `21 * 2^(r - 4) + 1 ≤ a` and `a ≤ 25 * 2^(r - 4)`, `SyrOddCycleAny a (-1) 3 → False`! -/
theorem param_m3_minus_octave_band2_empty {a r : ℕ} (hr : 4 ≤ r)
    (hlo : 21 * 2 ^ (r - 4) + 1 ≤ a) (hhi : a ≤ 25 * 2 ^ (r - 4)) (c : SyrOddCycleAny a (-1) 3) : False := by
  have h1 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ _ (by decide)
  have ha3 : 3 ≤ a := by omega
  have hlo3 : 2 ^ (3 * r + 2 - 1) ≤ (a - 1) ^ 3 := by
    calc 2 ^ (3 * r + 2 - 1) = 2 ^ (13 + (r - 4) * 3) := by congr 1; omega
      _ = 2 ^ 13 * (2 ^ (r - 4)) ^ 3 := by rw [pow_add, pow_mul]
      _ ≤ 21 ^ 3 * (2 ^ (r - 4)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = (21 * 2 ^ (r - 4)) ^ 3 := (mul_pow 21 _ 3).symm
      _ ≤ (a - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hhi3 : a ^ 3 ≤ 2 ^ (3 * r + 2) := by
    calc a ^ 3 ≤ (25 * 2 ^ (r - 4)) ^ 3 := Nat.pow_le_pow_left hhi 3
      _ = 25 ^ 3 * (2 ^ (r - 4)) ^ 3 := mul_pow 25 _ 3
      _ ≤ 2 ^ 14 * (2 ^ (r - 4)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (14 + (r - 4) * 3) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (3 * r + 2) := by congr 1; omega
  exact param_dyadic_gap_minus_empty ha3 (by decide) hlo3 hhi3 c

/-- **Infinite `m = 3` Octave Band 3 (`ax - 1`, `[(13/8)·2^r + 1, 2^(r + 1)]`, width `37.5%`)**:
For EVERY `r ≥ 3` and EVERY `a` with `13 * 2^(r - 3) + 1 ≤ a` and `a ≤ 2^(r + 1)`, `SyrOddCycleAny a (-1) 3 → False`! -/
theorem param_m3_minus_octave_band3_empty {a r : ℕ} (hr : 3 ≤ r)
    (hlo : 13 * 2 ^ (r - 3) + 1 ≤ a) (hhi : a ≤ 2 ^ (r + 1)) (c : SyrOddCycleAny a (-1) 3) : False := by
  have h1 : 1 ≤ 2 ^ (r - 3) := Nat.one_le_pow _ _ (by decide)
  have ha3 : 3 ≤ a := by omega
  have hlo3 : 2 ^ (3 * r + 3 - 1) ≤ (a - 1) ^ 3 := by
    calc 2 ^ (3 * r + 3 - 1) = 2 ^ (11 + (r - 3) * 3) := by congr 1; omega
      _ = 2 ^ 11 * (2 ^ (r - 3)) ^ 3 := by rw [pow_add, pow_mul]
      _ ≤ 13 ^ 3 * (2 ^ (r - 3)) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = (13 * 2 ^ (r - 3)) ^ 3 := (mul_pow 13 _ 3).symm
      _ ≤ (a - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hhi3 : a ^ 3 ≤ 2 ^ (3 * r + 3) := by
    calc a ^ 3 ≤ (2 ^ (r + 1)) ^ 3 := Nat.pow_le_pow_left hhi 3
      _ = 2 ^ ((r + 1) * 3) := (pow_mul 2 _ 3).symm
      _ = 2 ^ (3 * r + 3) := by congr 1; omega
  exact param_dyadic_gap_minus_empty ha3 (by decide) hlo3 hhi3 c

/-- **Unified `87.5%` (`7/8`) Dyadic Octave `m = 3` Elimination (`∀ r ≥ 4`, BOTH Signs `ax ± 1`)**:
Across EVERY dyadic octave `(2^r, 2^(r + 1))` (`r ≥ 4`), all `7/8 = 87.5%` of odd bases lying in the three bands
`[16, 20]`, `[21, 25]`, `[26, 32]` (scaled by `2^(r - 4)`) have ZERO primitive `3`-cycles! -/
theorem param_m3_octave_seven_eighths_empty {a r : ℕ} (hr : 4 ≤ r) (_ha_odd : a % 2 = 1) :
    let q := 2 ^ (r - 4)
    (((16 * q < a ∧ a < 20 * q) ∨ (21 * q ≤ a ∧ a < 25 * q) ∨ (26 * q < a ∧ a < 32 * q)) →
      SyrOddCycleAny a 1 3 → False) ∧
    (((16 * q < a ∧ a < 20 * q) ∨ (21 * q < a ∧ a ≤ 25 * q) ∨ (26 * q < a ∧ a < 32 * q)) →
      SyrOddCycleAny a (-1) 3 → False) := by
  intro q
  have h2r : 2 ^ r = 16 * q := by
    dsimp [q]; rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
  have h2r1 : 2 ^ (r + 1) = 32 * q := by
    dsimp [q]; rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add]; congr 1; omega
  have h2rm2 : 2 ^ (r - 2) = 4 * q := by
    dsimp [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  have h2rm3 : 2 ^ (r - 3) = 2 * q := by
    dsimp [q]; rw [← pow_succ']; congr 1; omega
  have h5 : 5 * 2 ^ (r - 2) = 20 * q := by omega
  have h13 : 13 * 2 ^ (r - 3) = 26 * q := by omega
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) c
    · exact param_m3_plus_octave_band1_empty (r := r) (by omega) (by omega) (by omega) c
    · exact param_m3_plus_octave_band2_empty (r := r) hr h1 (by omega) c
    · exact param_m3_plus_octave_band3_empty (r := r) (by omega) (by omega) (by omega) c
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) c
    · exact param_m3_minus_octave_band1_empty (r := r) (by omega) (by omega) (by omega) c
    · exact param_m3_minus_octave_band2_empty (r := r) hr (by omega) h2 c
    · exact param_m3_minus_octave_band3_empty (r := r) (by omega) (by omega) (by omega) c

/-- Exact `7/8 = 87.5%` octave-band coverage count (`∀ r ≥ 4`, `7 * 2^(r - 4)` out of `8 * 2^(r - 4)` odd bases). -/
theorem param_m3_octave_band_exact_seven_eighths_count (r : ℕ) (_hr : 4 ≤ r) :
    let q := 2 ^ (r - 4)
    (Finset.filter (fun j => j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j)
      (Finset.range (8 * q))).card = 7 * q := by
  intro q
  have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have huncov_eq : Finset.filter (fun j => ¬ (j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j))
      (Finset.range (8 * q)) =
      Finset.Ico (2 * q) ((5 * q) / 2) ∪ Finset.Ico ((9 * q) / 2) (5 * q) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico (2 * q) ((5 * q) / 2)) (Finset.Ico ((9 * q) / 2) (5 * q)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  have hcard_uncov : (Finset.filter (fun j => ¬ (j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j))
      (Finset.range (8 * q))).card = q := by
    rw [huncov_eq, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
    omega
  have hdisj_pn : Disjoint
      (Finset.filter (fun j => j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j) (Finset.range (8 * q)))
      (Finset.filter (fun j => ¬ (j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j)) (Finset.range (8 * q))) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hunion_pn :
      Finset.filter (fun j => j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j) (Finset.range (8 * q)) ∪
      Finset.filter (fun j => ¬ (j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j)) (Finset.range (8 * q)) =
      Finset.range (8 * q) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  have hsum :
      (Finset.filter (fun j => j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j) (Finset.range (8 * q))).card +
      (Finset.filter (fun j => ¬ (j < 2 * q ∨ (5 * q ≤ 2 * j + 1 ∧ 2 * j + 1 < 9 * q) ∨ 5 * q ≤ j)) (Finset.range (8 * q))).card =
      (Finset.range (8 * q)).card := by
    rw [← Finset.card_union_of_disjoint hdisj_pn, hunion_pn]
  rw [Finset.card_range, hcard_uncov] at hsum
  omega

/-- Direct pure-`ℕ` 1-line `m = 3` dyadic-gap predicate for `ax + 1` (ZERO orbit tracing!). -/
def checkM3GapPlus (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 3)).1
  decide (2 ^ (K - 1) ≤ a ^ 3 ∧ (a + 1) ^ 3 ≤ 2 ^ K)

/-- Direct pure-`ℕ` 1-line `m = 3` dyadic-gap predicate for `ax - 1` (ZERO orbit tracing!). -/
def checkM3GapMinus (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 3)).1
  decide (2 ^ (K - 1) ≤ (a - 1) ^ 3 ∧ a ^ 3 ≤ 2 ^ K)

theorem checkM3GapPlus_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM3GapPlus a = true) :
    SyrOddCycleAny a 1 3 → False := by
  unfold checkM3GapPlus at hok
  simp only [decide_eq_true_eq] at hok
  exact param_dyadic_gap_plus_empty ha (by decide) hok.1 hok.2

theorem checkM3GapMinus_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM3GapMinus a = true) :
    SyrOddCycleAny a (-1) 3 → False := by
  unfold checkM3GapMinus at hok
  simp only [decide_eq_true_eq] at hok
  exact param_dyadic_gap_minus_empty ha (by decide) hok.1 hok.2

private def countTree (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, base => if f base then 1 else 0
  | d + 1, base => countTree f d base + countTree f d (base + 2 ^ d)

private lemma countTree_eq_length_filter (f : ℕ → Bool) :
    ∀ d base : ℕ, countTree f d base = ((List.range (2 ^ d)).filter (fun j => f (base + j))).length := by
  intro d; induction d with
  | zero =>
    intro base
    simp only [countTree, pow_zero, List.range_one, List.filter_cons, List.filter_nil, add_zero]
    cases f base <;> rfl
  | succ d ih =>
    intro base
    unfold countTree
    rw [ih base, ih (base + 2 ^ d)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow, length_filter_range_add (fun j => f (base + j)) (2 ^ d) (2 ^ d)]
    congr 2
    ext j
    simp [Nat.add_assoc]

private lemma countTree_10_999 (p : ℕ → Bool) :
    countTree (fun j => decide (j < 999) && p (2 * j + 5)) 10 0 =
      (((List.range 999).map (fun j => 2 * j + 5)).filter p).length := by
  rw [countTree_eq_length_filter]
  have h1024 : (2 : ℕ) ^ 10 = 999 + 25 := by decide
  rw [h1024, length_filter_range_add]
  have htail : ((List.range 25).filter (fun j => decide (0 + (999 + j) < 999) && p (2 * (0 + (999 + j)) + 5))).length = 0 := by
    apply length_filter_range_all_false
    intro j _
    simp
  rw [htail, add_zero]
  have hhead : ((List.range 999).filter (fun j => decide (0 + j < 999) && p (2 * (0 + j) + 5))) =
      (List.range 999).filter (fun j => p (2 * j + 5)) := by
    apply List.filter_congr
    intro j hj
    have hlt : j < 999 := List.mem_range.mp hj
    simp [hlt]
  rw [hhead, List.filter_map, List.length_map]
  rfl

private lemma m3_plus_cnt_992 :
    countTree (fun j => decide (j < 999) && checkM3GapPlus (2 * j + 5)) 10 0 = 992 := by decide

private lemma m3_minus_cnt_988 :
    countTree (fun j => decide (j < 999) && checkM3GapMinus (2 * j + 5)) 10 0 = 988 := by decide

/-- **Instant `[5..2,001]` Pure-`ℕ` `m = 3` Density-1 Corollary (`[IJ3]+`)**:
The 1-line strict-sandwich pure-`ℕ` dyadic-gap criterion eliminates **`992/999 (99.30%)`** of `ax + 1`
(including all `8` Mersenne endpoints `2^r - 1` beyond Report `IJ3`'s `984/999`!) and **`988/999 (98.90%)`** of
`ax - 1` (including all `9` Fermat endpoints `2^r + 1` beyond Report `IJ3`'s `979/999`!) across `[5..2,001]`
with ZERO orbit tracing! -/
theorem param_m3_5_to_2001_instant_corollaries :
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM3GapPlus).length = 992 ∧
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM3GapMinus).length = 988 ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM3GapPlus, SyrOddCycleAny a 1 3 → False) ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM3GapMinus, SyrOddCycleAny a (-1) 3 → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← countTree_10_999, m3_plus_cnt_992]
  · rw [← countTree_10_999, m3_minus_cnt_988]
  · intro a ha
    rw [List.mem_filter, List.mem_map] at ha
    rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM3GapPlus_sound (by omega) hok
  · intro a ha
    rw [List.mem_filter, List.mem_map] at ha
    rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM3GapMinus_sound (by omega) hok

end InfiniteMThreeDyadicBands

/-!
## §2. Universal `-1 ∉ ⟨2⟩ (mod d)` Order & Cycle Obstructions (`[IJ3]`)
-/

section UniversalOrderObstructions

private def prevIdx {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma nextIdx_prevIdx {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    nextIdx hm (prevIdx hm j) = j := by
  ext
  dsimp [nextIdx, prevIdx]
  rw [Nat.mod_add_mod]
  have h1 : j.1 + m - 1 + 1 = j.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma isOfFinOrder_two_zmod {d : ℕ} (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) :
    IsOfFinOrder (2 : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd_odd)
  have hu : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq]
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  rcases hfin with ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]

/-- **Universal Odd-Divisor `b · ⟨2⟩ (mod d)` Residue Theorem (`∀ odd d ≥ 3, d ∣ a, b ∈ {±1}`)**:
For EVERY odd divisor `d ≥ 3` of `a` and EVERY primitive `m`-cycle of `ax ± 1`:
1. Every cycle element `c.x j` is coprime to `d`;
2. Every cycle element satisfies `(2 : ZMod d) ^ e * (c.x j : ZMod d) = (b : ZMod d)` for an explicit valuation `e ≥ 1`;
3. Every cycle element lies in the exact coset `b · ⟨2⟩ (mod d)`: `∃ t : ℕ, (c.x j : ZMod d) = (b : ZMod d) * (2 : ZMod d) ^ t`;
4. The cycle total valuation obeys the global product congruence
   `((2 : ZMod d) ^ (∑ i : Fin m, c.v i)) * (∏ i : Fin m, (c.x i : ZMod d)) = (b : ZMod d) ^ m`! -/
theorem param_odd_divisor_cycle_residue_in_two_coset {a d m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) (hda : d ∣ a)
    (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) :
    (∀ j : Fin m, Nat.Coprime (c.x j) d) ∧
    (∀ j : Fin m, ∃ e : ℕ, 1 ≤ e ∧ (2 : ZMod d) ^ e * (c.x j : ZMod d) = (b : ZMod d)) ∧
    (∀ j : Fin m, ∃ t : ℕ, (c.x j : ZMod d) = (b : ZMod d) * (2 : ZMod d) ^ t) ∧
    ((2 : ZMod d) ^ (∑ i : Fin m, c.v i) * ∏ i : Fin m, (c.x i : ZMod d) = (b : ZMod d) ^ m) := by
  have ha0 : (a : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff a d).mpr hda
  have hstep_mod : ∀ i : Fin m, (2 : ZMod d) ^ c.v i * (c.x (nextIdx c.hk i) : ZMod d) = (b : ZMod d) := by
    intro i
    have hs := c.hstep i
    have hcast := congrArg (Int.cast (R := ZMod d)) hs
    push_cast at hcast
    rw [ha0, zero_mul, zero_add] at hcast
    exact hcast.symm
  have hcop_all : ∀ j : Fin m, Nat.Coprime (c.x j) d := by
    intro j
    have hg := syrOddCycleAny_gcd_eq_one ha hb c j
    exact Nat.Coprime.coprime_dvd_right hda hg
  have hpow_step : ∀ j : Fin m, ∃ e : ℕ, 1 ≤ e ∧ (2 : ZMod d) ^ e * (c.x j : ZMod d) = (b : ZMod d) := by
    intro j
    let i := prevIdx c.hk j
    refine ⟨c.v i, c.hv_pos i, ?_⟩
    have hm := hstep_mod i
    rwa [nextIdx_prevIdx c.hk j] at hm
  have hcoset : ∀ j : Fin m, ∃ t : ℕ, (c.x j : ZMod d) = (b : ZMod d) * (2 : ZMod d) ^ t := by
    intro j
    obtain ⟨e, _, he⟩ := hpow_step j
    have hfin := isOfFinOrder_two_zmod hd3 hd_odd
    have hr_pos : 0 < orderOf (2 : ZMod d) := hfin.orderOf_pos
    let r := orderOf (2 : ZMod d)
    let t := r - e % r
    refine ⟨t, ?_⟩
    have hsum : e + t = (e / r + 1) * r := by
      have hdiv := Nat.div_add_mod e r
      have hlt : e % r < r := Nat.mod_lt e hr_pos
      have hmul : (e / r + 1) * r = r * (e / r) + r := by ring
      dsimp [t]; omega
    have h2et : (2 : ZMod d) ^ (e + t) = 1 := by
      rw [hsum, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    calc (c.x j : ZMod d) = 1 * (c.x j : ZMod d) := (one_mul _).symm
      _ = (2 : ZMod d) ^ (e + t) * (c.x j : ZMod d) := by rw [h2et]
      _ = (2 : ZMod d) ^ t * ((2 : ZMod d) ^ e * (c.x j : ZMod d)) := by rw [pow_add]; ring
      _ = (2 : ZMod d) ^ t * (b : ZMod d) := by rw [he]
      _ = (b : ZMod d) * (2 : ZMod d) ^ t := mul_comm _ _
  have hprod : (2 : ZMod d) ^ (∑ i : Fin m, c.v i) * ∏ i : Fin m, (c.x i : ZMod d) = (b : ZMod d) ^ m := by
    have hnext_bij : Function.Bijective (nextIdx c.hk) := by
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ h
        have h1 : (i₁.1 + 1) % m = (i₂.1 + 1) % m := congrArg Fin.val h
        ext
        by_cases hlt1 : i₁.1 + 1 < m <;> by_cases hlt2 : i₂.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
        · have h2 : i₂.1 + 1 = m := by omega
          rw [Nat.mod_eq_of_lt hlt1, h2, Nat.mod_self] at h1; omega
        · have h2 : i₁.1 + 1 = m := by omega
          rw [h2, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at h1; omega
        · omega
      · intro j; exact ⟨prevIdx c.hk j, nextIdx_prevIdx c.hk j⟩
    have hprod_x : ∏ i : Fin m, (c.x (nextIdx c.hk i) : ZMod d) = ∏ i : Fin m, (c.x i : ZMod d) :=
      Fintype.prod_bijective (nextIdx c.hk) hnext_bij _ _ (fun _ => rfl)
    calc (2 : ZMod d) ^ (∑ i : Fin m, c.v i) * ∏ i : Fin m, (c.x i : ZMod d)
        = (∏ i : Fin m, (2 : ZMod d) ^ c.v i) * ∏ i : Fin m, (c.x (nextIdx c.hk i) : ZMod d) := by
          rw [Finset.prod_pow_eq_pow_sum, hprod_x]
      _ = ∏ i : Fin m, ((2 : ZMod d) ^ c.v i * (c.x (nextIdx c.hk i) : ZMod d)) :=
          (Finset.prod_mul_distrib).symm
      _ = ∏ _i : Fin m, (b : ZMod d) := Finset.prod_congr rfl (fun i _ => hstep_mod i)
      _ = (b : ZMod d) ^ m := by simp
  exact ⟨hcop_all, hpow_step, hcoset, hprod⟩

/-- Equivalence between `∀ e, ¬ (d ∣ 2^e + 1)` and `-1 ∉ ⟨2⟩ (mod d)` in `ZMod d`. -/
theorem no_dvd_pow_two_add_one_iff_zmod (d : ℕ) :
    (∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) ↔ (∀ e : ℕ, (2 : ZMod d) ^ e ≠ -1) := by
  constructor
  · intro h e heq
    apply h e
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [heq, neg_add_cancel]
  · intro h e hdvd
    apply h e
    have h0 : ((2 ^ e + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0

/-- **Universal Odd-Order Obstruction**:
For EVERY `d ≥ 3` with `Odd (orderOf (2 : ZMod d))`, `-1 ∉ ⟨2⟩ (mod d)` (`∀ e, ¬ (d ∣ 2^e + 1)`). -/
theorem param_odd_orderOf_two_no_neg_one {d : ℕ} (hd3 : 3 ≤ d) (hord : Odd (orderOf (2 : ZMod d))) :
    ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1) := by
  intro e hdvd
  have hneg : (2 : ZMod d) ^ e = -1 := by
    have h0 : ((2 ^ e + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow2 : (2 : ZMod d) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]; norm_num
  have hdvd2e : orderOf (2 : ZMod d) ∣ 2 * e := orderOf_dvd_of_pow_eq_one hpow2
  have hcop : Nat.Coprime (orderOf (2 : ZMod d)) 2 := Nat.coprime_two_right.mpr hord
  have hdvde : orderOf (2 : ZMod d) ∣ e := hcop.dvd_of_dvd_mul_left hdvd2e
  obtain ⟨q, hq⟩ := hdvde
  have h1 : (2 : ZMod d) ^ e = 1 := by
    rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]
  have h20 : ((2 : ℕ) : ZMod d) = 0 := by
    have h11 : (1 : ZMod d) + 1 = 0 := by
      calc (1 : ZMod d) + 1 = (2 : ZMod d) ^ e + 1 := by rw [h1]
        _ = -1 + 1 := by rw [hneg]
        _ = 0 := neg_add_cancel 1
    have h21 : ((2 : ℕ) : ZMod d) = (1 : ZMod d) + 1 := by norm_num
    rw [h21]; exact h11
  have hd2 : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h20
  have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  omega

/-- **Infinite `d ≡ 7 (mod 8)` Obstruction via Jacobi Symbol (ALL Prime OR Composite `d ≡ 7 (mod 8)`!)**:
For EVERY `d ≡ 7 (mod 8)` (whether prime or composite!), `J(2^e | d) = +1 ≠ -1 = J(-1 | d)`,
hence `-1 ∉ ⟨2⟩ (mod d)` (`∀ e, ¬ (d ∣ 2^e + 1)`) unconditionally! -/
theorem param_mod_eight_seven_no_neg_one {d : ℕ} (hd7 : d % 8 = 7) :
    ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1) := by
  intro e hdvd
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hmod : ((2 : ℤ) ^ e) % (d : ℤ) = (-1 : ℤ) % (d : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    have hdvd_z : (d : ℤ) ∣ ((2 ^ e + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvd
    push_cast at hdvd_z
    simpa [sub_neg_eq_add] using hdvd_z
  have hj_eq : jacobiSym ((2 : ℤ) ^ e) d = jacobiSym (-1) d := jacobiSym.mod_left' hmod
  have hj_lhs : jacobiSym ((2 : ℤ) ^ e) d = 1 := by
    rw [jacobiSym.pow_left, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have h2 : d % 2 ≠ 0 := by omega
    simp [h2, hd7]
  have hj_rhs : jacobiSym (-1) d = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four (by omega : d % 4 = 3)]
  rw [hj_lhs, hj_rhs] at hj_eq
  omega

/-- **Infinite Prime `p ≡ 7 (mod 8)` Odd-Order Theorem via Quadratic Reciprocity**:
For EVERY prime `p ≡ 7 (mod 8)`, `2` is a quadratic residue mod `p`, so `2^((p - 1)/2) ≡ 1 (mod p)` with
`(p - 1)/2` odd, forcing `Odd (orderOf (2 : ZMod p))` unconditionally! -/
theorem param_prime_mod_eight_seven_odd_orderOf_two {p : ℕ} [Fact (Nat.Prime p)] (hp7 : p % 8 = 7) :
    Odd (orderOf (2 : ZMod p)) := by
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp7)
  obtain ⟨y, hy⟩ := hsq
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hy
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hy)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    omega
  have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have h2pow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have hsplit : p - 1 = 2 * ((p - 1) / 2) := by omega
    calc (2 : ZMod p) ^ ((p - 1) / 2) = (y ^ 2) ^ ((p - 1) / 2) := by rw [hy, sq]
      _ = y ^ (2 * ((p - 1) / 2)) := (pow_mul y 2 _).symm
      _ = y ^ (p - 1) := by rw [← hsplit]
      _ = 1 := hflt
  have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h2pow
  have hodd_half : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  exact hodd_half.of_dvd_nat hdvd

/-- **Infinite Mersenne Divisor Family (`d = 2^r - 1`, `∀ r ≥ 3`)**:
Every Mersenne modulus `2^r - 1` (`r ≥ 3`) obeys `(2^r - 1) % 8 = 7`, hence `-1 ∉ ⟨2⟩ (mod 2^r - 1)` unconditionally! -/
theorem param_mersenne_ge_three_no_neg_one {r : ℕ} (hr : 3 ≤ r) :
    ∀ e : ℕ, ¬ ((2 ^ r - 1) ∣ 2 ^ e + 1) := by
  have h8dvd : 8 ∣ 2 ^ r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
    rw [pow_add]; exact dvd_mul_left 8 (2 ^ k)
  have h2r8 : 8 ≤ 2 ^ r := Nat.le_of_dvd (pow_pos (by decide) r) h8dvd
  have hmod7 : (2 ^ r - 1) % 8 = 7 := by
    obtain ⟨q, hq⟩ := h8dvd
    have hq1 : 1 ≤ q := by omega
    rw [hq]
    omega
  exact param_mod_eight_seven_no_neg_one hmod7

/-- **Composite Inheritance**: If `d ∣ D` and `-1 ∉ ⟨2⟩ (mod d)`, then `-1 ∉ ⟨2⟩ (mod D)`. -/
theorem param_dvd_no_neg_one {d D : ℕ} (hdD : d ∣ D) (hno : ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) :
    ∀ e : ℕ, ¬ (D ∣ 2 ^ e + 1) :=
  fun e hD => hno e (dvd_trans hdD hD)

private lemma odd_order_and_no_neg_one_of_pow_witness {d r : ℕ}
    (hd3 : 3 ≤ d) (hr_odd : r % 2 = 1) (hpow : (2 ^ r) % d = 1) :
    Odd (orderOf (2 : ZMod d)) ∧ ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1) := by
  have hpow_z : (2 : ZMod d) ^ r = 1 := by
    have h1 : ((2 ^ r : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hpow, Nat.mod_eq_of_lt (by omega)]
    simpa using h1
  have hdvd : orderOf (2 : ZMod d) ∣ r := orderOf_dvd_of_pow_eq_one hpow_z
  have hord : Odd (orderOf (2 : ZMod d)) := (Nat.odd_iff.mpr hr_odd).of_dvd_nat hdvd
  exact ⟨hord, param_odd_orderOf_two_no_neg_one hd3 hord⟩

/-- **Verified 20-Modulus Instantiation (`[IJ3]`)**:
Every modulus `d ∈ [7, 23, 31, 47, 71, 73, 79, 89, 127, 151, 167, 191, 199, 223, 233, 239, 263, 271, 311, 337]`
(combining `16` primes `≡ 7 (mod 8)` and `4` primes `≡ 1 (mod 8)` with odd `ord_p(2)`: `73, 89, 233, 337`)
has `Odd (orderOf (2 : ZMod d))` AND `-1 ∉ ⟨2⟩ (mod d)`! -/
theorem param_ij3_twenty_moduli_odd_order_and_no_neg_one :
    ∀ d ∈ [7, 23, 31, 47, 71, 73, 79, 89, 127, 151, 167, 191, 199, 223, 233, 239, 263, 271, 311, 337],
      Odd (orderOf (2 : ZMod d)) ∧ ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1) := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 3) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 11) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 5) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 23) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 35) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 9) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 39) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 11) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 7) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 15) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 83) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 95) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 99) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 37) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 29) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 119) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 131) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 135) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 155) (by decide) (by decide) (by decide)
  · exact odd_order_and_no_neg_one_of_pow_witness (r := 21) (by decide) (by decide) (by decide)

/-- **Universal Predecessor-Free `1` Theorem (`-1 ∉ ⟨2⟩ (mod d)`, `d ∣ a`)**:
Whenever `d ∣ a` and `∀ e, ¬ (d ∣ 2^e + 1)`, NO integer `y` satisfies `a * y - 1 = 2^v` (`1` has ZERO `Syr_{a,-1}` predecessors!). -/
theorem param_no_neg_one_minus_no_pred_of_one {a d : ℕ} (hda : d ∣ a)
    (hno : ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) :
    ∀ y v : ℕ, a * y - 1 ≠ 2 ^ v := by
  intro y v heq
  have hpow_pos : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hay1 : 1 ≤ a * y := by omega
  have hadd : a * y = 2 ^ v + 1 := by omega
  have hdvd : d ∣ 2 ^ v + 1 := by rw [← hadd]; exact dvd_mul_of_dvd_left hda y
  exact hno v hdvd

/-- **Universal `-1 ∉ ⟨2⟩ (mod d)` No-`1`-in-Cycle & Forbidden-Coset Obstruction (`ax - 1`, ALL `m ≥ 1`)**:
Whenever `d ≥ 3` is odd, `d ∣ a`, and `∀ e, ¬ (d ∣ 2^e + 1)`:
1. For EVERY primitive `m`-cycle `c : SyrOddCycleAny a (-1) m` (`∀ m ≥ 1`) and EVERY `j : Fin m`:
   `c.x j ≠ 1`, `∀ s : ℕ, (c.x j : ZMod d) ≠ (2 : ZMod d) ^ s`, and `¬ (d ∣ c.x j - 1)`;
2. `ax - 1` has ZERO `1`-cycles (`SyrOddCycleAny a (-1) 1 → False`);
3. For EVERY (not necessarily primitive!) `AxbMCycle a (-1) l`, `C.t ⟨0, C.hm⟩ ≠ 1` AND `C.K ≠ 1`! -/
theorem param_no_neg_one_minus_cycle_obstructions {a d : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hda : d ∣ a) (hno : ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) :
    (∀ m : ℕ, ∀ c : SyrOddCycleAny a (-1) m, ∀ j : Fin m,
      c.x j ≠ 1 ∧ (∀ s : ℕ, (c.x j : ZMod d) ≠ (2 : ZMod d) ^ s) ∧ ¬ (d ∣ c.x j - 1)) ∧
    (SyrOddCycleAny a (-1) 1 → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle a (-1) l, C.t ⟨0, C.hm⟩ ≠ 1 ∧ C.K ≠ 1) := by
  have hz_no : ∀ e : ℕ, (2 : ZMod d) ^ e ≠ -1 := (no_dvd_pow_two_add_one_iff_zmod d).mp hno
  have hforbid : ∀ m : ℕ, ∀ c : SyrOddCycleAny a (-1) m, ∀ j : Fin m,
      c.x j ≠ 1 ∧ (∀ s : ℕ, (c.x j : ZMod d) ≠ (2 : ZMod d) ^ s) ∧ ¬ (d ∣ c.x j - 1) := by
    intro m c j
    obtain ⟨_, hstep_pow, _, _⟩ :=
      param_odd_divisor_cycle_residue_in_two_coset ha hd3 hd_odd hda (Or.inr rfl) c
    obtain ⟨e, _, he⟩ := hstep_pow j
    have hns : ∀ s : ℕ, (c.x j : ZMod d) ≠ (2 : ZMod d) ^ s := by
      intro s hs
      rw [hs, ← pow_add] at he
      exact hz_no (e + s) (by simpa using he)
    have hne1 : c.x j ≠ 1 := by
      intro h1
      have h0 := hns 0
      rw [h1] at h0
      exact h0 (by simp)
    have hndvd : ¬ (d ∣ c.x j - 1) := by
      intro hdvd
      have hx1 : 1 ≤ c.x j := c.hx_pos j
      have hz0 : ((c.x j - 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub hx1, Nat.cast_one] at hz0
      have hxeq : (c.x j : ZMod d) = (2 : ZMod d) ^ 0 := by
        rw [pow_zero]; exact sub_eq_zero.mp hz0
      exact hns 0 hxeq
    exact ⟨hne1, hns, hndvd⟩
  have hk1_empty : SyrOddCycleAny a (-1) 1 → False := by
    intro c
    have h1 := (syrOddCycleAny_k1_min_one ha (Or.inr rfl) c).1
    exact (hforbid 1 c ⟨0, c.hk⟩).1 h1
  refine ⟨hforbid, hk1_empty, ?_⟩
  intro l C
  obtain ⟨K_min, _, _, _, _, hdvd, _, c, hc0⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha ha_odd (Or.inr rfl) C
  refine ⟨?_, ?_⟩
  · intro h1
    rw [h1] at hc0
    exact (hforbid K_min c ⟨0, c.hk⟩).1 hc0
  · intro hK1
    rw [hK1] at hdvd
    have hKm1 : K_min = 1 := Nat.eq_one_of_dvd_one hdvd
    subst hKm1
    exact hk1_empty c

/-- **Universal `-1 ∉ ⟨2⟩ (mod d)` Forbidden-Coset Obstruction (`ax + 1`, ALL `m ≥ 1`)**:
Whenever `d ≥ 3` is odd, `d ∣ a`, and `∀ e, ¬ (d ∣ 2^e + 1)`, NO element of ANY `ax + 1` cycle
can lie in `-⟨2⟩ (mod d)` (in particular `¬ (d ∣ c.x j + 1)` — NO cycle element `≡ -1 (mod d)`!). -/
theorem param_no_neg_one_plus_forbids_neg_two_coset {a d m : ℕ}
    (ha : 3 ≤ a) (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) (hda : d ∣ a)
    (hno : ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) (c : SyrOddCycleAny a 1 m) (j : Fin m) :
    (∀ s : ℕ, (c.x j : ZMod d) ≠ -((2 : ZMod d) ^ s)) ∧ ¬ (d ∣ c.x j + 1) := by
  have hz_no : ∀ e : ℕ, (2 : ZMod d) ^ e ≠ -1 := (no_dvd_pow_two_add_one_iff_zmod d).mp hno
  obtain ⟨_, hstep_pow, _, _⟩ :=
    param_odd_divisor_cycle_residue_in_two_coset ha hd3 hd_odd hda (Or.inl rfl) c
  obtain ⟨e, _, he⟩ := hstep_pow j
  have hns : ∀ s : ℕ, (c.x j : ZMod d) ≠ -((2 : ZMod d) ^ s) := by
    intro s hs
    rw [hs, mul_neg, ← pow_add] at he
    have hneg : (2 : ZMod d) ^ (e + s) = -1 := by
      have : -((2 : ZMod d) ^ (e + s)) = 1 := by simpa using he
      calc (2 : ZMod d) ^ (e + s) = -(-((2 : ZMod d) ^ (e + s))) := (neg_neg _).symm
        _ = -1 := by rw [this]
    exact hz_no (e + s) hneg
  refine ⟨hns, ?_⟩
  intro hdvd
  have hz0 : ((c.x j + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz0
  have hxeq : (c.x j : ZMod d) = -((2 : ZMod d) ^ 0) := by
    rw [pow_zero]; exact eq_neg_of_add_eq_zero_left hz0
  exact hns 0 hxeq

/-- **Universal Sign-Disjointness Modulo `d` (`-1 ∉ ⟨2⟩ (mod d)`, `d ∣ a`)**:
Whenever `d ≥ 3` is odd, `d ∣ a`, and `∀ e, ¬ (d ∣ 2^e + 1)`, the residue classes mod `d` of ANY `ax + 1` cycle
and ANY `ax - 1` cycle are **strictly disjoint**: `∀ i j, (c₁.x i : ZMod d) ≠ (c₂.x j : ZMod d)`! -/
theorem param_no_neg_one_sign_disjoint_mod_d {a d m₁ m₂ : ℕ}
    (ha : 3 ≤ a) (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) (hda : d ∣ a)
    (hno : ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1))
    (c₁ : SyrOddCycleAny a 1 m₁) (c₂ : SyrOddCycleAny a (-1) m₂)
    (i : Fin m₁) (j : Fin m₂) :
    (c₁.x i : ZMod d) ≠ (c₂.x j : ZMod d) := by
  have hz_no : ∀ e : ℕ, (2 : ZMod d) ^ e ≠ -1 := (no_dvd_pow_two_add_one_iff_zmod d).mp hno
  obtain ⟨_, _, hcos1, _⟩ :=
    param_odd_divisor_cycle_residue_in_two_coset ha hd3 hd_odd hda (Or.inl rfl) c₁
  obtain ⟨_, hpow2, _, _⟩ :=
    param_odd_divisor_cycle_residue_in_two_coset ha hd3 hd_odd hda (Or.inr rfl) c₂
  obtain ⟨t, ht⟩ := hcos1 i
  obtain ⟨e, _, he⟩ := hpow2 j
  intro heq
  rw [← heq, ht] at he
  simp only [Int.cast_one, one_mul, Int.cast_neg] at he
  rw [← pow_add] at he
  exact hz_no (e + t) he

end UniversalOrderObstructions

/-!
## §3. CENTURY MILESTONE `1 ≤ K ≤ 100` Across ALL `[5..31]` (`420` New Sign-Cases → `2,800` Total, ZERO PNT)
-/

section CenturyFiveToThirtyOne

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
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hs1, hsk, rfl⟩
  | succ rem ih =>
    intro step step' cur' hs1 hsk h
    unfold walkChunkStep at h
    by_cases hble : Nat.ble ((syrStep2 a (decide (b = 1)))^[step] x₀) x₀ = true
    · simp only [hble, ↓reduceIte] at h
      have hle : (syrStep2 a (decide (b = 1)))^[step] x₀ ≤ x₀ := Nat.le_of_ble_eq_true hble
      by_cases hsk_eq : step = k
      · subst hsk_eq
        have hx_eq : (syrStep2 a (decide (b = 1)))^[step] x₀ = x₀ := by
          rw [horb]; congr 1; ext; exact Nat.mod_self step
        have hcond : (Nat.beq step step && Nat.beq ((syrStep2 a (decide (b = 1)))^[step] x₀) x₀) = true := by
          rw [hx_eq, Nat.beq_refl, Nat.beq_refl]; rfl
        simp only [hcond, ↓reduceIte] at h
        cases h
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
    intro step hs1 hsk h
    unfold walkExactKBlocks at h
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
      rw [hcur] at h
      exact ih p.1 hp1 hpk h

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
    rw [hx0_build] at hleaf
    simp only [hx0_lt, ↓reduceIte] at hleaf
    rw [← hx0_eq] at hleaf
    have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
    have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
    simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
    exact directExactKChunk_sound ha hb c' hmin_lt hleaf

private lemma pow31_lt_512 (k : ℕ) (hk : k ≤ 100) : (31 : ℕ) ^ k < (2 ^ 256) ^ 2 := by
  have h100 : (31 : ℕ) ^ 100 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 100 < (2 ^ 5) ^ 100 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (2 ^ 5) ^ 50 * (2 ^ 5) ^ 50 := by rw [← pow_add]
      _ = 2 ^ 250 * 2 ^ 250 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
      _ = (2 ^ 256) ^ 2 := (sq (2 ^ 256)).symm
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h100

/-! ### Direct-Return Macro Tables for `9x + 1` (`K ∈ {88, 94, 100}`) and `15x + 1` (`K ∈ {86, 97}`) -/

private def mac_9p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((((4, 13122, 59)))) ((((1, 576, 7))))) (cond (Nat.ble r 6) ((((3, 2916, 59)))) ((((2, 162, 5)))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((((5, 472392, 16871)))) ((((5, 118098, 5155))))) (cond (Nat.ble r 14) ((((3, 11664, 599)))) ((((4, 13122, 781))))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((((5, 118098, 7909)))) ((((4, 26244, 1967))))) (cond (Nat.ble r 22) ((((4, 13122, 1085)))) ((((3, 1458, 133)))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((((5, 118098, 11599)))) ((((4, 13122, 1393))))) (cond (Nat.ble r 30) ((((2, 2592, 295)))) ((((2, 648, 79)))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((((4, 13122, 1699)))) ((((4, 13122, 1805))))) (cond (Nat.ble r 38) ((((2, 324, 47)))) ((((2, 162, 25)))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((((4, 104976, 16871)))) ((((4, 13122, 2213))))) (cond (Nat.ble r 46) ((((6, 1062882, 187457)))) ((((3, 1458, 269))))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((((4, 13122, 2519)))) ((((3, 2916, 583))))) (cond (Nat.ble r 54) ((((4, 13122, 2725)))) ((((2, 162, 35)))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((((4, 13122, 2929)))) ((((3, 1458, 337))))) (cond (Nat.ble r 62) ((((5, 118098, 28211)))) ((((1, 288, 71))))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((((3, 1458, 371)))) ((((3, 1458, 383))))) (cond (Nat.ble r 70) ((((2, 648, 175)))) ((((1, 18, 5)))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((((7, 9565938, 2733125)))) ((((5, 236196, 69359))))) (cond (Nat.ble r 78) ((((5, 118098, 35591)))) ((((4, 26244, 8123))))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((((5, 236196, 74867)))) ((((3, 5832, 1895))))) (cond (Nat.ble r 86) ((((3, 1458, 485)))) ((((3, 2916, 995)))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((((5, 236196, 82247)))) ((((4, 26244, 9347))))) (cond (Nat.ble r 94) ((((4, 13122, 4775)))) ((((4, 13122, 4883)))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((((4, 26244, 9959)))) ((((3, 1458, 565))))) (cond (Nat.ble r 102) ((((1, 1152, 455)))) ((((2, 324, 131)))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((((6, 1062882, 436541)))) ((((4, 26244, 10987))))) (cond (Nat.ble r 110) ((((5, 118098, 50353)))) ((((3, 2916, 1267))))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((((4, 26244, 11599)))) ((((2, 1296, 583))))) (cond (Nat.ble r 118) ((((4, 26244, 12011)))) ((((2, 324, 151)))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((((4, 26244, 12419)))) ((((3, 2916, 1403))))) (cond (Nat.ble r 126) ((((4, 13122, 6415)))) ((((3, 1458, 725)))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((((3, 2916, 1471)))) ((((2, 162, 83))))) (cond (Nat.ble r 134) ((((4, 13122, 6827)))) ((((1, 36, 19)))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((((6, 1062882, 569401)))) ((((4, 52488, 28535))))) (cond (Nat.ble r 142) ((((4, 13122, 7235)))) ((((3, 5832, 3263))))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((((4, 52488, 29759)))) ((((5, 118098, 67901))))) (cond (Nat.ble r 150) ((((3, 2916, 1699)))) ((((2, 648, 383)))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((((4, 52488, 31399)))) ((((3, 5832, 3535))))) (cond (Nat.ble r 158) ((((3, 1458, 895)))) ((((3, 1458, 907)))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((((3, 5832, 3671)))) ((((3, 2916, 1859))))) (cond (Nat.ble r 166) ((((3, 1458, 941)))) ((((1, 72, 47)))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((((5, 118098, 78029)))) ((((3, 11664, 7799))))) (cond (Nat.ble r 174) ((((5, 236196, 159755)))) ((((2, 1296, 887))))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((((3, 11664, 8071)))) ((((4, 13122, 9185))))) (cond (Nat.ble r 182) ((((3, 5832, 4127)))) ((((1, 144, 103)))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((((3, 23328, 16871)))) ((((2, 2592, 1895))))) (cond (Nat.ble r 190) ((((4, 26244, 19391)))) ((((2, 162, 121))))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((((2, 5184, 3911)))) ((((2, 324, 247))))) (cond (Nat.ble r 198) ((((3, 1458, 1123)))) ((((0, 256, 199)))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((((6, 2125764, 1670243)))) ((((6, 1062882, 843557))))) (cond (Nat.ble r 206) ((((4, 26244, 21031)))) ((((5, 118098, 95603))))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((((6, 1062882, 868343)))) ((((4, 13122, 10825))))) (cond (Nat.ble r 214) ((((2, 1296, 1079)))) ((((4, 13122, 11039)))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((((6, 1062882, 901553)))) ((((5, 118098, 101111))))) (cond (Nat.ble r 222) ((((3, 2916, 2519)))) ((((3, 2916, 2543)))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((((5, 118098, 103865)))) ((((2, 648, 575))))) (cond (Nat.ble r 230) ((((2, 162, 145)))) ((((3, 1458, 1319)))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((((5, 236196, 215107)))) ((((5, 118098, 108491))))) (cond (Nat.ble r 238) ((((4, 52488, 48623)))) ((((4, 13122, 12263))))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((((5, 118098, 111245)))) ((((3, 1458, 1385))))) (cond (Nat.ble r 246) ((((5, 118098, 113099)))) ((((3, 1458, 1409)))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((((5, 118098, 114935)))) ((((4, 13122, 12875))))) (cond (Nat.ble r 254) ((((3, 5832, 5767)))) ((((2, 324, 323))))))))))
private lemma check_mac_9p : checkMacTable 9 true mac_9p = true := by decide
private lemma hpow_9p : fastPowR 9 10 100 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_9p : List (ℕ × ℕ) := [(88, 303), (94, 557), (100, 2138)]
private lemma ksB_9p_sort : strictSorted (ksB_9p.map Prod.fst) = true := by decide
private lemma ksB_9p_ok : ksB_9p.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 100 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 9 true kb.2 kb.1) = true := by decide
private def chk_9p (j : ℕ) : Bool := checkDRChunk 9 true mac_9p ksB_9p 16 5 (j * 2 ^ 5)

private lemma dr_9p_act_d1_0 : allTree chk_9p 1 0 = true := by decide
private lemma dr_9p_act_d1_2 : allTree chk_9p 1 2 = true := by decide
private lemma dr_9p_act_d1_4 : allTree chk_9p 1 4 = true := by decide
private lemma dr_9p_act_d1_6 : allTree chk_9p 1 6 = true := by decide
private lemma dr_9p_act_d1_8 : allTree chk_9p 1 8 = true := by decide
private lemma dr_9p_act_d1_10 : allTree chk_9p 1 10 = true := by decide
private lemma dr_9p_act_d1_12 : allTree chk_9p 1 12 = true := by decide
private lemma dr_9p_act_d1_14 : allTree chk_9p 1 14 = true := by decide
private lemma dr_9p_act_d1_16 : allTree chk_9p 1 16 = true := by decide
private lemma dr_9p_act_d1_18 : allTree chk_9p 1 18 = true := by decide
private lemma dr_9p_act_d1_20 : allTree chk_9p 1 20 = true := by decide
private lemma dr_9p_act_d1_22 : allTree chk_9p 1 22 = true := by decide
private lemma dr_9p_act_d1_24 : allTree chk_9p 1 24 = true := by decide
private lemma dr_9p_act_d1_26 : allTree chk_9p 1 26 = true := by decide
private lemma dr_9p_act_d1_28 : allTree chk_9p 1 28 = true := by decide
private lemma dr_9p_act_d1_30 : allTree chk_9p 1 30 = true := by decide
private lemma dr_9p_act_d1_32 : allTree chk_9p 1 32 = true := by decide
private lemma dr_9p_emp_d1_34 : allTree chk_9p 1 34 = true := by decide
private lemma dr_9p_emp_d2_36 : allTree chk_9p 2 36 = true := by decide
private lemma dr_9p_emp_d3_40 : allTree chk_9p 3 40 = true := by decide
private lemma dr_9p_emp_d4_48 : allTree chk_9p 4 48 = true := by decide
private lemma dr_9p_chunks_ok : allTree chk_9p 6 0 = true := by
  have n_d2_0 : allTree chk_9p 2 0 = true := allTree_succ_intro dr_9p_act_d1_0 dr_9p_act_d1_2
  have n_d2_4 : allTree chk_9p 2 4 = true := allTree_succ_intro dr_9p_act_d1_4 dr_9p_act_d1_6
  have n_d3_0 : allTree chk_9p 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d2_8 : allTree chk_9p 2 8 = true := allTree_succ_intro dr_9p_act_d1_8 dr_9p_act_d1_10
  have n_d2_12 : allTree chk_9p 2 12 = true := allTree_succ_intro dr_9p_act_d1_12 dr_9p_act_d1_14
  have n_d3_8 : allTree chk_9p 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_9p 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d2_16 : allTree chk_9p 2 16 = true := allTree_succ_intro dr_9p_act_d1_16 dr_9p_act_d1_18
  have n_d2_20 : allTree chk_9p 2 20 = true := allTree_succ_intro dr_9p_act_d1_20 dr_9p_act_d1_22
  have n_d3_16 : allTree chk_9p 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d2_24 : allTree chk_9p 2 24 = true := allTree_succ_intro dr_9p_act_d1_24 dr_9p_act_d1_26
  have n_d2_28 : allTree chk_9p 2 28 = true := allTree_succ_intro dr_9p_act_d1_28 dr_9p_act_d1_30
  have n_d3_24 : allTree chk_9p 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_9p 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_9p 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d2_32 : allTree chk_9p 2 32 = true := allTree_succ_intro dr_9p_act_d1_32 dr_9p_emp_d1_34
  have n_d3_32 : allTree chk_9p 3 32 = true := allTree_succ_intro n_d2_32 dr_9p_emp_d2_36
  have n_d4_32 : allTree chk_9p 4 32 = true := allTree_succ_intro n_d3_32 dr_9p_emp_d3_40
  have n_d5_32 : allTree chk_9p 5 32 = true := allTree_succ_intro n_d4_32 dr_9p_emp_d4_48
  have n_d6_0 : allTree chk_9p 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private lemma dr_9p_88_empty : SyrOddCycleAny 9 1 88 → False := fun c =>
  checkDRList_sound (a := 9) (k_hi := 100) (dOdd := 5) (dChunks := 6)
    (b := 1) (macT := mac_9p) (ksB := ksB_9p) (blocks := 16) (B := 303)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_9p check_mac_9p ksB_9p_sort ksB_9p_ok dr_9p_chunks_ok (by decide) c

private lemma dr_9p_94_empty : SyrOddCycleAny 9 1 94 → False := fun c =>
  checkDRList_sound (a := 9) (k_hi := 100) (dOdd := 5) (dChunks := 6)
    (b := 1) (macT := mac_9p) (ksB := ksB_9p) (blocks := 16) (B := 557)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_9p check_mac_9p ksB_9p_sort ksB_9p_ok dr_9p_chunks_ok (by decide) c

private lemma dr_9p_100_empty : SyrOddCycleAny 9 1 100 → False := fun c =>
  checkDRList_sound (a := 9) (k_hi := 100) (dOdd := 5) (dChunks := 6)
    (b := 1) (macT := mac_9p) (ksB := ksB_9p) (blocks := 16) (B := 2138)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_9p check_mac_9p ksB_9p_sort ksB_9p_ok dr_9p_chunks_ok (by decide) c

private def mac_15p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((((1, 240, 1)))) ((((4, 101250, 1217))))) (cond (Nat.ble r 6) ((((3, 54000, 1073)))) ((((5, 1518750, 41993)))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((((1, 480, 17)))) ((((4, 101250, 4381))))) (cond (Nat.ble r 14) ((((2, 450, 23)))) ((((2, 900, 53))))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((((0, 256, 17)))) ((((3, 6750, 503))))) (cond (Nat.ble r 22) ((((2, 7200, 593)))) ((((3, 13500, 1217)))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((((2, 3600, 353)))) ((((5, 1518750, 160637))))) (cond (Nat.ble r 30) ((((3, 6750, 767)))) ((((4, 101250, 12293)))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((((2, 1800, 233)))) ((((5, 1518750, 208099))))) (cond (Nat.ble r 38) ((((4, 405000, 58673)))) ((((5, 3037500, 463673)))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((((2, 1800, 289)))) ((((5, 1518750, 255559))))) (cond (Nat.ble r 46) ((((3, 6750, 1189)))) ((((4, 101250, 18623))))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((((2, 900, 173)))) ((((5, 1518750, 303023))))) (cond (Nat.ble r 54) ((((4, 202500, 41993)))) ((((3, 27000, 5809)))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((((4, 202500, 45173)))) ((((7, 341718750, 78858173))))) (cond (Nat.ble r 62) ((((5, 1518750, 362423)))) ((((4, 101250, 24949))))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((((2, 900, 229)))) ((((5, 1518750, 397943))))) (cond (Nat.ble r 70) ((((4, 202500, 54649)))) ((((3, 54000, 14993)))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((((2, 900, 257)))) ((((5, 1518750, 445403))))) (cond (Nat.ble r 78) ((((3, 6750, 2033)))) ((((2, 450, 139))))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((((2, 450, 143)))) ((((3, 13500, 4381))))) (cond (Nat.ble r 86) ((((4, 101250, 33653)))) ((((2, 7200, 2449)))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((((4, 101250, 35243)))) ((((5, 3037500, 1080649))))) (cond (Nat.ble r 94) ((((3, 13500, 4909)))) ((((3, 6750, 2507)))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((((4, 101250, 38423)))) ((((5, 3037500, 1175573))))) (cond (Nat.ble r 102) ((((6, 22781250, 8995673)))) ((((4, 405000, 163073)))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((((4, 101250, 41573)))) ((((5, 3037500, 1270493))))) (cond (Nat.ble r 110) ((((3, 13500, 5753)))) ((((3, 6750, 2929))))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((((2, 450, 199)))) ((((3, 27000, 12137))))) (cond (Nat.ble r 118) ((((4, 101250, 46309)))) ((((4, 202500, 94193)))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((((4, 101250, 47899)))) ((((5, 6075000, 2920673))))) (cond (Nat.ble r 126) ((((3, 27000, 13193)))) ((((5, 1518750, 753923)))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((((2, 450, 227)))) ((((3, 54000, 27649))))) (cond (Nat.ble r 134) ((((4, 101250, 52637)))) ((((4, 202500, 106849)))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((((2, 450, 241)))) ((((3, 108000, 58673))))) (cond (Nat.ble r 142) ((((1, 960, 529)))) ((((3, 6750, 3773))))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((((1, 30, 17)))) ((((2, 14400, 8273))))) (cond (Nat.ble r 150) ((((3, 6750, 3931)))) ((((4, 101250, 59753)))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((((3, 6750, 4037)))) ((((4, 810000, 490673))))) (cond (Nat.ble r 158) ((((2, 3600, 2209)))) ((((3, 13500, 8389)))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((((3, 6750, 4249)))) ((((4, 405000, 257993))))) (cond (Nat.ble r 166) ((((5, 1518750, 979399)))) ((((6, 22781250, 14868173)))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((((3, 6750, 4459)))) ((((4, 405000, 270649))))) (cond (Nat.ble r 174) ((((2, 1800, 1217)))) ((((3, 13500, 9233))))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((((3, 6750, 4673)))) ((((4, 202500, 141653))))) (cond (Nat.ble r 182) ((((5, 1518750, 1074323)))) ((((4, 101250, 72409)))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((((5, 1518750, 1098173)))) ((((6, 45562500, 33295673))))) (cond (Nat.ble r 190) ((((4, 202500, 149573)))) ((((3, 27000, 20153))))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((((3, 6750, 5093)))) ((((4, 202500, 154309))))) (cond (Nat.ble r 198) ((((5, 1518750, 1169243)))) ((((4, 101250, 78737)))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((((3, 6750, 5303)))) ((((4, 202500, 160637))))) (cond (Nat.ble r 206) ((((2, 900, 721)))) ((((1, 1920, 1553))))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((((1, 60, 49)))) ((((4, 101250, 83483))))) (cond (Nat.ble r 214) ((((3, 13500, 11237)))) ((((3, 6750, 5671)))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((((3, 13500, 11449)))) ((((6, 22781250, 19495493))))) (cond (Nat.ble r 222) ((((4, 101250, 87443)))) ((((2, 3600, 3137)))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((((3, 13500, 11873)))) ((((6, 22781250, 20207423))))) (cond (Nat.ble r 230) ((((5, 3037500, 2718173)))) ((((5, 1518750, 1370899)))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((((3, 13500, 12293)))) ((((6, 22781250, 20919323))))) (cond (Nat.ble r 238) ((((4, 101250, 93773)))) ((((2, 1800, 1681))))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((((1, 120, 113)))) ((((4, 101250, 96139))))) (cond (Nat.ble r 246) ((((3, 27000, 25849)))) ((((5, 1518750, 1465823)))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((((3, 27000, 26273)))) ((((6, 22781250, 22343149))))) (cond (Nat.ble r 254) ((((4, 101250, 100099)))) ((((4, 202500, 201773))))))))))
private lemma check_mac_15p : checkMacTable 15 true mac_15p = true := by decide
private lemma hpow_15p : fastPowR 15 10 97 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_15p : List (ℕ × ℕ) := [(86, 1117), (97, 296)]
private lemma ksB_15p_sort : strictSorted (ksB_15p.map Prod.fst) = true := by decide
private lemma ksB_15p_ok : ksB_15p.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 97 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 15 true kb.2 kb.1) = true := by decide
private def chk_15p (j : ℕ) : Bool := checkDRChunk 15 true mac_15p ksB_15p 16 5 (j * 2 ^ 5)

private lemma dr_15p_act_d1_0 : allTree chk_15p 1 0 = true := by decide
private lemma dr_15p_act_d1_2 : allTree chk_15p 1 2 = true := by decide
private lemma dr_15p_act_d1_4 : allTree chk_15p 1 4 = true := by decide
private lemma dr_15p_act_d1_6 : allTree chk_15p 1 6 = true := by decide
private lemma dr_15p_act_d1_8 : allTree chk_15p 1 8 = true := by decide
private lemma dr_15p_act_d1_10 : allTree chk_15p 1 10 = true := by decide
private lemma dr_15p_act_d1_12 : allTree chk_15p 1 12 = true := by decide
private lemma dr_15p_act_d1_14 : allTree chk_15p 1 14 = true := by decide
private lemma dr_15p_act_d1_16 : allTree chk_15p 1 16 = true := by decide
private lemma dr_15p_emp_d1_18 : allTree chk_15p 1 18 = true := by decide
private lemma dr_15p_emp_d2_20 : allTree chk_15p 2 20 = true := by decide
private lemma dr_15p_emp_d3_24 : allTree chk_15p 3 24 = true := by decide
private lemma dr_15p_chunks_ok : allTree chk_15p 5 0 = true := by
  have n_d2_0 : allTree chk_15p 2 0 = true := allTree_succ_intro dr_15p_act_d1_0 dr_15p_act_d1_2
  have n_d2_4 : allTree chk_15p 2 4 = true := allTree_succ_intro dr_15p_act_d1_4 dr_15p_act_d1_6
  have n_d3_0 : allTree chk_15p 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d2_8 : allTree chk_15p 2 8 = true := allTree_succ_intro dr_15p_act_d1_8 dr_15p_act_d1_10
  have n_d2_12 : allTree chk_15p 2 12 = true := allTree_succ_intro dr_15p_act_d1_12 dr_15p_act_d1_14
  have n_d3_8 : allTree chk_15p 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_15p 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d2_16 : allTree chk_15p 2 16 = true := allTree_succ_intro dr_15p_act_d1_16 dr_15p_emp_d1_18
  have n_d3_16 : allTree chk_15p 3 16 = true := allTree_succ_intro n_d2_16 dr_15p_emp_d2_20
  have n_d4_16 : allTree chk_15p 4 16 = true := allTree_succ_intro n_d3_16 dr_15p_emp_d3_24
  have n_d5_0 : allTree chk_15p 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private lemma dr_15p_86_empty : SyrOddCycleAny 15 1 86 → False := fun c =>
  checkDRList_sound (a := 15) (k_hi := 97) (dOdd := 5) (dChunks := 5)
    (b := 1) (macT := mac_15p) (ksB := ksB_15p) (blocks := 16) (B := 1117)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_15p check_mac_15p ksB_15p_sort ksB_15p_ok dr_15p_chunks_ok (by decide) c

private lemma dr_15p_97_empty : SyrOddCycleAny 15 1 97 → False := fun c =>
  checkDRList_sound (a := 15) (k_hi := 97) (dOdd := 5) (dChunks := 5)
    (b := 1) (macT := mac_15p) (ksB := ksB_15p) (blocks := 16) (B := 296)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_15p check_mac_15p ksB_15p_sort ksB_15p_ok dr_15p_chunks_ok (by decide) c

/-! ### Complete `C.K = 86..100` Closures Across `[5..31]` (`420` Sign-Cases, `0` Primitive Cycles) -/

private lemma k86_9p_ok : checkFixedKSignChunk 9 true 86 7 = true := by decide
private lemma k86_9m_ok : checkFixedKSignChunk 9 false 86 7 = true := by decide
private lemma k86_13p_ok : checkFixedKSignChunk 13 true 86 7 = true := by decide
private lemma k86_13m_ok : checkFixedKSignChunk 13 false 86 7 = true := by decide
private lemma k86_15m_ok : checkFixedKSignChunk 15 false 86 7 = true := by decide
private lemma k86_17p_ok : checkFixedKSignChunk 17 true 86 7 = true := by decide
private lemma k86_17m_ok : checkFixedKSignChunk 17 false 86 7 = true := by decide
private lemma k86_19p_ok : checkFixedKSignChunk 19 true 86 7 = true := by decide
private lemma k86_19m_ok : checkFixedKSignChunk 19 false 86 7 = true := by decide

/-- Unbounded `C.K = 86` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightySix_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 86 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 86 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 86) (pow31_lt_512 86 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 86 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 86 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 86 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 86 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k86_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k86_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 86 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 86 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k86_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k86_13m_ok c
  · rcases hb with rfl | rfl
    · exact dr_15p_86_empty c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k86_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k86_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k86_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k86_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k86_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 86 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 86 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 86 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 86 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 86 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 86 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 86 (by decide) (by decide) c

private lemma k87_9p_ok : checkFixedKSignChunk 9 true 87 7 = true := by decide
private lemma k87_9m_ok : checkFixedKSignChunk 9 false 87 7 = true := by decide
private lemma k87_13p_ok : checkFixedKSignChunk 13 true 87 7 = true := by decide
private lemma k87_13m_ok : checkFixedKSignChunk 13 false 87 7 = true := by decide
private lemma k87_15p_ok : checkFixedKSignChunk 15 true 87 7 = true := by decide
private lemma k87_15m_ok : checkFixedKSignChunk 15 false 87 7 = true := by decide
private lemma k87_17p_ok : checkFixedKSignChunk 17 true 87 7 = true := by decide
private lemma k87_17m_ok : checkFixedKSignChunk 17 false 87 7 = true := by decide
private lemma k87_19p_ok : checkFixedKSignChunk 19 true 87 7 = true := by decide
private lemma k87_19m_ok : checkFixedKSignChunk 19 false 87 7 = true := by decide

/-- Unbounded `C.K = 87` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightySeven_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 87 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 87 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 87) (pow31_lt_512 87 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 87 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 87 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 87 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 87 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k87_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k87_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 87 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 87 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k87_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k87_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k87_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k87_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k87_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k87_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k87_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k87_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 87 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 87 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 87 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 87 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 87 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 87 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 87 (by decide) (by decide) c

private lemma k88_9m_ok : checkFixedKSignChunk 9 false 88 7 = true := by decide
private lemma k88_13p_ok : checkFixedKSignChunk 13 true 88 7 = true := by decide
private lemma k88_13m_ok : checkFixedKSignChunk 13 false 88 7 = true := by decide
private lemma k88_15p_ok : checkFixedKSignChunk 15 true 88 7 = true := by decide
private lemma k88_15m_ok : checkFixedKSignChunk 15 false 88 7 = true := by decide
private lemma k88_17p_ok : checkFixedKSignChunk 17 true 88 7 = true := by decide
private lemma k88_17m_ok : checkFixedKSignChunk 17 false 88 7 = true := by decide
private lemma k88_19p_ok : checkFixedKSignChunk 19 true 88 7 = true := by decide
private lemma k88_19m_ok : checkFixedKSignChunk 19 false 88 7 = true := by decide

/-- Unbounded `C.K = 88` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyEight_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 88 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 88 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 88) (pow31_lt_512 88 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 88 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 88 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 88 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 88 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact dr_9p_88_empty c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k88_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 88 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 88 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k88_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k88_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k88_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k88_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k88_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k88_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k88_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k88_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 88 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 88 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 88 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 88 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 88 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 88 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 88 (by decide) (by decide) c

private lemma k89_9p_ok : checkFixedKSignChunk 9 true 89 7 = true := by decide
private lemma k89_9m_ok : checkFixedKSignChunk 9 false 89 7 = true := by decide
private lemma k89_13p_ok : checkFixedKSignChunk 13 true 89 7 = true := by decide
private lemma k89_13m_ok : checkFixedKSignChunk 13 false 89 7 = true := by decide
private lemma k89_15p_ok : checkFixedKSignChunk 15 true 89 7 = true := by decide
private lemma k89_15m_ok : checkFixedKSignChunk 15 false 89 7 = true := by decide
private lemma k89_17p_ok : checkFixedKSignChunk 17 true 89 7 = true := by decide
private lemma k89_17m_ok : checkFixedKSignChunk 17 false 89 7 = true := by decide
private lemma k89_19p_ok : checkFixedKSignChunk 19 true 89 7 = true := by decide
private lemma k89_19m_ok : checkFixedKSignChunk 19 false 89 7 = true := by decide

/-- Unbounded `C.K = 89` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyNine_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 89 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 89 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 89) (pow31_lt_512 89 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 89 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 89 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 89 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 89 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k89_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k89_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 89 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 89 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k89_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k89_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k89_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k89_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k89_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k89_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k89_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k89_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 89 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 89 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 89 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 89 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 89 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 89 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 89 (by decide) (by decide) c

private lemma k90_9p_ok : checkFixedKSignChunk 9 true 90 7 = true := by decide
private lemma k90_9m_ok : checkFixedKSignChunk 9 false 90 7 = true := by decide
private lemma k90_13p_ok : checkFixedKSignChunk 13 true 90 7 = true := by decide
private lemma k90_13m_ok : checkFixedKSignChunk 13 false 90 7 = true := by decide
private lemma k90_15p_ok : checkFixedKSignChunk 15 true 90 7 = true := by decide
private lemma k90_15m_ok : checkFixedKSignChunk 15 false 90 7 = true := by decide
private lemma k90_17p_ok : checkFixedKSignChunk 17 true 90 7 = true := by decide
private lemma k90_17m_ok : checkFixedKSignChunk 17 false 90 7 = true := by decide
private lemma k90_19p_ok : checkFixedKSignChunk 19 true 90 7 = true := by decide
private lemma k90_19m_ok : checkFixedKSignChunk 19 false 90 7 = true := by decide

/-- Unbounded `C.K = 90` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninety_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 90 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 90 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 90) (pow31_lt_512 90 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 90 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 90 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 90 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 90 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k90_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k90_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 90 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 90 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k90_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k90_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k90_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k90_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k90_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k90_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k90_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k90_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 90 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 90 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 90 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 90 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 90 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 90 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 90 (by decide) (by decide) c

private lemma k91_9p_ok : checkFixedKSignChunk 9 true 91 7 = true := by decide
private lemma k91_9m_ok : checkFixedKSignChunk 9 false 91 7 = true := by decide
private lemma k91_13p_ok : checkFixedKSignChunk 13 true 91 7 = true := by decide
private lemma k91_13m_ok : checkFixedKSignChunk 13 false 91 7 = true := by decide
private lemma k91_15p_ok : checkFixedKSignChunk 15 true 91 7 = true := by decide
private lemma k91_15m_ok : checkFixedKSignChunk 15 false 91 7 = true := by decide
private lemma k91_17p_ok : checkFixedKSignChunk 17 true 91 7 = true := by decide
private lemma k91_17m_ok : checkFixedKSignChunk 17 false 91 7 = true := by decide
private lemma k91_19p_ok : checkFixedKSignChunk 19 true 91 7 = true := by decide
private lemma k91_19m_ok : checkFixedKSignChunk 19 false 91 7 = true := by decide

/-- Unbounded `C.K = 91` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyOne_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 91 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 91 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 91) (pow31_lt_512 91 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 91 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 91 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 91 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 91 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k91_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k91_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 91 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 91 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k91_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k91_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k91_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k91_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k91_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k91_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k91_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k91_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 91 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 91 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 91 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 91 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 91 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 91 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 91 (by decide) (by decide) c

private lemma k92_9p_ok : checkFixedKSignChunk 9 true 92 7 = true := by decide
private lemma k92_9m_ok : checkFixedKSignChunk 9 false 92 7 = true := by decide
private lemma k92_13p_ok : checkFixedKSignChunk 13 true 92 7 = true := by decide
private lemma k92_13m_ok : checkFixedKSignChunk 13 false 92 7 = true := by decide
private lemma k92_15p_ok : checkFixedKSignChunk 15 true 92 7 = true := by decide
private lemma k92_15m_ok : checkFixedKSignChunk 15 false 92 7 = true := by decide
private lemma k92_17p_ok : checkFixedKSignChunk 17 true 92 7 = true := by decide
private lemma k92_17m_ok : checkFixedKSignChunk 17 false 92 7 = true := by decide
private lemma k92_19p_ok : checkFixedKSignChunk 19 true 92 7 = true := by decide
private lemma k92_19m_ok : checkFixedKSignChunk 19 false 92 7 = true := by decide

/-- Unbounded `C.K = 92` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyTwo_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 92 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 92 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 92) (pow31_lt_512 92 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 92 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 92 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 92 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 92 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k92_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k92_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 92 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 92 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k92_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k92_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k92_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k92_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k92_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k92_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k92_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k92_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 92 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 92 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 92 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 92 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 92 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 92 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 92 (by decide) (by decide) c

private lemma k93_9p_ok : checkFixedKSignChunk 9 true 93 7 = true := by decide
private lemma k93_9m_ok : checkFixedKSignChunk 9 false 93 7 = true := by decide
private lemma k93_13p_ok : checkFixedKSignChunk 13 true 93 7 = true := by decide
private lemma k93_13m_ok : checkFixedKSignChunk 13 false 93 7 = true := by decide
private lemma k93_15p_ok : checkFixedKSignChunk 15 true 93 7 = true := by decide
private lemma k93_15m_ok : checkFixedKSignChunk 15 false 93 7 = true := by decide
private lemma k93_17p_ok : checkFixedKSignChunk 17 true 93 7 = true := by decide
private lemma k93_17m_ok : checkFixedKSignChunk 17 false 93 7 = true := by decide
private lemma k93_19p_ok : checkFixedKSignChunk 19 true 93 7 = true := by decide
private lemma k93_19m_ok : checkFixedKSignChunk 19 false 93 7 = true := by decide

/-- Unbounded `C.K = 93` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyThree_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 93 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 93 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 93) (pow31_lt_512 93 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 93 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 93 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 93 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 93 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k93_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k93_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 93 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 93 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k93_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k93_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k93_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k93_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k93_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k93_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k93_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k93_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 93 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 93 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 93 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 93 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 93 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 93 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 93 (by decide) (by decide) c

private lemma k94_9m_ok : checkFixedKSignChunk 9 false 94 7 = true := by decide
private lemma k94_13p_ok : checkFixedKSignChunk 13 true 94 7 = true := by decide
private lemma k94_13m_ok : checkFixedKSignChunk 13 false 94 7 = true := by decide
private lemma k94_15p_ok : checkFixedKSignChunk 15 true 94 7 = true := by decide
private lemma k94_15m_ok : checkFixedKSignChunk 15 false 94 7 = true := by decide
private lemma k94_17p_ok : checkFixedKSignChunk 17 true 94 7 = true := by decide
private lemma k94_17m_ok : checkFixedKSignChunk 17 false 94 7 = true := by decide
private lemma k94_19p_ok : checkFixedKSignChunk 19 true 94 7 = true := by decide
private lemma k94_19m_ok : checkFixedKSignChunk 19 false 94 7 = true := by decide

/-- Unbounded `C.K = 94` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyFour_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 94 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 94 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 94) (pow31_lt_512 94 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 94 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 94 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 94 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 94 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact dr_9p_94_empty c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k94_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 94 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 94 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k94_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k94_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k94_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k94_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k94_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k94_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k94_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k94_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 94 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 94 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 94 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 94 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 94 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 94 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 94 (by decide) (by decide) c

private lemma k95_9p_ok : checkFixedKSignChunk 9 true 95 7 = true := by decide
private lemma k95_9m_ok : checkFixedKSignChunk 9 false 95 7 = true := by decide
private lemma k95_13p_ok : checkFixedKSignChunk 13 true 95 7 = true := by decide
private lemma k95_13m_ok : checkFixedKSignChunk 13 false 95 7 = true := by decide
private lemma k95_15p_ok : checkFixedKSignChunk 15 true 95 7 = true := by decide
private lemma k95_15m_ok : checkFixedKSignChunk 15 false 95 7 = true := by decide
private lemma k95_17p_ok : checkFixedKSignChunk 17 true 95 7 = true := by decide
private lemma k95_17m_ok : checkFixedKSignChunk 17 false 95 7 = true := by decide
private lemma k95_19p_ok : checkFixedKSignChunk 19 true 95 7 = true := by decide
private lemma k95_19m_ok : checkFixedKSignChunk 19 false 95 7 = true := by decide

/-- Unbounded `C.K = 95` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyFive_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 95 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 95 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 95) (pow31_lt_512 95 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 95 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 95 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 95 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 95 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k95_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k95_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 95 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 95 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k95_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k95_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k95_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k95_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k95_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k95_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k95_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k95_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 95 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 95 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 95 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 95 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 95 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 95 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 95 (by decide) (by decide) c

private lemma k96_9p_ok : checkFixedKSignChunk 9 true 96 7 = true := by decide
private lemma k96_9m_ok : checkFixedKSignChunk 9 false 96 7 = true := by decide
private lemma k96_13p_ok : checkFixedKSignChunk 13 true 96 7 = true := by decide
private lemma k96_13m_ok : checkFixedKSignChunk 13 false 96 7 = true := by decide
private lemma k96_15p_ok : checkFixedKSignChunk 15 true 96 7 = true := by decide
private lemma k96_15m_ok : checkFixedKSignChunk 15 false 96 7 = true := by decide
private lemma k96_17p_ok : checkFixedKSignChunk 17 true 96 7 = true := by decide
private lemma k96_17m_ok : checkFixedKSignChunk 17 false 96 7 = true := by decide
private lemma k96_19p_ok : checkFixedKSignChunk 19 true 96 7 = true := by decide
private lemma k96_19m_ok : checkFixedKSignChunk 19 false 96 7 = true := by decide

/-- Unbounded `C.K = 96` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetySix_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 96 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 96 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 96) (pow31_lt_512 96 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 96 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 96 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 96 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 96 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k96_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k96_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 96 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 96 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k96_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k96_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k96_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k96_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k96_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k96_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k96_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k96_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 96 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 96 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 96 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 96 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 96 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 96 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 96 (by decide) (by decide) c

private lemma k97_9p_ok : checkFixedKSignChunk 9 true 97 7 = true := by decide
private lemma k97_9m_ok : checkFixedKSignChunk 9 false 97 7 = true := by decide
private lemma k97_13p_ok : checkFixedKSignChunk 13 true 97 7 = true := by decide
private lemma k97_13m_ok : checkFixedKSignChunk 13 false 97 7 = true := by decide
private lemma k97_15m_ok : checkFixedKSignChunk 15 false 97 7 = true := by decide
private lemma k97_17p_ok : checkFixedKSignChunk 17 true 97 7 = true := by decide
private lemma k97_17m_ok : checkFixedKSignChunk 17 false 97 7 = true := by decide
private lemma k97_19p_ok : checkFixedKSignChunk 19 true 97 7 = true := by decide
private lemma k97_19m_ok : checkFixedKSignChunk 19 false 97 7 = true := by decide

/-- Unbounded `C.K = 97` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetySeven_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 97 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 97 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 97) (pow31_lt_512 97 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 97 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 97 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 97 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 97 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k97_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k97_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 97 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 97 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k97_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k97_13m_ok c
  · rcases hb with rfl | rfl
    · exact dr_15p_97_empty c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k97_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k97_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k97_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k97_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k97_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 97 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 97 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 97 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 97 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 97 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 97 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 97 (by decide) (by decide) c

private lemma k98_9p_ok : checkFixedKSignChunk 9 true 98 7 = true := by decide
private lemma k98_9m_ok : checkFixedKSignChunk 9 false 98 7 = true := by decide
private lemma k98_13p_ok : checkFixedKSignChunk 13 true 98 7 = true := by decide
private lemma k98_13m_ok : checkFixedKSignChunk 13 false 98 7 = true := by decide
private lemma k98_15p_ok : checkFixedKSignChunk 15 true 98 7 = true := by decide
private lemma k98_15m_ok : checkFixedKSignChunk 15 false 98 7 = true := by decide
private lemma k98_17p_ok : checkFixedKSignChunk 17 true 98 7 = true := by decide
private lemma k98_17m_ok : checkFixedKSignChunk 17 false 98 7 = true := by decide
private lemma k98_19p_ok : checkFixedKSignChunk 19 true 98 7 = true := by decide
private lemma k98_19m_ok : checkFixedKSignChunk 19 false 98 7 = true := by decide

/-- Unbounded `C.K = 98` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyEight_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 98 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 98 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 98) (pow31_lt_512 98 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 98 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 98 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 98 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 98 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k98_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k98_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 98 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 98 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k98_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k98_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k98_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k98_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k98_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k98_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k98_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k98_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 98 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 98 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 98 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 98 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 98 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 98 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 98 (by decide) (by decide) c

private lemma k99_9p_ok : checkFixedKSignChunk 9 true 99 7 = true := by decide
private lemma k99_9m_ok : checkFixedKSignChunk 9 false 99 7 = true := by decide
private lemma k99_13p_ok : checkFixedKSignChunk 13 true 99 7 = true := by decide
private lemma k99_13m_ok : checkFixedKSignChunk 13 false 99 7 = true := by decide
private lemma k99_15p_ok : checkFixedKSignChunk 15 true 99 7 = true := by decide
private lemma k99_15m_ok : checkFixedKSignChunk 15 false 99 7 = true := by decide
private lemma k99_17p_ok : checkFixedKSignChunk 17 true 99 7 = true := by decide
private lemma k99_17m_ok : checkFixedKSignChunk 17 false 99 7 = true := by decide
private lemma k99_19p_ok : checkFixedKSignChunk 19 true 99 7 = true := by decide
private lemma k99_19m_ok : checkFixedKSignChunk 19 false 99 7 = true := by decide

/-- Unbounded `C.K = 99` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_ninetyNine_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 99 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 99 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 99) (pow31_lt_512 99 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 99 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 99 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 99 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 99 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k99_9p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k99_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 99 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 99 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k99_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k99_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k99_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k99_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k99_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k99_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k99_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k99_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 99 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 99 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 99 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 99 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 99 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 99 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 99 (by decide) (by decide) c

private lemma k100_9m_ok : checkFixedKSignChunk 9 false 100 7 = true := by decide
private lemma k100_13p_ok : checkFixedKSignChunk 13 true 100 7 = true := by decide
private lemma k100_13m_ok : checkFixedKSignChunk 13 false 100 7 = true := by decide
private lemma k100_15p_ok : checkFixedKSignChunk 15 true 100 7 = true := by decide
private lemma k100_15m_ok : checkFixedKSignChunk 15 false 100 7 = true := by decide
private lemma k100_17p_ok : checkFixedKSignChunk 17 true 100 7 = true := by decide
private lemma k100_17m_ok : checkFixedKSignChunk 17 false 100 7 = true := by decide
private lemma k100_19p_ok : checkFixedKSignChunk 19 true 100 7 = true := by decide
private lemma k100_19m_ok : checkFixedKSignChunk 19 false 100 7 = true := by decide

/-- Unbounded `C.K = 100` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_hundred_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 100 → False := by
  have hpow_a : ∀ a : ℕ, a ≤ 31 → a ^ 100 < (2 ^ 256) ^ 2 := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_left ha 100) (pow31_lt_512 100 (by decide))
  intro a ha_lo ha_hi ha_odd b hb c
  have ha_cases : a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨
      a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.1 100 (by decide) (by decide) c
      rcases h5 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have h5 := UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT.five_x_pm_one_le_400_complete.2.2.2.1 100 (by decide) (by decide) c
      omega
  · rcases hb with rfl | rfl
    · have h7 := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.1 100 (by decide) (by decide) c
      omega
    · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.seven_x_pm_one_le_500_complete.2.2.2.1 100 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact dr_9p_100_empty c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 9 (by decide)) k100_9m_ok c
  · rcases hb with rfl | rfl
    · exact eleven_x_pm_one_le_100_complete.1 100 (by decide) (by decide) c
    · exact eleven_x_pm_one_le_100_complete.2.2.1 100 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k100_13p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 13 (by decide)) k100_13m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k100_15p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 15 (by decide)) k100_15m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k100_17p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 17 (by decide)) k100_17m_ok c
  · rcases hb with rfl | rfl
    · exact checkFixedKSignChunk_sound (by decide) (Or.inl rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k100_19p_ok c
    · exact checkFixedKSignChunk_sound (by decide) (Or.inr rfl) (by decide) (by decide) (hpow_a 19 (by decide)) k100_19m_ok c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) b hb).1 100 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 23 (by decide) b hb).1 100 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 25 (by decide) b hb).1 100 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 27 (by decide) b hb).1 100 (by decide) (by decide) c
  · exact (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 29 (by decide) b hb).1 100 (by decide) (by decide) c
  · rcases hb with rfl | rfl
    · have h31 := thirtyOne_x_pm_one_le_250_complete.1 100 (by decide) (by decide) c
      omega
    · exact thirtyOne_x_pm_one_le_250_complete.2.2.2.1 100 (by decide) (by decide) c


private lemma prim_empty_4_to_20_5_to_31 :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 4 ≤ K → K ≤ 20 → SyrOddCycleAny a b K → False := by
  intro a ha5 ha31 ha_odd b hb K hK_lo hK_hi c
  interval_cases K
  · exact unbounded_four_odd_step_3_to_2501_complete a (by omega) (by omega) ha_odd b hb c
  · exact unbounded_five_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_six_odd_step_3_to_10001_complete a (by omega) (by omega) ha_odd b hb c
  · exact (by obtain ⟨rfl, _⟩ := UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_seven_odd_step_3_to_5001_complete a (by omega) (by omega) ha_odd b hb c; omega)
  · exact unbounded_eight_odd_step_3_to_2501_complete a (by omega) (by omega) ha_odd b hb c
  · exact unbounded_nine_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact unbounded_ten_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_eleven_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twelve_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_thirteen_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_fourteen_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_fifteen_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_sixteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_seventeen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_eighteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_nineteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_twenty_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c

private lemma prim_empty_21_to_40_5_to_31 :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 21 ≤ K → K ≤ 40 → SyrOddCycleAny a b K → False := by
  intro a ha5 ha31 ha_odd b hb K hK_lo hK_hi c
  interval_cases K
  · exact unbounded_twentyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_twentyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_twentyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_twentyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_twentyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twentySix_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twentySeven_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twentyEight_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twentyNine_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_thirty_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyOne_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyTwo_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyThree_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyFour_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyFive_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtySix_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtySeven_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtyEight_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtyNine_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_forty_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c

private lemma prim_empty_41_to_60_5_to_31 :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 41 ≤ K → K ≤ 60 → SyrOddCycleAny a b K → False := by
  intro a ha5 ha31 ha_odd b hb K hK_lo hK_hi c
  interval_cases K
  · exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_fortySix_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_fortySeven_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_fortyEight_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_fortyNine_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_fifty_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_fiftyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_fiftyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_fiftyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_fiftyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_fiftyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_fiftySix_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_fiftySeven_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_fiftyEight_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_fiftyNine_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_sixty_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c

private lemma prim_empty_61_to_85_5_to_31 :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 61 ≤ K → K ≤ 85 → SyrOddCycleAny a b K → False := by
  intro a ha5 ha31 ha_odd b hb K hK_lo hK_hi c
  interval_cases K
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_sixtyOne_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_sixtyTwo_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_sixtyThree_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_sixtyFour_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_sixtyFive_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_sixtySix_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_sixtySeven_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_sixtyEight_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_sixtyNine_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_seventy_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_seventyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_seventyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_seventyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_seventyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT.unbounded_seventyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_seventySix_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_seventySeven_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_seventyEight_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_seventyNine_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_eighty_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_eightyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_eightyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_eightyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_eightyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT.unbounded_eightyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c

private lemma prim_empty_86_to_100_5_to_31 :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 86 ≤ K → K ≤ 100 → SyrOddCycleAny a b K → False := by
  intro a ha5 ha31 ha_odd b hb K hK_lo hK_hi c
  interval_cases K
  · exact unbounded_eightySix_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_eightySeven_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_eightyEight_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_eightyNine_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninety_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetySix_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetySeven_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyEight_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_ninetyNine_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · exact unbounded_hundred_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c


private lemma k2_pair_5p {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    (h0 : x i₀ = 1) (h1 : x (nextIdx hk i₀) = 3) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_tri1_5p {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 13) (h1 : x (nextIdx hk i₀) = 33) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 83) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_tri2_5p {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 17) (h1 : x (nextIdx hk i₀) = 43) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 27) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

/-- **CENTURY MILESTONE (`1 ≤ K ≤ 100` Across ALL `[5..31]`, `2,800` Sign-Cases, ZERO PNT)**:
Complete unconditional classification of EVERY primitive `SyrOddCycleAny a b K` and EVERY `AxbMCycle a b m`
with `1 ≤ C.K ≤ 100` across ALL `14` odd bases `a ∈ [5..31]` and BOTH signs `b ∈ {+1, -1}`:
1. ZERO primitive `K`-cycles for ALL `4 ≤ K ≤ 100` across ALL `28` signs in `[5..31]`;
2. Every primitive `1 ≤ K ≤ 100` cycle is either a trivial `K = 1` fixed point `{1}` (only for `a + b = 2^r`),
   or one of the three known `5x + 1` primitive cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`);
3. ZERO minimal-period `AxbMCycle a b m` with `4 ≤ C.K ≤ 100` across ALL `28` signs in `[5..31]`;
4. Every `AxbMCycle a b m` (`1 ≤ C.K ≤ 100`) satisfies
   `C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])`! -/
theorem unbounded_one_to_hundred_odd_step_5_to_31_century_complete :
    (∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 4 ≤ K → K ≤ 100 → SyrOddCycleAny a b K → False) ∧
    (∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 1 ≤ K → K ≤ 100 → ∀ c : SyrOddCycleAny a b K,
        (K = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∨
        (a = 5 ∧ b = 1 ∧ K = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
        (a = 5 ∧ b = 1 ∧ K = 3 ∧
          ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧ c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
           (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧ c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)))) ∧
    (∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 4 ≤ C.K → C.K ≤ 100 →
        (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 100 →
        C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) := by
  have h4_100 : ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 4 ≤ K → K ≤ 100 → SyrOddCycleAny a b K → False := by
    intro a ha5 ha31 ha_odd b hb K hK4 hK100 c
    by_cases h20 : K ≤ 20
    · exact prim_empty_4_to_20_5_to_31 a ha5 ha31 ha_odd b hb K hK4 h20 c
    · by_cases h40 : K ≤ 40
      · exact prim_empty_21_to_40_5_to_31 a ha5 ha31 ha_odd b hb K (by omega) h40 c
      · by_cases h60 : K ≤ 60
        · exact prim_empty_41_to_60_5_to_31 a ha5 ha31 ha_odd b hb K (by omega) h60 c
        · by_cases h85 : K ≤ 85
          · exact prim_empty_61_to_85_5_to_31 a ha5 ha31 ha_odd b hb K (by omega) h85 c
          · exact prim_empty_86_to_100_5_to_31 a ha5 ha31 ha_odd b hb K (by omega) hK100 c
  have hprim : ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ K : ℕ, 1 ≤ K → K ≤ 100 → ∀ c : SyrOddCycleAny a b K,
        (K = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∨
        (a = 5 ∧ b = 1 ∧ K = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
        (a = 5 ∧ b = 1 ∧ K = 3 ∧
          ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧ c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
           (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧ c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27))) := by
    intro a ha5 ha31 ha_odd b hb K hK1 hK100 c
    by_cases hK4 : 4 ≤ K
    · exact False.elim (h4_100 a ha5 ha31 ha_odd b hb K hK4 hK100 c)
    · have hK123 : K = 1 ∨ K = 2 ∨ K = 3 := by omega
      rcases hK123 with rfl | rfl | rfl
      · left; exact ⟨rfl, (syrOddCycleAny_k1_min_one (by omega) hb c).1⟩
      · right; left
        rcases unbounded_k2_3_to_2501_complete a (by omega) (by omega) ha_odd b hb c with
          ⟨rfl, _⟩ | ⟨rfl, rfl, hi0⟩ | ⟨rfl, _⟩
        · omega
        · exact ⟨rfl, rfl, rfl, hi0⟩
        · omega
      · right; right
        obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
        exact ⟨rfl, rfl, rfl, htri⟩
  refine ⟨h4_100, hprim, ?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK4 hK100 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    exact h4_100 a ha5 ha31 ha_odd b hb C.K hK4 hK100 c
  · intro a ha5 ha31 ha_odd b hb m C hK1 hK100
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    have hKm100 : K_min ≤ 100 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK100
    rcases hprim a ha5 ha31 ha_odd b hb K_min hKm1 hKm100 c with
      ⟨rfl, hx1⟩ | ⟨rfl, rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, rfl, ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩⟩
    · left; rw [← hc0]; exact hx1
    · right; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_5p c.hk i₀ h1 h3
    · right; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k3_tri1_5p c.hk i₀ h1 h2 h3
    · right; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k3_tri2_5p c.hk i₀ h1 h2 h3

end CenturyFiveToThirtyOne

/-!
## §4. Master Capstone Theorem (`infinite_parametric_m3_order_obstructions_and_century_5_to_31_master`)
-/

section Phase24Wave1Master

/-- **Master Capstone (Report `IJ3` Complete: Infinite `m = 3` Octave Bands + Universal `-1 ∉ ⟨2⟩ (mod d)` Order Obstructions + `[5..31]` `1 ≤ K ≤ 100` Century Milestone, ZERO PNT)**:
Unifies:
1. All `6` Pure-`ℕ` Infinite `m = 3` Dyadic Octave Band Theorems (`87.5% = 7/8` of EVERY octave `r ≥ 4` for BOTH `ax ± 1`) + `[5..2,001]` instant `992/999` & `988/999` density-1 corollaries;
2. Universal `-1 ∉ ⟨2⟩ (mod d)` obstructions for EVERY `d ≡ 7 (mod 8)` (prime or composite), EVERY Mersenne modulus `2^r - 1 (r ≥ 3)`, EVERY odd-order modulus (`20` concrete `[IJ3]` moduli), giving predecessor-free `1`, No-`1`-in-Cycle (`∀ m ≥ 1`, primitive & `AxbMCycle`), forbidden `-⟨2⟩` residues (`ax + 1`), and mod-`d` sign-disjointness;
3. **CENTURY MILESTONE `unbounded_one_to_hundred_odd_step_5_to_31_century_complete`**: complete classification of ALL `2,800` sign-cases (`1 ≤ C.K ≤ 100`) across `[5..31]`! -/
theorem infinite_parametric_m3_order_obstructions_and_century_5_to_31_master :
    (∀ a r : ℕ, 4 ≤ r → a % 2 = 1 →
      let q := 2 ^ (r - 4)
      (((16 * q < a ∧ a < 20 * q) ∨ (21 * q ≤ a ∧ a < 25 * q) ∨ (26 * q < a ∧ a < 32 * q)) →
        SyrOddCycleAny a 1 3 → False) ∧
      (((16 * q < a ∧ a < 20 * q) ∨ (21 * q < a ∧ a ≤ 25 * q) ∨ (26 * q < a ∧ a < 32 * q)) →
        SyrOddCycleAny a (-1) 3 → False)) ∧
    ((((List.range 999).map (fun j => 2 * j + 5)).filter checkM3GapPlus).length = 992 ∧
     (((List.range 999).map (fun j => 2 * j + 5)).filter checkM3GapMinus).length = 988) ∧
    (∀ d : ℕ, d % 8 = 7 → ∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) ∧
    (∀ r : ℕ, 3 ≤ r → ∀ e : ℕ, ¬ ((2 ^ r - 1) ∣ 2 ^ e + 1)) ∧
    (∀ a d : ℕ, 3 ≤ a → a % 2 = 1 → 3 ≤ d → d % 2 = 1 → d ∣ a → (∀ e : ℕ, ¬ (d ∣ 2 ^ e + 1)) →
      (∀ l : ℕ, ∀ C : AxbMCycle a (-1) l, C.t ⟨0, C.hm⟩ ≠ 1 ∧ C.K ≠ 1) ∧
      (∀ m₁ m₂ : ℕ, ∀ c₁ : SyrOddCycleAny a 1 m₁, ∀ c₂ : SyrOddCycleAny a (-1) m₂,
        ∀ i : Fin m₁, ∀ j : Fin m₂, (c₁.x i : ZMod d) ≠ (c₂.x j : ZMod d))) ∧
    (∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 100 →
        C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) :=
  ⟨fun _ _ hr ho => param_m3_octave_seven_eighths_empty hr ho,
   ⟨param_m3_5_to_2001_instant_corollaries.1, param_m3_5_to_2001_instant_corollaries.2.1⟩,
   fun _ hd7 => param_mod_eight_seven_no_neg_one hd7,
   fun _ hr => param_mersenne_ge_three_no_neg_one hr,
   fun _ _ ha ho hd3 hdo hda hno =>
     ⟨(param_no_neg_one_minus_cycle_obstructions ha ho hd3 hdo hda hno).2.2,
      fun _ _ c₁ c₂ i j => param_no_neg_one_sign_disjoint_mod_d ha hd3 hdo hda hno c₁ c₂ i j⟩,
   unbounded_one_to_hundred_odd_step_5_to_31_century_complete.2.2.2⟩

end Phase24Wave1Master

end InfiniteParametricMThreeOctaveBandsOrderObstructionsAndCenturyFiveToThirtyOneZeroPNT

end
