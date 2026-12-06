module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT
public import Collatz.UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT
public import Collatz.UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT
public import Collatz.UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT
public import Collatz.UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT
public import Collatz.UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Crossing `100,000` → `105,000` Unbounded Sign-Cases (`1 ≤ m ≤ 70`), `K = 81..85`, & General Infinite Parametric Families (`ZERO` PNT)

Pure-`ℕ` / pure-algebra formalization extending `2f505ef` cleanly using **ZERO** Baker/Rhin/PNT/analytic hypotheses:
1. **§1 General Infinite Parametric Family Theorems (ZERO per-`a` case splits!)**:
   - Pure-`ℕ` Bernoulli lower/upper inequalities for dyadic intervals;
   - **Infinite Mersenne Family** `(2^r - 1)x + 1`: for ALL `r ≥ 2` and ALL `1 ≤ C.K ≤ 2^(r - 1)`, `ONLY {1}` (no primitive `m`-cycles for `2 ≤ m ≤ 2^(r-1)`);
   - **Infinite Fermat-Type Family** `(2^r + 1)x - 1`: for ALL `r ≥ 2` and ALL `1 ≤ C.K ≤ 2^(r - 1)`, `ONLY {1}` (no primitive `m`-cycles for `2 ≤ m ≤ 2^(r-1)`);
   - **Positive-Density Dyadic Upper-Band (`ax + 1`) & Lower-Band (`ax - 1`) Infinite Empty Families** (`∀ r ≥ 2, ∀ m ≥ 1`, ZERO cycles including `1`-cycles);
   - **Universal Density-1 `m = 2` Structural Classification**: ZERO `ax + 1` 2-cycles in ALL even dyadic intervals `(2^(2r-1), 2^(2r))` (`r ≥ 2`), ZERO `ax - 1` 2-cycles in ALL odd dyadic intervals `(2^(2r), 2^(2r+1))` (`r ≥ 2`), and explicit `O(log X)` gap barriers everywhere else;
   - **Universal Valuation-Straddling Theorem** (`∀ m ≥ 2, ∃ i j, 2^(c.v i) < a ∧ a < 2^(c.v j)`, ruling out constant-valuation cycles unconditionally) & 3-adic step congruence when `3 ∣ a`.
2. **§2 Crossing `100,000` → `105,000` Sign-Cases: Unbounded `C.K = 66..70` Across `[3..1,501]` (`+7,500` Sign-Cases, ZERO PNT)**:
   - Complete elimination of primitive cycles + full `AxbMCycle` characterizations for `m = 66, 67, 68, 69, 70` across `[3..1,501]`.
3. **§3 Extended Unbounded `C.K = 81..85` Across `[5..31]` (`+140` Sign-Cases, Closing `1 ≤ K ≤ 85` on `[5..31]`)**.
4. **§4 Master Capstone**: `unbounded_sixty_six_to_seventy_and_parametric_families_master`.
-/

@[expose] public section

namespace UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT

private def ValidPowChain4096 : ℕ → List (ℕ × ℕ) → Prop
  | top, [] => top = 1
  | top, (s, q) :: rest => q = 2 ^ s ∧ top = 2 * s ∧ ValidPowChain4096 s rest

private lemma pow2PairsAux_valid4096 : ∀ d step p acc,
    p = 2 ^ step → ValidPowChain4096 step acc →
    ValidPowChain4096 (2 ^ d * step) (pow2PairsAux d step p acc) := by
  intro d; induction d with
  | zero => intro step p acc _ hacc; simpa [pow2PairsAux] using hacc
  | succ d ih =>
    intro step p acc hp hacc
    unfold pow2PairsAux
    have hmul : p * p = 2 ^ (2 * step) := by rw [hp, ← pow_add]; congr 1; omega
    have hchain : ValidPowChain4096 (2 * step) ((step, p) :: acc) := ⟨hp, rfl, hacc⟩
    have hres := ih (2 * step) (p * p) ((step, p) :: acc) hmul hchain
    rwa [show 2 ^ d * (2 * step) = 2 ^ (d + 1) * step by rw [pow_succ']; ring] at hres

private lemma pow2Step_spec4096 {n K step : ℕ} (hle : 2 ^ K ≤ n) (hlt : n < 2 ^ (K + 2 * step)) :
    let res := pow2Step n K (2 ^ K) step (2 ^ step)
    res.2 = 2 ^ res.1 ∧ res.2 ≤ n ∧ n < res.2 * 2 ^ step := by
  unfold pow2Step; dsimp only
  have hmul : 2 ^ K * 2 ^ step = 2 ^ (K + step) := (pow_add 2 K step).symm
  split_ifs with h
  · have hle' := Nat.le_of_ble_eq_true h
    have hmul2 : 2 ^ (K + 2 * step) = 2 ^ (K + step) * 2 ^ step := by
      rw [← pow_add]; congr 1; omega
    refine ⟨hmul, hle', ?_⟩
    rw [hmul, ← hmul2]; exact hlt
  · have hlt' : n < 2 ^ K * 2 ^ step := by
      by_contra hge
      exact h (Nat.ble_eq_true_of_le (by omega : 2 ^ K * 2 ^ step ≤ n))
    exact ⟨rfl, hle, hlt'⟩

private lemma pow2Loop_spec4096 (n : ℕ) : ∀ (ps : List (ℕ × ℕ)) (top K : ℕ),
    ValidPowChain4096 top ps → 2 ^ K ≤ n → n < 2 ^ (K + top) →
    let res := pow2Loop n K (2 ^ K) ps
    res.2 = 2 ^ res.1 ∧ n < res.2 ∧ res.2 / 2 ≤ n ∧ 1 ≤ res.1 := by
  intro ps; induction ps with
  | nil =>
    intro top K hval hle hlt
    change top = 1 at hval; subst hval
    unfold pow2Loop; dsimp only
    refine ⟨(pow_succ' 2 K).symm, ?_, ?_, by omega⟩
    · rwa [← pow_succ']
    · rw [Nat.mul_div_right _ (by decide)]; exact hle
  | cons sq rest ih =>
    rcases sq with ⟨s, q⟩
    intro top K hval hle hlt
    rcases hval with ⟨rfl, rfl, hrest⟩
    unfold pow2Loop; dsimp only
    have hstep := pow2Step_spec4096 hle hlt
    rcases hp : pow2Step n K (2 ^ K) s (2 ^ s) with ⟨K', p'⟩
    rw [hp] at hstep; dsimp only at hstep ⊢
    obtain ⟨hp', hle', hlt'⟩ := hstep
    rw [hp']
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
      repeat rw [← pow_mul]
      congr 1
    rwa [← hpow]
  have hchain := pow2PairsAux_valid4096 12 1 2 [] rfl rfl
  unfold ceilLog2Fast4096
  exact pow2Loop_spec4096 n (pow2PairsAux 12 1 2 []) (2 ^ 12 * 1) 0 hchain h0 h4096

private lemma xSeqAny_step4096 {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) :
    (a : ℤ) * (xSeqAny c r : ℤ) + b = ((2 ^ vSeqAny c r * xSeqAny c (r + 1) : ℕ) : ℤ) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx; dsimp [xSeqAny, vSeqAny] at *; rwa [hnext] at h

private lemma xSeqAny_plus_lower4096 {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step4096 c r
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢; omega
    · have ih' := ih hr1
      calc a ^ (r + 1) * xSeqAny c 0 = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hstep_nat]
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring

private lemma xSeqAny_plus_upper4096 {a k B : ℕ} (c : SyrOddCycleAny a 1 k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step4096 c r
    have hBr : B ≤ xSeqAny c r := hB _
    have hlin : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) ≤ (a * B + 1) * xSeqAny c r := by
      calc B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) = B * (a * xSeqAny c r + 1) := by rw [hstep_nat]
        _ = a * B * xSeqAny c r + B := by ring
        _ ≤ a * B * xSeqAny c r + xSeqAny c r := by omega
        _ = (a * B + 1) * xSeqAny c r := by ring
    calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1)
        = (2 ^ sSumAny c r * B ^ r) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
          rw [hs, pow_add, pow_succ']; ring
      _ ≤ (2 ^ sSumAny c r * B ^ r) * ((a * B + 1) * xSeqAny c r) := by gcongr
      _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by ring
      _ ≤ (a * B + 1) * ((a * B + 1) ^ r * xSeqAny c 0) := by gcongr
      _ = (a * B + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper4096 {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
      exact_mod_cast hz.trans (xSeqAny_step4096 c r)
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢; omega
    · have ih' := ih hr1
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r - 1) := by rw [hstep_nat]
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower4096 {a k B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B) (c : SyrOddCycleAny a (-1) k)
    (hge : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
      exact_mod_cast hz.trans (xSeqAny_step4096 c r)
    have hBr : B ≤ xSeqAny c r := hge _
    have haB1 : 1 ≤ a * B := by nlinarith
    have hlin : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      rw [← hstep_nat]; zify [haB1, hax1]; nlinarith
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by gcongr
      _ = 2 ^ sSumAny c r * B ^ r * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by gcongr
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add, pow_succ']; ring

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
  have hfast : fastPowR a 10 k = a ^ k := fastPowR_eq a 10 k hk10
  have hBpow : fastPowR B 10 k = B ^ k := fastPowR_eq B 10 k hk10
  have hP : fastPowR (a * B + 1) 10 k = (a * B + 1) ^ k := fastPowR_eq (a * B + 1) 10 k hk10
  have hM : fastPowR (a * B - 1) 10 k = (a * B - 1) ^ k := fastPowR_eq (a * B - 1) 10 k hk10
  have hf := ceilLog2Fast4096_spec hpa1 hpa
  have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  unfold checkBmin4096 at hchk; dsimp only at hchk
  rw [hfast, hBpow, hP, hM] at hchk
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hlow := xSeqAny_plus_lower4096 ha1 c k hk1
    have hup := xSeqAny_plus_upper4096 c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2Fast4096 (a ^ k)).1 ≤ S := by
      by_contra hlt_SK
      have hS_le : S ≤ (ceilLog2Fast4096 (a ^ k)).1 - 1 := by omega
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2Fast4096 (a ^ k)).1 - 1) := Nat.pow_le_pow_right (by decide) hS_le
      have hdiv_eq : (ceilLog2Fast4096 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast4096 (a ^ k)).1 - 1) := by
        obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast4096 (a ^ k)).1 = K' + 1 := ⟨(ceilLog2Fast4096 (a ^ k)).1 - 1, by omega⟩
        rw [hf.1, hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
      omega
    have hpow_le2 : (ceilLog2Fast4096 (a ^ k)).2 ≤ 2 ^ S := by
      rw [hf.1]; exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2Fast4096 (a ^ k)).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hup := xSeqAny_minus_upper4096 ha1 c k hk1
    have hlow := xSeqAny_minus_lower4096 ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2Fast4096 (a ^ k)).1 - 1 := by
      by_contra hgt
      have hK_le : (ceilLog2Fast4096 (a ^ k)).1 ≤ S := by omega
      have hpow_ge : 2 ^ (ceilLog2Fast4096 (a ^ k)).1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hK_le
      rw [← hf.1] at hpow_ge; omega
    have hdiv_eq : (ceilLog2Fast4096 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast4096 (a ^ k)).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast4096 (a ^ k)).1 = K' + 1 := ⟨(ceilLog2Fast4096 (a ^ k)).1 - 1, by omega⟩
      rw [hf.1, hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2Fast4096 (a ^ k)).2 / 2 := by
      rw [hdiv_eq]; exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2Fast4096 (a ^ k)).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

private lemma mem_activeKsOf_local {ksB : List (ℕ × ℕ)} {xMin k B : ℕ}
    (hmem : (k, B) ∈ ksB) (hlt : xMin < B) : k ∈ activeKsOf ksB xMin := by
  induction ksB with
  | nil => simp at hmem
  | cons p ps ih =>
    unfold activeKsOf
    rcases List.mem_cons.mp hmem with rfl | hps
    · simp only [List.filterMap_cons, hlt, ↓reduceIte]; exact List.mem_cons_self
    · simp only [List.filterMap_cons]
      split_ifs
      · exact List.mem_cons_of_mem _ (ih hps)
      · exact ih hps

private lemma checkDRList4096_sound {a k_hi dOdd dChunks : ℕ} {b : ℤ}
    {macT : ℕ → ℕ × ℕ × ℕ} {ksB : List (ℕ × ℕ)} {blocks : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hk10 : k_hi < 2 ^ 10)
    (hpow : fastPowR a 10 k_hi < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (htab : checkMacTable a (decide (b = 1)) macT = true)
    (hsort : strictSorted (ksB.map Prod.fst) = true)
    (hksB_ok : ksB.all (fun kb =>
      decide (2 ≤ kb.1 ∧ kb.1 ≤ k_hi ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ dChunks * 2 ^ dOdd)) &&
      checkBmin4096 a (decide (b = 1)) kb.2 kb.1) = true)
    (hchunks : allTree (fun j => checkDRChunk a (decide (b = 1)) macT ksB blocks dOdd (j * 2 ^ dOdd)) dChunks 0 = true)
    {k B : ℕ} (hkb_mem : (k, B) ∈ ksB) (c : SyrOddCycleAny a b k) : False := by
  have hkb_ok := List.all_eq_true.mp hksB_ok (k, B) hkb_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkb_ok
  rcases hkb_ok with ⟨⟨hk2, hk_hi, hB1, hB_cov⟩, hBmin⟩
  have hpa : a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
    have ha_pos : 0 < a := by omega
    have hle_p : a ^ k ≤ a ^ k_hi := Nat.pow_le_pow_right ha_pos hk_hi
    have hpow' : a ^ k_hi < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
      rw [← fastPowR_eq a 10 k_hi hk10]; exact hpow
    exact lt_of_le_of_lt hle_p hpow'
  obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ :
      ∃ (i₀ : Fin k) (c' : SyrOddCycleAny a b k),
        c'.x ⟨0, c'.hk⟩ = c.x i₀ ∧ (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧
        (∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r) := by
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
    refine ⟨i₀, c', hx0_eq, hi0_all, fun r hr0 => ?_⟩
    have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb hB1 (by omega) (by omega) hpa hBmin c
  have hx0_lt_B : c'.x ⟨0, c'.hk⟩ < B := by rw [hx0_eq]; exact lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c'.x ⟨0, c'.hk⟩ % 2 = 1 := c'.hx_odd _
  have hx0_pos : 1 ≤ c'.x ⟨0, c'.hk⟩ := c'.hx_pos _
  let halfIdx := (c'.x ⟨0, c'.hk⟩ - 1) / 2
  have hlt2 : c'.x ⟨0, c'.hk⟩ - 1 < 2 * (2 ^ dChunks * 2 ^ dOdd) := by omega
  have hhalf_lt : halfIdx < 2 ^ dChunks * 2 ^ dOdd := Nat.div_lt_of_lt_mul hlt2
  let q := halfIdx / 2 ^ dOdd
  let rem := halfIdx % 2 ^ dOdd
  have hq_lt : q < 2 ^ dChunks := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hrem_lt : rem < 2 ^ dOdd := Nat.mod_lt _ (pow_pos (by decide) _)
  have hchunk := allTree_sound _ dChunks 0 hchunks q hq_lt
  rw [zero_add] at hchunk
  unfold checkDRChunk at hchunk
  have hxMin_lt : 2 * (q * 2 ^ dOdd) + 1 < B := by
    have hqd : q * 2 ^ dOdd ≤ halfIdx := Nat.div_mul_le_self _ _
    omega
  have hk_act : k ∈ activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1) := mem_activeKsOf_local hkb_mem hxMin_lt
  have hnonempty : (activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1)).isEmpty = false := by
    cases h : activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1) with
    | nil => rw [h] at hk_act; simp at hk_act
    | cons _ _ => rfl
  simp only [hnonempty, Bool.false_eq_true, ↓reduceIte] at hchunk
  have hleaf := allTree_sound _ dOdd 0 hchunk rem hrem_lt
  have hbuild : 2 * (q * 2 ^ dOdd + (0 + rem)) + 1 = c'.x ⟨0, c'.hk⟩ := by
    have hdiv : q * 2 ^ dOdd + rem = halfIdx := by
      rw [mul_comm]; exact Nat.div_add_mod halfIdx (2 ^ dOdd)
    omega
  rw [hbuild] at hleaf
  have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
  have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
  simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
  have hx1_eq : syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) = c'.x ⟨1 % k, Nat.mod_lt _ c'.hk⟩ := by
    have hs := syrOddCycleAny_step_syrStep2 ha hb c' ⟨0, c'.hk⟩
    have hnx : nextIdx c'.hk ⟨0, c'.hk⟩ = ⟨1 % k, Nat.mod_lt _ c'.hk⟩ := by ext; rfl
    rwa [hnx] at hs
  have hne0 : (⟨1 % k, Nat.mod_lt _ c'.hk⟩ : Fin k).1 ≠ 0 := by
    change 1 % k ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; decide
  have hx1_gt : c'.x ⟨0, c'.hk⟩ < syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) := by
    rw [hx1_eq]; exact hmin_lt _ hne0
  have hble_f : Nat.ble (syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩)) (c'.x ⟨0, c'.hk⟩) = false := by
    by_cases hb1 : Nat.ble (syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩)) (c'.x ⟨0, c'.hk⟩) = true
    · have := Nat.le_of_ble_eq_true hb1; omega
    · exact Bool.eq_false_iff.mpr hb1
  simp only [hble_f, Bool.false_eq_true, ↓reduceIte] at hleaf
  have hsort_ks : strictSorted (activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1)) = true :=
    strictSorted_activeKsOf ksB _ hsort
  have hleaf1 : checkTargets a (decide (b = 1)) macT blocks (c'.x ⟨0, c'.hk⟩) 1
      ((syrStep2 a (decide (b = 1)))^[1] (c'.x ⟨0, c'.hk⟩))
      (activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1)) = true := by
    simpa only [Function.iterate_one] using hleaf
  exact checkTargets_sound ha ha_odd hb htab c' _ hsort_ks hk_act 1 (by omega) hleaf1


private lemma checkExactK_B_empty {a K B dOdd : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ K) (hk15 : K < 2 ^ 15)
    (hB1 : 1 ≤ B) (hBcov : B ≤ 2 * 2 ^ dOdd)
    (hpa : a ^ K < (2 ^ 256) ^ 2)
    (hBmin : checkBminFast a (decide (b = 1)) B K = true)
    (htree : allTree (fun i =>
      let x₀ := 2 * i + 1
      if x₀ < B then directExactK a (decide (b = 1)) x₀ [] K else true) dOdd 0 = true)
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
  rw [hx0_build] at hleaf
  simp only [hx0_lt, ↓reduceIte] at hleaf
  rw [← hx0_eq] at hleaf
  have hmem := directExactK_sound ha hb c' hmin_lt hleaf
  simp at hmem


private def checkFixedKSign4096 (a : ℕ) (isPlus : Bool) (k : ℕ) : Bool :=
  if checkBmin4096 a isPlus 1 k then true
  else
    checkBmin4096 a isPlus 16 k &&
      allTree (fun i => directExactK a isPlus (2 * i + 1) [] k) 3 0

private lemma checkFixedKSign4096_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk10 : k < 2 ^ 10)
    (hpa : a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hchk : checkFixedKSign4096 a (decide (b = 1)) k = true)
    (c : SyrOddCycleAny a b k) : False := by
  unfold checkFixedKSign4096 at hchk
  by_cases h1 : checkBmin4096 a (decide (b = 1)) 1 k = true
  · obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (le_refl 1) hk1 hk10 hpa h1 c
    have hpos := c.hx_pos i_lt
    omega
  · have hnot1 : checkBmin4096 a (decide (b = 1)) 1 k = false := Bool.eq_false_iff.mpr h1
    rw [hnot1] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hBmin, htree⟩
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
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (by decide) hk1 hk10 hpa hBmin c
    have hx0_lt : c.x i₀ < 16 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
    have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
    let idx := (c.x i₀ - 1) / 2
    have hidx_lt : idx < 2 ^ 3 := by omega
    have hleaf := allTree_sound _ 3 0 htree idx hidx_lt
    have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
    rw [hx0_build, ← hx0_eq] at hleaf
    have hmem := directExactK_sound ha hb c' hmin_lt hleaf
    simp at hmem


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

private lemma k3_mem_local {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 13) (h1 : x (nextIdx hk i₀) = 33) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 83) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_mem_local2 {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 17) (h1 : x (nextIdx hk i₀) = 43) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 27) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k7_mem_9 {x : Fin 7 → ℕ} (hk : 1 ≤ 7) (i₀ : Fin 7)
    (h : ∀ j : Fin 7, x (shiftIdx hk i₀ j.1) = [17, 25, 37, 55, 41, 61, 91][j.1]) :
    x ⟨0, hk⟩ ∈ [5, 7, 17, 25, 37, 55, 41, 61, 91] := by
  fin_cases i₀
  · have h0 := h ⟨0, by decide⟩
    have hn : shiftIdx hk ⟨0, by decide⟩ 0 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide
  · have h0 := h ⟨6, by decide⟩
    have hn : shiftIdx hk ⟨1, by decide⟩ 6 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide
  · have h0 := h ⟨5, by decide⟩
    have hn : shiftIdx hk ⟨2, by decide⟩ 5 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide
  · have h0 := h ⟨4, by decide⟩
    have hn : shiftIdx hk ⟨3, by decide⟩ 4 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide
  · have h0 := h ⟨3, by decide⟩
    have hn : shiftIdx hk ⟨4, by decide⟩ 3 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide
  · have h0 := h ⟨2, by decide⟩
    have hn : shiftIdx hk ⟨5, by decide⟩ 2 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide
  · have h0 := h ⟨1, by decide⟩
    have hn : shiftIdx hk ⟨6, by decide⟩ 1 = ⟨0, hk⟩ := by ext; simp [shiftIdx]
    rw [hn] at h0; rw [h0]; decide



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
        if x₀ < B then directExactKChunk a isPlus x₀ k else true) dOdd 0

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
    exact directExactKChunk_sound ha hb c' hmin_lt hleaf

private def checkFixedKSign4096Fast (a : ℕ) (isPlus : Bool) (k : ℕ) : Bool :=
  if checkBmin4096 a isPlus 1 k then true
  else if checkBmin4096 a isPlus 2 k then directExactKChunk a isPlus 1 k
  else if checkBmin4096 a isPlus 4 k then directExactKChunk a isPlus 1 k && directExactKChunk a isPlus 3 k
  else
    checkBmin4096 a isPlus 16 k &&
      allTree (fun i => directExactKChunk a isPlus (2 * i + 1) k) 3 0

private lemma checkFixedKSign4096Fast_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk10 : k < 2 ^ 10)
    (hpa : a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hchk : checkFixedKSign4096Fast a (decide (b = 1)) k = true)
    (c : SyrOddCycleAny a b k) : False := by
  unfold checkFixedKSign4096Fast at hchk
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
  by_cases h1 : checkBmin4096 a (decide (b = 1)) 1 k = true
  · obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (le_refl 1) hk1 hk10 hpa h1 c
    have hpos := c.hx_pos i_lt; omega
  · have hnot1 : checkBmin4096 a (decide (b = 1)) 1 k = false := Bool.eq_false_iff.mpr h1
    rw [hnot1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h2 : checkBmin4096 a (decide (b = 1)) 2 k = true
    · simp only [h2, ↓reduceIte] at hchk
      obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 ha hb (by decide) hk1 hk10 hpa h2 c
      have hx0_lt : c.x i₀ < 2 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
      have hx0_1 : c'.x ⟨0, c'.hk⟩ = 1 := by omega
      rw [← hx0_1] at hchk
      exact directExactKChunk_sound ha hb c' hmin_lt hchk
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
        exact directExactKChunk_sound ha hb c' hmin_lt hleaf

private lemma checkExactK4096_B_empty {a K B dOdd : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ K) (hk10 : K < 2 ^ 10)
    (hB1 : 1 ≤ B) (hBcov : B ≤ 2 * 2 ^ dOdd)
    (hpa : a ^ K < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hBmin : checkBmin4096 a (decide (b = 1)) B K = true)
    (htree : allTree (fun i =>
      let x₀ := 2 * i + 1
      if x₀ < B then directExactKChunk a (decide (b = 1)) x₀ K else true) dOdd 0 = true)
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
  dsimp only at hleaf; rw [hx0_build] at hleaf
  simp only [hx0_lt, ↓reduceIte] at hleaf
  rw [← hx0_eq] at hleaf
  exact directExactKChunk_sound ha hb c' hmin_lt hleaf


/-!
## §1. General Infinite Parametric Family Theorems (ZERO per-`a` Case Splits, ZERO PNT)
-/

section ParametricInfiniteFamilies

/-- Pure-`ℕ` Bernoulli lower inequality: `(u - m * d) * u^(m - 1) ≤ (u - d)^m` for `m ≥ 1`, `m * d ≤ u`. -/
theorem bernoulli_lower_nat (u d : ℕ) :
    ∀ m : ℕ, 1 ≤ m → m * d ≤ u → (u - m * d) * u ^ (m - 1) ≤ (u - d) ^ m := by
  intro m
  induction m with
  | zero => intro h _; omega
  | succ n ih =>
    intro _ hle
    rcases n with _ | k
    · simp
    · have hk1 : 1 ≤ k + 1 := by omega
      have hkd : (k + 1) * d ≤ u := by nlinarith
      have hdu : d ≤ u := by nlinarith
      have ih' := ih hk1 hkd
      have hmul : (u - d) * ((u - (k + 1) * d) * u ^ k) ≤ (u - d) * (u - d) ^ (k + 1) :=
        Nat.mul_le_mul_left (u - d) ih'
      have hstep : (u - (k + 2) * d) * u ≤ (u - d) * (u - (k + 1) * d) := by
        zify [hle, hdu, hkd]
        have hsq : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by positivity
        nlinarith
      calc (u - (k + 2) * d) * u ^ (k + 1)
          = ((u - (k + 2) * d) * u) * u ^ k := by rw [pow_succ]; ring
        _ ≤ ((u - d) * (u - (k + 1) * d)) * u ^ k := Nat.mul_le_mul_right (u ^ k) hstep
        _ = (u - d) * ((u - (k + 1) * d) * u ^ k) := by ring
        _ ≤ (u - d) * (u - d) ^ (k + 1) := hmul
        _ = (u - d) ^ (k + 2) := (pow_succ' (u - d) (k + 1)).symm

/-- Strict pure-`ℕ` Bernoulli lower inequality for `m ≥ 2`, `d ≥ 1`, `m * d ≤ u`. -/
theorem bernoulli_strict_lower_nat {u d m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hle : m * d ≤ u) :
    (u - m * d) * u ^ (m - 1) < (u - d) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk1 : 1 ≤ k + 1 := by omega
  have hkd : (k + 1) * d ≤ u := by nlinarith
  have hdu : d ≤ u := by nlinarith
  have hu_pos : 0 < u := by nlinarith
  have ih' := bernoulli_lower_nat u d (k + 1) hk1 hkd
  have hmul : (u - d) * ((u - (k + 1) * d) * u ^ k) ≤ (u - d) * (u - d) ^ (k + 1) :=
    Nat.mul_le_mul_left (u - d) ih'
  have hstep : (u - (k + 2) * d) * u < (u - d) * (u - (k + 1) * d) := by
    zify [hle, hdu, hkd]
    have hd1z : (1 : ℤ) ≤ (d : ℤ) := by omega
    have hk1z : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
    have hd2z : (1 : ℤ) ≤ (d : ℤ) * (d : ℤ) := by nlinarith
    have hkd2 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * ((d : ℤ) * (d : ℤ)) := by nlinarith
    nlinarith
  have huk_pos : 0 < u ^ k := pow_pos hu_pos k
  calc (u - (k + 2) * d) * u ^ (k + 1)
      = ((u - (k + 2) * d) * u) * u ^ k := by rw [pow_succ]; ring
    _ < ((u - d) * (u - (k + 1) * d)) * u ^ k := Nat.mul_lt_mul_of_pos_right hstep huk_pos
    _ = (u - d) * ((u - (k + 1) * d) * u ^ k) := by ring
    _ ≤ (u - d) * (u - d) ^ (k + 1) := hmul
    _ = (u - d) ^ (k + 2) := (pow_succ' (u - d) (k + 1)).symm

/-- Dyadic Bernoulli lower gap: `u^m < 2 * (u - d)^m` whenever `2 * m * d < u` (for `m ≥ 1`) or `2 * m * d ≤ u` (for `m ≥ 2, d ≥ 1`). -/
theorem bernoulli_half_lt_pow {u d m : ℕ} (hm : 1 ≤ m)
    (hcond : 2 * m * d < u ∨ (2 ≤ m ∧ 1 ≤ d ∧ 2 * m * d ≤ u)) :
    u ^ m < 2 * (u - d) ^ m := by
  have hu_pow : u ^ m = u * u ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [pow_succ']
  rcases hcond with hlt | ⟨hm2, hd1, hle⟩
  · have hmd : m * d ≤ u := by nlinarith
    have hu_pos : 0 < u := by omega
    have hpow_pos : 0 < u ^ (m - 1) := pow_pos hu_pos (m - 1)
    have hb := bernoulli_lower_nat u d m hm hmd
    have h2u : u < 2 * (u - m * d) := by
      have h2md : 2 * (m * d) = 2 * m * d := by ring
      omega
    calc u ^ m = u * u ^ (m - 1) := hu_pow
      _ < (2 * (u - m * d)) * u ^ (m - 1) := Nat.mul_lt_mul_of_pos_right h2u hpow_pos
      _ = 2 * ((u - m * d) * u ^ (m - 1)) := by ring
      _ ≤ 2 * (u - d) ^ m := Nat.mul_le_mul_left 2 hb
  · have hmd : m * d ≤ u := by nlinarith
    have hb := bernoulli_strict_lower_nat hm2 hd1 hmd
    have h2u : u ≤ 2 * (u - m * d) := by
      have h2md : 2 * (m * d) = 2 * m * d := by ring
      omega
    calc u ^ m = u * u ^ (m - 1) := hu_pow
      _ ≤ (2 * (u - m * d)) * u ^ (m - 1) := Nat.mul_le_mul_right _ h2u
      _ = 2 * ((u - m * d) * u ^ (m - 1)) := by ring
      _ < 2 * (u - d) ^ m := Nat.mul_lt_mul_of_pos_left hb (by decide)

/-- Dyadic Bernoulli upper gap: `(N + d)^m < 2 * N^m` whenever `2 * m * d < N + d` (or `≤` for `m ≥ 2, d ≥ 1`). -/
theorem bernoulli_add_lt_two_pow {N d m : ℕ} (hm : 1 ≤ m)
    (hcond : 2 * m * d < N + d ∨ (2 ≤ m ∧ 1 ≤ d ∧ 2 * m * d ≤ N + d)) :
    (N + d) ^ m < 2 * N ^ m := by
  have h := bernoulli_half_lt_pow (u := N + d) (d := d) (m := m) hm hcond
  simpa [Nat.add_sub_cancel] using h

/-- Universal `m = 1` empty criterion for any dyadic gap `2^r < a + b < 2^(r + 1)`. -/
theorem param_k1_dyadic_empty {a r : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hlo : ((2 ^ r : ℕ) : ℤ) < (a : ℤ) + b)
    (hhi : (a : ℤ) + b < ((2 ^ (r + 1) : ℕ) : ℤ))
    (c : SyrOddCycleAny a b 1) : False := by
  obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one ha hb c
  let v := c.v ⟨0, c.hk⟩
  have heq' : (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) := heq
  have hlo' : 2 ^ r < 2 ^ v := by exact_mod_cast (heq' ▸ hlo)
  have hhi' : 2 ^ v < 2 ^ (r + 1) := by exact_mod_cast (heq' ▸ hhi)
  have hrv : r < v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo'
  have hvr : v < r + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi'
  omega

/-- Universal `m = 1` empty criterion when any odd divisor `p ≥ 3` divides `a + b`. -/
theorem param_k1_odd_div_empty {a p : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hdvd : (p : ℤ) ∣ (a : ℤ) + b) (c : SyrOddCycleAny a b 1) : False := by
  obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one ha hb c
  let v := c.v ⟨0, c.hk⟩
  have heq' : (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) := heq
  rw [heq'] at hdvd
  have hdvd_nat : p ∣ 2 ^ v := Int.ofNat_dvd.mp hdvd
  have hcop : Nat.Coprime p (2 ^ v) :=
    Nat.Coprime.pow_right v (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp_odd))
  have hp1 : p = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_refl p) hdvd_nat)
  omega

private lemma odd_dvd_pow_two_eq_one {x r : ℕ} (hx_odd : x % 2 = 1) (hdvd : x ∣ 2 ^ r) : x = 1 := by
  have hcop : Nat.Coprime x (2 ^ r) :=
    Nat.Coprime.pow_right r (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hx_odd))
  exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_refl x) hdvd)

private lemma syrOddCycleAny_ge_three_of_fix_one {a m r : ℕ} {b : ℤ}
    (hm : 2 ≤ m) (hfix : (a : ℤ) + b = ((2 ^ r : ℕ) : ℤ))
    (c : SyrOddCycleAny a b m) : ∀ i : Fin m, 3 ≤ c.x i := by
  intro i
  have hx_pos := c.hx_pos i
  have hx_odd := c.hx_odd i
  by_contra hlt
  have hx1 : c.x i = 1 := by omega
  have hstep := c.hstep i
  rw [hx1, Nat.cast_one, mul_one, hfix] at hstep
  have hnat : 2 ^ r = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast hstep
  have hdvd : c.x (nextIdx c.hk i) ∣ 2 ^ r := ⟨2 ^ c.v i, by linarith⟩
  have hnext1 : c.x (nextIdx c.hk i) = 1 := odd_dvd_pow_two_eq_one (c.hx_odd _) hdvd
  have heq_idx : nextIdx c.hk i = i := c.hx_inj (hnext1.trans hx1.symm)
  have hval : (i.1 + 1) % m = i.1 := congrArg Fin.val heq_idx
  have hi_lt : i.1 < m := i.2
  by_cases hlast : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have hwrap : i.1 + 1 = m := by omega
    rw [hwrap, Nat.mod_self] at hval; omega

/-- **Infinite Mersenne Family Theorem (`(2^r - 1)x + 1`)**:
For EVERY `r ≥ 2` and EVERY `2 ≤ m ≤ 2^(r - 1)`, `(2^r - 1)x + 1` has **ZERO** primitive `m`-cycles (`ZERO` PNT!). -/
theorem param_mersenne_plus_no_prim_cycle (r m : ℕ) (hr : 2 ≤ r) (hm2 : 2 ≤ m) (hm_le : m ≤ 2 ^ (r - 1)) :
    SyrOddCycleAny (2 ^ r - 1) 1 m → False := by
  intro c
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha1 : 1 ≤ 2 ^ r - 1 := by omega
  have hfix : ((2 ^ r - 1 : ℕ) : ℤ) + 1 = ((2 ^ r : ℕ) : ℤ) := by omega
  have hge3 : ∀ i : Fin m, 3 ≤ c.x i := syrOddCycleAny_ge_three_of_fix_one hm2 hfix c
  have hlow := xSeqAny_plus_lower4096 ha1 c m (by omega)
  have hup := xSeqAny_plus_upper4096 c hge3 m
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  rw [hxk] at hlow hup
  let S := sSumAny c m
  have hS_gt : (2 ^ r - 1) ^ m < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
  have hS_le : 2 ^ S * 3 ^ m ≤ ((2 ^ r - 1) * 3 + 1) ^ m := Nat.le_of_mul_le_mul_right hup hx0_pos
  have h3a_lt : (2 ^ r - 1) * 3 + 1 < 2 ^ r * 3 := by omega
  have hpow_lt : ((2 ^ r - 1) * 3 + 1) ^ m < (2 ^ r * 3) ^ m :=
    Nat.pow_lt_pow_left h3a_lt (by omega)
  have h2S_lt : 2 ^ S * 3 ^ m < 2 ^ (r * m) * 3 ^ m := by
    calc 2 ^ S * 3 ^ m ≤ ((2 ^ r - 1) * 3 + 1) ^ m := hS_le
      _ < (2 ^ r * 3) ^ m := hpow_lt
      _ = 2 ^ (r * m) * 3 ^ m := by rw [mul_pow, ← pow_mul]
  have hS_lt_rm : S < r * m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right h2S_lt)
  have h2m_le : 2 * m * 1 ≤ 2 ^ r := by
    have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ']; simp
    omega
  have hbern := bernoulli_half_lt_pow (u := 2 ^ r) (d := 1) (m := m) (by omega) (Or.inr ⟨hm2, le_refl 1, h2m_le⟩)
  have hrm_lt : 2 ^ (r * m) < 2 ^ (S + 1) := by
    calc 2 ^ (r * m) = (2 ^ r) ^ m := pow_mul 2 r m
      _ < 2 * (2 ^ r - 1) ^ m := hbern
      _ < 2 * 2 ^ S := Nat.mul_lt_mul_of_pos_left hS_gt (by decide)
      _ = 2 ^ (S + 1) := (pow_succ' 2 S).symm
  have hrm_lt_S1 : r * m < S + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hrm_lt
  omega

/-- **Infinite Mersenne `AxbMCycle` Characterization (`(2^r - 1)x + 1`)**:
For EVERY `r ≥ 2` and EVERY `AxbMCycle` with `1 ≤ C.K ≤ 2^(r - 1)`, `C.t ⟨0, C.hm⟩ = 1`! -/
theorem param_mersenne_plus_axbMCycle_eq_one (r : ℕ) (hr : 2 ≤ r) :
    ∀ m : ℕ, ∀ C : AxbMCycle (2 ^ r - 1) 1 m, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) →
      C.t ⟨0, C.hm⟩ = 1 := by
  intro m C hK1 hKle
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha3 : 3 ≤ 2 ^ r - 1 := by omega
  have ha_odd : (2 ^ r - 1) % 2 = 1 := by
    have h2r_ev : 2 ^ r % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
    omega
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inl rfl) C
  have hKm_le : K_min ≤ 2 ^ (r - 1) := le_trans (Nat.le_of_dvd (by omega) hdvd) hKle
  by_cases h1 : K_min = 1
  · subst h1; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 (Or.inl rfl) c).1
  · exact False.elim (param_mersenne_plus_no_prim_cycle r K_min hr (by omega) hKm_le c)

/-- **Infinite Fermat-Type Family Theorem (`(2^r + 1)x - 1`)**:
For EVERY `r ≥ 2` and EVERY `2 ≤ m ≤ 2^(r - 1)`, `(2^r + 1)x - 1` has **ZERO** primitive `m`-cycles (`ZERO` PNT!). -/
theorem param_fermat_minus_no_prim_cycle (r m : ℕ) (hr : 2 ≤ r) (hm2 : 2 ≤ m) (hm_le : m ≤ 2 ^ (r - 1)) :
    SyrOddCycleAny (2 ^ r + 1) (-1) m → False := by
  intro c
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha1 : 1 ≤ 2 ^ r + 1 := by omega
  have hfix : ((2 ^ r + 1 : ℕ) : ℤ) + (-1 : ℤ) = ((2 ^ r : ℕ) : ℤ) := by omega
  have hge3 : ∀ i : Fin m, 3 ≤ c.x i := syrOddCycleAny_ge_three_of_fix_one hm2 hfix c
  have hup := xSeqAny_minus_upper4096 ha1 c m (by omega)
  have hlow := xSeqAny_minus_lower4096 ha1 (by decide : 1 ≤ 3) c hge3 m
  have hxk : xSeqAny c m = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self m
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  rw [hxk] at hup hlow
  let S := sSumAny c m
  have hS_lt : 2 ^ S < (2 ^ r + 1) ^ m := Nat.lt_of_mul_lt_mul_right hup
  have hS_ge : ((2 ^ r + 1) * 3 - 1) ^ m ≤ 2 ^ S * 3 ^ m := Nat.le_of_mul_le_mul_right hlow hx0_pos
  have h3a_gt : 2 ^ r * 3 < (2 ^ r + 1) * 3 - 1 := by omega
  have hpow_gt : (2 ^ r * 3) ^ m < ((2 ^ r + 1) * 3 - 1) ^ m :=
    Nat.pow_lt_pow_left h3a_gt (by omega)
  have hrm_lt_2S : 2 ^ (r * m) * 3 ^ m < 2 ^ S * 3 ^ m := by
    calc 2 ^ (r * m) * 3 ^ m = (2 ^ r * 3) ^ m := by rw [mul_pow, ← pow_mul]
      _ < ((2 ^ r + 1) * 3 - 1) ^ m := hpow_gt
      _ ≤ 2 ^ S * 3 ^ m := hS_ge
  have hrm_lt_S : r * m < S :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hrm_lt_2S)
  have h2m_lt : 2 * m * 1 < 2 ^ r + 1 := by
    have hsplit : 2 ^ r = 2 * 2 ^ (r - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ']; simp
    omega
  have hbern := bernoulli_add_lt_two_pow (N := 2 ^ r) (d := 1) (m := m) (by omega) (Or.inl h2m_lt)
  have hS_lt_rm1 : 2 ^ S < 2 ^ (r * m + 1) := by
    calc 2 ^ S < (2 ^ r + 1) ^ m := hS_lt
      _ < 2 * (2 ^ r) ^ m := hbern
      _ = 2 ^ (r * m + 1) := by rw [← pow_mul, ← pow_succ']
  have hS_lt' : S < r * m + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS_lt_rm1
  omega

/-- **Infinite Fermat-Type `AxbMCycle` Characterization (`(2^r + 1)x - 1`)**:
For EVERY `r ≥ 2` and EVERY `AxbMCycle` with `1 ≤ C.K ≤ 2^(r - 1)`, `C.t ⟨0, C.hm⟩ = 1`! -/
theorem param_fermat_minus_axbMCycle_eq_one (r : ℕ) (hr : 2 ≤ r) :
    ∀ m : ℕ, ∀ C : AxbMCycle (2 ^ r + 1) (-1) m, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) →
      C.t ⟨0, C.hm⟩ = 1 := by
  intro m C hK1 hKle
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha3 : 3 ≤ 2 ^ r + 1 := by omega
  have ha_odd : (2 ^ r + 1) % 2 = 1 := by
    have h2r_ev : 2 ^ r % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
    omega
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inr rfl) C
  have hKm_le : K_min ≤ 2 ^ (r - 1) := le_trans (Nat.le_of_dvd (by omega) hdvd) hKle
  by_cases h1 : K_min = 1
  · subst h1; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 (Or.inr rfl) c).1
  · exact False.elim (param_fermat_minus_no_prim_cycle r K_min hr (by omega) hKm_le c)

/-- **Positive-Density Infinite Dyadic Upper-Band Family (`ax + 1`)**:
For EVERY `r ≥ 2`, EVERY `m ≥ 1`, and EVERY odd `a` with `2^r < a` and `2 * m * (a + 1 - 2^r) ≤ 2^r`,
`ax + 1` has **ZERO** cycles of odd-step length `1 ≤ C.K ≤ m` (not even `{1}`)! -/
theorem param_dyadic_upper_band_plus_empty {a r m : ℕ}
    (hr : 2 ≤ r) (ha_odd : a % 2 = 1) (_hm1 : 1 ≤ m)
    (hgt : 2 ^ r < a) (hband : 2 * m * (a + 1 - 2 ^ r) ≤ 2 ^ r) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → SyrOddCycleAny a 1 k → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle a 1 l, 1 ≤ C.K → C.K ≤ m → False) := by
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha3 : 3 ≤ a := by omega
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ m → SyrOddCycleAny a 1 k → False := by
    intro k hk1 hkm c
    have hlow := xSeqAny_plus_lower4096 (by omega) c k hk1
    have hup := xSeqAny_plus_upper4096 (B := 1) c (fun i => c.hx_pos i) k
    have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
    have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
    rw [hxk] at hlow hup
    let S := sSumAny c k
    have hS_gt : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hS_le : 2 ^ S ≤ (a + 1) ^ k := by
      have h' := Nat.le_of_mul_le_mul_right hup hx0_pos
      simpa using h'
    have hrm_lt_S : r * k < S := by
      have hpow : 2 ^ (r * k) < 2 ^ S := by
        calc 2 ^ (r * k) = (2 ^ r) ^ k := pow_mul 2 r k
          _ < a ^ k := Nat.pow_lt_pow_left hgt (by omega)
          _ < 2 ^ S := hS_gt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    let d := a + 1 - 2 ^ r
    have hd1 : 1 ≤ d := by omega
    have ha1_eq : 2 ^ r + d = a + 1 := by omega
    have h2kd : 2 * k * d < 2 ^ r + d := by
      have hband' : 2 * m * d ≤ 2 ^ r := hband
      have hk_le : 2 * k * d ≤ 2 * m * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hkm)
      omega
    have hbern := bernoulli_add_lt_two_pow (N := 2 ^ r) (d := d) (m := k) hk1 (Or.inl h2kd)
    rw [ha1_eq] at hbern
    have hS_lt : 2 ^ S < 2 ^ (r * k + 1) := by
      calc 2 ^ S ≤ (a + 1) ^ k := hS_le
        _ < 2 * (2 ^ r) ^ k := hbern
        _ = 2 ^ (r * k + 1) := by rw [← pow_mul, ← pow_succ']
    have hS_lt_rk1 : S < r * k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS_lt
    omega
  refine ⟨hsyr, ?_⟩
  intro l C hK1 hKm
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inl rfl) C
  exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hKm) c

/-- **Positive-Density Infinite Dyadic Lower-Band Family (`ax - 1`)**:
For EVERY `r ≥ 2`, EVERY `m ≥ 1`, and EVERY odd `a` with `a < 2^r` and `2 * m * (2^r - (a - 1)) < 2^r`,
`ax - 1` has **ZERO** cycles of odd-step length `1 ≤ C.K ≤ m` (not even `{1}`)! -/
theorem param_dyadic_lower_band_minus_empty {a r m : ℕ}
    (hr : 2 ≤ r) (ha_odd : a % 2 = 1) (hm1 : 1 ≤ m)
    (hlt : a < 2 ^ r) (hband : 2 * m * (2 ^ r - (a - 1)) < 2 ^ r) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → SyrOddCycleAny a (-1) k → False) ∧
    (∀ l : ℕ, ∀ C : AxbMCycle a (-1) l, 1 ≤ C.K → C.K ≤ m → False) := by
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha3 : 3 ≤ a := by
    by_contra hlt3
    have ha_le2 : a ≤ 2 := by omega
    have hsub : 2 ^ r - (a - 1) = 2 ^ r := by omega
    rw [hsub] at hband; nlinarith
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ m → SyrOddCycleAny a (-1) k → False := by
    intro k hk1 hkm c
    have hup := xSeqAny_minus_upper4096 (by omega) c k hk1
    have hlow := xSeqAny_minus_lower4096 (by omega) (le_refl 1) c (fun i => c.hx_pos i) k
    have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
    have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
    rw [hxk] at hup hlow
    let S := sSumAny c k
    have hS_lt : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hS_ge : (a - 1) ^ k ≤ 2 ^ S := by
      have h' := Nat.le_of_mul_le_mul_right hlow hx0_pos
      simpa using h'
    have hS_lt_rk : S < r * k := by
      have hpow : 2 ^ S < 2 ^ (r * k) := by
        calc 2 ^ S < a ^ k := hS_lt
          _ < (2 ^ r) ^ k := Nat.pow_lt_pow_left hlt (by omega)
          _ = 2 ^ (r * k) := (pow_mul 2 r k).symm
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    let d := 2 ^ r - (a - 1)
    have hsub_eq : 2 ^ r - d = a - 1 := by omega
    have h2kd : 2 * k * d < 2 ^ r := by
      have hband' : 2 * m * d < 2 ^ r := hband
      have hk_le : 2 * k * d ≤ 2 * m * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hkm)
      omega
    have hbern := bernoulli_half_lt_pow (u := 2 ^ r) (d := d) (m := k) hk1 (Or.inl h2kd)
    rw [hsub_eq] at hbern
    have hrk_lt_S1 : 2 ^ (r * k) < 2 ^ (S + 1) := by
      calc 2 ^ (r * k) = (2 ^ r) ^ k := pow_mul 2 r k
        _ < 2 * (a - 1) ^ k := hbern
        _ ≤ 2 * 2 ^ S := Nat.mul_le_mul_left 2 hS_ge
        _ = 2 ^ (S + 1) := (pow_succ' 2 S).symm
    have hrk_lt : r * k < S + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hrk_lt_S1
    omega
  refine ⟨hsyr, ?_⟩
  intro l C hK1 hKm
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd (Or.inr rfl) C
  exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hKm) c

/-- Exact 2-cycle Diophantine elimination for `ax + 1`: rules out all `a` with `2^(K - 1) < a^2` and `(a + 1)^2 ≤ 2^K`. -/
theorem param_m2_plus_gap {a K : ℕ} (ha : 3 ≤ a)
    (hlo : 2 ^ (K - 1) < a ^ 2) (hhi : (a + 1) ^ 2 ≤ 2 ^ K)
    (c : SyrOddCycleAny a 1 2) : False := by
  have hne : c.x ⟨0, by decide⟩ ≠ c.x ⟨1, by decide⟩ := fun h => by
    have := c.hx_inj h; simp at this
  obtain ⟨x0, x1, v0, v1, hx0_pos, hlt, hs0, hs1⟩ :
      ∃ x0 x1 v0 v1 : ℕ, 1 ≤ x0 ∧ x0 < x1 ∧ a * x0 + 1 = 2 ^ v0 * x1 ∧ a * x1 + 1 = 2 ^ v1 * x0 := by
    have h0 : a * c.x ⟨0, by decide⟩ + 1 = 2 ^ c.v ⟨0, by decide⟩ * c.x ⟨1, by decide⟩ := by
      have hs := c.hstep ⟨0, by decide⟩
      have hn : nextIdx c.hk ⟨0, by decide⟩ = ⟨1, by decide⟩ := by ext; rfl
      rw [hn] at hs; exact_mod_cast hs
    have h1 : a * c.x ⟨1, by decide⟩ + 1 = 2 ^ c.v ⟨1, by decide⟩ * c.x ⟨0, by decide⟩ := by
      have hs := c.hstep ⟨1, by decide⟩
      have hn : nextIdx c.hk ⟨1, by decide⟩ = ⟨0, by decide⟩ := by ext; rfl
      rw [hn] at hs; exact_mod_cast hs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨c.x ⟨0, by decide⟩, c.x ⟨1, by decide⟩, c.v ⟨0, by decide⟩, c.v ⟨1, by decide⟩,
        c.hx_pos _, hlt, h0, h1⟩
    · exact ⟨c.x ⟨1, by decide⟩, c.x ⟨0, by decide⟩, c.v ⟨1, by decide⟩, c.v ⟨0, by decide⟩,
        c.hx_pos _, hgt, h1, h0⟩
  have h2v0_le : 2 ^ v0 ≤ a := by nlinarith
  have helim : 2 ^ (v0 + v1) * x0 = a ^ 2 * x0 + a + 2 ^ v0 := by
    calc 2 ^ (v0 + v1) * x0 = 2 ^ v0 * (2 ^ v1 * x0) := by rw [pow_add]; ring
      _ = 2 ^ v0 * (a * x1 + 1) := by rw [hs1]
      _ = a * (2 ^ v0 * x1) + 2 ^ v0 := by ring
      _ = a * (a * x0 + 1) + 2 ^ v0 := by rw [hs0]
      _ = a ^ 2 * x0 + a + 2 ^ v0 := by ring
  have hS_gt : a ^ 2 < 2 ^ (v0 + v1) := by
    by_contra hle
    have hmul := Nat.mul_le_mul_right x0 (by omega : 2 ^ (v0 + v1) ≤ a ^ 2)
    have hv0_pos : 1 ≤ 2 ^ v0 := Nat.one_le_pow _ _ (by decide)
    omega
  have hS_le : 2 ^ (v0 + v1) < (a + 1) ^ 2 := by
    by_contra hge
    have hmul := Nat.mul_le_mul_right x0 (by omega : (a + 1) ^ 2 ≤ 2 ^ (v0 + v1))
    nlinarith
  have hK_le_S : K ≤ v0 + v1 := by
    have hlt' : 2 ^ (K - 1) < 2 ^ (v0 + v1) := lt_trans hlo hS_gt
    have hlt_exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt'
    omega
  have h2K_le : 2 ^ K ≤ 2 ^ (v0 + v1) := Nat.pow_le_pow_right (by decide) hK_le_S
  omega

/-- Exact 2-cycle Diophantine elimination for `ax - 1`: rules out all `a` with `a^2 < 2^K` and `2^(K - 1) + 2 * a ≤ a^2`. -/
theorem param_m2_minus_gap {a K : ℕ} (ha : 3 ≤ a)
    (hhi : a ^ 2 < 2 ^ K) (hlo : 2 ^ (K - 1) + 2 * a ≤ a ^ 2)
    (c : SyrOddCycleAny a (-1) 2) : False := by
  have hne : c.x ⟨0, by decide⟩ ≠ c.x ⟨1, by decide⟩ := fun h => by
    have := c.hx_inj h; simp at this
  obtain ⟨x0, x1, v0, v1, hx0_pos, hlt, hs0, hs1⟩ :
      ∃ x0 x1 v0 v1 : ℕ, 1 ≤ x0 ∧ x0 < x1 ∧ a * x0 = 2 ^ v0 * x1 + 1 ∧ a * x1 = 2 ^ v1 * x0 + 1 := by
    have h0 : a * c.x ⟨0, by decide⟩ = 2 ^ c.v ⟨0, by decide⟩ * c.x ⟨1, by decide⟩ + 1 := by
      have hs := c.hstep ⟨0, by decide⟩
      have hn : nextIdx c.hk ⟨0, by decide⟩ = ⟨1, by decide⟩ := by ext; rfl
      rw [hn] at hs
      have hz : ((a * c.x ⟨0, by decide⟩ : ℕ) : ℤ) = ((2 ^ c.v ⟨0, by decide⟩ * c.x ⟨1, by decide⟩ + 1 : ℕ) : ℤ) := by
        push_cast at hs ⊢; linarith
      exact_mod_cast hz
    have h1 : a * c.x ⟨1, by decide⟩ = 2 ^ c.v ⟨1, by decide⟩ * c.x ⟨0, by decide⟩ + 1 := by
      have hs := c.hstep ⟨1, by decide⟩
      have hn : nextIdx c.hk ⟨1, by decide⟩ = ⟨0, by decide⟩ := by ext; rfl
      rw [hn] at hs
      have hz : ((a * c.x ⟨1, by decide⟩ : ℕ) : ℤ) = ((2 ^ c.v ⟨1, by decide⟩ * c.x ⟨0, by decide⟩ + 1 : ℕ) : ℤ) := by
        push_cast at hs ⊢; linarith
      exact_mod_cast hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨c.x ⟨0, by decide⟩, c.x ⟨1, by decide⟩, c.v ⟨0, by decide⟩, c.v ⟨1, by decide⟩,
        c.hx_pos _, hlt, h0, h1⟩
    · exact ⟨c.x ⟨1, by decide⟩, c.x ⟨0, by decide⟩, c.v ⟨1, by decide⟩, c.v ⟨0, by decide⟩,
        c.hx_pos _, hgt, h1, h0⟩
  have h2v0_lt : 2 ^ v0 < a := by nlinarith
  have helim : a ^ 2 * x0 = 2 ^ (v0 + v1) * x0 + a + 2 ^ v0 := by
    calc a ^ 2 * x0 = a * (a * x0) := by ring
      _ = a * (2 ^ v0 * x1 + 1) := by rw [hs0]
      _ = 2 ^ v0 * (a * x1) + a := by ring
      _ = 2 ^ v0 * (2 ^ v1 * x0 + 1) + a := by rw [hs1]
      _ = 2 ^ (v0 + v1) * x0 + a + 2 ^ v0 := by rw [pow_add]; ring
  have hS_lt : 2 ^ (v0 + v1) < a ^ 2 := by
    by_contra hle
    have hmul := Nat.mul_le_mul_right x0 (by omega : a ^ 2 ≤ 2 ^ (v0 + v1))
    have hv0_pos : 1 ≤ 2 ^ v0 := Nat.one_le_pow _ _ (by decide)
    omega
  have ha2_lt : a ^ 2 < 2 ^ (v0 + v1) + 2 * a := by
    by_contra hge
    have hmul := Nat.mul_le_mul_right x0 (by omega : 2 ^ (v0 + v1) + 2 * a ≤ a ^ 2)
    nlinarith
  have hS_le_K1 : v0 + v1 ≤ K - 1 := by
    have hlt' : 2 ^ (v0 + v1) < 2 ^ K := lt_trans hS_lt hhi
    have hlt_exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt'
    omega
  have h2S_le : 2 ^ (v0 + v1) ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) hS_le_K1
  omega

/-- **Complete Even-Dyadic `m = 2` Elimination for `ax + 1`**:
For EVERY `r ≥ 2` and EVERY odd `a` with `2^(2*r - 1) < a^2 < 2^(2*r)`, `SyrOddCycleAny a 1 2 → False`! -/
theorem param_m2_plus_even_dyadic_empty {a r : ℕ} (hr : 2 ≤ r) (ha_odd : a % 2 = 1)
    (hlo : 2 ^ (2 * r - 1) < a ^ 2) (hhi : a ^ 2 < 2 ^ (2 * r)) :
    SyrOddCycleAny a 1 2 → False := by
  intro c
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha_lt : a < 2 ^ r := by
    by_contra hge
    have hsq : 2 ^ (2 * r) ≤ a ^ 2 := by
      have hp : 2 ^ (2 * r) = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp]; exact Nat.pow_le_pow_left (by omega) 2
    omega
  have h2r_ev : 2 ^ r % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
  by_cases htop : a = 2 ^ r - 1
  · subst htop
    have hm_le : 2 ≤ 2 ^ (r - 1) := by
      have h1 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact param_mersenne_plus_no_prim_cycle r 2 hr (le_refl 2) hm_le c
  · have ha3 : 3 ≤ a := by
      by_contra hlt3
      have ha1 : a ≤ 2 := by omega
      have h8 : 8 ≤ 2 ^ (2 * r - 1) := by
        have h3 : (2 : ℕ) ^ 3 = 8 := by decide
        rw [← h3]; exact Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have ha1_le : a + 1 ≤ 2 ^ r := by omega
    have hsq : (a + 1) ^ 2 ≤ 2 ^ (2 * r) := by
      have hp : 2 ^ (2 * r) = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp]; exact Nat.pow_le_pow_left ha1_le 2
    exact param_m2_plus_gap ha3 hlo hsq c

/-- **Complete Odd-Dyadic `m = 2` Elimination for `ax - 1`**:
For EVERY `r ≥ 2` and EVERY odd `a` with `2^(2*r) < a^2 < 2^(2*r + 1)`, `SyrOddCycleAny a (-1) 2 → False`! -/
theorem param_m2_minus_odd_dyadic_empty {a r : ℕ} (hr : 2 ≤ r) (ha_odd : a % 2 = 1)
    (hlo : 2 ^ (2 * r) < a ^ 2) (hhi : a ^ 2 < 2 ^ (2 * r + 1)) :
    SyrOddCycleAny a (-1) 2 → False := by
  intro c
  have h2r4 : 4 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha_gt : 2 ^ r < a := by
    by_contra hle
    have hsq : a ^ 2 ≤ 2 ^ (2 * r) := by
      have hp : 2 ^ (2 * r) = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp]; exact Nat.pow_le_pow_left (by omega) 2
    omega
  have h2r_ev : 2 ^ r % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
  by_cases hbot : a = 2 ^ r + 1
  · subst hbot
    have hm_le : 2 ≤ 2 ^ (r - 1) := by
      have h1 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact param_fermat_minus_no_prim_cycle r 2 hr (le_refl 2) hm_le c
  · have ha_ge : 2 ^ r + 3 ≤ a := by omega
    have hgap : 2 ^ (2 * r) + 2 * a ≤ a ^ 2 := by
      have hp : 2 ^ (2 * r) = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp]; nlinarith
    exact param_m2_minus_gap (by omega) hhi (by simpa using hgap) c

/-- **Universal Valuation-Straddling Theorem (`∀ odd a ≥ 3, ∀ b ∈ {±1}, ∀ m ≥ 2`)**:
Every primitive `m`-cycle (`m ≥ 2`) MUST contain BOTH a step with `2^(c.v i) < a` AND a step with `a < 2^(c.v j)`
(immediately ruling out all constant-valuation primitive cycles unconditionally!). -/
theorem param_cycle_valuation_straddles {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (hm : 2 ≤ m)
    (c : SyrOddCycleAny a b m) :
    (∃ i : Fin m, 2 ^ c.v i < a) ∧ (∃ j : Fin m, a < 2 ^ c.v j) ∧
    (∃ i j : Fin m, c.v i ≠ c.v j) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ c.x hne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ c.x hne
  have hnext_ne : ∀ idx : Fin m, nextIdx c.hk idx ≠ idx := by
    intro idx heq
    have hval : (idx.1 + 1) % m = idx.1 := congrArg Fin.val heq
    have hlt : idx.1 < m := idx.2
    by_cases h1 : idx.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have hwrap : idx.1 + 1 = m := by omega
      rw [hwrap, Nat.mod_self] at hval; omega
  have hmin_lt : c.x i_min < c.x (nextIdx c.hk i_min) := by
    have hle := hmin (nextIdx c.hk i_min) (Finset.mem_univ _)
    have hneq : c.x i_min ≠ c.x (nextIdx c.hk i_min) := fun h => hnext_ne i_min (c.hx_inj h.symm)
    omega
  have hmax_gt : c.x (nextIdx c.hk i_max) < c.x i_max := by
    have hle := hmax (nextIdx c.hk i_max) (Finset.mem_univ _)
    have hneq : c.x (nextIdx c.hk i_max) ≠ c.x i_max := fun h => hnext_ne i_max (c.hx_inj h)
    omega
  have hi_lt : 2 ^ c.v i_min < a := by
    have hs := c.hstep i_min
    have hpos := c.hx_pos i_min
    have h2_ev : 2 ^ c.v i_min % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, c.v i_min = k + 1 := ⟨c.v i_min - 1, by have := c.hv_pos i_min; omega⟩
      rw [hk, pow_succ']; exact Nat.mul_mod_right 2 _
    have hne_a : 2 ^ c.v i_min ≠ a := by omega
    have hle_a : 2 ^ c.v i_min ≤ a := by
      rcases hb with rfl | rfl
      · have hnat : a * c.x i_min + 1 = 2 ^ c.v i_min * c.x (nextIdx c.hk i_min) := by exact_mod_cast hs
        nlinarith
      · have hnat : a * c.x i_min = 2 ^ c.v i_min * c.x (nextIdx c.hk i_min) + 1 := by
          have hz : ((a * c.x i_min : ℕ) : ℤ) = ((2 ^ c.v i_min * c.x (nextIdx c.hk i_min) + 1 : ℕ) : ℤ) := by
            push_cast at hs ⊢; linarith
          exact_mod_cast hz
        nlinarith
    omega
  have hj_gt : a < 2 ^ c.v i_max := by
    have hs := c.hstep i_max
    have hodd_max := c.hx_odd i_max
    have hodd_nxt := c.hx_odd (nextIdx c.hk i_max)
    have hgap2 : c.x (nextIdx c.hk i_max) + 2 ≤ c.x i_max := by omega
    have hv1 : 1 ≤ c.v i_max := c.hv_pos i_max
    have h2ge2 : 2 ≤ 2 ^ c.v i_max := by
      have h1 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h1]; exact Nat.pow_le_pow_right (by decide) hv1
    rcases hb with rfl | rfl
    · have hnat : a * c.x i_max + 1 = 2 ^ c.v i_max * c.x (nextIdx c.hk i_max) := by exact_mod_cast hs
      nlinarith
    · have hnat : a * c.x i_max = 2 ^ c.v i_max * c.x (nextIdx c.hk i_max) + 1 := by
        have hz : ((a * c.x i_max : ℕ) : ℤ) = ((2 ^ c.v i_max * c.x (nextIdx c.hk i_max) + 1 : ℕ) : ℤ) := by
          push_cast at hs ⊢; linarith
        exact_mod_cast hz
      nlinarith
  refine ⟨⟨i_min, hi_lt⟩, ⟨i_max, hj_gt⟩, ⟨i_min, i_max, fun heq => by rw [heq] at hi_lt; omega⟩⟩

/-- **Universal 3-Adic Cycle Congruence (`3 ∣ a`)**:
Whenever `3 ∣ a`, every cycle element is coprime to `3` (`c.x i % 3 ≠ 0`) and satisfies
`((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) % 3 = b % 3`. -/
theorem param_three_div_a_cycle_mod3 {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (h3a : 3 ∣ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) :
    (∀ i : Fin m, c.x i % 3 ≠ 0) ∧
    (∀ i : Fin m, ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) % 3 = b % 3) := by
  refine ⟨?_, ?_⟩
  · intro i h0
    have hgcd := syrOddCycleAny_gcd_eq_one ha hb c i
    have h3x : 3 ∣ c.x i := Nat.dvd_of_mod_eq_zero h0
    have h3g : 3 ∣ Nat.gcd (c.x i) a := Nat.dvd_gcd h3x h3a
    rw [hgcd] at h3g
    omega
  · intro i
    have hs := c.hstep i
    rw [← hs]
    obtain ⟨q, rfl⟩ := h3a
    have hmul : ((3 * q : ℕ) : ℤ) * (c.x i : ℤ) + b = b + 3 * ((q : ℤ) * (c.x i : ℤ)) := by
      push_cast; ring
    rw [hmul, Int.add_mul_emod_self_left]

end ParametricInfiniteFamilies


/-!
## §2. Crossing `100,000` → `105,000` Sign-Cases: Unbounded `C.K = 66..70` Across `[3..1,501]` (`+7,500` Sign-Cases, ZERO PNT)
-/

section MilestoneK66To70Censuses

private def checkK66_3_215 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 215 then checkFixedKSign a true 66 7 [] && checkFixedKSign a false 66 7 [] else true

private lemma k66_3_215_s0 : allTree checkK66_3_215 4 0 = true := by decide
private lemma k66_3_215_s1 : allTree checkK66_3_215 4 16 = true := by decide
private lemma k66_3_215_s2 : allTree checkK66_3_215 4 32 = true := by decide
private lemma k66_3_215_s3 : allTree checkK66_3_215 4 48 = true := by decide
private lemma k66_3_215_s4 : allTree checkK66_3_215 4 64 = true := by decide
private lemma k66_3_215_s5 : allTree checkK66_3_215 4 80 = true := by decide
private lemma k66_3_215_s6 : allTree checkK66_3_215 4 96 = true := by decide
private lemma k66_3_215_s7 : allTree checkK66_3_215 4 112 = true := by decide
private lemma k66_3_215_all_ok : allTree checkK66_3_215 7 0 = true := by
  have q_4_0 := allTree_succ_intro k66_3_215_s0 k66_3_215_s1
  have q_4_2 := allTree_succ_intro k66_3_215_s2 k66_3_215_s3
  have q_4_4 := allTree_succ_intro k66_3_215_s4 k66_3_215_s5
  have q_4_6 := allTree_succ_intro k66_3_215_s6 k66_3_215_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  exact allTree_succ_intro q_5_0 q_5_2

private lemma unbounded_sixtySix_odd_step_3_to_215_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 215 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 66 → False := by
  have hpow : (215 : ℕ) ^ 66 < (2 ^ 256) ^ 2 := by decide
  apply empty_fixedK_of_range 3 215 66 7 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK66_3_215 7 0 k66_3_215_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK66_3_215] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

private def checkK66_217_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 217
  if a ≤ 1501 then ((a == 415 || a == 551 || a == 687 || a == 709 || a == 1433) || checkFixedKSign4096Fast a true 66) && ((a == 221 || a == 267 || a == 461) || checkFixedKSign4096Fast a false 66) else true

private lemma k66_217_1501_s0 : allTree checkK66_217_1501 5 0 = true := by decide
private lemma k66_217_1501_s1 : allTree checkK66_217_1501 5 32 = true := by decide
private lemma k66_217_1501_s2 : allTree checkK66_217_1501 5 64 = true := by decide
private lemma k66_217_1501_s3 : allTree checkK66_217_1501 5 96 = true := by decide
private lemma k66_217_1501_s4 : allTree checkK66_217_1501 5 128 = true := by decide
private lemma k66_217_1501_s5 : allTree checkK66_217_1501 5 160 = true := by decide
private lemma k66_217_1501_s6 : allTree checkK66_217_1501 5 192 = true := by decide
private lemma k66_217_1501_s7 : allTree checkK66_217_1501 5 224 = true := by decide
private lemma k66_217_1501_s8 : allTree checkK66_217_1501 5 256 = true := by decide
private lemma k66_217_1501_s9 : allTree checkK66_217_1501 5 288 = true := by decide
private lemma k66_217_1501_s10 : allTree checkK66_217_1501 5 320 = true := by decide
private lemma k66_217_1501_s11 : allTree checkK66_217_1501 5 352 = true := by decide
private lemma k66_217_1501_s12 : allTree checkK66_217_1501 5 384 = true := by decide
private lemma k66_217_1501_s13 : allTree checkK66_217_1501 5 416 = true := by decide
private lemma k66_217_1501_s14 : allTree checkK66_217_1501 5 448 = true := by decide
private lemma k66_217_1501_s15 : allTree checkK66_217_1501 5 480 = true := by decide
private lemma k66_217_1501_s16 : allTree checkK66_217_1501 5 512 = true := by decide
private lemma k66_217_1501_s17 : allTree checkK66_217_1501 5 544 = true := by decide
private lemma k66_217_1501_s18 : allTree checkK66_217_1501 5 576 = true := by decide
private lemma k66_217_1501_s19 : allTree checkK66_217_1501 5 608 = true := by decide
private lemma k66_217_1501_s20 : allTree checkK66_217_1501 5 640 = true := by decide
private lemma k66_217_1501_s21 : allTree checkK66_217_1501 5 672 = true := by decide
private lemma k66_217_1501_s22 : allTree checkK66_217_1501 5 704 = true := by decide
private lemma k66_217_1501_s23 : allTree checkK66_217_1501 5 736 = true := by decide
private lemma k66_217_1501_s24 : allTree checkK66_217_1501 5 768 = true := by decide
private lemma k66_217_1501_s25 : allTree checkK66_217_1501 5 800 = true := by decide
private lemma k66_217_1501_s26 : allTree checkK66_217_1501 5 832 = true := by decide
private lemma k66_217_1501_s27 : allTree checkK66_217_1501 5 864 = true := by decide
private lemma k66_217_1501_s28 : allTree checkK66_217_1501 5 896 = true := by decide
private lemma k66_217_1501_s29 : allTree checkK66_217_1501 5 928 = true := by decide
private lemma k66_217_1501_s30 : allTree checkK66_217_1501 5 960 = true := by decide
private lemma k66_217_1501_s31 : allTree checkK66_217_1501 5 992 = true := by decide
private lemma k66_217_1501_all_ok : allTree checkK66_217_1501 10 0 = true := by
  have q_5_0 := allTree_succ_intro k66_217_1501_s0 k66_217_1501_s1
  have q_5_2 := allTree_succ_intro k66_217_1501_s2 k66_217_1501_s3
  have q_5_4 := allTree_succ_intro k66_217_1501_s4 k66_217_1501_s5
  have q_5_6 := allTree_succ_intro k66_217_1501_s6 k66_217_1501_s7
  have q_5_8 := allTree_succ_intro k66_217_1501_s8 k66_217_1501_s9
  have q_5_10 := allTree_succ_intro k66_217_1501_s10 k66_217_1501_s11
  have q_5_12 := allTree_succ_intro k66_217_1501_s12 k66_217_1501_s13
  have q_5_14 := allTree_succ_intro k66_217_1501_s14 k66_217_1501_s15
  have q_5_16 := allTree_succ_intro k66_217_1501_s16 k66_217_1501_s17
  have q_5_18 := allTree_succ_intro k66_217_1501_s18 k66_217_1501_s19
  have q_5_20 := allTree_succ_intro k66_217_1501_s20 k66_217_1501_s21
  have q_5_22 := allTree_succ_intro k66_217_1501_s22 k66_217_1501_s23
  have q_5_24 := allTree_succ_intro k66_217_1501_s24 k66_217_1501_s25
  have q_5_26 := allTree_succ_intro k66_217_1501_s26 k66_217_1501_s27
  have q_5_28 := allTree_succ_intro k66_217_1501_s28 k66_217_1501_s29
  have q_5_30 := allTree_succ_intro k66_217_1501_s30 k66_217_1501_s31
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
  exact allTree_succ_intro q_8_0 q_8_2

private def mac_415p_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 344450, 1349))) (((4, 59322901250, 695751339)))) (cond (Nat.ble r 6) (((4, 59322901250, 1159214209))) (((3, 571787000, 15640209))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 59322901250, 2086139949))) (((6, 10216886667781250, 439103482695199)))) (cond (Nat.ble r 14) (((4, 59322901250, 3013054899))) (((3, 571787000, 33508553)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 344450, 22877))) (((4, 59322901250, 4403432667)))) (cond (Nat.ble r 22) (((4, 59322901250, 4866895537))) (((3, 1143574000, 102753793))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((2, 344450, 33641))) (((4, 59322901250, 6257273331)))) (cond (Nat.ble r 30) (((2, 344450, 39023))) (((1, 53120, 6433))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((1, 830, 107))) (((3, 142946750, 19544853)))) (cond (Nat.ble r 38) (((3, 142946750, 20661631))) (((2, 5511200, 839649))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 142946750, 22895187))) (((5, 24619004018750, 4135456183537)))) (cond (Nat.ble r 46) (((3, 142946750, 25128717))) (((2, 2755600, 505937)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 142946750, 27362299))) (((5, 24619004018750, 4904800059149)))) (cond (Nat.ble r 54) (((5, 24619004018750, 5097137150199))) (((4, 237291605000, 50982862673))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 142946750, 31829359))) (((5, 24619004018750, 5674143934709)))) (cond (Nat.ble r 62) (((3, 142946750, 34062889))) (((2, 1377800, 339081)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 142946750, 36296523))) (((5, 24619004018750, 6443487810373)))) (cond (Nat.ble r 70) (((5, 24619004018750, 6635824901423))) (((4, 118645802500, 32906793993))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 24619004018750, 7020499083523))) (((7, 4240007967129218750, 1242229937100812273)))) (cond (Nat.ble r 78) (((5, 24619004018750, 7405168787773))) (((4, 118645802500, 36614475373)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 142946750, 45230643))) (((5, 24619004018750, 7982175561493)))) (cond (Nat.ble r 86) (((5, 24619004018750, 8174512652543))) (((4, 118645802500, 40322156649))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 142946750, 49697703))) (((5, 24619004018750, 8751519437053)))) (cond (Nat.ble r 94) (((3, 142946750, 51931233))) (((2, 688900, 255653))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((1, 1660, 629))) (((3, 285893500, 110563081)))) (cond (Nat.ble r 102) (((3, 285893500, 112796637))) (((4, 59322901250, 23868759653))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 285893500, 117263749))) (((5, 49238008037500, 20580414376449)))) (cond (Nat.ble r 110) (((3, 285893500, 121730809))) (((4, 59322901250, 25722600343)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 285893500, 126197973))) (((5, 49238008037500, 22119102127673)))) (cond (Nat.ble r 118) (((5, 49238008037500, 22503776309773))) (((6, 10216886667781250, 4749352547909773))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 285893500, 135132093))) (((5, 49238008037500, 23657789878793)))) (cond (Nat.ble r 126) (((3, 285893500, 139599153))) (((4, 59322901250, 29430281723))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((1, 3320, 1673))) (((3, 571787000, 292599537)))) (cond (Nat.ble r 134) (((3, 571787000, 297066649))) (((4, 59322901250, 31284122309))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 571787000, 306000873))) (((5, 98476016075000, 53470330762273)))) (cond (Nat.ble r 142) (((3, 571787000, 314934993))) (((4, 59322901250, 33137962999)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((1, 6640, 3761))) (((3, 1143574000, 656672449)))) (cond (Nat.ble r 150) (((3, 1143574000, 665606673))) (((4, 59322901250, 34991803637))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((1, 13280, 7937))) (((3, 2287148000, 1384818273)))) (cond (Nat.ble r 158) (((1, 26560, 16289))) (((2, 344450, 213939))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((0, 256, 161))) (((2, 11022400, 7018273)))) (cond (Nat.ble r 166) (((2, 5511200, 3552193))) (((3, 142946750, 93251771))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 2755600, 1819153))) (((4, 474583210000, 317011242273)))) (cond (Nat.ble r 174) (((2, 2755600, 1862209))) (((3, 142946750, 97718857)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 1377800, 952633))) (((4, 237291605000, 165920983793)))) (cond (Nat.ble r 182) (((4, 237291605000, 167774835273))) (((5, 24619004018750, 17598974011699))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 1377800, 995689))) (((4, 237291605000, 173336346449)))) (cond (Nat.ble r 190) (((2, 1377800, 1017217))) (((3, 142946750, 106653029)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 688900, 519373))) (((4, 118645802500, 90375854553)))) (cond (Nat.ble r 198) (((4, 118645802500, 91302780293))) (((5, 24619004018750, 19137661762923))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 118645802500, 93156631773))) (((6, 20433773335562500, 16203536967062273)))) (cond (Nat.ble r 206) (((4, 118645802500, 95010461673))) (((5, 24619004018750, 19907005649273)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((2, 688900, 562429))) (((4, 118645802500, 97791217209)))) (cond (Nat.ble r 214) (((4, 118645802500, 98718142949))) (((5, 24619004018750, 20676349514043))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 688900, 583957))) (((4, 118645802500, 101498898537)))) (cond (Nat.ble r 222) (((2, 688900, 594721))) (((3, 142946750, 124521373))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 344450, 302743))) (((4, 59322901250, 52603289933)))) (cond (Nat.ble r 230) (((4, 59322901250, 53066752803))) (((3, 285893500, 257976917))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 59322901250, 53993678543))) (((6, 10216886667781250, 9378879317003793)))) (cond (Nat.ble r 238) (((4, 59322901250, 54920593493))) (((3, 285893500, 266911089)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 59322901250, 55847530023))) (((6, 10216886667781250, 9698157025382773)))) (cond (Nat.ble r 246) (((6, 10216886667781250, 9777976918168523))) (((5, 49238008037500, 47507450032773))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 59322901250, 57701359923))) (((6, 10216886667781250, 10017434733740173)))) (cond (Nat.ble r 254) (((4, 59322901250, 58628274873))) (((3, 285893500, 284779433)))))))))
private lemma check_mac_415p_k66 : checkMacTable 415 true mac_415p_k66 = true := by decide
private lemma hpow_415p_k66 : fastPowR 415 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_415p_k66 : List (ℕ × ℕ) := [(66, 1602)]
private lemma ksB_415p_k66_sort : strictSorted (ksB_415p_k66.map Prod.fst) = true := by decide
private lemma ksB_415p_k66_ok : ksB_415p_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin4096 415 true kb.2 kb.1) = true := by decide
private def chk_415p_k66 (j : ℕ) : Bool := checkDRChunk 415 true mac_415p_k66 ksB_415p_k66 16 5 (j * 2 ^ 5)

private lemma dr_415p_k66_b2_0 : allTree chk_415p_k66 2 0 = true := by decide
private lemma dr_415p_k66_b2_4 : allTree chk_415p_k66 2 4 = true := by decide
private lemma dr_415p_k66_b2_8 : allTree chk_415p_k66 2 8 = true := by decide
private lemma dr_415p_k66_b2_12 : allTree chk_415p_k66 2 12 = true := by decide
private lemma dr_415p_k66_b2_16 : allTree chk_415p_k66 2 16 = true := by decide
private lemma dr_415p_k66_b2_20 : allTree chk_415p_k66 2 20 = true := by decide
private lemma dr_415p_k66_b1_24 : allTree chk_415p_k66 1 24 = true := by decide
private lemma dr_415p_k66_emp_d1_26 : allTree chk_415p_k66 1 26 = true := by decide
private lemma dr_415p_k66_emp_d2_28 : allTree chk_415p_k66 2 28 = true := by decide
private lemma dr_415p_k66_chunks_ok : allTree chk_415p_k66 5 0 = true := by
  have n_d3_0 : allTree chk_415p_k66 3 0 = true := allTree_succ_intro dr_415p_k66_b2_0 dr_415p_k66_b2_4
  have n_d3_8 : allTree chk_415p_k66 3 8 = true := allTree_succ_intro dr_415p_k66_b2_8 dr_415p_k66_b2_12
  have n_d4_0 : allTree chk_415p_k66 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d3_16 : allTree chk_415p_k66 3 16 = true := allTree_succ_intro dr_415p_k66_b2_16 dr_415p_k66_b2_20
  have n_d2_24 : allTree chk_415p_k66 2 24 = true := allTree_succ_intro dr_415p_k66_b1_24 dr_415p_k66_emp_d1_26
  have n_d3_24 : allTree chk_415p_k66 3 24 = true := allTree_succ_intro n_d2_24 dr_415p_k66_emp_d2_28
  have n_d4_16 : allTree chk_415p_k66 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_415p_k66 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0
private lemma dr_415p_k66_empty : SyrOddCycleAny 415 1 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 415) (k_hi := 66) (dOdd := 5) (dChunks := 5)
    (b := 1) (macT := mac_415p_k66) (ksB := ksB_415p_k66) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_415p_k66 check_mac_415p_k66 ksB_415p_k66_sort ksB_415p_k66_ok dr_415p_k66_chunks_ok (List.mem_cons_self) c

private def mac_551p_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 2428808, 9505))) (((5, 203150542111004, 2382115874025)))) (cond (Nat.ble r 6) (((3, 669136604, 13073853))) (((3, 334568302, 9150733))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 334568302, 11764677))) (((3, 1338273208, 57513449)))) (cond (Nat.ble r 14) (((4, 368694268804, 18725388697))) (((2, 9715232, 569321)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 101575271055502, 6745963442871))) (((6, 55967974351581602, 4154271320267669)))) (cond (Nat.ble r 22) (((4, 184347134402, 15123542333))) (((4, 184347134402, 16563749577))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 334568302, 32675127))) (((3, 2676546416, 282311049)))) (cond (Nat.ble r 30) (((4, 368694268804, 41768780497))) (((4, 737388537608, 89298389969))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 1214404, 156553))) (((3, 5353092832, 731906249)))) (cond (Nat.ble r 38) (((1, 35264, 5097))) (((3, 669136604, 101943541))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((1, 2204, 353))) (((2, 19430464, 3263849)))) (cond (Nat.ble r 46) (((4, 184347134402, 32406086149))) (((4, 368694268804, 67692586785)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 669136604, 128081741))) (((5, 101575271055502, 20236421259919)))) (cond (Nat.ble r 54) (((3, 334568302, 69268483))) (((4, 184347134402, 39607141377))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 669136604, 148992329))) (((4, 737388537608, 169950261201)))) (cond (Nat.ble r 62) (((6, 55967974351581602, 13336518557782687))) (((4, 368694268804, 90735978585)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 184347134402, 46808215615))) (((4, 737388537608, 192993653001)))) (cond (Nat.ble r 70) (((2, 2428808, 654657))) (((1, 70528, 19561))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((1, 4408, 1257))) (((4, 368694268804, 108018522401)))) (cond (Nat.ble r 78) (((4, 184347134402, 55449477949))) (((4, 184347134402, 56889685193)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 1338273208, 423447633))) (((7, 30838353867721462702, 9998591964397851295)))) (cond (Nat.ble r 86) (((5, 101575271055502, 33726889589359))) (((3, 334568302, 113703327))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((1, 8816, 3065))) (((4, 368694268804, 131061914201)))) (cond (Nat.ble r 94) (((4, 184347134402, 66971173849))) (((6, 55967974351581602, 20769763711140131))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 607202, 230077))) (((4, 368694268804, 142583610101)))) (cond (Nat.ble r 102) (((2, 1214404, 479129))) (((2, 2428808, 977233))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((0, 256, 105))) (((4, 184347134402, 77052653001)))) (cond (Nat.ble r 110) (((3, 334568302, 142455299))) (((4, 184347134402, 79933076993)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 4857616, 2144217))) (((5, 203150542111004, 91260478047589)))) (cond (Nat.ble r 118) (((3, 669136604, 305821117))) (((5, 101575271055502, 47217352662603))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((2, 2428808, 1148009))) (((6, 55967974351581602, 26891260900616739)))) (cond (Nat.ble r 126) (((5, 101575271055502, 49598025672737))) (((4, 184347134402, 91454772893))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 334568302, 168593465))) (((6, 55967974351581602, 28640260099084689)))) (cond (Nat.ble r 134) (((4, 184347134402, 95775413703))) (((2, 1214404, 640417))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 1214404, 649905))) (((4, 184347134402, 100096044801)))) (cond (Nat.ble r 142) (((5, 101575271055502, 55946480113775))) (((3, 334568302, 186890143)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 368694268804, 208833390093))) (((5, 406301084222008, 233308591622929)))) (cond (Nat.ble r 150) (((3, 1338273208, 778926385))) (((3, 669136604, 394690805))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 1214404, 725805))) (((4, 184347134402, 111617740701)))) (cond (Nat.ble r 158) (((5, 101575271055502, 62294934554675))) (((5, 101575271055502, 63088488745981))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 334568302, 210414503))) (((4, 184347134402, 117378588651)))) (cond (Nat.ble r 166) (((2, 607202, 391365))) (((4, 184347134402, 120259012747))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 607202, 400853))) (((3, 334568302, 223483551)))) (cond (Nat.ble r 174) (((3, 669136604, 452194749))) (((5, 101575271055502, 69436943187019)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 184347134402, 127460086847))) (((4, 1474777075216, 1031202276409)))) (cond (Nat.ble r 182) (((2, 4857616, 3434521))) (((3, 1338273208, 956665761))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 184347134402, 133220953841))) (((5, 101575271055502, 74198284008189)))) (cond (Nat.ble r 190) (((5, 203150542111004, 149983686873225))) (((5, 101575271055502, 75785397627919)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 669136604, 504471081))) (((5, 101575271055502, 77372511228639)))) (cond (Nat.ble r 198) (((3, 334568302, 257463153))) (((2, 607202, 472009))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 607202, 476753))) (((5, 101575271055502, 80546738449227)))) (cond (Nat.ble r 206) (((3, 1338273208, 1071673649))) (((3, 669136604, 541064437)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 184347134402, 150503478647))) (((6, 111935948703163204, 92260504167907741)))) (cond (Nat.ble r 214) (((4, 368694268804, 306767786269))) (((2, 4857616, 4079673))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 607202, 514703))) (((5, 101575271055502, 86895192890127)))) (cond (Nat.ble r 222) (((3, 2676546416, 2310631449))) (((5, 203150542111004, 176964613019713))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((1, 17632, 15497))) (((5, 101575271055502, 90069420110577)))) (cond (Nat.ble r 230) (((3, 334568302, 299284191))) (((3, 334568302, 301897997))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((1, 1102, 1003))) (((3, 669136604, 614251253)))) (cond (Nat.ble r 238) (((2, 9715232, 8994249))) (((3, 1338273208, 1249413025)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 334568302, 314967097))) (((6, 55967974351581602, 53126248877901571)))) (cond (Nat.ble r 246) (((4, 184347134402, 176427284935))) (((4, 368694268804, 355734984357))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 334568302, 325422391))) (((5, 203150542111004, 199184203544129)))) (cond (Nat.ble r 254) (((4, 737388537608, 728752531401))) (((3, 2676546416, 2666110201)))))))))
private lemma check_mac_551p_k66 : checkMacTable 551 true mac_551p_k66 = true := by decide
private lemma hpow_551p_k66 : fastPowR 551 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_551p_k66 : List (ℕ × ℕ) := [(66, 18)]
private lemma ksB_551p_k66_sort : strictSorted (ksB_551p_k66.map Prod.fst) = true := by decide
private lemma ksB_551p_k66_ok : ksB_551p_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 551 true kb.2 kb.1) = true := by decide
private def chk_551p_k66 (j : ℕ) : Bool := checkDRChunk 551 true mac_551p_k66 ksB_551p_k66 16 5 (j * 2 ^ 5)

private lemma dr_551p_k66_c_0 : allTree chk_551p_k66 0 0 = true := by decide
private lemma dr_551p_k66_chunks_ok : allTree chk_551p_k66 0 0 = true := dr_551p_k66_c_0
private lemma dr_551p_k66_empty : SyrOddCycleAny 551 1 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 551) (k_hi := 66) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_551p_k66) (ksB := ksB_551p_k66) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_551p_k66 check_mac_551p_k66 ksB_551p_k66_sort ksB_551p_k66_ok dr_551p_k66_chunks_ok (List.mem_cons_self) c

private def mac_687p_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 445509473922, 1742863697))) (((5, 612130017168828, 7176889343717)))) (cond (Nat.ble r 6) (((6, 210266660897492418, 4107973268503799))) (((5, 306065008584414, 8370710445739))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 445509473922, 15665005259))) (((5, 612130017168828, 26305952380157)))) (cond (Nat.ble r 14) (((3, 1296970812, 65869217))) (((2, 3775752, 221257)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 943938, 62689))) (((3, 2593941624, 192533897)))) (cond (Nat.ble r 22) (((4, 445509473922, 36548246971))) (((5, 306065008584414, 27499773482351))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 445509473922, 43509347293))) (((5, 1224260034337656, 129128156906417)))) (cond (Nat.ble r 30) (((3, 2593941624, 293859785))) (((4, 891018947844, 107901906929))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 943938, 121685))) (((3, 5187883248, 709310497)))) (cond (Nat.ble r 38) (((4, 445509473922, 64392589091))) (((5, 306065008584414, 46628836518791))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 943938, 151183))) (((3, 10375766496, 1742863697)))) (cond (Nat.ble r 46) (((1, 43968, 7729))) (((2, 1887876, 346613)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((1, 1374, 263))) (((2, 30206016, 6017777)))) (cond (Nat.ble r 54) (((3, 648485406, 134260453))) (((3, 1296970812, 278653469))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 648485406, 144393059))) (((4, 3564075791376, 821428416881)))) (cond (Nat.ble r 62) (((2, 7551504, 1799425))) (((4, 445509473922, 109639637705)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 648485406, 164658271))) (((4, 1782037895688, 466402892681)))) (cond (Nat.ble r 70) (((5, 306065008584414, 82495834778569))) (((5, 612130017168828, 169773925183685))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 648485406, 184923397))) (((4, 1782037895688, 522091576921)))) (cond (Nat.ble r 78) (((2, 3775752, 1135697))) (((4, 445509473922, 137483979911)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 648485406, 205188695))) (((4, 891018947844, 288890130581)))) (cond (Nat.ble r 86) (((5, 306065008584414, 101624897815181))) (((3, 2593941624, 881549641))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 306065008584414, 106407173736395))) (((6, 420533321794984836, 149488852346100449)))) (cond (Nat.ble r 94) (((4, 891018947844, 323695573109))) (((4, 445509473922, 165328321945))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 648485406, 245718947))) (((4, 891018947844, 344578814821)))) (cond (Nat.ble r 102) (((5, 306065008584414, 120753960851621))) (((3, 5187883248, 2087341985))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 648485406, 265984073))) (((4, 891018947844, 372423156941)))) (cond (Nat.ble r 110) (((2, 1887876, 803833))) (((2, 943938, 409291)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((1, 2748, 1213))) (((4, 445509473922, 200133749531)))) (cond (Nat.ble r 118) (((3, 1296970812, 592763609))) (((2, 15103008, 7020625))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 1296970812, 613028821))) (((6, 210266660897492418, 101027758785236777)))) (cond (Nat.ble r 126) (((4, 445509473922, 217536470795))) (((3, 648485406, 321713255))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 1296970812, 653559245))) (((6, 210266660897492418, 107598591938312999)))) (cond (Nat.ble r 134) (((5, 612130017168828, 318024173849345))) (((4, 1782037895688, 939756708809))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 1296970812, 694089497))) (((6, 210266660897492418, 114169425091330139)))) (cond (Nat.ble r 142) (((4, 445509473922, 245380813001))) (((3, 648485406, 362243593)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((1, 5496, 3113))) (((4, 445509473922, 255822433771)))) (cond (Nat.ble r 150) (((3, 2593941624, 1509769921))) (((4, 891018947844, 525567038645))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 2593941624, 1550300345))) (((6, 210266660897492418, 127311091397423329)))) (cond (Nat.ble r 158) (((4, 445509473922, 273225155035))) (((5, 306065008584414, 190096809322319))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((1, 10992, 6913))) (((4, 445509473922, 283666775891)))) (cond (Nat.ble r 166) (((3, 5187883248, 3343782545))) (((4, 891018947844, 581255722885))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((1, 21984, 14513))) (((4, 445509473922, 297588946951)))) (cond (Nat.ble r 174) (((2, 943938, 637901))) (((3, 648485406, 443304269)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((0, 256, 177))) (((3, 648485406, 453436853)))) (cond (Nat.ble r 182) (((2, 15103008, 10678385))) (((4, 445509473922, 318472203563))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 7551504, 5457185))) (((5, 306065008584414, 223572669591863)))) (cond (Nat.ble r 190) (((3, 648485406, 478768325))) (((3, 1296970812, 967669213)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 3775752, 2846585))) (((5, 306065008584414, 233137201110169)))) (cond (Nat.ble r 198) (((4, 1782037895688, 1371344041169))) (((6, 210266660897492418, 163450673749342007))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 3775752, 2964577))) (((5, 306065008584414, 242701732628389)))) (cond (Nat.ble r 206) (((3, 648485406, 519298663))) (((3, 1296970812, 1048729889)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((2, 1887876, 1541285))) (((5, 306065008584414, 252266264146781)))) (cond (Nat.ble r 214) (((4, 891018947844, 741360704825))) (((4, 445509473922, 374160887803))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 891018947844, 755282905469))) (((7, 144453196036577291166, 123576018799174149815)))) (cond (Nat.ble r 222) (((5, 306065008584414, 264221933655149))) (((3, 2593941624, 2259581129))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 1887876, 1659277))) (((5, 306065008584414, 271395327183221)))) (cond (Nat.ble r 230) (((4, 891018947844, 797049389065))) (((4, 445509473922, 402005229923))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 1887876, 1718273))) (((5, 306065008584414, 280959858701441)))) (cond (Nat.ble r 238) (((3, 648485406, 600359339))) (((1, 87936, 82097)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 943938, 888635))) (((3, 1296970812, 1231116409)))) (cond (Nat.ble r 246) (((4, 445509473922, 426369036653))) (((3, 648485406, 625690789))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 445509473922, 433330136975))) (((5, 612130017168828, 600177843475933)))) (cond (Nat.ble r 254) (((3, 1296970812, 1281779353))) (((2, 7551504, 7522049)))))))))
private lemma check_mac_687p_k66 : checkMacTable 687 true mac_687p_k66 = true := by decide
private lemma hpow_687p_k66 : fastPowR 687 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_687p_k66 : List (ℕ × ℕ) := [(66, 28)]
private lemma ksB_687p_k66_sort : strictSorted (ksB_687p_k66.map Prod.fst) = true := by decide
private lemma ksB_687p_k66_ok : ksB_687p_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 687 true kb.2 kb.1) = true := by decide
private def chk_687p_k66 (j : ℕ) : Bool := checkDRChunk 687 true mac_687p_k66 ksB_687p_k66 16 5 (j * 2 ^ 5)

private lemma dr_687p_k66_c_0 : allTree chk_687p_k66 0 0 = true := by decide
private lemma dr_687p_k66_chunks_ok : allTree chk_687p_k66 0 0 = true := dr_687p_k66_c_0
private lemma dr_687p_k66_empty : SyrOddCycleAny 687 1 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 687) (k_hi := 66) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_687p_k66) (ksB := ksB_687p_k66) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_687p_k66 check_mac_687p_k66 ksB_687p_k66_sort ksB_687p_k66_ok dr_687p_k66_chunks_ok (List.mem_cons_self) c

private def mac_709p_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 4021448, 15731))) (((4, 505376375522, 5925226795)))) (cond (Nat.ble r 6) (((5, 358311850245098, 7000258036083))) (((4, 505376375522, 13821685403))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 716623700490196, 25197761423831))) (((2, 4021448, 172819)))) (cond (Nat.ble r 14) (((3, 1425603316, 72401795))) (((2, 2010724, 117827)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 1425603316, 94676847))) (((3, 712801658, 52907353)))) (cond (Nat.ble r 22) (((7, 180116559193056107738, 14776181659402056929))) (((4, 505376375522, 45407708873))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 358311850245098, 34993371352323))) (((3, 1425603316, 150364543)))) (cond (Nat.ble r 30) (((5, 358311850245098, 40591993996605))) (((5, 358311850245098, 43391310942623))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 1005362, 129603))) (((2, 2010724, 274915)))) (cond (Nat.ble r 38) (((4, 2021505502088, 292181886131))) (((3, 712801658, 108594827))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 358311850245098, 57387861992553))) (((2, 1005362, 168875)))) (cond (Nat.ble r 46) (((3, 2851206632, 501204419))) (((3, 712801658, 130869879)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 2851206632, 545754523))) (((2, 1005362, 200293)))) (cond (Nat.ble r 54) (((6, 254043101823774482, 52596264539540297))) (((6, 254043101823774482, 54580980231960501))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 505376375522, 112528000893))) (((3, 2851206632, 657129915)))) (cond (Nat.ble r 62) (((3, 5702413264, 1358809667))) (((4, 505376375522, 124372767593)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 505376375522, 128321012761))) (((3, 712801658, 186557575)))) (cond (Nat.ble r 70) (((4, 505376375522, 136217518473))) (((4, 1010752751044, 280331558567))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 2021505502088, 576456097451))) (((4, 505376375522, 148062300993)))) (cond (Nat.ble r 78) (((2, 32171584, 9676787))) (((1, 45376, 14003)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 8042896, 2544867))) (((2, 1005362, 325963)))) (cond (Nat.ble r 86) (((6, 254043101823774482, 84351652267512107))) (((4, 1010752751044, 343503605507))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 505376375522, 175700047833))) (((2, 8042896, 2859043)))) (cond (Nat.ble r 94) (((5, 716623700490196, 260339913115759))) (((4, 505376375522, 187544814533))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 2010724, 761887))) (((1, 11344, 4387)))) (cond (Nat.ble r 102) (((6, 254043101823774482, 100229346131498101))) (((3, 1425603316, 573590483))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 505376375522, 207286071303))) (((2, 2010724, 840431)))) (cond (Nat.ble r 110) (((5, 358311850245098, 152564447198287))) (((3, 1425603316, 618140587)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 358311850245098, 158163069905493))) (((1, 1418, 637)))) (cond (Nat.ble r 118) (((5, 358311850245098, 163761692518313))) (((5, 358311850245098, 166561009432869))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 712801658, 336914097))) (((5, 358311850245098, 172159643261981)))) (cond (Nat.ble r 126) (((5, 358311850245098, 174958937838517))) (((3, 712801658, 353620397))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 712801658, 359189149))) (((3, 1425603316, 729515979)))) (cond (Nat.ble r 134) (((4, 1010752751044, 525123224707))) (((3, 2851206632, 1503581795))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((6, 254043101823774482, 135954157336635331))) (((3, 712801658, 387032997)))) (cond (Nat.ble r 142) (((4, 505376375522, 278354624089))) (((3, 712801658, 398170501)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 505376375522, 286251130023))) (((2, 2010724, 1154607)))) (cond (Nat.ble r 150) (((6, 508086203647548964, 295724855446911455))) (((3, 5702413264, 3363564419))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 1010752751044, 604088283427))) (((4, 505376375522, 305992418255)))) (cond (Nat.ble r 158) (((4, 2021505502088, 1239762590235))) (((4, 1010752751044, 627777816827))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((1, 90752, 57075))) (((3, 712801658, 453858197)))) (cond (Nat.ble r 166) (((5, 358311850245098, 230945164439269))) (((2, 16085792, 10493555))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 1010752751044, 667260330367))) (((1, 22688, 15155)))) (cond (Nat.ble r 174) (((4, 505376375522, 341526671029))) (((2, 4021448, 2749059)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 505376375522, 349423176963))) (((1, 2836, 1983)))) (cond (Nat.ble r 182) (((5, 716623700490196, 506679310159175))) (((5, 716623700490196, 512277943988287))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 1425603316, 1030229023))) (((4, 505376375522, 369164465195)))) (cond (Nat.ble r 190) (((4, 505376375522, 373112694499))) (((3, 1425603316, 1063641623)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 1425603316, 1074779127))) (((2, 4021448, 3063235)))) (cond (Nat.ble r 198) (((3, 11404826528, 8776433427))) (((5, 358311850245098, 278533462634551))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((5, 358311850245098, 281332768395739))) (((3, 1425603316, 1130466823)))) (cond (Nat.ble r 206) (((3, 712801658, 570802141))) (((2, 1005362, 812935)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 712801658, 581939667))) (((1, 5672, 4675)))) (cond (Nat.ble r 214) (((5, 1433247400980392, 1192514545440899))) (((5, 358311850245098, 300927953274781))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 2851206632, 2416858875))) (((3, 712801658, 609783515)))) (cond (Nat.ble r 222) (((6, 254043101823774482, 219312050111423807))) (((3, 2851206632, 2483684075))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 712801658, 626489771))) (((2, 1005362, 891479)))) (cond (Nat.ble r 230) (((5, 716623700490196, 641046254001087))) (((4, 505376375522, 456026013985))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 5702413264, 5190118579))) (((3, 712801658, 654333619)))) (cond (Nat.ble r 238) (((4, 1010752751044, 935741529819))) (((4, 505376375522, 471819025853)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 1010752751044, 951534541687))) (((0, 256, 243)))) (cond (Nat.ble r 246) (((4, 4043011004176, 3869310213155))) (((4, 2021505502088, 1950448149819))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 16085792, 15646035))) (((4, 1010752751044, 991017118151)))) (cond (Nat.ble r 254) (((4, 1010752751044, 998913576759))) (((2, 8042896, 8011523)))))))))
private lemma check_mac_709p_k66 : checkMacTable 709 true mac_709p_k66 = true := by decide
private lemma hpow_709p_k66 : fastPowR 709 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_709p_k66 : List (ℕ × ℕ) := [(66, 37)]
private lemma ksB_709p_k66_sort : strictSorted (ksB_709p_k66.map Prod.fst) = true := by decide
private lemma ksB_709p_k66_ok : ksB_709p_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 709 true kb.2 kb.1) = true := by decide
private def chk_709p_k66 (j : ℕ) : Bool := checkDRChunk 709 true mac_709p_k66 ksB_709p_k66 16 5 (j * 2 ^ 5)

private lemma dr_709p_k66_c_0 : allTree chk_709p_k66 0 0 = true := by decide
private lemma dr_709p_k66_chunks_ok : allTree chk_709p_k66 0 0 = true := dr_709p_k66_c_0
private lemma dr_709p_k66_empty : SyrOddCycleAny 709 1 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 709) (k_hi := 66) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_709p_k66) (ksB := ksB_709p_k66) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_709p_k66 check_mac_709p_k66 ksB_709p_k66_sort ksB_709p_k66_ok dr_709p_k66_chunks_ok (List.mem_cons_self) c

private def mac_1433p_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 16867268292484, 65933809931))) (((3, 5885299474, 68984441)))) (cond (Nat.ble r 6) (((4, 8433634146242, 164742438635))) (((2, 8213956, 224623))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 16867268292484, 593035944071))) (((3, 11770598948, 505800099)))) (cond (Nat.ble r 14) (((4, 16867268292484, 856587011231))) (((3, 5885299474, 344857899)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 11770598948, 781673467))) (((1, 91712, 6807)))) (cond (Nat.ble r 22) (((2, 16427912, 1347647))) (((1, 5732, 515))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((6, 17318374949332338338, 1691294828210478185))) (((4, 33734536584968, 3558031620295)))) (cond (Nat.ble r 30) (((4, 16867268292484, 1910791279511))) (((3, 23541197896, 2850756463))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 33734536584968, 4348684692983))) (((4, 16867268292484, 2306117944467)))) (cond (Nat.ble r 38) (((3, 5885299474, 850625755))) (((2, 16427912, 2502735))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 33734536584968, 5402888961263))) (((3, 23541197896, 3954249935)))) (cond (Nat.ble r 46) (((3, 11770598948, 2069082727))) (((3, 5885299474, 1080520333)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 23541197896, 4505996671))) (((4, 8433634146242, 1680161106553)))) (cond (Nat.ble r 54) (((1, 183424, 37975))) (((1, 11464, 2463))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 12085397731564786, 2690922328595269))) (((3, 47082395792, 10851149607)))) (cond (Nat.ble r 62) (((4, 33734536584968, 8038399632143))) (((2, 32855824, 8085703)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 47082395792, 11954643079))) (((3, 11770598948, 3080618619)))) (cond (Nat.ble r 70) (((4, 16867268292484, 4546301950391))) (((1, 22928, 6359))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 94164791584, 26851935895))) (((2, 65711648, 19251639)))) (cond (Nat.ble r 78) (((3, 23541197896, 7080815191))) (((2, 4106978, 1267399)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 131423296, 41583511))) (((3, 5885299474, 1908140527)))) (cond (Nat.ble r 86) (((4, 8433634146242, 2800253109515))) (((0, 256, 87))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((6, 34636749898664676676, 12041777131087125539))) (((6, 17318374949332338338, 6156188435815074757)))) (cond (Nat.ble r 94) (((3, 47082395792, 17104280119))) (((5, 12085397731564786, 4484848692503907))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((6, 17318374949332338338, 6562087782710326865))) (((3, 23541197896, 9103886975)))) (cond (Nat.ble r 102) (((3, 11770598948, 4643901247))) (((4, 8433634146242, 3393243235023))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((6, 17318374949332338338, 7103286999876834095))) (((5, 12085397731564786, 5051351619084859)))) (cond (Nat.ble r 110) (((2, 65711648, 27978967))) (((3, 11770598948, 5103690403)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 12085397731564786, 5334603082375335))) (((3, 5885299474, 2643802961)))) (cond (Nat.ble r 118) (((3, 5885299474, 2689781841))) (((3, 5885299474, 2735761079))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 24170795463129572, 11424543522972931))) (((5, 12085397731564786, 5806688977307479)))) (cond (Nat.ble r 126) (((6, 17318374949332338338, 8456285042885509175))) (((4, 8433634146242, 4183896307711))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 12085397731564786, 6089940440597955))) (((2, 32855824, 16813031)))) (cond (Nat.ble r 134) (((3, 23541197896, 12230452231))) (((3, 5885299474, 3103592117))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((5, 12085397731564786, 6467609119709265))) (((4, 8433634146242, 4579222844055)))) (cond (Nat.ble r 142) (((5, 12085397731564786, 6656443459329405))) (((2, 8213956, 4588287)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 8433634146242, 4776886112227))) (((2, 4106978, 2358315)))) (cond (Nat.ble r 150) (((3, 5885299474, 3425444275))) (((2, 4106978, 2422487))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 48341590926259144, 28891785911728255))) (((5, 12085397731564786, 7317363693753077)))) (cond (Nat.ble r 158) (((5, 12085397731564786, 7411780817552025))) (((4, 8433634146242, 5238100575991))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 12085397731564786, 7600615157043553))) (((5, 12085397731564786, 7695032372992999)))) (cond (Nat.ble r 166) (((2, 32855824, 21176695))) (((3, 5885299474, 3839254551))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 12085397731564786, 7978283836154863))) (((4, 8433634146242, 5633427112335)))) (cond (Nat.ble r 174) (((4, 8433634146242, 5699314847017))) (((2, 16427912, 11230063)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 8433634146242, 5831090380507))) (((3, 11770598948, 8230255659)))) (cond (Nat.ble r 182) (((2, 4106978, 2903773))) (((2, 4106978, 2935859))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 67469073169936, 48757131580615))) (((4, 8433634146242, 6160529246475)))) (cond (Nat.ble r 190) (((5, 12085397731564786, 8922455533997623))) (((3, 5885299474, 4391001287)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 8433634146242, 6358192514647))) (((4, 8433634146242, 6424080313635)))) (cond (Nat.ble r 198) (((5, 12085397731564786, 9300124213237545))) (((2, 4106978, 3192545))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 8433634146242, 6621743581717))) (((3, 5885299474, 4666874655)))) (cond (Nat.ble r 206) (((4, 8433634146242, 6753519115297))) (((1, 45856, 37079)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 5885299474, 4804811339))) (((2, 8213956, 6770119)))) (cond (Nat.ble r 214) (((3, 11770598948, 9793538287))) (((1, 2866, 2407))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((7, 24817231302393240838354, 21036548965620545867871))) (((5, 24170795463129572, 20677426253288547)))) (cond (Nat.ble r 222) (((4, 8433634146242, 7280621249437))) (((4, 16867268292484, 14693018225103))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 24170795463129572, 21243929179869499))) (((4, 8433634146242, 7478284581915)))) (cond (Nat.ble r 230) (((4, 8433634146242, 7544172316597))) (((3, 11770598948, 10621158839))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 24170795463129572, 21999266538092119))) (((4, 16867268292484, 15483671297791)))) (cond (Nat.ble r 238) (((3, 5885299474, 5448515969))) (((4, 8433634146242, 7873611246871)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 16867268292484, 15878997834135))) (((2, 16427912, 15593727)))) (cond (Nat.ble r 246) (((2, 8213956, 7861035))) (((2, 8213956, 7925207))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((6, 17318374949332338338, 16844872908876274231))) (((4, 16867268292484, 16537875566071)))) (cond (Nat.ble r 254) (((5, 24170795463129572, 23887609933777639))) (((3, 11770598948, 11724652311)))))))))
private lemma check_mac_1433p_k66 : checkMacTable 1433 true mac_1433p_k66 = true := by decide
private lemma hpow_1433p_k66 : fastPowR 1433 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1433p_k66 : List (ℕ × ℕ) := [(66, 40)]
private lemma ksB_1433p_k66_sort : strictSorted (ksB_1433p_k66.map Prod.fst) = true := by decide
private lemma ksB_1433p_k66_ok : ksB_1433p_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 1433 true kb.2 kb.1) = true := by decide
private def chk_1433p_k66 (j : ℕ) : Bool := checkDRChunk 1433 true mac_1433p_k66 ksB_1433p_k66 16 5 (j * 2 ^ 5)

private lemma dr_1433p_k66_c_0 : allTree chk_1433p_k66 0 0 = true := by decide
private lemma dr_1433p_k66_chunks_ok : allTree chk_1433p_k66 0 0 = true := dr_1433p_k66_c_0
private lemma dr_1433p_k66_empty : SyrOddCycleAny 1433 1 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 1433) (k_hi := 66) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_1433p_k66) (ksB := ksB_1433p_k66) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_1433p_k66 check_mac_1433p_k66 ksB_1433p_k66_sort ksB_1433p_k66_ok dr_1433p_k66_chunks_ok (List.mem_cons_self) c

private def mac_221m_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 43175444, 167877))) (((5, 2108731860404, 24674088549)))) (cond (Nat.ble r 6) (((1, 3536, 69))) (((2, 390728, 10677))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 1054365930202, 37048572489))) (((6, 233014870574642, 10008201487069)))) (cond (Nat.ble r 14) (((2, 781456, 39669))) (((3, 43175444, 2529041)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 9541773124, 633461637))) (((6, 233014870574642, 17289916195607)))) (cond (Nat.ble r 22) (((2, 97682, 8011))) (((5, 1054365930202, 94709377951))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 21587722, 2107787))) (((3, 21587722, 2276445)))) (cond (Nat.ble r 30) (((3, 43175444, 4890177))) (((4, 9541773124, 1155278881))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 9541773124, 1229822457))) (((3, 345403552, 47216981)))) (cond (Nat.ble r 38) (((3, 21587722, 3119691))) (((3, 21587722, 3288369))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 781456, 125141))) (((4, 4770886562, 801274755)))) (cond (Nat.ble r 46) (((3, 86350888, 15177285))) (((4, 9541773124, 1751639701)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((6, 233014870574642, 44596308728133))) (((6, 233014870574642, 46416775017437)))) (cond (Nat.ble r 54) (((2, 97682, 20221))) (((2, 781456, 167877))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 43175444, 9612505))) (((4, 4770886562, 1099455165)))) (cond (Nat.ble r 62) (((1, 7072, 1685))) (((6, 233014870574642, 57339346735235)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 21587722, 5480869))) (((5, 1054365930202, 275928526825)))) (cond (Nat.ble r 70) (((2, 195364, 52653))) (((3, 43175444, 11973669))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 86350888, 24621941))) (((4, 19083546248, 5590542301)))) (cond (Nat.ble r 78) (((3, 43175444, 12985573))) (((3, 21587722, 6661451)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 4770886562, 1509452459))) (((7, 51496286396995882, 16695143078478117)))) (cond (Nat.ble r 86) (((3, 21587722, 7167361))) (((3, 86350888, 29344269))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((1, 14144, 4917))) (((4, 4770886562, 1695815985)))) (cond (Nat.ble r 94) (((3, 21587722, 7842019))) (((4, 4770886562, 1770361081))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 4770886562, 1807632869))) (((4, 9541773124, 3689812381)))) (cond (Nat.ble r 102) (((4, 4770886562, 1882173351))) (((1, 28288, 11381))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 43175444, 17707901))) (((5, 1054365930202, 440673203405)))) (cond (Nat.ble r 110) (((4, 9541773124, 4062533273))) (((4, 4770886562, 2068541491)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 19083546248, 8423253117))) (((4, 38167092496, 17144692805)))) (cond (Nat.ble r 118) (((0, 256, 117))) (((3, 43175444, 20069065))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 21587722, 10203183))) (((5, 1054365930202, 506571074015)))) (cond (Nat.ble r 126) (((2, 195364, 95389))) (((4, 19083546248, 9466887605))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 4770886562, 2403993689))) (((6, 233014870574642, 119233922071985)))) (cond (Nat.ble r 134) (((2, 97682, 50747))) (((3, 21587722, 11383765))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 9541773124, 5106167761))) (((5, 2108731860404, 1144937889361)))) (cond (Nat.ble r 142) (((3, 21587722, 11889717))) (((4, 4770886562, 2664902311)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 1054365930202, 597180475989))) (((5, 4217463720808, 2421671520053)))) (cond (Nat.ble r 150) (((1, 1768, 1029))) (((4, 9541773124, 5627985005))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 195364, 116757))) (((2, 3125824, 1892533)))) (cond (Nat.ble r 158) (((4, 4770886562, 2925807839))) (((5, 1054365930202, 654841281451))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 1054365930202, 663078346599))) (((4, 4770886562, 3037627831)))) (cond (Nat.ble r 166) (((2, 390728, 251829))) (((2, 195364, 127441))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 21587722, 14250881))) (((3, 172701776, 115356309)))) (cond (Nat.ble r 174) (((4, 4770886562, 3223988277))) (((5, 1054365930202, 720739152061)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 2108731860404, 1457952434529))) (((5, 2108731860404, 1474427242577)))) (cond (Nat.ble r 182) (((1, 884, 625))) (((3, 21587722, 15431463))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 4770886562, 3447625083))) (((3, 86350888, 63075085)))) (cond (Nat.ble r 190) (((2, 97682, 72115))) (((5, 2108731860404, 1573274045453)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 1562912, 1178261))) (((4, 19083546248, 14535954605)))) (cond (Nat.ble r 198) (((3, 21587722, 16612017))) (((4, 4770886562, 3708533705))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 4770886562, 3745805521))) (((5, 1054365930202, 836060427231)))) (cond (Nat.ble r 206) (((4, 4770886562, 3820349097))) (((2, 1562912, 1263733)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 172701776, 140991701))) (((6, 466029741149284, 384102138253177)))) (cond (Nat.ble r 214) (((2, 195364, 162545))) (((4, 4770886562, 4006714143))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 97682, 82799))) (((3, 43175444, 36934473)))) (cond (Nat.ble r 222) (((2, 390728, 337301))) (((3, 172701776, 150436357))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 86350888, 75892781))) (((5, 1054365930202, 934907233201)))) (cond (Nat.ble r 230) (((3, 43175444, 38620965))) (((2, 97682, 88141))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 4770886562, 4342166341))) (((4, 9541773124, 8758879353)))) (cond (Nat.ble r 238) (((5, 1054365930202, 976092891767))) (((3, 86350888, 80615109)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 1054365930202, 992567699815))) (((5, 1054365930202, 1000805103839)))) (cond (Nat.ble r 246) (((1, 442, 423))) (((4, 4770886562, 4603074963))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 390728, 380037))) (((4, 9541773124, 9355240173)))) (cond (Nat.ble r 254) (((3, 21587722, 21334345))) (((5, 1054365930202, 1050228505277)))))))))
private lemma check_mac_221m_k66 : checkMacTable 221 false mac_221m_k66 = true := by decide
private lemma hpow_221m_k66 : fastPowR 221 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_221m_k66 : List (ℕ × ℕ) := [(66, 275)]
private lemma ksB_221m_k66_sort : strictSorted (ksB_221m_k66.map Prod.fst) = true := by decide
private lemma ksB_221m_k66_ok : ksB_221m_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin4096 221 false kb.2 kb.1) = true := by decide
private def chk_221m_k66 (j : ℕ) : Bool := checkDRChunk 221 false mac_221m_k66 ksB_221m_k66 16 5 (j * 2 ^ 5)

private lemma dr_221m_k66_b2_0 : allTree chk_221m_k66 2 0 = true := by decide
private lemma dr_221m_k66_c_4 : allTree chk_221m_k66 0 4 = true := by decide
private lemma dr_221m_k66_emp_d0_5 : allTree chk_221m_k66 0 5 = true := by decide
private lemma dr_221m_k66_emp_d1_6 : allTree chk_221m_k66 1 6 = true := by decide
private lemma dr_221m_k66_chunks_ok : allTree chk_221m_k66 3 0 = true := by
  have n_d1_4 : allTree chk_221m_k66 1 4 = true := allTree_succ_intro dr_221m_k66_c_4 dr_221m_k66_emp_d0_5
  have n_d2_4 : allTree chk_221m_k66 2 4 = true := allTree_succ_intro n_d1_4 dr_221m_k66_emp_d1_6
  have n_d3_0 : allTree chk_221m_k66 3 0 = true := allTree_succ_intro dr_221m_k66_b2_0 n_d2_4
  exact n_d3_0
private lemma dr_221m_k66_empty : SyrOddCycleAny 221 (-1) 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 221) (k_hi := 66) (dOdd := 5) (dChunks := 3)
    (b := (-1)) (macT := mac_221m_k66) (ksB := ksB_221m_k66) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_221m_k66 check_mac_221m_k66 ksB_221m_k66_sort ksB_221m_k66_ok dr_221m_k66_chunks_ok (List.mem_cons_self) c

private def mac_267m_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 20328486084, 79108495))) (((3, 38068326, 445489)))) (cond (Nat.ble r 6) (((3, 152273304, 2971843))) (((3, 38068326, 1040365))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 40656972168, 1428747371))) (((4, 10164243042, 436591591)))) (cond (Nat.ble r 14) (((2, 2281248, 115811))) (((4, 40656972168, 2381640667)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 2713852892214, 180176789879))) (((3, 38068326, 2824793)))) (cond (Nat.ble r 22) (((3, 38068326, 3122231))) (((4, 10164243042, 913042745))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 5427705784428, 529969385555))) (((3, 38068326, 4014445)))) (cond (Nat.ble r 30) (((3, 304546608, 34494931))) (((3, 38068326, 4609271))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 4562496, 588067))) (((1, 534, 73)))) (cond (Nat.ble r 38) (((3, 76136652, 11003003))) (((2, 570312, 86875))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 10164243042, 1627717223))) (((3, 38068326, 6393715)))) (cond (Nat.ble r 46) (((3, 152273304, 26764547))) (((4, 10164243042, 1865940547)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 304546608, 58287635))) (((1, 4272, 851)))) (cond (Nat.ble r 54) (((1, 34176, 7075))) (((4, 10164243042, 2183573125))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((7, 193467858833043846, 43073976117545611))) (((4, 10164243042, 2342387195)))) (cond (Nat.ble r 62) (((6, 724598722221138, 172647607684633))) (((4, 10164243042, 2501205737)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 152273304, 38660899))) (((2, 142578, 37313)))) (cond (Nat.ble r 70) (((5, 2713852892214, 731428151893))) (((2, 142578, 39541))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 5427705784428, 1547664220135))) (((2, 570312, 167075)))) (cond (Nat.ble r 78) (((3, 76136652, 22899355))) (((5, 5427705784428, 1674875475151)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((6, 724598722221138, 229256883452977))) (((4, 10164243042, 3295280491)))) (cond (Nat.ble r 86) (((4, 10164243042, 3374696437))) (((4, 20328486084, 6908207011))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 2713852892214, 943447915831))) (((4, 10164243042, 3612917575)))) (cond (Nat.ble r 94) (((5, 2713852892214, 985851865027))) (((4, 10164243042, 3771736117))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 76136652, 28847531))) (((2, 142578, 55135)))) (cond (Nat.ble r 102) (((3, 38068326, 15018583))) (((3, 76136652, 30631975))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 20328486084, 8337555967))) (((2, 142578, 59591)))) (cond (Nat.ble r 110) (((5, 2713852892214, 1155467670757))) (((4, 20328486084, 8814002615)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 2713852892214, 1197871624459))) (((3, 38068326, 17100415)))) (cond (Nat.ble r 118) (((3, 38068326, 17397853))) (((2, 1140624, 530195))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((6, 724598722221138, 342475433804519))) (((4, 20328486084, 9766895911)))) (cond (Nat.ble r 126) (((4, 40656972168, 19851437851))) (((4, 20328486084, 10084532995))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 2713852892214, 1367487430189))) (((2, 285156, 145915)))) (cond (Nat.ble r 134) (((4, 10164243042, 5280492041))) (((2, 285156, 150371))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((5, 2713852892214, 1452295333121))) (((3, 76136652, 41338675)))) (cond (Nat.ble r 142) (((3, 38068326, 20966759))) (((5, 2713852892214, 1515900960629)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 40656972168, 23027763835))) (((2, 570312, 327475)))) (cond (Nat.ble r 150) (((2, 570312, 331931))) (((3, 152273304, 89815195))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((6, 724598722221138, 433050274082161))) (((2, 1140624, 690595)))) (cond (Nat.ble r 158) (((4, 10164243042, 6233389843))) (((2, 2281248, 1416835))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 38068326, 23940847))) (((0, 256, 163)))) (cond (Nat.ble r 166) (((4, 10164243042, 6551022421))) (((3, 38068326, 24833069))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 609093216, 402087715))) (((2, 285156, 190471)))) (cond (Nat.ble r 174) (((4, 10164243042, 6868655033))) (((3, 304546608, 208181635)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 10164243042, 7027471339))) (((2, 142578, 99691)))) (cond (Nat.ble r 182) (((2, 142578, 100805))) (((3, 76136652, 54424679))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((6, 1449197444442276, 1047250228719607))) (((3, 152273304, 111228595)))) (cond (Nat.ble r 190) (((5, 5427705784428, 4007093399215))) (((3, 152273304, 113607899)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 10164243042, 7662736529))) (((1, 2136, 1627)))) (cond (Nat.ble r 198) (((4, 20328486084, 15643105603))) (((1, 17088, 13283))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((6, 724598722221138, 568912534498591))) (((3, 38068326, 30186419)))) (cond (Nat.ble r 206) (((4, 10164243042, 8139185413))) (((6, 724598722221138, 585895237043227)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((5, 5427705784428, 4431132918079))) (((3, 76136652, 62752075)))) (cond (Nat.ble r 214) (((3, 76136652, 63346951))) (((5, 2713852892214, 2279172082075))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 81313944336, 68925074515))) (((3, 76136652, 65131379)))) (cond (Nat.ble r 222) (((4, 20328486084, 17548901207))) (((3, 76136652, 66321031))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 10164243042, 8933266909))) (((1, 1068, 947)))) (cond (Nat.ble r 230) (((2, 1140624, 1020307))) (((4, 10164243042, 9171490183))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 2713852892214, 2469990167701))) (((1, 8544, 7843)))) (cond (Nat.ble r 238) (((4, 20328486084, 18819431587))) (((5, 2713852892214, 2533595795209)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 20328486084, 19137064199))) (((2, 285156, 270671)))) (cond (Nat.ble r 246) (((2, 285156, 272899))) (((3, 38068326, 36729421))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 10855411568856, 10558423893859))) (((5, 2713852892214, 2660807050225)))) (cond (Nat.ble r 254) (((5, 2713852892214, 2682009922661))) (((5, 2713852892214, 2703211600939)))))))))
private lemma check_mac_267m_k66 : checkMacTable 267 false mac_267m_k66 = true := by decide
private lemma hpow_267m_k66 : fastPowR 267 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_267m_k66 : List (ℕ × ℕ) := [(66, 61)]
private lemma ksB_267m_k66_sort : strictSorted (ksB_267m_k66.map Prod.fst) = true := by decide
private lemma ksB_267m_k66_ok : ksB_267m_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 267 false kb.2 kb.1) = true := by decide
private def chk_267m_k66 (j : ℕ) : Bool := checkDRChunk 267 false mac_267m_k66 ksB_267m_k66 16 5 (j * 2 ^ 5)

private lemma dr_267m_k66_c_0 : allTree chk_267m_k66 0 0 = true := by decide
private lemma dr_267m_k66_chunks_ok : allTree chk_267m_k66 0 0 = true := dr_267m_k66_c_0
private lemma dr_267m_k66_empty : SyrOddCycleAny 267 (-1) 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 267) (k_hi := 66) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_267m_k66) (ksB := ksB_267m_k66) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_267m_k66 check_mac_267m_k66 ksB_267m_k66_sort ksB_267m_k66_ok dr_267m_k66_chunks_ok (List.mem_cons_self) c

private def mac_461m_k66 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 361321403528, 1408323421))) (((4, 722642807056, 8462320453)))) (cond (Nat.ble r 6) (((0, 256, 5))) (((2, 3400336, 92949))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 1700168, 59757))) (((5, 41642291756602, 1788962833411)))) (cond (Nat.ble r 14) (((2, 850084, 43161))) (((5, 83284583513204, 4879247271049)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 90330350882, 5997727785))) (((6, 19197096499793522, 1424621131860981)))) (cond (Nat.ble r 22) (((2, 425042, 34863))) (((3, 391888724, 35205417))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 41642291756602, 4066274113111))) (((5, 83284583513204, 8783212136513)))) (cond (Nat.ble r 30) (((3, 195944362, 22195133))) (((2, 6800672, 823461))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 41642291756602, 5367595743845))) (((5, 166569167026408, 22771710742717)))) (cond (Nat.ble r 38) (((1, 3688, 533))) (((3, 783777448, 119396925))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 195944362, 31380039))) (((2, 13601344, 2284485)))) (cond (Nat.ble r 46) (((4, 90330350882, 15877603185))) (((3, 1567554896, 287779941)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 41642291756602, 7970238978575))) (((4, 90330350882, 17994730847)))) (cond (Nat.ble r 54) (((2, 1700168, 351973))) (((1, 59008, 12677))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 3400336, 757077))) (((3, 1567554896, 361259077)))) (cond (Nat.ble r 62) (((4, 90330350882, 21523250173))) (((3, 783777448, 192876061)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 83284583513204, 21145764426841))) (((5, 83284583513204, 21796428310509)))) (cond (Nat.ble r 70) (((1, 1844, 497))) (((3, 391888724, 108684553))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 391888724, 111746169))) (((3, 783777448, 229615629)))) (cond (Nat.ble r 78) (((2, 425042, 127841))) (((5, 41642291756602, 12850196574675)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 6800672, 2151717))) (((4, 361321403528, 117144098829)))) (cond (Nat.ble r 86) (((3, 195944362, 65057933))) (((3, 195944362, 66588799))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 783777448, 272478429))) (((5, 41642291756602, 14802179007407)))) (cond (Nat.ble r 94) (((4, 90330350882, 32814544033))) (((3, 391888724, 145424121))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 1567554896, 593942949))) (((6, 38394192999587044, 14847427576093029)))) (cond (Nat.ble r 102) (((2, 850084, 335377))) (((4, 180660701764, 72686166653))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((1, 29504, 12101))) (((3, 391888724, 163793905)))) (cond (Nat.ble r 110) (((2, 1700168, 723885))) (((4, 180660701764, 78331813641)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 783777448, 345957565))) (((5, 41642291756602, 18706143859617)))) (cond (Nat.ble r 118) (((3, 391888724, 179101957))) (((2, 850084, 395149))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 391888724, 185225305))) (((4, 180660701764, 86800284065)))) (cond (Nat.ble r 126) (((5, 41642291756602, 20332791268903))) (((4, 180660701764, 89623107501))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 41642291756602, 20983455152571))) (((5, 41642291756602, 21308787094405)))) (cond (Nat.ble r 134) (((1, 922, 479))) (((3, 195944362, 103328367))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 195944362, 104859175))) (((4, 180660701764, 98091577925)))) (cond (Nat.ble r 142) (((3, 195944362, 107920791))) (((6, 19197096499793522, 10723214745873555)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 391888724, 221964873))) (((5, 83284583513204, 47822860658385)))) (cond (Nat.ble r 150) (((1, 7376, 4293))) (((4, 90330350882, 53280024059))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 180660701764, 107971453325))) (((6, 19197096499793522, 11623078647363007)))) (cond (Nat.ble r 158) (((2, 3400336, 2085333))) (((3, 195944362, 121698151))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 180660701764, 113617100313))) (((6, 19197096499793522, 12222987912994895)))) (cond (Nat.ble r 166) (((2, 425042, 273949))) (((4, 90330350882, 58925671047))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 850084, 561181))) (((3, 195944362, 130883043)))) (cond (Nat.ble r 174) (((3, 391888724, 264827673))) (((4, 90330350882, 61748494541)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 180660701764, 124908394173))) (((3, 3135109792, 2192100869)))) (cond (Nat.ble r 182) (((3, 195944362, 138537069))) (((2, 425042, 303835))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 195944362, 141598743))) (((4, 90330350882, 65982729753)))) (cond (Nat.ble r 190) (((3, 783777448, 578641437))) (((4, 90330350882, 67394141471)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((6, 19197096499793522, 14472646950283611))) (((6, 19197096499793522, 14622624975469085)))) (cond (Nat.ble r 198) (((2, 425042, 327079))) (((4, 90330350882, 70216964907))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 90330350882, 70922667395))) (((4, 90330350882, 71628376683)))) (cond (Nat.ble r 206) (((1, 14752, 11813))) (((4, 361321403528, 292159153605)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 195944362, 159968527))) (((5, 41642291756602, 34322003268343)))) (cond (Nat.ble r 214) (((2, 850084, 707289))) (((2, 1700168, 1427861))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 90330350882, 76568314383))) (((4, 361321403528, 309096094453)))) (cond (Nat.ble r 222) (((3, 391888724, 338306809))) (((4, 90330350882, 78685435331))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 90330350882, 79391137877))) (((7, 8849861486404813642, 7847262799491850005)))) (cond (Nat.ble r 230) (((3, 195944362, 175276579))) (((5, 41642291756602, 37575307291817))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 425042, 386851))) (((4, 90330350882, 82919670543)))) (cond (Nat.ble r 238) (((3, 195944362, 181399927))) (((5, 41642291756602, 38876628922551)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 90330350882, 85036784807))) (((4, 180660701764, 171484988017)))) (cond (Nat.ble r 246) (((4, 90330350882, 86448176529))) (((3, 195944362, 189054025))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 90330350882, 87859608243))) (((5, 41642291756602, 40828611355283)))) (cond (Nat.ble r 254) (((4, 180660701764, 178542026669))) (((5, 41642291756602, 41479272157281)))))))))
private lemma check_mac_461m_k66 : checkMacTable 461 false mac_461m_k66 = true := by decide
private lemma hpow_461m_k66 : fastPowR 461 10 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_461m_k66 : List (ℕ × ℕ) := [(66, 23)]
private lemma ksB_461m_k66_sort : strictSorted (ksB_461m_k66.map Prod.fst) = true := by decide
private lemma ksB_461m_k66_ok : ksB_461m_k66.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 66 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 461 false kb.2 kb.1) = true := by decide
private def chk_461m_k66 (j : ℕ) : Bool := checkDRChunk 461 false mac_461m_k66 ksB_461m_k66 16 5 (j * 2 ^ 5)

private lemma dr_461m_k66_c_0 : allTree chk_461m_k66 0 0 = true := by decide
private lemma dr_461m_k66_chunks_ok : allTree chk_461m_k66 0 0 = true := dr_461m_k66_c_0
private lemma dr_461m_k66_empty : SyrOddCycleAny 461 (-1) 66 → False := by
  intro c
  exact checkDRList4096_sound (a := 461) (k_hi := 66) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_461m_k66) (ksB := ksB_461m_k66) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_461m_k66 check_mac_461m_k66 ksB_461m_k66_sort ksB_461m_k66_ok dr_461m_k66_chunks_ok (List.mem_cons_self) c

private lemma k66_217_1501_empty :
    ∀ a : ℕ, 217 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 66 → False := by
  have hpow : (1501 : ℕ) ^ 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 415 ∧ b = 1
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_415p_k66_empty c
  by_cases he1 : a = 551 ∧ b = 1
  · rcases he1 with ⟨rfl, rfl⟩
    exact dr_551p_k66_empty c
  by_cases he2 : a = 687 ∧ b = 1
  · rcases he2 with ⟨rfl, rfl⟩
    exact dr_687p_k66_empty c
  by_cases he3 : a = 709 ∧ b = 1
  · rcases he3 with ⟨rfl, rfl⟩
    exact dr_709p_k66_empty c
  by_cases he4 : a = 1433 ∧ b = 1
  · rcases he4 with ⟨rfl, rfl⟩
    exact dr_1433p_k66_empty c
  by_cases he5 : a = 221 ∧ b = (-1)
  · rcases he5 with ⟨rfl, rfl⟩
    exact dr_221m_k66_empty c
  by_cases he6 : a = 267 ∧ b = (-1)
  · rcases he6 with ⟨rfl, rfl⟩
    exact dr_267m_k66_empty c
  by_cases he7 : a = 461 ∧ b = (-1)
  · rcases he7 with ⟨rfl, rfl⟩
    exact dr_461m_k66_empty c
  have hpa : a ^ 66 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 66) hpow
  let j := (a - 217) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 217 = a := by omega
  have hp := allTree_sound checkK66_217_1501 10 0 k66_217_1501_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK66_217_1501] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 66 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · exact False.elim (he1 ⟨rfl, rfl⟩)
      · exact False.elim (he2 ⟨rfl, rfl⟩)
      · exact False.elim (he3 ⟨rfl, rfl⟩)
      · exact False.elim (he4 ⟨rfl, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp2
      rcases hp2 with rfl | rfl | rfl | hok
      · exact False.elim (he5 ⟨rfl, rfl⟩)
      · exact False.elim (he6 ⟨rfl, rfl⟩)
      · exact False.elim (he7 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 66` empty across `[3..1,501]` (`1,500` sign-cases, `ZERO` PNT). -/
theorem unbounded_sixtySix_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 66 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha_cut : a ≤ 215
  · exact unbounded_sixtySix_odd_step_3_to_215_complete a ha3 ha_cut ha_odd b hb c
  · exact k66_217_1501_empty a (by omega) ha1501 ha_odd b hb c

private def checkK67_3_199 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 199 then checkFixedKSign a true 67 7 [] && checkFixedKSign a false 67 7 [] else true

private lemma k67_3_199_s0 : allTree checkK67_3_199 4 0 = true := by decide
private lemma k67_3_199_s1 : allTree checkK67_3_199 4 16 = true := by decide
private lemma k67_3_199_s2 : allTree checkK67_3_199 4 32 = true := by decide
private lemma k67_3_199_s3 : allTree checkK67_3_199 4 48 = true := by decide
private lemma k67_3_199_s4 : allTree checkK67_3_199 4 64 = true := by decide
private lemma k67_3_199_s5 : allTree checkK67_3_199 4 80 = true := by decide
private lemma k67_3_199_s6 : allTree checkK67_3_199 4 96 = true := by decide
private lemma k67_3_199_s7 : allTree checkK67_3_199 4 112 = true := by decide
private lemma k67_3_199_all_ok : allTree checkK67_3_199 7 0 = true := by
  have q_4_0 := allTree_succ_intro k67_3_199_s0 k67_3_199_s1
  have q_4_2 := allTree_succ_intro k67_3_199_s2 k67_3_199_s3
  have q_4_4 := allTree_succ_intro k67_3_199_s4 k67_3_199_s5
  have q_4_6 := allTree_succ_intro k67_3_199_s6 k67_3_199_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  exact allTree_succ_intro q_5_0 q_5_2

private lemma unbounded_sixtySeven_odd_step_3_to_199_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 199 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 67 → False := by
  have hpow : (199 : ℕ) ^ 67 < (2 ^ 256) ^ 2 := by decide
  apply empty_fixedK_of_range 3 199 67 7 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK67_3_199 7 0 k67_3_199_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK67_3_199] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

private def checkK67_201_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 201
  if a ≤ 1501 then ((a == 335 || a == 425 || a == 743 || a == 1003) || checkFixedKSign4096Fast a true 67) && ((a == 217 || a == 281 || a == 299 || a == 443 || a == 677 || a == 933) || checkFixedKSign4096Fast a false 67) else true

private lemma k67_201_1501_s0 : allTree checkK67_201_1501 5 0 = true := by decide
private lemma k67_201_1501_s1 : allTree checkK67_201_1501 5 32 = true := by decide
private lemma k67_201_1501_s2 : allTree checkK67_201_1501 5 64 = true := by decide
private lemma k67_201_1501_s3 : allTree checkK67_201_1501 5 96 = true := by decide
private lemma k67_201_1501_s4 : allTree checkK67_201_1501 5 128 = true := by decide
private lemma k67_201_1501_s5 : allTree checkK67_201_1501 5 160 = true := by decide
private lemma k67_201_1501_s6 : allTree checkK67_201_1501 5 192 = true := by decide
private lemma k67_201_1501_s7 : allTree checkK67_201_1501 5 224 = true := by decide
private lemma k67_201_1501_s8 : allTree checkK67_201_1501 5 256 = true := by decide
private lemma k67_201_1501_s9 : allTree checkK67_201_1501 5 288 = true := by decide
private lemma k67_201_1501_s10 : allTree checkK67_201_1501 5 320 = true := by decide
private lemma k67_201_1501_s11 : allTree checkK67_201_1501 5 352 = true := by decide
private lemma k67_201_1501_s12 : allTree checkK67_201_1501 5 384 = true := by decide
private lemma k67_201_1501_s13 : allTree checkK67_201_1501 5 416 = true := by decide
private lemma k67_201_1501_s14 : allTree checkK67_201_1501 5 448 = true := by decide
private lemma k67_201_1501_s15 : allTree checkK67_201_1501 5 480 = true := by decide
private lemma k67_201_1501_s16 : allTree checkK67_201_1501 5 512 = true := by decide
private lemma k67_201_1501_s17 : allTree checkK67_201_1501 5 544 = true := by decide
private lemma k67_201_1501_s18 : allTree checkK67_201_1501 5 576 = true := by decide
private lemma k67_201_1501_s19 : allTree checkK67_201_1501 5 608 = true := by decide
private lemma k67_201_1501_s20 : allTree checkK67_201_1501 5 640 = true := by decide
private lemma k67_201_1501_s21 : allTree checkK67_201_1501 5 672 = true := by decide
private lemma k67_201_1501_s22 : allTree checkK67_201_1501 5 704 = true := by decide
private lemma k67_201_1501_s23 : allTree checkK67_201_1501 5 736 = true := by decide
private lemma k67_201_1501_s24 : allTree checkK67_201_1501 5 768 = true := by decide
private lemma k67_201_1501_s25 : allTree checkK67_201_1501 5 800 = true := by decide
private lemma k67_201_1501_s26 : allTree checkK67_201_1501 5 832 = true := by decide
private lemma k67_201_1501_s27 : allTree checkK67_201_1501 5 864 = true := by decide
private lemma k67_201_1501_s28 : allTree checkK67_201_1501 5 896 = true := by decide
private lemma k67_201_1501_s29 : allTree checkK67_201_1501 5 928 = true := by decide
private lemma k67_201_1501_s30 : allTree checkK67_201_1501 5 960 = true := by decide
private lemma k67_201_1501_s31 : allTree checkK67_201_1501 5 992 = true := by decide
private lemma k67_201_1501_all_ok : allTree checkK67_201_1501 10 0 = true := by
  have q_5_0 := allTree_succ_intro k67_201_1501_s0 k67_201_1501_s1
  have q_5_2 := allTree_succ_intro k67_201_1501_s2 k67_201_1501_s3
  have q_5_4 := allTree_succ_intro k67_201_1501_s4 k67_201_1501_s5
  have q_5_6 := allTree_succ_intro k67_201_1501_s6 k67_201_1501_s7
  have q_5_8 := allTree_succ_intro k67_201_1501_s8 k67_201_1501_s9
  have q_5_10 := allTree_succ_intro k67_201_1501_s10 k67_201_1501_s11
  have q_5_12 := allTree_succ_intro k67_201_1501_s12 k67_201_1501_s13
  have q_5_14 := allTree_succ_intro k67_201_1501_s14 k67_201_1501_s15
  have q_5_16 := allTree_succ_intro k67_201_1501_s16 k67_201_1501_s17
  have q_5_18 := allTree_succ_intro k67_201_1501_s18 k67_201_1501_s19
  have q_5_20 := allTree_succ_intro k67_201_1501_s20 k67_201_1501_s21
  have q_5_22 := allTree_succ_intro k67_201_1501_s22 k67_201_1501_s23
  have q_5_24 := allTree_succ_intro k67_201_1501_s24 k67_201_1501_s25
  have q_5_26 := allTree_succ_intro k67_201_1501_s26 k67_201_1501_s27
  have q_5_28 := allTree_succ_intro k67_201_1501_s28 k67_201_1501_s29
  have q_5_30 := allTree_succ_intro k67_201_1501_s30 k67_201_1501_s31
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
  exact allTree_succ_intro q_8_0 q_8_2

private def mac_335p_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 75190750, 294633))) (((4, 50377802500, 590955829)))) (cond (Nat.ble r 6) (((5, 8438281918750, 164909769783))) (((4, 25188901250, 689054507))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 75190750, 2644323))) (((4, 50377802500, 2165262157)))) (cond (Nat.ble r 14) (((2, 448900, 22801))) (((1, 42880, 2513)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((1, 1340, 89))) (((4, 25188901250, 1869784243)))) (cond (Nat.ble r 22) (((3, 150381500, 12337757))) (((3, 75190750, 6756301))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 150381500, 14687489))) (((6, 2826824442781250, 298174800458533)))) (cond (Nat.ble r 30) (((4, 25188901250, 2853727483))) (((2, 1795600, 217457))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 150381500, 19386953))) (((6, 2826824442781250, 386513064302503)))) (cond (Nat.ble r 38) (((5, 16876563837500, 2439390019253))) (((5, 8438281918750, 1285618499689))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 150381500, 24086333))) (((6, 2826824442781250, 474851328132403)))) (cond (Nat.ble r 46) (((4, 25188901250, 4428033853))) (((2, 897800, 164841)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((1, 2680, 513))) (((4, 25188901250, 5018396899)))) (cond (Nat.ble r 54) (((3, 300763000, 62270889))) (((5, 8438281918750, 1813011119653))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 300763000, 66970353))) (((6, 2826824442781250, 651527855806189)))) (cond (Nat.ble r 62) (((4, 25188901250, 6002340139))) (((4, 50377802500, 12398253353)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((1, 5360, 1361))) (((4, 25188901250, 6592703227)))) (cond (Nat.ble r 70) (((3, 601526000, 162137153))) (((5, 8438281918750, 2340403739533))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((1, 10720, 3057))) (((4, 25188901250, 7379856391)))) (cond (Nat.ble r 78) (((2, 224450, 67513))) (((2, 448900, 138533)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((0, 256, 81))) (((3, 75190750, 24379133)))) (cond (Nat.ble r 86) (((2, 3591200, 1192433))) (((3, 150381500, 51107977))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 1795600, 624273))) (((5, 8438281918750, 2999644510907)))) (cond (Nat.ble r 94) (((3, 75190750, 27316277))) (((4, 25188901250, 9347739333))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 897800, 340193))) (((5, 8438281918750, 3263340820889)))) (cond (Nat.ble r 102) (((4, 100755605000, 39752423753))) (((5, 16876563837500, 6790377958753))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 897800, 368249))) (((5, 8438281918750, 3527037130829)))) (cond (Nat.ble r 110) (((3, 75190750, 32015699))) (((4, 25188901250, 10922045703)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 448900, 198153))) (((5, 8438281918750, 3790733440853)))) (cond (Nat.ble r 118) (((4, 50377802500, 23024824533))) (((3, 300763000, 139811329))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 50377802500, 23811984753))) (((7, 946986188331718750, 455008378778003003)))) (cond (Nat.ble r 126) (((5, 8438281918750, 4120354426253))) (((4, 25188901250, 12496351989))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 448900, 226209))) (((5, 8438281918750, 4318126060733)))) (cond (Nat.ble r 134) (((4, 50377802500, 26173437189))) (((3, 601526000, 317218033))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 448900, 240237))) (((5, 8438281918750, 4581822370673)))) (cond (Nat.ble r 142) (((3, 75190750, 41414543))) (((2, 224450, 125379)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 224450, 127133))) (((3, 150381500, 86353641)))) (cond (Nat.ble r 150) (((4, 25188901250, 14661024923))) (((2, 3591200, 2118289))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 25188901250, 15054605033))) (((5, 16876563837500, 10218429981189)))) (cond (Nat.ble r 158) (((3, 150381500, 92227929))) (((3, 75190750, 46701387))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 25188901250, 15841765253))) (((5, 16876563837500, 10745822601153)))) (cond (Nat.ble r 166) (((6, 2826824442781250, 1822010049615503))) (((4, 100755605000, 65728471153))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 25188901250, 16628911403))) (((5, 16876563837500, 11273215221033)))) (cond (Nat.ble r 174) (((3, 150381500, 101626773))) (((3, 75190750, 51400809)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 224450, 155189))) (((3, 300763000, 210302657)))) (cond (Nat.ble r 182) (((4, 25188901250, 17809637579))) (((4, 50377802500, 36012848233))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 25188901250, 18203217689))) (((5, 33753127675000, 24656000921753)))) (cond (Nat.ble r 190) (((3, 300763000, 222051233))) (((5, 8438281918750, 6295848396003)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 224450, 169217))) (((3, 601526000, 458200689)))) (cond (Nat.ble r 198) (((4, 25188901250, 19383943907))) (((4, 50377802500, 39161460889))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 224450, 176231))) (((3, 1203052000, 953996753)))) (cond (Nat.ble r 206) (((1, 21440, 17169))) (((3, 75190750, 60799653)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((1, 670, 547))) (((2, 7182400, 5919953)))) (cond (Nat.ble r 214) (((3, 75190750, 62561941))) (((4, 25188901250, 21155036773))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 75190750, 63736807))) (((4, 201511210000, 172388906753)))) (cond (Nat.ble r 222) (((2, 1795600, 1550129))) (((3, 150381500, 130998149))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 75190750, 66086539))) (((4, 100755605000, 89343066033)))) (cond (Nat.ble r 230) (((5, 8438281918750, 7548406448689))) (((6, 2826824442781250, 2550800529481753))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 75190750, 68436229))) (((4, 100755605000, 92491678689)))) (cond (Nat.ble r 238) (((2, 897800, 831177))) (((3, 150381500, 140396993)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 75190750, 70786003))) (((4, 50377802500, 47820145673)))) (cond (Nat.ble r 246) (((5, 8438281918750, 8075799068653))) (((4, 25188901250, 24303649429))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 8438281918750, 8207648405503))) (((6, 5653648885562500, 5543292375784253)))) (cond (Nat.ble r 254) (((4, 50377802500, 49788032153))) (((3, 300763000, 299591673)))))))))
private lemma check_mac_335p_k67 : checkMacTable 335 true mac_335p_k67 = true := by decide
private lemma hpow_335p_k67 : fastPowR 335 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_335p_k67 : List (ℕ × ℕ) := [(67, 102)]
private lemma ksB_335p_k67_sort : strictSorted (ksB_335p_k67.map Prod.fst) = true := by decide
private lemma ksB_335p_k67_ok : ksB_335p_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin4096 335 true kb.2 kb.1) = true := by decide
private def chk_335p_k67 (j : ℕ) : Bool := checkDRChunk 335 true mac_335p_k67 ksB_335p_k67 16 5 (j * 2 ^ 5)

private lemma dr_335p_k67_b1_0 : allTree chk_335p_k67 1 0 = true := by decide
private lemma dr_335p_k67_chunks_ok : allTree chk_335p_k67 1 0 = true := by
  exact dr_335p_k67_b1_0
private lemma dr_335p_k67_empty : SyrOddCycleAny 335 1 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 335) (k_hi := 67) (dOdd := 5) (dChunks := 1)
    (b := 1) (macT := mac_335p_k67) (ksB := ksB_335p_k67) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_335p_k67 check_mac_335p_k67 ksB_335p_k67_sort ksB_335p_k67_ok dr_335p_k67_chunks_ok (List.mem_cons_self) c

private def mac_425p_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 130501562500, 510976863))) (((3, 153531250, 1800619)))) (cond (Nat.ble r 6) (((2, 361250, 7059))) (((2, 722500, 19763))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((6, 11785922363281250, 414457671758413))) (((4, 130501562500, 5608699819)))) (cond (Nat.ble r 14) (((4, 261003125000, 13256475263))) (((3, 307062500, 17994819)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 130501562500, 8667324519))) (((2, 2890000, 214519)))) (cond (Nat.ble r 22) (((5, 27731582031250, 2275112446513))) (((2, 722500, 64919))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 130501562500, 12745498347))) (((3, 307062500, 32388347)))) (cond (Nat.ble r 30) (((3, 614125000, 69574519))) (((3, 153531250, 18593113))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 307062500, 39585111))) (((2, 361250, 49393)))) (cond (Nat.ble r 38) (((3, 307062500, 44382963))) (((1, 1700, 259))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((6, 11785922363281250, 1887697967168569))) (((4, 261003125000, 43842790263)))) (cond (Nat.ble r 46) (((3, 1228250000, 215914663))) (((3, 614125000, 112755263)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 261003125000, 49960039663))) (((5, 27731582031250, 5524908415263)))) (cond (Nat.ble r 54) (((4, 65250781250, 13509553413))) (((2, 1445000, 310463))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 261003125000, 58116387319))) (((3, 614125000, 141542319)))) (cond (Nat.ble r 62) (((2, 5780000, 1377319))) (((3, 153531250, 37784519)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 614125000, 155935847))) (((3, 307062500, 80366863)))) (cond (Nat.ble r 70) (((2, 722500, 194743))) (((1, 3400, 943))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 27731582031250, 7908090029597))) (((3, 1228250000, 359850263)))) (cond (Nat.ble r 78) (((6, 11785922363281250, 3545093301915263))) (((2, 2890000, 891863)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 1228250000, 388637319))) (((4, 65250781250, 21156132163)))) (cond (Nat.ble r 86) (((4, 65250781250, 21665901069))) (((1, 6800, 2311))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 2456500000, 854040263))) (((2, 5780000, 2054663)))) (cond (Nat.ble r 94) (((5, 27731582031250, 10074619881513))) (((2, 361250, 134061))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 11560000, 4380263))) (((2, 722500, 279411)))) (cond (Nat.ble r 102) (((2, 1445000, 570111))) (((0, 256, 103))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((6, 23571844726562500, 9668357115977763))) (((6, 11785922363281250, 4926256588634013)))) (cond (Nat.ble r 110) (((5, 27731582031250, 11807843758413))) (((5, 27731582031250, 12024500352763)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((6, 11785922363281250, 5202488631852763))) (((4, 65250781250, 29312479819)))) (cond (Nat.ble r 118) (((3, 153531250, 70169997))) (((4, 65250781250, 30332040263))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((6, 11785922363281250, 5570798705694013))) (((5, 27731582031250, 13324415850263)))) (cond (Nat.ble r 126) (((4, 65250781250, 31861335613))) (((3, 307062500, 152334663))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 27731582031250, 13974373599013))) (((2, 1445000, 739447)))) (cond (Nat.ble r 134) (((1, 54400, 28263))) (((3, 153531250, 80965263))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((5, 55463164062500, 29681971074819))) (((5, 27731582031250, 15057639727163)))) (cond (Nat.ble r 142) (((5, 27731582031250, 15274291512319))) (((4, 65250781250, 36449289663)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 27731582031250, 15707597475913))) (((3, 153531250, 88161947)))) (cond (Nat.ble r 150) (((4, 130501562500, 75957192763))) (((3, 153531250, 90560913))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 27731582031250, 16574209414363))) (((4, 65250781250, 39507914363)))) (cond (Nat.ble r 158) (((4, 65250781250, 40017683269))) (((2, 722500, 448747))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 65250781250, 41037226713))) (((1, 27200, 17319)))) (cond (Nat.ble r 166) (((4, 65250781250, 42056770263))) (((2, 361250, 235663))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 110926328125000, 73229733165263))) (((5, 27731582031250, 18524087481069)))) (cond (Nat.ble r 174) (((4, 65250781250, 44095857097))) (((4, 65250781250, 44605637319)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 27731582031250, 19174045229819))) (((4, 130501562500, 91250350263)))) (cond (Nat.ble r 182) (((3, 307062500, 217105619))) (((3, 153531250, 109752319))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 27731582031250, 20040657168269))) (((4, 65250781250, 47664262019)))) (cond (Nat.ble r 190) (((3, 153531250, 113350661))) (((2, 1445000, 1078119)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 65250781250, 49193574369))) (((4, 65250781250, 49703349013)))) (cond (Nat.ble r 198) (((3, 153531250, 118148513))) (((2, 361250, 280819))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 522006250000, 409861290263))) (((4, 65250781250, 51742435847)))) (cond (Nat.ble r 206) (((5, 55463164062500, 44414374040263))) (((3, 153531250, 124145847)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 65250781250, 53271748197))) (((3, 307062500, 253089519)))) (cond (Nat.ble r 214) (((3, 614125000, 510976863))) (((2, 361250, 303397))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 65250781250, 55310835111))) (((3, 153531250, 131342611)))) (cond (Nat.ble r 222) (((4, 130501562500, 112660757163))) (((1, 13600, 11847))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 153531250, 134940993))) (((3, 153531250, 136140463)))) (cond (Nat.ble r 230) (((3, 153531250, 137339919))) (((1, 850, 767))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((7, 5009017004394531250, 4559034389342540263))) (((5, 55463164062500, 50913965977763)))) (cond (Nat.ble r 238) (((4, 130501562500, 120817104819))) (((4, 130501562500, 121836665263)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 55463164062500, 52213881475263))) (((3, 614125000, 582944663)))) (cond (Nat.ble r 246) (((2, 2890000, 2765847))) (((3, 307062500, 296270263))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 55463164062500, 53947105352163))) (((4, 130501562500, 127953914663)))) (cond (Nat.ble r 254) (((3, 307062500, 303466947))) (((4, 65250781250, 64996506513)))))))))
private lemma check_mac_425p_k67 : checkMacTable 425 true mac_425p_k67 = true := by decide
private lemma hpow_425p_k67 : fastPowR 425 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_425p_k67 : List (ℕ × ℕ) := [(67, 140)]
private lemma ksB_425p_k67_sort : strictSorted (ksB_425p_k67.map Prod.fst) = true := by decide
private lemma ksB_425p_k67_ok : ksB_425p_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 425 true kb.2 kb.1) = true := by decide
private def chk_425p_k67 (j : ℕ) : Bool := checkDRChunk 425 true mac_425p_k67 ksB_425p_k67 16 5 (j * 2 ^ 5)

private lemma dr_425p_k67_b1_0 : allTree chk_425p_k67 1 0 = true := by decide
private lemma dr_425p_k67_c_2 : allTree chk_425p_k67 0 2 = true := by decide
private lemma dr_425p_k67_emp_d0_3 : allTree chk_425p_k67 0 3 = true := by decide
private lemma dr_425p_k67_chunks_ok : allTree chk_425p_k67 2 0 = true := by
  have n_d1_2 : allTree chk_425p_k67 1 2 = true := allTree_succ_intro dr_425p_k67_c_2 dr_425p_k67_emp_d0_3
  have n_d2_0 : allTree chk_425p_k67 2 0 = true := allTree_succ_intro dr_425p_k67_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_425p_k67_empty : SyrOddCycleAny 425 1 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 425) (k_hi := 67) (dOdd := 5) (dChunks := 2)
    (b := 1) (macT := mac_425p_k67) (ksB := ksB_425p_k67) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_425p_k67 check_mac_425p_k67 ksB_425p_k67_sort ksB_425p_k67_ok dr_425p_k67_chunks_ok (List.mem_cons_self) c

private def mac_743p_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 609516196802, 2384161805))) (((4, 2438064787208, 28583924209)))) (cond (Nat.ble r 6) (((2, 4416392, 86281))) (((1, 95104, 2601))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((1, 5944, 209))) (((4, 1219032393604, 52386724405)))) (cond (Nat.ble r 14) (((4, 609516196802, 30955216139))) (((4, 609516196802, 35717052801)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 3281379256, 217921529))) (((7, 250006725547762042414, 18556504595312972109)))) (cond (Nat.ble r 22) (((5, 452870534223886, 37151929820277))) (((3, 820344814, 73707179))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((1, 11888, 1161))) (((4, 1219032393604, 128576249005)))) (cond (Nat.ble r 30) (((4, 609516196802, 69049978439))) (((6, 336482806928347298, 40747738714554123))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 1104098, 142331))) (((4, 1219032393604, 166671011305)))) (cond (Nat.ble r 38) (((2, 2208196, 319165))) (((2, 4416392, 672833))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((0, 256, 41))) (((4, 609516196802, 102382886803)))) (cond (Nat.ble r 46) (((3, 820344814, 144205573))) (((4, 609516196802, 111906577401)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 8832784, 1690697))) (((5, 905741068447772, 180445378177601)))) (cond (Nat.ble r 54) (((3, 1640689628, 339682697))) (((5, 452870534223886, 97298791237943))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 4416392, 983361))) (((6, 336482806928347298, 77550545709524221)))) (cond (Nat.ble r 62) (((5, 452870534223886, 107912950758163))) (((4, 609516196802, 150001339701)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 820344814, 208295035))) (((6, 336482806928347298, 88065633426000571)))) (cond (Nat.ble r 70) (((4, 609516196802, 164286884329))) (((2, 2208196, 612441))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((2, 2208196, 629693))) (((4, 609516196802, 178572411403)))) (cond (Nat.ble r 78) (((5, 452870534223886, 136217359147249))) (((3, 820344814, 253157607)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 1219032393604, 385715946425))) (((5, 1811482136895544, 587326023467145)))) (cond (Nat.ble r 86) (((3, 3281379256, 1089537801))) (((3, 1640689628, 557586765))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 2208196, 767705))) (((4, 609516196802, 216667173703)))) (cond (Nat.ble r 94) (((5, 452870534223886, 164521767536149))) (((5, 452870534223886, 168059812175829))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 820344814, 310838137))) (((4, 609516196802, 235714554853)))) (cond (Nat.ble r 102) (((2, 1104098, 435607))) (((4, 609516196802, 245238245591))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 1104098, 452859))) (((3, 820344814, 342882821)))) (cond (Nat.ble r 110) (((3, 1640689628, 698583553))) (((5, 452870534223886, 196364220564915)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 609516196802, 269047497813))) (((4, 4876129574416, 2190474537225)))) (cond (Nat.ble r 118) (((2, 8832784, 4036905))) (((3, 3281379256, 1525345937))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 609516196802, 288094913559))) (((5, 452870534223886, 217592526839315)))) (cond (Nat.ble r 126) (((5, 905741068447772, 442261168628269))) (((5, 452870534223886, 224668628953815))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 1640689628, 826762477))) (((5, 452870534223886, 231744731033765)))) (cond (Nat.ble r 134) (((3, 820344814, 426199103))) (((2, 1104098, 582245))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 1104098, 590871))) (((5, 452870534223886, 245896935228401)))) (cond (Nat.ble r 142) (((3, 3281379256, 1807339513))) (((3, 1640689628, 916487621)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 609516196802, 345237022413))) (((6, 672965613856694596, 386433021182218017)))) (cond (Nat.ble r 150) (((4, 1219032393604, 709521391473))) (((2, 8832784, 5210009))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 1104098, 659877))) (((5, 452870534223886, 274201343617301)))) (cond (Nat.ble r 158) (((3, 6562758512, 4024851433))) (((5, 905741068447772, 562554891463601))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((1, 23776, 14953))) (((5, 452870534223886, 288353547811751)))) (cond (Nat.ble r 166) (((3, 820344814, 528742205))) (((3, 820344814, 535151137))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((1, 1486, 981))) (((3, 1640689628, 1095938049)))) (cond (Nat.ble r 174) (((2, 17665568, 11938153))) (((3, 3281379256, 2243147649)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 820344814, 567195891))) (((6, 336482806928347298, 235276861457152421)))) (cond (Nat.ble r 182) (((4, 609516196802, 430950220337))) (((4, 1219032393604, 871424113997))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 820344814, 592831713))) (((5, 905741068447772, 661620320790573)))) (cond (Nat.ble r 190) (((4, 2438064787208, 1799990405761))) (((3, 6562758512, 4896467705)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 4416392, 3329569))) (((5, 905741068447772, 689924729179473)))) (cond (Nat.ble r 198) (((3, 1640689628, 1262570613))) (((3, 820344814, 637694239))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 820344814, 644103357))) (((3, 3281379256, 2602048505)))) (cond (Nat.ble r 206) (((4, 1219032393604, 976184727481))) (((2, 17665568, 14284361)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((5, 452870534223886, 369728741208831))) (((6, 336482806928347298, 277337212323195833)))) (cond (Nat.ble r 214) (((4, 609516196802, 507139744937))) (((4, 609516196802, 511901581599))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 820344814, 695374815))) (((3, 6562758512, 5614269417)))) (cond (Nat.ble r 222) (((4, 1219032393604, 1052374252081))) (((4, 2438064787208, 2123795850809))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 2208196, 1940809))) (((3, 13125517024, 11638711241)))) (cond (Nat.ble r 230) (((1, 47552, 42537))) (((3, 1640689628, 1480474681))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((1, 2972, 2705))) (((2, 35331136, 32433065)))) (cond (Nat.ble r 238) (((4, 609516196802, 564281888341))) (((4, 1219032393604, 1138087450005)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 1640689628, 1544564189))) (((5, 452870534223886, 429875589756715)))) (cond (Nat.ble r 246) (((3, 820344814, 785099959))) (((4, 609516196802, 588091106199))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 1640689628, 1595835833))) (((4, 2438064787208, 2390459186817)))) (cond (Nat.ble r 254) (((6, 336482806928347298, 332541427609575583))) (((4, 1219032393604, 1214276974605)))))))))
private lemma check_mac_743p_k67 : checkMacTable 743 true mac_743p_k67 = true := by decide
private lemma hpow_743p_k67 : fastPowR 743 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_743p_k67 : List (ℕ × ℕ) := [(67, 21)]
private lemma ksB_743p_k67_sort : strictSorted (ksB_743p_k67.map Prod.fst) = true := by decide
private lemma ksB_743p_k67_ok : ksB_743p_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 743 true kb.2 kb.1) = true := by decide
private def chk_743p_k67 (j : ℕ) : Bool := checkDRChunk 743 true mac_743p_k67 ksB_743p_k67 16 5 (j * 2 ^ 5)

private lemma dr_743p_k67_c_0 : allTree chk_743p_k67 0 0 = true := by decide
private lemma dr_743p_k67_chunks_ok : allTree chk_743p_k67 0 0 = true := dr_743p_k67_c_0
private lemma dr_743p_k67_empty : SyrOddCycleAny 743 1 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 743) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_743p_k67) (ksB := ksB_743p_k67) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_743p_k67 check_mac_743p_k67 ksB_743p_k67_sort ksB_743p_k67_ok dr_743p_k67_chunks_ok (List.mem_cons_self) c

private def mac_1003p_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 4036108108, 15781829))) (((5, 2030180540810486, 23799100714391)))) (cond (Nat.ble r 6) (((3, 4036108108, 78846081))) (((4, 16192865729296, 442836862477))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 2030180540810486, 71381472968685))) (((4, 2024108216162, 86981298907)))) (cond (Nat.ble r 14) (((3, 4036108108, 204974585))) (((5, 4060361081620972, 237927627066889)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((6, 2036271082432917458, 135229088650429535))) (((3, 4036108108, 299570649)))) (cond (Nat.ble r 22) (((3, 2018054054, 165551419))) (((6, 2036271082432917458, 182954176300010629))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((1, 64192, 6269))) (((5, 2030180540810486, 214128526478375)))) (cond (Nat.ble r 30) (((1, 8024, 909))) (((4, 2024108216162, 245114753075))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 8072216216, 1040590685))) (((6, 2036271082432917458, 278404383320648605)))) (cond (Nat.ble r 38) (((3, 8072216216, 1166719189))) (((6, 4072542164865834916, 620442237904135689))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 4036108108, 646423721))) (((1, 128384, 21565)))) (cond (Nat.ble r 46) (((2, 2012018, 353683))) (((4, 2024108216162, 371621516585)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 16144432432, 3090208397))) (((3, 8072216216, 1608168325)))) (cond (Nat.ble r 54) (((2, 4024036, 833117))) (((3, 32288864864, 6937186813))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 2018054054, 449340239))) (((3, 4036108108, 930212541)))) (cond (Nat.ble r 62) (((0, 256, 61))) (((3, 2018054054, 496638365)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((2, 32192288, 8173949))) (((3, 16144432432, 4225363677)))) (cond (Nat.ble r 70) (((2, 16096144, 4338477))) (((6, 2036271082432917458, 564755004256182527))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 8072216216, 2301874469))) (((3, 2018054054, 591234649)))) (cond (Nat.ble r 78) (((2, 8048072, 2420741))) (((4, 8096432864648, 2498540174421)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 2030180540810486, 642369750008633))) (((2, 32192288, 10437469)))) (cond (Nat.ble r 86) (((3, 4036108108, 1340129865))) (((5, 2030180540810486, 689952090636331))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 4024036, 1398997))) (((3, 8072216216, 2869452109)))) (cond (Nat.ble r 94) (((2, 4024036, 1461873))) (((5, 2030180540810486, 753395232536847))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 4048216432324, 1533910336609))) (((5, 2030180540810486, 785116803518323)))) (cond (Nat.ble r 102) (((4, 4048216432324, 1597163781365))) (((6, 2036271082432917458, 819288889560297209))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 16096144, 6601997))) (((2, 4024036, 1681937)))) (cond (Nat.ble r 110) (((3, 2018054054, 859257563))) (((5, 2030180540810486, 880281516337377)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 4048216432324, 1786923863629))) (((4, 4048216432324, 1818550523069)))) (cond (Nat.ble r 118) (((2, 2012018, 919563))) (((4, 4048216432324, 1881803904761))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 4036108108, 1907707505))) (((2, 16096144, 7733757)))) (cond (Nat.ble r 126) (((2, 2012018, 982439))) (((3, 4036108108, 2002303757))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 2024108216162, 1019968695325))) (((4, 4048216432324, 2071564050089)))) (cond (Nat.ble r 134) (((4, 2024108216162, 1051595417703))) (((5, 2030180540810486, 1070610942038297))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 4048216432324, 2166444154285))) (((3, 4036108108, 2191496325)))) (cond (Nat.ble r 142) (((4, 2024108216162, 1114848862459))) (((6, 2036271082432917458, 1137456246190503563)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 4060361081620972, 2299829770422509))) (((4, 2024108216162, 1162288788555)))) (cond (Nat.ble r 150) (((2, 8048072, 4684261))) (((5, 4060361081620972, 2394994451677905))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 2012018, 1202503))) (((4, 4048216432324, 2451084340745)))) (cond (Nat.ble r 158) (((2, 2012018, 1233941))) (((3, 8072216216, 5013634541))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 2024108216162, 1272982222345))) (((5, 4060361081620972, 2585323877441889)))) (cond (Nat.ble r 166) (((4, 2024108216162, 1304608944723))) (((7, 2042379895680216210374, 1332341730149032153221))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 2024108216162, 1336235604163))) (((2, 2012018, 1343973)))) (cond (Nat.ble r 174) (((1, 16048, 10845))) (((3, 16144432432, 11036296109)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 2024108216162, 1399488985855))) (((4, 2024108216162, 1415302315575)))) (cond (Nat.ble r 182) (((3, 2018054054, 1426835203))) (((4, 2024108216162, 1446929006421))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 8048072, 5816021))) (((4, 2024108216162, 1478555697393)))) (cond (Nat.ble r 190) (((1, 2006, 1481))) (((2, 64384576, 48037181)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 2018054054, 1521431455))) (((4, 2024108216162, 1541809079085)))) (cond (Nat.ble r 198) (((3, 2018054054, 1552963581))) (((5, 4060361081620972, 3156312154481837))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 2024108216162, 1589249131183))) (((2, 8048072, 6381901)))) (cond (Nat.ble r 206) (((3, 2018054054, 1616027833))) (((5, 2030180540810486, 1641599219141309)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 8096432864648, 6610010051501))) (((3, 2018054054, 1663325865)))) (cond (Nat.ble r 214) (((4, 2024108216162, 1684129235379))) (((4, 8096432864648, 6799770133765))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 2018054054, 1710624023))) (((4, 2024108216162, 1731569224413)))) (cond (Nat.ble r 222) (((3, 2018054054, 1742156337))) (((4, 4048216432324, 3526391830393))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 2030180540810486, 1784346304214657))) (((4, 8096432864648, 7179290424421)))) (cond (Nat.ble r 230) (((5, 2030180540810486, 1816067906759791))) (((5, 8120722163241944, 7327714579368917))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 2018054054, 1836752401))) (((3, 2018054054, 1852518433)))) (cond (Nat.ble r 238) (((2, 4024036, 3725393))) (((4, 4048216432324, 3779405357413)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 2030180540810486, 1911232588015187))) (((5, 2030180540810486, 1927093357724347)))) (cond (Nat.ble r 246) (((1, 32096, 30717))) (((5, 2030180540810486, 1958814928642885))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 2024108216162, 1968769421839))) (((3, 2018054054, 1978646811)))) (cond (Nat.ble r 254) (((1, 4012, 3965))) (((4, 2024108216162, 2016209442217)))))))))
private lemma check_mac_1003p_k67 : checkMacTable 1003 true mac_1003p_k67 = true := by decide
private lemma hpow_1003p_k67 : fastPowR 1003 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1003p_k67 : List (ℕ × ℕ) := [(67, 34)]
private lemma ksB_1003p_k67_sort : strictSorted (ksB_1003p_k67.map Prod.fst) = true := by decide
private lemma ksB_1003p_k67_ok : ksB_1003p_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 1003 true kb.2 kb.1) = true := by decide
private def chk_1003p_k67 (j : ℕ) : Bool := checkDRChunk 1003 true mac_1003p_k67 ksB_1003p_k67 16 5 (j * 2 ^ 5)

private lemma dr_1003p_k67_c_0 : allTree chk_1003p_k67 0 0 = true := by decide
private lemma dr_1003p_k67_chunks_ok : allTree chk_1003p_k67 0 0 = true := dr_1003p_k67_c_0
private lemma dr_1003p_k67_empty : SyrOddCycleAny 1003 1 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 1003) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_1003p_k67) (ksB := ksB_1003p_k67) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_1003p_k67 check_mac_1003p_k67 ksB_1003p_k67_sort ksB_1003p_k67_ok dr_1003p_k67_chunks_ok (List.mem_cons_self) c

private def mac_217m_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 20436626, 79449))) (((5, 962340281714, 11259939311)))) (cond (Nat.ble r 6) (((4, 4434747842, 86534853))) (((4, 35477982736, 969456505))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 94178, 3309))) (((2, 94178, 4045)))) (cond (Nat.ble r 14) (((3, 40873252, 2074845))) (((4, 4434747842, 259767933)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 376712, 25009))) (((4, 4434747842, 329060861)))) (cond (Nat.ble r 22) (((4, 4434747842, 363706593))) (((5, 962340281714, 86442775305))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 20436626, 1995369))) (((2, 753424, 79449)))) (cond (Nat.ble r 30) (((5, 962340281714, 108997461541))) (((5, 962340281714, 116515909095))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 4434747842, 571583913))) (((5, 962340281714, 131552474525)))) (cond (Nat.ble r 38) (((5, 962340281714, 139070598315))) (((5, 3849361126856, 586356171649))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 94178, 15081))) (((3, 20436626, 3432343)))) (cond (Nat.ble r 46) (((2, 94178, 16553))) (((4, 4434747842, 814111413)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 188356, 36049))) (((5, 962340281714, 191698742105)))) (cond (Nat.ble r 54) (((4, 4434747842, 918050073))) (((5, 962340281714, 206735310519))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 20436626, 4549947))) (((3, 81746504, 18838529)))) (cond (Nat.ble r 62) (((2, 753424, 179513))) (((5, 962340281714, 236808444309)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 4434747842, 1125927393))) (((6, 208827841131938, 54650367113471)))) (cond (Nat.ble r 70) (((5, 962340281714, 259363133529))) (((5, 1924680563428, 533763156253))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 20436626, 5827209))) (((3, 20436626, 5986921)))) (cond (Nat.ble r 78) (((3, 20436626, 6146579))) (((5, 962340281714, 296954711889)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 40873252, 12931789))) (((2, 1506848, 488521)))) (cond (Nat.ble r 86) (((5, 962340281714, 319509401109))) (((6, 208827841131938, 70965042524169))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 4434747842, 1541682033))) (((3, 40873252, 14528421)))) (cond (Nat.ble r 94) (((3, 81746504, 29695473))) (((6, 208827841131938, 77490912556599))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((5, 962340281714, 364618779549))) (((3, 163493008, 63222841)))) (cond (Nat.ble r 102) (((6, 208827841131938, 82385280117339))) (((6, 417655682263876, 168033565189885))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((0, 256, 105))) (((4, 4434747842, 1853505391)))) (cond (Nat.ble r 110) (((3, 20436626, 8701157))) (((2, 3013696, 1306665)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 94178, 41569))) (((3, 81746504, 36720577)))) (cond (Nat.ble r 118) (((2, 1506848, 688649))) (((3, 326986016, 151991465))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((1, 3472, 1641))) (((4, 8869495684, 4261354317)))) (cond (Nat.ble r 126) (((3, 40873252, 19956893))) (((3, 163493008, 81104889))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 753424, 379641))) (((4, 17738991368, 9077052169)))) (cond (Nat.ble r 134) (((3, 163493008, 84936729))) (((5, 962340281714, 507466648555))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((1, 1736, 929))) (((1, 27776, 15081)))) (cond (Nat.ble r 142) (((4, 4434747842, 2442494603))) (((3, 81746504, 45661601)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 20436626, 11575051))) (((3, 40873252, 23469445)))) (cond (Nat.ble r 150) (((3, 81746504, 47577521))) (((4, 17738991368, 10462910897))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 376712, 225137))) (((3, 20436626, 12373367)))) (cond (Nat.ble r 158) (((4, 8869495684, 5439332741))) (((4, 17738991368, 11017254377))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 81746504, 51409361))) (((4, 8869495684, 5647213045)))) (cond (Nat.ble r 166) (((4, 17738991368, 11433009017))) (((6, 208827841131938, 136223742877927))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((1, 868, 573))) (((2, 376712, 251625)))) (cond (Nat.ble r 174) (((1, 13888, 9385))) (((3, 40873252, 27939957)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 20436626, 14129629))) (((4, 8869495684, 6201556525)))) (cond (Nat.ble r 182) (((3, 40873252, 28897917))) (((4, 8869495684, 6340142409))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 188356, 136113))) (((4, 4434747842, 3239364119)))) (cond (Nat.ble r 190) (((3, 20436626, 15087603))) (((4, 8869495684, 6617314149)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 40873252, 30813837))) (((5, 1924680563428, 1466030301193)))) (cond (Nat.ble r 198) (((4, 8869495684, 6825191469))) (((6, 208827841131938, 162327223019419))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 188356, 147885))) (((2, 188356, 149357)))) (cond (Nat.ble r 206) (((2, 376712, 301657))) (((4, 8869495684, 7171657629)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 4434747842, 3620473027))) (((3, 20436626, 16843879)))) (cond (Nat.ble r 214) (((4, 8869495684, 7379534949))) (((5, 1924680563428, 1616395973181))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 40873252, 34645677))) (((4, 4434747842, 3793707599)))) (cond (Nat.ble r 222) (((4, 4434747842, 3828353331))) (((5, 1924680563428, 1676542240761))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 8869495684, 7795289589))) (((4, 4434747842, 3932293483)))) (cond (Nat.ble r 230) (((5, 1924680563428, 1721651619201))) (((7, 45315641525630546, 40889462585917795))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((1, 434, 395))) (((3, 40873252, 37519625)))) (cond (Nat.ble r 238) (((2, 188356, 174373))) (((3, 20436626, 19079135)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((1, 6944, 6537))) (((4, 4434747842, 4209465223)))) (cond (Nat.ble r 246) (((3, 20436626, 19558115))) (((4, 4434747842, 4278758165))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 94178, 91601))) (((5, 962340281714, 943527084251)))) (cond (Nat.ble r 254) (((4, 4434747842, 4382696811))) (((4, 4434747842, 4417344035)))))))))
private lemma check_mac_217m_k67 : checkMacTable 217 false mac_217m_k67 = true := by decide
private lemma hpow_217m_k67 : fastPowR 217 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_217m_k67 : List (ℕ × ℕ) := [(67, 19)]
private lemma ksB_217m_k67_sort : strictSorted (ksB_217m_k67.map Prod.fst) = true := by decide
private lemma ksB_217m_k67_ok : ksB_217m_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 217 false kb.2 kb.1) = true := by decide
private def chk_217m_k67 (j : ℕ) : Bool := checkDRChunk 217 false mac_217m_k67 ksB_217m_k67 16 5 (j * 2 ^ 5)

private lemma dr_217m_k67_c_0 : allTree chk_217m_k67 0 0 = true := by decide
private lemma dr_217m_k67_chunks_ok : allTree chk_217m_k67 0 0 = true := dr_217m_k67_c_0
private lemma dr_217m_k67_empty : SyrOddCycleAny 217 (-1) 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 217) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_217m_k67) (ksB := ksB_217m_k67) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_217m_k67 check_mac_217m_k67 ksB_217m_k67_sort ksB_217m_k67_ok dr_217m_k67_chunks_ok (List.mem_cons_self) c

private def mac_281m_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 12469679042, 48531369))) (((6, 984618326835362, 11524709780405)))) (cond (Nat.ble r 6) (((5, 3503979810802, 68387697649))) (((5, 7007959621604, 191525778189))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 44376082, 1559409))) (((3, 44376082, 1906163)))) (cond (Nat.ble r 14) (((3, 44376082, 2252847))) (((5, 3503979810802, 205262258129)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 88752164, 5892429))) (((2, 2526752, 187497)))) (cond (Nat.ble r 22) (((5, 3503979810802, 287386435789))) (((6, 984618326835362, 88448017262729))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 12469679042, 1217558809))) (((3, 88752164, 9359337)))) (cond (Nat.ble r 30) (((3, 177504328, 20105409))) (((6, 984618326835362, 119217339971399))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 3503979810802, 451634791109))) (((3, 355008656, 48531369)))) (cond (Nat.ble r 38) (((6, 984618326835362, 142294233893859))) (((6, 1969236653670724, 299973325379949))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((0, 256, 41))) (((4, 12469679042, 2094341753)))) (cond (Nat.ble r 46) (((3, 44376082, 7799857))) (((2, 5053504, 927721)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 157922, 30225))) (((3, 177504328, 35359705)))) (cond (Nat.ble r 54) (((2, 2526752, 523081))) (((3, 710017312, 152532841))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((1, 4496, 1001))) (((4, 24939358084, 5747393457)))) (cond (Nat.ble r 62) (((3, 88752164, 21146725))) (((3, 355008656, 87360441)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((2, 1263376, 320761))) (((4, 49878716168, 13053496865)))) (cond (Nat.ble r 70) (((3, 355008656, 95680921))) (((5, 3503979810802, 971757841795))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((1, 2248, 641))) (((1, 35968, 10537)))) (cond (Nat.ble r 78) (((4, 12469679042, 3750469767))) (((3, 177504328, 54774241)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 44376082, 14040235))) (((3, 88752164, 28773873)))) (cond (Nat.ble r 86) (((3, 177504328, 58934481))) (((4, 49878716168, 16950271601))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 631688, 219601))) (((3, 44376082, 15773689)))) (cond (Nat.ble r 94) (((4, 24939358084, 9059649485))) (((4, 49878716168, 18508981481))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 177504328, 67254961))) (((4, 24939358084, 9644168193)))) (cond (Nat.ble r 102) (((4, 49878716168, 19678008921))) (((6, 984618326835362, 396141244398815))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((1, 1124, 461))) (((2, 631688, 264017)))) (cond (Nat.ble r 110) (((1, 17984, 7657))) (((3, 88752164, 38481141)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 44376082, 19587245))) (((4, 24939358084, 11202878073)))) (cond (Nat.ble r 118) (((3, 88752164, 40561261))) (((4, 24939358084, 11592555561))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((2, 315844, 149281))) (((4, 12469679042, 5991116489)))) (cond (Nat.ble r 126) (((3, 44376082, 21667383))) (((4, 24939358084, 12371910501))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 88752164, 44721501))) (((5, 7007959621604, 3586006214933)))) (cond (Nat.ble r 134) (((4, 24939358084, 12956424221))) (((6, 984618326835362, 519218535253235))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 315844, 169021))) (((2, 315844, 171489)))) (cond (Nat.ble r 142) (((2, 631688, 347913))) (((4, 24939358084, 13930620381)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 12469679042, 7062725795))) (((3, 44376082, 25480957)))) (cond (Nat.ble r 150) (((4, 24939358084, 14515134101))) (((5, 7007959621604, 4133503065341))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 88752164, 53041981))) (((4, 12469679042, 7549826369)))) (cond (Nat.ble r 158) (((4, 12469679042, 7647244503))) (((5, 7007959621604, 4352501803481))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 24939358084, 15684161541))) (((4, 12469679042, 7939503857)))) (cond (Nat.ble r 166) (((5, 7007959621604, 4516750158801))) (((7, 276677749840736722, 180485127136251195))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((1, 562, 371))) (((3, 88752164, 59282429)))) (cond (Nat.ble r 174) (((2, 315844, 213437))) (((3, 44376082, 30334591)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((1, 8992, 6217))) (((4, 12469679042, 8718858797)))) (cond (Nat.ble r 182) (((3, 44376082, 31374651))) (((4, 12469679042, 8913697541))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 157922, 114121))) (((5, 3503979810802, 2559498686109)))) (cond (Nat.ble r 190) (((4, 12469679042, 9205954383))) (((4, 12469679042, 9303375011)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 44376082, 33454771))) (((5, 3503979810802, 2668998060167)))) (cond (Nat.ble r 198) (((4, 12469679042, 9595631871))) (((4, 99757432336, 77544419849))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 157922, 123991))) (((2, 157922, 125225)))) (cond (Nat.ble r 206) (((3, 88752164, 71069817))) (((4, 12469679042, 10082729951)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((2, 631688, 515705))) (((4, 12469679042, 10277568677)))) (cond (Nat.ble r 214) (((4, 12469679042, 10374986811))) (((5, 3503979810802, 2942746485371))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 44376082, 37615011))) (((2, 1263376, 1080761)))) (cond (Nat.ble r 222) (((5, 3503979810802, 3024870658043))) (((5, 3503979810802, 3052245854441))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 12469679042, 10959500531))) (((5, 3503979810802, 3106995536517)))) (cond (Nat.ble r 230) (((5, 3503979810802, 3134370032101))) (((5, 14015919243208, 12646980894185))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 157922, 143731))) (((3, 44376082, 40735235)))) (cond (Nat.ble r 238) (((2, 157922, 146199))) (((4, 12469679042, 11641439831)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 315844, 297333))) (((5, 3503979810802, 3325994274657)))) (cond (Nat.ble r 246) (((4, 12469679042, 11933696691))) (((5, 3503979810802, 3380743961721))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 44376082, 43162021))) (((3, 177504328, 174034961)))) (cond (Nat.ble r 254) (((2, 1263376, 1248553))) (((5, 3503979810802, 3490243330791)))))))))
private lemma check_mac_281m_k67 : checkMacTable 281 false mac_281m_k67 = true := by decide
private lemma hpow_281m_k67 : fastPowR 281 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_281m_k67 : List (ℕ × ℕ) := [(67, 53)]
private lemma ksB_281m_k67_sort : strictSorted (ksB_281m_k67.map Prod.fst) = true := by decide
private lemma ksB_281m_k67_ok : ksB_281m_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 281 false kb.2 kb.1) = true := by decide
private def chk_281m_k67 (j : ℕ) : Bool := checkDRChunk 281 false mac_281m_k67 ksB_281m_k67 16 5 (j * 2 ^ 5)

private lemma dr_281m_k67_c_0 : allTree chk_281m_k67 0 0 = true := by decide
private lemma dr_281m_k67_chunks_ok : allTree chk_281m_k67 0 0 = true := dr_281m_k67_c_0
private lemma dr_281m_k67_empty : SyrOddCycleAny 281 (-1) 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 281) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_281m_k67) (ksB := ksB_281m_k67) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_281m_k67 check_mac_281m_k67 ksB_281m_k67_sort ksB_281m_k67_ok dr_281m_k67_chunks_ok (List.mem_cons_self) c

private def mac_299m_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 5721664, 22275))) (((1, 598, 7)))) (cond (Nat.ble r 6) (((4, 15985077602, 311998277))) (((2, 715208, 19547))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 15985077602, 561765143))) (((3, 53461798, 2296469)))) (cond (Nat.ble r 14) (((4, 15985077602, 811531971))) (((4, 15985077602, 936413993)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 427694384, 28395955))) (((1, 4784, 355)))) (cond (Nat.ble r 22) (((2, 178802, 14665))) (((4, 15985077602, 1435947649))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((7, 427295494886224198, 41722455729631319))) (((4, 15985077602, 1685711693)))) (cond (Nat.ble r 30) (((5, 9559076405996, 1082738394107))) (((4, 15985077602, 1935481343))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 213847192, 27563427))) (((2, 178802, 24443)))) (cond (Nat.ble r 38) (((4, 31970155204, 4620265955))) (((2, 178802, 27237))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 9559076405996, 1530820106263))) (((2, 715208, 120123)))) (cond (Nat.ble r 46) (((4, 15985077602, 2809666671))) (((5, 9559076405996, 1754860118563)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((6, 1429081922696402, 273516415964993))) (((4, 15985077602, 3184307093)))) (cond (Nat.ble r 54) (((3, 106923596, 22135119))) (((4, 31970155204, 6868164699))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 4779538202998, 1064131190819))) (((4, 15985077602, 3683846393)))) (cond (Nat.ble r 62) (((4, 31970155204, 7617468043))) (((4, 15985077602, 3933616043)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 106923596, 27147163))) (((2, 178802, 46793)))) (cond (Nat.ble r 70) (((2, 1430416, 385523))) (((3, 106923596, 29653175))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 31970155204, 9116069087))) (((2, 178802, 52381)))) (cond (Nat.ble r 78) (((4, 31970155204, 9615602743))) (((4, 31970155204, 9865366787)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 4779538202998, 1512212897331))) (((3, 53461798, 17332581)))) (cond (Nat.ble r 86) (((2, 357604, 118731))) (((2, 1430416, 486099))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((6, 1429081922696402, 496810466391931))) (((4, 31970155204, 11363962187)))) (cond (Nat.ble r 94) (((5, 4779538202998, 1736253747803))) (((4, 31970155204, 11863501487))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((5, 4779538202998, 1810934034981))) (((2, 357604, 138287)))) (cond (Nat.ble r 102) (((3, 213847192, 84366587))) (((2, 357604, 143875))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 4779538202998, 1960294603881))) (((3, 106923596, 44689287)))) (cond (Nat.ble r 110) (((2, 2860832, 1218051))) (((5, 4779538202998, 2072314610031)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 63940310408, 28222811675))) (((2, 715208, 321275)))) (cond (Nat.ble r 118) (((3, 53461798, 24433009))) (((3, 213847192, 99402699))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((6, 1429081922696402, 675445706728981))) (((2, 1430416, 687251)))) (cond (Nat.ble r 126) (((3, 427694384, 208829523))) (((2, 2860832, 1419203))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 53461798, 26939031))) (((0, 256, 131)))) (cond (Nat.ble r 134) (((3, 106923596, 55548743))) (((3, 53461798, 28192037))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 855388768, 457755395))) (((2, 357604, 194163)))) (cond (Nat.ble r 142) (((3, 213847192, 117780211))) (((3, 427694384, 238901747)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 15985077602, 9053837619))) (((2, 178802, 102669)))) (cond (Nat.ble r 150) (((1, 38272, 22275))) (((3, 106923596, 63066799))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((6, 2858163845392804, 1708161894132063))) (((3, 213847192, 129474923)))) (cond (Nat.ble r 158) (((6, 1429081922696402, 876410351267197))) (((3, 213847192, 132816323))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 15985077602, 10052904969))) (((1, 2392, 1523)))) (cond (Nat.ble r 166) (((5, 4779538202998, 3080498861771))) (((1, 19136, 12483))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((6, 1429081922696402, 943398567234519))) (((3, 53461798, 35710093)))) (cond (Nat.ble r 174) (((3, 106923596, 72255555))) (((6, 1429081922696402, 976892549073369)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 9559076405996, 6609079446911))) (((3, 106923596, 74761511)))) (cond (Nat.ble r 182) (((4, 15985077602, 11301739091))) (((5, 4779538202998, 3416559723999))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 127880620816, 92412047955))) (((3, 106923596, 78102911)))) (cond (Nat.ble r 190) (((5, 4779538202998, 3528580573927))) (((3, 106923596, 79773611)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 15985077602, 12051039669))) (((1, 1196, 911)))) (cond (Nat.ble r 198) (((3, 53461798, 41139821))) (((4, 15985077602, 12425688463))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((5, 4779538202998, 3752621430005))) (((1, 9568, 7587)))) (cond (Nat.ble r 206) (((5, 4779538202998, 3827301711577))) (((5, 4779538202998, 3864641436155)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 31970155204, 26100214039))) (((2, 357604, 294739)))) (cond (Nat.ble r 214) (((3, 53461798, 44481183))) (((3, 53461798, 44898849))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 19118152811992, 16205370270771))) (((5, 4779538202998, 4088681448455)))) (cond (Nat.ble r 222) (((4, 63940310408, 55197630091))) (((5, 4779538202998, 4163362573805))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 31970155204, 28098348739))) (((3, 53461798, 47404805)))) (cond (Nat.ble r 230) (((4, 15985077602, 14298941179))) (((3, 53461798, 48240211))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 63940310408, 58194832179))) (((4, 15985077602, 14673587207)))) (cond (Nat.ble r 238) (((3, 53461798, 49493227))) (((4, 63940310408, 59693427579)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 4779538202998, 4499424274205))) (((3, 53461798, 50746205)))) (cond (Nat.ble r 246) (((2, 715208, 684467))) (((4, 15985077602, 15422890551))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 9559076405996, 9297569686135))) (((3, 53461798, 52416905)))) (cond (Nat.ble r 254) (((4, 15985077602, 15797542223))) (((3, 53461798, 53252255)))))))))
private lemma check_mac_299m_k67 : checkMacTable 299 false mac_299m_k67 = true := by decide
private lemma hpow_299m_k67 : fastPowR 299 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_299m_k67 : List (ℕ × ℕ) := [(67, 40)]
private lemma ksB_299m_k67_sort : strictSorted (ksB_299m_k67.map Prod.fst) = true := by decide
private lemma ksB_299m_k67_ok : ksB_299m_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 299 false kb.2 kb.1) = true := by decide
private def chk_299m_k67 (j : ℕ) : Bool := checkDRChunk 299 false mac_299m_k67 ksB_299m_k67 16 5 (j * 2 ^ 5)

private lemma dr_299m_k67_c_0 : allTree chk_299m_k67 0 0 = true := by decide
private lemma dr_299m_k67_chunks_ok : allTree chk_299m_k67 0 0 = true := dr_299m_k67_c_0
private lemma dr_299m_k67_empty : SyrOddCycleAny 299 (-1) 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 299) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_299m_k67) (ksB := ksB_299m_k67) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_299m_k67 check_mac_299m_k67 ksB_299m_k67_sort ksB_299m_k67_ok dr_299m_k67_chunks_ok (List.mem_cons_self) c

private def mac_443m_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 77027340002, 300205761))) (((1, 7088, 83)))) (cond (Nat.ble r 6) (((3, 173876614, 3394487))) (((3, 347753228, 9505783))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((6, 30233076896104996, 1062613813808679))) (((4, 77027340002, 3309076989)))) (cond (Nat.ble r 14) (((5, 34123111620886, 1732512003219))) (((4, 77027340002, 4512635337)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 77027340002, 5114414511))) (((2, 392498, 29127)))) (cond (Nat.ble r 22) (((4, 77027340002, 6317966657))) (((1, 28352, 2547))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((6, 15116538448052498, 1476090559907565))) (((2, 1569992, 165571)))) (cond (Nat.ble r 30) (((2, 6279968, 711347))) (((5, 68246223241772, 8263583861303))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 68246223241772, 8796760209467))) (((4, 77027340002, 10530377793)))) (cond (Nat.ble r 38) (((2, 1569992, 226899))) (((5, 34123111620886, 5198139156483))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 616218720016, 98685821091))) (((4, 77027340002, 12937494489)))) (cond (Nat.ble r 46) (((3, 1391012912, 244501667))) (((4, 77027340002, 14141052837)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 77027340002, 14742832011))) (((2, 392498, 78189)))) (cond (Nat.ble r 54) (((4, 77027340002, 15946384157))) (((4, 77027340002, 16548157129))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 34123111620886, 7597421819219))) (((2, 392498, 90455)))) (cond (Nat.ble r 62) (((3, 695506456, 165719987))) (((4, 154054680004, 37910523175)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 154054680004, 39114081523))) (((3, 173876614, 45505181)))) (cond (Nat.ble r 70) (((2, 392498, 105787))) (((3, 173876614, 48222045))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 136492446483544, 38920465182099))) (((4, 154054680004, 45131823979)))) (cond (Nat.ble r 78) (((6, 15116538448052498, 4546637429439141))) (((4, 154054680004, 47538940675)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 154054680004, 48742499023))) (((2, 784996, 254503)))) (cond (Nat.ble r 86) (((4, 154054680004, 51149603315))) (((3, 173876614, 59089333))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 308109360008, 107113415547))) (((3, 347753228, 123612283)))) (cond (Nat.ble r 94) (((3, 347753228, 126329147))) (((5, 34123111620886, 12662569835873))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((5, 34123111620886, 12929158009955))) (((2, 1569992, 607131)))) (cond (Nat.ble r 102) (((3, 347753228, 137196435))) (((4, 77027340002, 30990783435))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 68246223241772, 27991010496271))) (((2, 3139984, 1312387)))) (cond (Nat.ble r 110) (((5, 34123111620886, 14528678861051))) (((2, 6279968, 2722899)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 12559936, 5543923))) (((0, 256, 115)))) (cond (Nat.ble r 118) (((2, 3139984, 1435043))) (((2, 1569992, 729787))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 77027340002, 36406771387))) (((2, 784996, 377159)))) (cond (Nat.ble r 126) (((5, 34123111620886, 16661373337301))) (((3, 1391012912, 690060435))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 1391012912, 700927779))) (((2, 392498, 200845)))) (cond (Nat.ble r 134) (((2, 784996, 407823))) (((4, 77027340002, 40619200935))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((7, 6696626532487256614, 3583682226002250705))) (((3, 695506456, 377632027)))) (cond (Nat.ble r 142) (((4, 308109360008, 169698129243))) (((3, 695506456, 388499371)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 695506456, 393933043))) (((1, 3544, 2035)))) (cond (Nat.ble r 150) (((3, 695506456, 404800331))) (((2, 392498, 231509))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 68246223241772, 40787177354103))) (((3, 173876614, 105275295)))) (cond (Nat.ble r 158) (((3, 173876614, 106633727))) (((6, 15116538448052498, 9388653049304863))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((6, 15116538448052498, 9506751610423189))) (((3, 347753228, 221417823)))) (cond (Nat.ble r 166) (((3, 173876614, 112067371))) (((4, 154054680004, 100495236871))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 34123111620886, 22526283153357))) (((3, 347753228, 232285167)))) (cond (Nat.ble r 174) (((4, 77027340002, 52052949811))) (((3, 347753228, 237718839)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 347753228, 240435675))) (((1, 1772, 1239)))) (cond (Nat.ble r 182) (((3, 347753228, 245869319))) (((3, 347753228, 248586127))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 154054680004, 111327212775))) (((1, 14176, 10355)))) (cond (Nat.ble r 190) (((4, 77027340002, 56867158561))) (((5, 34123111620886, 25458736693705)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 34123111620886, 25725324867787))) (((2, 784996, 597939)))) (cond (Nat.ble r 198) (((1, 56704, 43635))) (((2, 3139984, 2440819))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((6, 15116538448052498, 11868710742943713))) (((5, 34123111620886, 27058254821791)))) (cond (Nat.ble r 206) (((5, 68246223241772, 54649691437767))) (((5, 34123111620886, 27591431169955)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((5, 34123111620886, 27858019344037))) (((3, 173876614, 143310721)))) (cond (Nat.ble r 214) (((5, 34123111620886, 28391192944715))) (((2, 784996, 659267))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 34123111620886, 28924366582273))) (((4, 77027340002, 65893790685)))) (cond (Nat.ble r 222) (((4, 77027340002, 66495576061))) (((4, 308109360008, 268389396355))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 308109360008, 270796513051))) (((3, 173876614, 154178065)))) (cond (Nat.ble r 230) (((4, 77027340002, 68902680353))) (((3, 695506456, 627579715))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((6, 15116538448052498, 13758278048950275))) (((3, 173876614, 159611737)))) (cond (Nat.ble r 238) (((4, 154054680004, 142619569623))) (((3, 173876614, 162328573)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 173876614, 163686991))) (((1, 886, 841)))) (cond (Nat.ble r 246) (((3, 173876614, 166403813))) (((3, 173876614, 167762217))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 2782025824, 2705930163))) (((3, 173876614, 170479025)))) (cond (Nat.ble r 254) (((4, 154054680004, 152247987123))) (((4, 77027340002, 76725766589)))))))))
private lemma check_mac_443m_k67 : checkMacTable 443 false mac_443m_k67 = true := by decide
private lemma hpow_443m_k67 : fastPowR 443 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_443m_k67 : List (ℕ × ℕ) := [(67, 28)]
private lemma ksB_443m_k67_sort : strictSorted (ksB_443m_k67.map Prod.fst) = true := by decide
private lemma ksB_443m_k67_ok : ksB_443m_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 443 false kb.2 kb.1) = true := by decide
private def chk_443m_k67 (j : ℕ) : Bool := checkDRChunk 443 false mac_443m_k67 ksB_443m_k67 16 5 (j * 2 ^ 5)

private lemma dr_443m_k67_c_0 : allTree chk_443m_k67 0 0 = true := by decide
private lemma dr_443m_k67_chunks_ok : allTree chk_443m_k67 0 0 = true := dr_443m_k67_c_0
private lemma dr_443m_k67_empty : SyrOddCycleAny 443 (-1) 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 443) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_443m_k67) (ksB := ksB_443m_k67) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_443m_k67 check_mac_443m_k67 ksB_443m_k67_sort ksB_443m_k67_ok dr_443m_k67_chunks_ok (List.mem_cons_self) c

private def mac_677m_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 284428649414314, 1109398521289))) (((5, 284428649414314, 3331502236153)))) (cond (Nat.ble r 6) (((3, 1241154932, 24234061))) (((4, 840261888964, 22971048357))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 420130944482, 14767790021))) (((7, 130361898457413121306, 5600733415207378545)))) (cond (Nat.ble r 14) (((3, 620577466, 31509949))) (((4, 420130944482, 24614616151)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 1833316, 121733))) (((3, 1241154932, 92109785)))) (cond (Nat.ble r 22) (((2, 3666632, 300757))) (((6, 192558195653490578, 17299036039608009))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 420130944482, 41025974051))) (((5, 284428649414314, 29996688118787)))) (cond (Nat.ble r 30) (((4, 420130944482, 47590476963))) (((3, 620577466, 75144461))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 7333264, 945261))) (((4, 840261888964, 114874692505)))) (cond (Nat.ble r 38) (((4, 840261888964, 121439195417))) (((3, 620577466, 94537507))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 1680523777928, 269136632325))) (((4, 3361047555856, 564531506141)))) (cond (Nat.ble r 46) (((0, 256, 45))) (((5, 284428649414314, 52217676311185)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 420130944482, 80413249969))) (((4, 840261888964, 167391060565)))) (cond (Nat.ble r 54) (((3, 620577466, 128475305))) (((4, 420130944482, 90260076269))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 420130944482, 93542342111))) (((5, 568857298828628, 131100538591153)))) (cond (Nat.ble r 62) (((2, 916658, 218417))) (((2, 1833316, 451157)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 2482309864, 630259581))) (((6, 192558195653490578, 50394975927248225)))) (cond (Nat.ble r 70) (((3, 620577466, 167261397))) (((4, 420130944482, 116518260299))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 284428649414314, 81104956197795))) (((5, 1137714597657256, 333308239535885)))) (cond (Nat.ble r 78) (((1, 5416, 1629))) (((2, 7333264, 2262957)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 916658, 290031))) (((3, 620577466, 201199259)))) (cond (Nat.ble r 86) (((3, 1241154932, 412094977))) (((4, 1680523777928, 571105777317))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 284428649414314, 98881746786105))) (((3, 9929239456, 3529476877)))) (cond (Nat.ble r 94) (((2, 3666632, 1331997))) (((4, 420130944482, 155905536217))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 1241154932, 470274157))) (((4, 420130944482, 162470082373)))) (cond (Nat.ble r 102) (((4, 420130944482, 165752333829))) (((4, 420130944482, 169034628359))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 568857298828628, 233317074749169))) (((5, 568857298828628, 237761282121521)))) (cond (Nat.ble r 110) (((1, 2708, 1153))) (((3, 2482309864, 1076299677)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 3666632, 1618453))) (((4, 420130944482, 188728266403)))) (cond (Nat.ble r 118) (((1, 21664, 9901))) (((5, 284428649414314, 132213233987691))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((2, 14666528, 6932141))) (((5, 284428649414314, 136657431649155)))) (cond (Nat.ble r 126) (((3, 620577466, 303012675))) (((2, 916658, 454743))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 840261888964, 423408340409))) (((4, 1680523777928, 859945801733)))) (cond (Nat.ble r 134) (((4, 420130944482, 218268701889))) (((5, 284428649414314, 149990024576001))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 4964619728, 2656818461))) (((6, 385116391306981156, 209103936909642361)))) (cond (Nat.ble r 142) (((2, 1833316, 1009745))) (((3, 1241154932, 693294205)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 620577466, 351495353))) (((4, 420130944482, 241244634463)))) (cond (Nat.ble r 150) (((3, 620577466, 361191855))) (((5, 568857298828628, 335533630328961))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 2482309864, 1483553597))) (((4, 840261888964, 508747452957)))) (cond (Nat.ble r 158) (((3, 1241154932, 761169717))) (((2, 3666632, 2277301))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 620577466, 390281445))) (((5, 284428649414314, 181099408120099)))) (cond (Nat.ble r 166) (((5, 284428649414314, 183321492355811))) (((2, 14666528, 9567533))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 284428649414314, 187765699728163))) (((5, 284428649414314, 189987803414339)))) (cond (Nat.ble r 174) (((1, 1354, 915))) (((4, 840261888964, 574392912905)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 1241154932, 858135073))) (((5, 284428649414314, 198876198708409)))) (cond (Nat.ble r 182) (((2, 1833316, 1296201))) (((3, 4964619728, 3548898653))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 1241154932, 896921165))) (((6, 192558195653490578, 140656630139850579)))) (cond (Nat.ble r 190) (((1, 10832, 7997))) (((3, 620577466, 463005377)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 420130944482, 316736906325))) (((5, 568857298828628, 433305978593777)))) (cond (Nat.ble r 198) (((2, 7333264, 5643133))) (((3, 2482309864, 1929593693))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 840261888964, 659731996765))) (((6, 192558195653490578, 152691517368193825)))) (cond (Nat.ble r 206) (((2, 916658, 734037))) (((3, 620577466, 501791469)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((1, 43328, 35373))) (((2, 29333056, 24176685)))) (cond (Nat.ble r 214) (((4, 420130944482, 349559621955))) (((5, 284428649414314, 238873977518059))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 840261888964, 712248364825))) (((4, 420130944482, 359406462599)))) (cond (Nat.ble r 222) (((3, 620577466, 535729225))) (((3, 1241154932, 1081155121))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 420130944482, 369253274385))) (((3, 4964619728, 4402192669)))) (cond (Nat.ble r 230) (((3, 2482309864, 2220489253))) (((3, 1241154932, 1119941213))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((6, 192558195653490578, 175256927629338995))) (((6, 192558195653490578, 176761291824880147)))) (cond (Nat.ble r 238) (((2, 916658, 848619))) (((4, 420130944482, 392229192573)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 620577466, 584211903))) (((3, 2482309864, 2356240701)))) (cond (Nat.ble r 246) (((2, 916658, 877265))) (((4, 840261888964, 810716569261))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 620577466, 603604949))) (((4, 1680523777928, 1647691322637)))) (cond (Nat.ble r 254) (((2, 1833316, 1811821))) (((1, 86656, 86317)))))))))
private lemma check_mac_677m_k67 : checkMacTable 677 false mac_677m_k67 = true := by decide
private lemma hpow_677m_k67 : fastPowR 677 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_677m_k67 : List (ℕ × ℕ) := [(67, 80)]
private lemma ksB_677m_k67_sort : strictSorted (ksB_677m_k67.map Prod.fst) = true := by decide
private lemma ksB_677m_k67_ok : ksB_677m_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin4096 677 false kb.2 kb.1) = true := by decide
private def chk_677m_k67 (j : ℕ) : Bool := checkDRChunk 677 false mac_677m_k67 ksB_677m_k67 16 5 (j * 2 ^ 5)

private lemma dr_677m_k67_b1_0 : allTree chk_677m_k67 1 0 = true := by decide
private lemma dr_677m_k67_chunks_ok : allTree chk_677m_k67 1 0 = true := by
  exact dr_677m_k67_b1_0
private lemma dr_677m_k67_empty : SyrOddCycleAny 677 (-1) 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 677) (k_hi := 67) (dOdd := 5) (dChunks := 1)
    (b := (-1)) (macT := mac_677m_k67) (ksB := ksB_677m_k67) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_677m_k67 check_mac_677m_k67 ksB_677m_k67_sort ksB_677m_k67_ok dr_677m_k67_chunks_ok (List.mem_cons_self) c

private def mac_933m_k67 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 1413963550959786, 5517349701235))) (((5, 1413963550959786, 16563952714931)))) (cond (Nat.ble r 6) (((3, 3248664948, 63436769))) (((4, 3031004396484, 82866309049))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 1515502198242, 53273001847))) (((7, 1230839717511433155354, 52882479807150726331)))) (cond (Nat.ble r 14) (((3, 1624332474, 82478599))) (((4, 1515502198242, 88792598161)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 3481956, 231209))) (((3, 3248664948, 241098221)))) (cond (Nat.ble r 22) (((2, 6963912, 571229))) (((6, 1319227993045480338, 118518854814328579))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 1515502198242, 147991889237))) (((5, 1413963550959786, 149123035617469)))) (cond (Nat.ble r 30) (((4, 1515502198242, 171671529301))) (((3, 1624332474, 196689695))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 13927824, 1795325))) (((4, 3031004396484, 414382414973)))) (cond (Nat.ble r 38) (((4, 3031004396484, 438062055037))) (((3, 1624332474, 247450085))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 6062008792968, 970843106509))) (((4, 12124017585936, 2036405209453)))) (cond (Nat.ble r 46) (((0, 256, 45))) (((5, 1413963550959786, 259588937954419)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 1515502198242, 290070220147))) (((4, 3031004396484, 603820189753)))) (cond (Nat.ble r 54) (((3, 1624332474, 336280723))) (((4, 1515502198242, 325589816695))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 1515502198242, 337429664017))) (((5, 2827927101919572, 651736958974885)))) (cond (Nat.ble r 62) (((2, 1740978, 414835))) (((2, 3481956, 856873)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 6497329896, 1649685349))) (((6, 1319227993045480338, 345261166144400707)))) (cond (Nat.ble r 70) (((3, 1624332474, 437801503))) (((4, 1515502198242, 420308704085))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 1413963550959786, 403194598463197))) (((5, 5655854203839144, 1656964805689717)))) (cond (Nat.ble r 78) (((1, 7464, 2245))) (((2, 13927824, 4297981)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 1740978, 550849))) (((3, 1624332474, 526632229)))) (cond (Nat.ble r 86) (((3, 3248664948, 1078644565))) (((4, 6062008792968, 2060110365901))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 1413963550959786, 491567320398067))) (((3, 25989319584, 9238281901)))) (cond (Nat.ble r 94) (((2, 6963912, 2529829))) (((4, 1515502198242, 562387034995))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 3248664948, 1230925793))) (((4, 1515502198242, 586066757047)))) (cond (Nat.ble r 102) (((4, 1515502198242, 597906577079))) (((4, 1515502198242, 609746478865))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 2827927101919572, 1159880084666341))) (((5, 2827927101919572, 1181973290584805)))) (cond (Nat.ble r 110) (((1, 3732, 1589))) (((3, 6497329896, 2817174373)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 6963912, 3073885))) (((4, 1515502198242, 680785644437)))) (cond (Nat.ble r 118) (((1, 29856, 13645))) (((5, 1413963550959786, 657266186716381))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((2, 27855648, 13166029))) (((5, 1413963550959786, 679359367227389)))) (cond (Nat.ble r 126) (((3, 1624332474, 793124173))) (((2, 1740978, 863681))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 3031004396484, 1527329314429))) (((4, 6062008792968, 3102018127309)))) (cond (Nat.ble r 134) (((4, 1515502198242, 787344351859))) (((5, 1413963550959786, 745638908651251))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 12994659792, 6954118765))) (((6, 2638455986090960676, 1432588078376993149)))) (cond (Nat.ble r 142) (((2, 3481956, 1917781))) (((3, 3248664948, 1814670305)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 1624332474, 920025235))) (((4, 1515502198242, 870223419217)))) (cond (Nat.ble r 150) (((3, 1624332474, 945405401))) (((5, 2827927101919572, 1668023261172709))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 6497329896, 3883142501))) (((4, 3031004396484, 1835165725825)))) (cond (Nat.ble r 158) (((3, 3248664948, 1992331465))) (((2, 6963912, 4325213))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 1624332474, 1021546015))) (((5, 1413963550959786, 900291172064797)))) (cond (Nat.ble r 166) (((5, 1413963550959786, 911337724154653))) (((2, 27855648, 18171341))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 1413963550959786, 933430930073117))) (((5, 1413963550959786, 944477533032349)))) (cond (Nat.ble r 174) (((1, 1866, 1261))) (((4, 3031004396484, 2071962944125)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 3248664948, 2246133589))) (((5, 1413963550959786, 988663893999667)))) (cond (Nat.ble r 182) (((2, 3481956, 2461837))) (((3, 12994659792, 9289096813))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 3248664948, 2347654369))) (((6, 1319227993045480338, 963649287884524021)))) (cond (Nat.ble r 190) (((1, 14928, 11021))) (((3, 1624332474, 1211897491)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 1515502198242, 1142540206775))) (((5, 2827927101919572, 2154073231869541)))) (cond (Nat.ble r 198) (((2, 13927824, 10717837))) (((3, 6497329896, 5050631525))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 3031004396484, 2379799301057))) (((6, 1319227993045480338, 1046101037449866659)))) (cond (Nat.ble r 206) (((2, 1740978, 1394135))) (((3, 1624332474, 1313418271)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((1, 59712, 48749))) (((2, 55711296, 45918061)))) (cond (Nat.ble r 214) (((4, 1515502198242, 1260938788693))) (((5, 1413963550959786, 1187502518326301))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 3031004396484, 2569237075837))) (((4, 1515502198242, 1296458412473)))) (cond (Nat.ble r 222) (((3, 1624332474, 1402248851))) (((3, 3248664948, 2829878101))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 1515502198242, 1331977981555))) (((3, 12994659792, 11522553965)))) (cond (Nat.ble r 230) (((3, 6497329896, 5812037197))) (((3, 3248664948, 2931398881))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((6, 1319227993045480338, 1200698056019588245))) (((6, 1319227993045480338, 1211004536580551701)))) (cond (Nat.ble r 238) (((2, 1740978, 1611757))) (((4, 1515502198242, 1414857021623)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 1624332474, 1529149913))) (((3, 6497329896, 6167360101)))) (cond (Nat.ble r 246) (((2, 1740978, 1666163))) (((4, 3031004396484, 2924432930753))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 1624332474, 1579910303))) (((4, 6062008792968, 5943584749013)))) (cond (Nat.ble r 254) (((2, 3481956, 3441137))) (((1, 119424, 118957)))))))))
private lemma check_mac_933m_k67 : checkMacTable 933 false mac_933m_k67 = true := by decide
private lemma hpow_933m_k67 : fastPowR 933 10 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_933m_k67 : List (ℕ × ℕ) := [(67, 26)]
private lemma ksB_933m_k67_sort : strictSorted (ksB_933m_k67.map Prod.fst) = true := by decide
private lemma ksB_933m_k67_ok : ksB_933m_k67.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 67 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 933 false kb.2 kb.1) = true := by decide
private def chk_933m_k67 (j : ℕ) : Bool := checkDRChunk 933 false mac_933m_k67 ksB_933m_k67 16 5 (j * 2 ^ 5)

private lemma dr_933m_k67_c_0 : allTree chk_933m_k67 0 0 = true := by decide
private lemma dr_933m_k67_chunks_ok : allTree chk_933m_k67 0 0 = true := dr_933m_k67_c_0
private lemma dr_933m_k67_empty : SyrOddCycleAny 933 (-1) 67 → False := by
  intro c
  exact checkDRList4096_sound (a := 933) (k_hi := 67) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_933m_k67) (ksB := ksB_933m_k67) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_933m_k67 check_mac_933m_k67 ksB_933m_k67_sort ksB_933m_k67_ok dr_933m_k67_chunks_ok (List.mem_cons_self) c

private lemma k67_201_1501_empty :
    ∀ a : ℕ, 201 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 67 → False := by
  have hpow : (1501 : ℕ) ^ 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 335 ∧ b = 1
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_335p_k67_empty c
  by_cases he1 : a = 425 ∧ b = 1
  · rcases he1 with ⟨rfl, rfl⟩
    exact dr_425p_k67_empty c
  by_cases he2 : a = 743 ∧ b = 1
  · rcases he2 with ⟨rfl, rfl⟩
    exact dr_743p_k67_empty c
  by_cases he3 : a = 1003 ∧ b = 1
  · rcases he3 with ⟨rfl, rfl⟩
    exact dr_1003p_k67_empty c
  by_cases he4 : a = 217 ∧ b = (-1)
  · rcases he4 with ⟨rfl, rfl⟩
    exact dr_217m_k67_empty c
  by_cases he5 : a = 281 ∧ b = (-1)
  · rcases he5 with ⟨rfl, rfl⟩
    exact dr_281m_k67_empty c
  by_cases he6 : a = 299 ∧ b = (-1)
  · rcases he6 with ⟨rfl, rfl⟩
    exact dr_299m_k67_empty c
  by_cases he7 : a = 443 ∧ b = (-1)
  · rcases he7 with ⟨rfl, rfl⟩
    exact dr_443m_k67_empty c
  by_cases he8 : a = 677 ∧ b = (-1)
  · rcases he8 with ⟨rfl, rfl⟩
    exact dr_677m_k67_empty c
  by_cases he9 : a = 933 ∧ b = (-1)
  · rcases he9 with ⟨rfl, rfl⟩
    exact dr_933m_k67_empty c
  have hpa : a ^ 67 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 67) hpow
  let j := (a - 201) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 201 = a := by omega
  have hp := allTree_sound checkK67_201_1501 10 0 k67_201_1501_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK67_201_1501] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 67 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · exact False.elim (he1 ⟨rfl, rfl⟩)
      · exact False.elim (he2 ⟨rfl, rfl⟩)
      · exact False.elim (he3 ⟨rfl, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | hok
      · exact False.elim (he4 ⟨rfl, rfl⟩)
      · exact False.elim (he5 ⟨rfl, rfl⟩)
      · exact False.elim (he6 ⟨rfl, rfl⟩)
      · exact False.elim (he7 ⟨rfl, rfl⟩)
      · exact False.elim (he8 ⟨rfl, rfl⟩)
      · exact False.elim (he9 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 67` empty across `[3..1,501]` (`1,500` sign-cases, `ZERO` PNT). -/
theorem unbounded_sixtySeven_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 67 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha_cut : a ≤ 199
  · exact unbounded_sixtySeven_odd_step_3_to_199_complete a ha3 ha_cut ha_odd b hb c
  · exact k67_201_1501_empty a (by omega) ha1501 ha_odd b hb c

private def checkK68_3_183 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 183 then checkFixedKSign a true 68 7 [] && checkFixedKSign a false 68 7 [] else true

private lemma k68_3_183_s0 : allTree checkK68_3_183 4 0 = true := by decide
private lemma k68_3_183_s1 : allTree checkK68_3_183 4 16 = true := by decide
private lemma k68_3_183_s2 : allTree checkK68_3_183 4 32 = true := by decide
private lemma k68_3_183_s3 : allTree checkK68_3_183 4 48 = true := by decide
private lemma k68_3_183_s4 : allTree checkK68_3_183 4 64 = true := by decide
private lemma k68_3_183_s5 : allTree checkK68_3_183 4 80 = true := by decide
private lemma k68_3_183_s6 : allTree checkK68_3_183 4 96 = true := by decide
private lemma k68_3_183_s7 : allTree checkK68_3_183 4 112 = true := by decide
private lemma k68_3_183_all_ok : allTree checkK68_3_183 7 0 = true := by
  have q_4_0 := allTree_succ_intro k68_3_183_s0 k68_3_183_s1
  have q_4_2 := allTree_succ_intro k68_3_183_s2 k68_3_183_s3
  have q_4_4 := allTree_succ_intro k68_3_183_s4 k68_3_183_s5
  have q_4_6 := allTree_succ_intro k68_3_183_s6 k68_3_183_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  exact allTree_succ_intro q_5_0 q_5_2

private lemma unbounded_sixtyEight_odd_step_3_to_183_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 183 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 68 → False := by
  have hpow : (183 : ℕ) ^ 68 < (2 ^ 256) ^ 2 := by decide
  apply empty_fixedK_of_range 3 183 68 7 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK68_3_183 7 0 k68_3_183_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK68_3_183] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

private def checkK68_185_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 185
  if a ≤ 1501 then ((a == 453 || a == 1111) || checkFixedKSign4096Fast a true 68) && ((a == 327 || a == 381 || a == 405 || a == 435 || a == 567 || a == 739 || a == 1463) || checkFixedKSign4096Fast a false 68) else true

private lemma k68_185_1501_s0 : allTree checkK68_185_1501 5 0 = true := by decide
private lemma k68_185_1501_s1 : allTree checkK68_185_1501 5 32 = true := by decide
private lemma k68_185_1501_s2 : allTree checkK68_185_1501 5 64 = true := by decide
private lemma k68_185_1501_s3 : allTree checkK68_185_1501 5 96 = true := by decide
private lemma k68_185_1501_s4 : allTree checkK68_185_1501 5 128 = true := by decide
private lemma k68_185_1501_s5 : allTree checkK68_185_1501 5 160 = true := by decide
private lemma k68_185_1501_s6 : allTree checkK68_185_1501 5 192 = true := by decide
private lemma k68_185_1501_s7 : allTree checkK68_185_1501 5 224 = true := by decide
private lemma k68_185_1501_s8 : allTree checkK68_185_1501 5 256 = true := by decide
private lemma k68_185_1501_s9 : allTree checkK68_185_1501 5 288 = true := by decide
private lemma k68_185_1501_s10 : allTree checkK68_185_1501 5 320 = true := by decide
private lemma k68_185_1501_s11 : allTree checkK68_185_1501 5 352 = true := by decide
private lemma k68_185_1501_s12 : allTree checkK68_185_1501 5 384 = true := by decide
private lemma k68_185_1501_s13 : allTree checkK68_185_1501 5 416 = true := by decide
private lemma k68_185_1501_s14 : allTree checkK68_185_1501 5 448 = true := by decide
private lemma k68_185_1501_s15 : allTree checkK68_185_1501 5 480 = true := by decide
private lemma k68_185_1501_s16 : allTree checkK68_185_1501 5 512 = true := by decide
private lemma k68_185_1501_s17 : allTree checkK68_185_1501 5 544 = true := by decide
private lemma k68_185_1501_s18 : allTree checkK68_185_1501 5 576 = true := by decide
private lemma k68_185_1501_s19 : allTree checkK68_185_1501 5 608 = true := by decide
private lemma k68_185_1501_s20 : allTree checkK68_185_1501 5 640 = true := by decide
private lemma k68_185_1501_s21 : allTree checkK68_185_1501 5 672 = true := by decide
private lemma k68_185_1501_s22 : allTree checkK68_185_1501 5 704 = true := by decide
private lemma k68_185_1501_s23 : allTree checkK68_185_1501 5 736 = true := by decide
private lemma k68_185_1501_s24 : allTree checkK68_185_1501 5 768 = true := by decide
private lemma k68_185_1501_s25 : allTree checkK68_185_1501 5 800 = true := by decide
private lemma k68_185_1501_s26 : allTree checkK68_185_1501 5 832 = true := by decide
private lemma k68_185_1501_s27 : allTree checkK68_185_1501 5 864 = true := by decide
private lemma k68_185_1501_s28 : allTree checkK68_185_1501 5 896 = true := by decide
private lemma k68_185_1501_s29 : allTree checkK68_185_1501 5 928 = true := by decide
private lemma k68_185_1501_s30 : allTree checkK68_185_1501 5 960 = true := by decide
private lemma k68_185_1501_s31 : allTree checkK68_185_1501 5 992 = true := by decide
private lemma k68_185_1501_all_ok : allTree checkK68_185_1501 10 0 = true := by
  have q_5_0 := allTree_succ_intro k68_185_1501_s0 k68_185_1501_s1
  have q_5_2 := allTree_succ_intro k68_185_1501_s2 k68_185_1501_s3
  have q_5_4 := allTree_succ_intro k68_185_1501_s4 k68_185_1501_s5
  have q_5_6 := allTree_succ_intro k68_185_1501_s6 k68_185_1501_s7
  have q_5_8 := allTree_succ_intro k68_185_1501_s8 k68_185_1501_s9
  have q_5_10 := allTree_succ_intro k68_185_1501_s10 k68_185_1501_s11
  have q_5_12 := allTree_succ_intro k68_185_1501_s12 k68_185_1501_s13
  have q_5_14 := allTree_succ_intro k68_185_1501_s14 k68_185_1501_s15
  have q_5_16 := allTree_succ_intro k68_185_1501_s16 k68_185_1501_s17
  have q_5_18 := allTree_succ_intro k68_185_1501_s18 k68_185_1501_s19
  have q_5_20 := allTree_succ_intro k68_185_1501_s20 k68_185_1501_s21
  have q_5_22 := allTree_succ_intro k68_185_1501_s22 k68_185_1501_s23
  have q_5_24 := allTree_succ_intro k68_185_1501_s24 k68_185_1501_s25
  have q_5_26 := allTree_succ_intro k68_185_1501_s26 k68_185_1501_s27
  have q_5_28 := allTree_succ_intro k68_185_1501_s28 k68_185_1501_s29
  have q_5_30 := allTree_succ_intro k68_185_1501_s30 k68_185_1501_s31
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
  exact allTree_succ_intro q_8_0 q_8_2

private def mac_453p_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 1641672, 6427))) (((4, 84221467362, 987722333)))) (cond (Nat.ble r 6) (((5, 38152324714986, 745493041133))) (((4, 84221467362, 2303663437))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 76304649429972, 2683246242491))) (((2, 1641672, 70555)))) (cond (Nat.ble r 14) (((3, 371838708, 18885655))) (((2, 820836, 48103)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 371838708, 24695635))) (((3, 185919354, 13800419)))) (cond (Nat.ble r 22) (((7, 7829200402437562074, 642306906630132587))) (((4, 84221467362, 7567505147))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 38152324714986, 3726143415989))) (((3, 371838708, 39220627)))) (cond (Nat.ble r 30) (((5, 38152324714986, 4322273483191))) (((5, 38152324714986, 4620339991817))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 410418, 52909))) (((2, 820836, 112231)))) (cond (Nat.ble r 38) (((4, 336885869448, 48693453691))) (((3, 185919354, 28325269))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 38152324714986, 6110663710619))) (((2, 410418, 68941)))) (cond (Nat.ble r 46) (((3, 743677416, 130730987))) (((3, 185919354, 34135249)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 743677416, 142350947))) (((2, 410418, 81767)))) (cond (Nat.ble r 54) (((6, 17283003095888658, 3578271428112203))) (((6, 17283003095888658, 3713295550696919))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 84221467362, 18753165575))) (((3, 743677416, 171400931)))) (cond (Nat.ble r 62) (((3, 1487354832, 354421651))) (((4, 84221467362, 20727109451)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 84221467362, 21385086515))) (((3, 185919354, 48660241)))) (cond (Nat.ble r 70) (((4, 84221467362, 22701046843))) (((4, 168442934724, 46718060555))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 336885869448, 96068029139))) (((4, 84221467362, 24674997203)))) (cond (Nat.ble r 78) (((2, 13133376, 3950387))) (((1, 28992, 8947)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 3283344, 1038899))) (((2, 410418, 133069)))) (cond (Nat.ble r 86) (((6, 17283003095888658, 5738646815098285))) (((4, 168442934724, 57245743975))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 84221467362, 29280848995))) (((2, 3283344, 1167155)))) (cond (Nat.ble r 94) (((5, 76304649429972, 27720709323875))) (((4, 84221467362, 31254792871))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 820836, 311027))) (((1, 7248, 2803)))) (cond (Nat.ble r 102) (((6, 17283003095888658, 6818834508591383))) (((3, 371838708, 149610215))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 84221467362, 34544690705))) (((2, 820836, 343091)))) (cond (Nat.ble r 110) (((5, 38152324714986, 16244874956681))) (((3, 371838708, 161230175)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 38152324714986, 16841005049591))) (((1, 906, 407)))) (cond (Nat.ble r 118) (((5, 38152324714986, 17437135103939))) (((5, 38152324714986, 17735201599711))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 185919354, 87877555))) (((5, 38152324714986, 18331334591255)))) (cond (Nat.ble r 126) (((5, 38152324714986, 18629395251311))) (((3, 185919354, 92235047))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 185919354, 93687535))) (((3, 371838708, 190280159)))) (cond (Nat.ble r 134) (((4, 168442934724, 87512827367))) (((3, 743677416, 392180107))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((6, 17283003095888658, 9249256821868541))) (((3, 185919354, 100950031)))) (cond (Nat.ble r 142) (((4, 84221467362, 46388334539))) (((3, 185919354, 103855007)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 84221467362, 47704295009))) (((2, 820836, 471347)))) (cond (Nat.ble r 150) (((6, 34566006191777316, 20118795178140899))) (((3, 1487354832, 877319891))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 168442934724, 100672431671))) (((4, 84221467362, 50994205697)))) (cond (Nat.ble r 158) (((4, 336885869448, 206608704995))) (((4, 168442934724, 104620319423))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((1, 57984, 36467))) (((3, 185919354, 118379999)))) (cond (Nat.ble r 166) (((5, 38152324714986, 24590695987999))) (((2, 6566688, 4283795))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 168442934724, 111200115091))) (((1, 14496, 9683)))) (cond (Nat.ble r 174) (((4, 84221467362, 56916017959))) (((2, 1641672, 1122251)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 84221467362, 58231978429))) (((1, 1812, 1267)))) (cond (Nat.ble r 182) (((5, 76304649429972, 53950432565371))) (((5, 76304649429972, 54546565556915))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 371838708, 268714787))) (((4, 84221467362, 61521889117)))) (cond (Nat.ble r 190) (((4, 84221467362, 62179859669))) (((3, 371838708, 277429771)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 371838708, 280334747))) (((2, 1641672, 1250507)))) (cond (Nat.ble r 198) (((3, 2974709664, 2289157811))) (((5, 38152324714986, 29657803073201))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((5, 38152324714986, 29955866657485))) (((3, 371838708, 294859739)))) (cond (Nat.ble r 206) (((3, 185919354, 148882343))) (((2, 410418, 331865)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 185919354, 151787333))) (((1, 3624, 2987)))) (cond (Nat.ble r 214) (((5, 152609298859944, 126977027488235))) (((5, 38152324714986, 32042323367831))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 743677416, 630389251))) (((3, 185919354, 159049829)))) (cond (Nat.ble r 222) (((6, 17283003095888658, 14920242209802017))) (((3, 743677416, 647819219))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 185919354, 163407293))) (((2, 410418, 363929)))) (cond (Nat.ble r 230) (((5, 76304649429972, 68257554333491))) (((4, 84221467362, 75997447379))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 1487354832, 1353738179))) (((3, 185919354, 170669789)))) (cond (Nat.ble r 238) (((4, 168442934724, 155942769599))) (((4, 84221467362, 78629368319)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 168442934724, 158574690539))) (((0, 256, 243)))) (cond (Nat.ble r 246) (((4, 673771738896, 644826445235))) (((4, 336885869448, 325045156355))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 6566688, 6387187))) (((4, 168442934724, 165154511915)))) (cond (Nat.ble r 254) (((4, 168442934724, 166470453019))) (((2, 3283344, 3270547)))))))))
private lemma check_mac_453p_k68 : checkMacTable 453 true mac_453p_k68 = true := by decide
private lemma hpow_453p_k68 : fastPowR 453 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_453p_k68 : List (ℕ × ℕ) := [(68, 20)]
private lemma ksB_453p_k68_sort : strictSorted (ksB_453p_k68.map Prod.fst) = true := by decide
private lemma ksB_453p_k68_ok : ksB_453p_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 453 true kb.2 kb.1) = true := by decide
private def chk_453p_k68 (j : ℕ) : Bool := checkDRChunk 453 true mac_453p_k68 ksB_453p_k68 16 5 (j * 2 ^ 5)

private lemma dr_453p_k68_c_0 : allTree chk_453p_k68 0 0 = true := by decide
private lemma dr_453p_k68_chunks_ok : allTree chk_453p_k68 0 0 = true := dr_453p_k68_c_0
private lemma dr_453p_k68_empty : SyrOddCycleAny 453 1 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 453) (k_hi := 68) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_453p_k68) (ksB := ksB_453p_k68) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_453p_k68 check_mac_453p_k68 ksB_453p_k68_sort ksB_453p_k68_ok dr_453p_k68_chunks_ok (List.mem_cons_self) c

private def mac_1111p_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 3047096662082, 11913512141))) (((7, 4178576988330902833742, 48982417356448815905)))) (cond (Nat.ble r 6) (((5, 3385324391573102, 66131562752899))) (((3, 5485322524, 150008609))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 2468642, 86797))) (((4, 6094193324164, 261881335081)))) (cond (Nat.ble r 14) (((3, 21941290096, 1114283561))) (((4, 12188386648328, 714206211681)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((1, 35552, 2361))) (((4, 6094193324164, 452324876461)))) (cond (Nat.ble r 22) (((2, 4937284, 405029))) (((4, 3047096662082, 273773323819))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((1, 2222, 217))) (((4, 3047096662082, 321384208921)))) (cond (Nat.ble r 30) (((2, 39498272, 4474553))) (((4, 6094193324164, 737990188601))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 2742661262, 353555891))) (((5, 6770648783146204, 925698486694809)))) (cond (Nat.ble r 38) (((3, 5485322524, 792819877))) (((3, 10970645048, 1671347849))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 2742661262, 439264125))) (((6, 3761095399037716322, 631759740578972319)))) (cond (Nat.ble r 46) (((4, 12188386648328, 2142532849177))) (((4, 6094193324164, 1118877271361)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 9874568, 1890089))) (((6, 3761095399037716322, 749293971798823809)))) (cond (Nat.ble r 54) (((4, 3047096662082, 630854983193))) (((2, 2468642, 530381))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 2742661262, 610680593))) (((4, 3047096662082, 702271291681)))) (cond (Nat.ble r 62) (((4, 6094193324164, 1452153507349))) (((4, 3047096662082, 749882177061)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 3385324391573102, 859567009881927))) (((5, 13541297566292408, 3544059169176169)))) (cond (Nat.ble r 70) (((3, 10970645048, 2956970385))) (((2, 19749136, 5477369))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 2742661262, 782096783))) (((4, 3047096662082, 892714833061)))) (cond (Nat.ble r 78) (((4, 6094193324164, 1833040590109))) (((6, 3761095399037716322, 1160663781111505259)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 4937284, 1562205))) (((4, 3047096662082, 987936603751)))) (cond (Nat.ble r 86) (((2, 2468642, 819675))) (((3, 2742661262, 932085949))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((1, 4444, 1545))) (((3, 2742661262, 974940031)))) (cond (Nat.ble r 94) (((4, 3047096662082, 1106963836435))) (((4, 3047096662082, 1130769259821))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 5485322524, 2078442413))) (((4, 24376773296656, 9427041161049)))) (cond (Nat.ble r 102) (((2, 19749136, 7791721))) (((4, 6094193324164, 2451982061161))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 5485322524, 2249858881))) (((5, 3385324391573102, 1414971728477409)))) (cond (Nat.ble r 110) (((6, 3761095399037716322, 1601417171991680313))) (((4, 3047096662082, 1321212801201)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 3047096662082, 1345018301941))) (((5, 3385324391573102, 1520763115713999)))) (cond (Nat.ble r 118) (((3, 2742661262, 1253491583))) (((3, 2742661262, 1274918607))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((1, 8888, 4201))) (((5, 3385324391573102, 1626554502950867)))) (cond (Nat.ble r 126) (((4, 3047096662082, 1487850919195))) (((3, 2742661262, 1360626771))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 10970645048, 5528215457))) (((6, 7522190798075432644, 3849272567996220041)))) (cond (Nat.ble r 134) (((4, 6094193324164, 3166145379909))) (((4, 3047096662082, 1606878113341))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((1, 17776, 9513))) (((5, 3385324391573102, 1838137277424047)))) (cond (Nat.ble r 142) (((4, 3047096662082, 1678294460575))) (((5, 3385324391573102, 1891032971080949)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 2468642, 1398263))) (((5, 3385324391573102, 1943928664660637)))) (cond (Nat.ble r 150) (((3, 2742661262, 1596324241))) (((3, 5485322524, 3235502529))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((0, 256, 153))) (((3, 5485322524, 3321210693)))) (cond (Nat.ble r 158) (((3, 2742661262, 1682032405))) (((5, 3385324391573102, 2102615745554407))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((2, 19749136, 12420425))) (((6, 3761095399037716322, 2394773208877824561)))) (cond (Nat.ble r 166) (((4, 3047096662082, 1963959772715))) (((4, 3047096662082, 1987765196101))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 9874568, 6518793))) (((5, 6770648783146204, 4522605652741369)))) (cond (Nat.ble r 174) (((5, 3385324391573102, 2287750694645463))) (((5, 3385324391573102, 2314198520027587)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 2742661262, 1896302851))) (((5, 6770648783146204, 4734188427214549)))) (cond (Nat.ble r 182) (((3, 5485322524, 3878313797))) (((1, 142208, 101657))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 4937284, 3567977))) (((3, 10970645048, 8013752017)))) (cond (Nat.ble r 190) (((5, 3385324391573102, 2499333469118921))) (((3, 5485322524, 4092584173)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 6094193324164, 4594472017405))) (((6, 3761095399037716322, 2864910133757539101)))) (cond (Nat.ble r 198) (((4, 3047096662082, 2344846855475))) (((3, 2742661262, 2132000251))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 4937284, 3876557))) (((3, 21941290096, 17398834665)))) (cond (Nat.ble r 206) (((5, 3385324391573102, 2710916243592101))) (((5, 6770648783146204, 5474728137948449)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 2742661262, 2239135509))) (((3, 43882580192, 36168999961)))) (cond (Nat.ble r 214) (((1, 71104, 59161))) (((2, 9874568, 8293129))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 2468642, 2092569))) (((2, 78996544, 67579353)))) (cond (Nat.ble r 222) (((3, 5485322524, 4735395441))) (((3, 10970645048, 9556498977))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 3047096662082, 2678123091463))) (((5, 3385324391573102, 3001842537027231)))) (cond (Nat.ble r 230) (((3, 2742661262, 2453405885))) (((5, 3385324391573102, 3054738230761487))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 3047096662082, 2773344939437))) (((4, 12188386648328, 11188600987449)))) (cond (Nat.ble r 238) (((5, 6770648783146204, 6268163585077477))) (((3, 21941290096, 20484328585)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 5485322524, 5163936333))) (((4, 12188386648328, 11569488070209)))) (cond (Nat.ble r 246) (((2, 9874568, 9450305))) (((2, 4937284, 4763725))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 2468642, 2401149))) (((4, 6094193324164, 5975187576485)))) (cond (Nat.ble r 254) (((3, 10970645048, 10842121513))) (((2, 39498272, 39344121)))))))))
private lemma check_mac_1111p_k68 : checkMacTable 1111 true mac_1111p_k68 = true := by decide
private lemma hpow_1111p_k68 : fastPowR 1111 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1111p_k68 : List (ℕ × ℕ) := [(68, 329)]
private lemma ksB_1111p_k68_sort : strictSorted (ksB_1111p_k68.map Prod.fst) = true := by decide
private lemma ksB_1111p_k68_ok : ksB_1111p_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin4096 1111 true kb.2 kb.1) = true := by decide
private def chk_1111p_k68 (j : ℕ) : Bool := checkDRChunk 1111 true mac_1111p_k68 ksB_1111p_k68 16 5 (j * 2 ^ 5)

private lemma dr_1111p_k68_b2_0 : allTree chk_1111p_k68 2 0 = true := by decide
private lemma dr_1111p_k68_b1_4 : allTree chk_1111p_k68 1 4 = true := by decide
private lemma dr_1111p_k68_emp_d1_6 : allTree chk_1111p_k68 1 6 = true := by decide
private lemma dr_1111p_k68_chunks_ok : allTree chk_1111p_k68 3 0 = true := by
  have n_d2_4 : allTree chk_1111p_k68 2 4 = true := allTree_succ_intro dr_1111p_k68_b1_4 dr_1111p_k68_emp_d1_6
  have n_d3_0 : allTree chk_1111p_k68 3 0 = true := allTree_succ_intro dr_1111p_k68_b2_0 n_d2_4
  exact n_d3_0
private lemma dr_1111p_k68_empty : SyrOddCycleAny 1111 1 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 1111) (k_hi := 68) (dOdd := 5) (dChunks := 3)
    (b := 1) (macT := mac_1111p_k68) (ksB := ksB_1111p_k68) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_1111p_k68 check_mac_1111p_k68 ksB_1111p_k68_sort ksB_1111p_k68_ok dr_1111p_k68_chunks_ok (List.mem_cons_self) c

private def mac_327m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((6, 2445211961606178, 9522218558773))) (((3, 559452528, 6549319)))) (cond (Nat.ble r 6) (((5, 7477712420814, 145959194347))) (((2, 213858, 5845))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 69931566, 2457691))) (((4, 45735244164, 1964633167)))) (cond (Nat.ble r 14) (((6, 4890423923212356, 248283060716935))) (((4, 22867622082, 1339619837)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 22867622082, 1518278167))) (((3, 279726264, 20757551)))) (cond (Nat.ble r 22) (((5, 7477712420814, 613316220607))) (((2, 213858, 19211))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((1, 41856, 4087))) (((3, 69931566, 7374749)))) (cond (Nat.ble r 30) (((5, 7477712420814, 846994733819))) (((3, 139863132, 16934839))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 45735244164, 5895009095))) (((5, 14955424841628, 2044506137959)))) (cond (Nat.ble r 38) (((5, 7477712420814, 1080673246949))) (((4, 22867622082, 3483452683))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 22867622082, 3662117717))) (((2, 1710864, 287351)))) (cond (Nat.ble r 46) (((4, 182940976656, 32155394743))) (((4, 22867622082, 4198072597)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 45735244164, 8753461855))) (((3, 139863132, 27861667)))) (cond (Nat.ble r 54) (((3, 69931566, 14477179))) (((2, 213858, 45943))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 139863132, 31139719))) (((2, 213858, 49285)))) (cond (Nat.ble r 62) (((4, 22867622082, 5448650723))) (((3, 69931566, 17208865)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 91470488328, 23223829231))) (((5, 7477712420814, 1956967121581)))) (cond (Nat.ble r 70) (((4, 22867622082, 6163263913))) (((2, 427716, 118619))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 22867622082, 6520570477))) (((3, 279726264, 81947671)))) (cond (Nat.ble r 78) (((5, 29910849683256, 8996263250887))) (((4, 45735244164, 14113050715)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 3421728, 1082615))) (((5, 7477712420814, 2424324147841)))) (cond (Nat.ble r 86) (((4, 22867622082, 7592490293))) (((2, 427716, 145351))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 69931566, 24311305))) (((4, 22867622082, 8128448443)))) (cond (Nat.ble r 94) (((6, 2445211961606178, 888270268360357))) (((3, 69931566, 25950311))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 559452528, 211973335))) (((5, 7477712420814, 2891681174183)))) (cond (Nat.ble r 102) (((6, 2445211961606178, 964683142153867))) (((2, 855432, 344167))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 45735244164, 18758046475))) (((3, 139863132, 58456727)))) (cond (Nat.ble r 110) (((5, 14955424841628, 6367559730647))) (((2, 1710864, 741799)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 279726264, 123469559))) (((3, 69931566, 31413725)))) (cond (Nat.ble r 118) (((4, 22867622082, 10450943053))) (((0, 256, 119))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 69931566, 33052751))) (((2, 427716, 205499)))) (cond (Nat.ble r 126) (((4, 45735244164, 22331112487))) (((2, 213858, 106091))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 14955424841628, 7535952289675))) (((4, 22867622082, 11701514455)))) (cond (Nat.ble r 134) (((4, 45735244164, 23760338867))) (((1, 5232, 2759))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 1710864, 915559))) (((5, 7477712420814, 4060073733211)))) (cond (Nat.ble r 142) (((7, 799584311445220206, 440386436149828975))) (((3, 279726264, 156249919)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 139863132, 79217671))) (((4, 22867622082, 13130740835)))) (cond (Nat.ble r 150) (((4, 45735244164, 26618791627))) (((1, 2616, 1543))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 213858, 127811))) (((2, 855432, 517927)))) (cond (Nat.ble r 158) (((4, 91470488328, 56096036015))) (((4, 22867622082, 14202657217))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 7477712420814, 4702690197439))) (((6, 2445211961606178, 1556882734359385)))) (cond (Nat.ble r 166) (((4, 91470488328, 58954488775))) (((3, 139863132, 91237087))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 279726264, 184659679))) (((3, 69931566, 46711255)))) (cond (Nat.ble r 174) (((5, 7477712420814, 5053207970527))) (((3, 139863132, 95607851)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 7477712420814, 5170047223699))) (((4, 22867622082, 15989193595)))) (cond (Nat.ble r 182) (((2, 6843456, 4838455))) (((1, 1308, 935))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 22867622082, 16525155097))) (((1, 20928, 15287)))) (cond (Nat.ble r 190) (((3, 1118905056, 826053175))) (((2, 427716, 319111)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 7477712420814, 5637404250041))) (((4, 45735244164, 34836839951)))) (cond (Nat.ble r 198) (((3, 559452528, 430509479))) (((3, 69931566, 54359989))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 139863132, 109812731))) (((4, 22867622082, 18133033145)))) (cond (Nat.ble r 206) (((6, 2445211961606178, 1958050501563101))) (((5, 7477712420814, 6046340002309)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 69931566, 57091727))) (((4, 45735244164, 37695292711)))) (cond (Nat.ble r 214) (((3, 279726264, 232737631))) (((3, 69931566, 58730671))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 427716, 362551))) (((3, 139863132, 119646847)))) (cond (Nat.ble r 222) (((5, 14955424841628, 12910558098859))) (((2, 855432, 745151))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 22867622082, 20098221109))) (((4, 91470488328, 81107490943)))) (cond (Nat.ble r 230) (((5, 14955424841628, 13377915125119))) (((3, 69931566, 63101435))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 7477712420814, 6805796809069))) (((4, 22867622082, 20991485905)))) (cond (Nat.ble r 238) (((6, 2445211961606178, 2263701996763873))) (((3, 69931566, 65286817)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 22867622082, 21527447489))) (((2, 3421728, 3247927)))) (cond (Nat.ble r 246) (((3, 139863132, 133851707))) (((1, 654, 631))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 855432, 832031))) (((3, 69931566, 68564869)))) (cond (Nat.ble r 254) (((5, 7477712420814, 7389993102031))) (((1, 10464, 10423)))))))))
private lemma check_mac_327m_k68 : checkMacTable 327 false mac_327m_k68 = true := by decide
private lemma hpow_327m_k68 : fastPowR 327 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_327m_k68 : List (ℕ × ℕ) := [(68, 22)]
private lemma ksB_327m_k68_sort : strictSorted (ksB_327m_k68.map Prod.fst) = true := by decide
private lemma ksB_327m_k68_ok : ksB_327m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 327 false kb.2 kb.1) = true := by decide
private def chk_327m_k68 (j : ℕ) : Bool := checkDRChunk 327 false mac_327m_k68 ksB_327m_k68 16 5 (j * 2 ^ 5)

private lemma dr_327m_k68_c_0 : allTree chk_327m_k68 0 0 = true := by decide
private lemma dr_327m_k68_chunks_ok : allTree chk_327m_k68 0 0 = true := dr_327m_k68_c_0
private lemma dr_327m_k68_empty : SyrOddCycleAny 327 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 327) (k_hi := 68) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_327m_k68) (ksB := ksB_327m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_327m_k68 check_mac_327m_k68 ksB_327m_k68_sort ksB_327m_k68_ok dr_327m_k68_chunks_ok (List.mem_cons_self) c

private def mac_381m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 16056647531802, 62554919149))) (((4, 42143431842, 493433981)))) (cond (Nat.ble r 6) (((2, 1161288, 22669))) (((3, 110612682, 3023425))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 110612682, 3887581))) (((3, 884901456, 38013989)))) (cond (Nat.ble r 14) (((4, 42143431842, 2139654947))) (((4, 84286863684, 4937814673)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 32113295063604, 2132190779869))) (((5, 32113295063604, 2383077634997)))) (cond (Nat.ble r 22) (((1, 1524, 125))) (((2, 2322576, 208645))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 42143431842, 4115132803))) (((3, 442450728, 46660165)))) (cond (Nat.ble r 30) (((2, 290322, 32885))) (((6, 6117582709616562, 740737977242761))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 4645152, 598741))) (((4, 168573727368, 23045451845)))) (cond (Nat.ble r 38) (((3, 110612682, 15985807))) (((3, 221225364, 33700021))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 42143431842, 6749097341))) (((5, 16056647531802, 2696849523581)))) (cond (Nat.ble r 46) (((4, 42143431842, 7407583927))) (((3, 110612682, 20306657)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 884901456, 169366501))) (((6, 12235165419233124, 2437348256337997)))) (cond (Nat.ble r 54) (((2, 580644, 120205))) (((3, 442450728, 95053213))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 290322, 64639))) (((3, 221225364, 50983253)))) (cond (Nat.ble r 62) (((2, 1161288, 276701))) (((4, 42143431842, 10370800807)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 442450728, 112336421))) (((5, 16056647531802, 4202160229711)))) (cond (Nat.ble r 70) (((3, 221225364, 59624785))) (((1, 48768, 13525))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 42143431842, 12017026321))) (((4, 84286863684, 24692548373)))) (cond (Nat.ble r 78) (((5, 16056647531802, 4829370417757))) (((4, 42143431842, 13004765297)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 16056647531802, 5080257272885))) (((5, 16056647531802, 5205700700449)))) (cond (Nat.ble r 86) (((1, 762, 253))) (((3, 221225364, 75179777))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 1161288, 403717))) (((4, 84286863684, 29960477353)))) (cond (Nat.ble r 94) (((3, 110612682, 40182355))) (((4, 168573727368, 62554919149))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 221225364, 83821381))) (((5, 32113295063604, 12418482342373)))) (cond (Nat.ble r 102) (((1, 6096, 2405))) (((3, 110612682, 44503181))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 16056647531802, 6585567969871))) (((6, 6117582709616562, 2556895345888501)))) (cond (Nat.ble r 110) (((2, 2322576, 988885))) (((4, 42143431842, 18272694277)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 84286863684, 37203875141))) (((6, 6117582709616562, 2748069805573139)))) (cond (Nat.ble r 118) (((2, 290322, 132683))) (((4, 84286863684, 39179352997))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 110612682, 52280629))) (((3, 110612682, 53144797)))) (cond (Nat.ble r 126) (((3, 221225364, 108017881))) (((5, 16056647531802, 7965436990417))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 84286863684, 42471804121))) (((3, 1769802912, 905623093)))) (cond (Nat.ble r 134) (((3, 110612682, 57465563))) (((2, 580644, 306193))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 2322576, 1242917))) (((4, 42143431842, 22882132147)))) (cond (Nat.ble r 142) (((3, 442450728, 243688933))) (((5, 16056647531802, 8968977461107)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((6, 6117582709616562, 3464973698373325))) (((6, 6117582709616562, 3512767644275209)))) (cond (Nat.ble r 150) (((2, 290322, 168973))) (((3, 110612682, 65243059))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 221225364, 132214429))) (((4, 42143431842, 25516096637)))) (cond (Nat.ble r 158) (((1, 12192, 7477))) (((5, 32113295063604, 19945035863785))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 110612682, 69563861))) (((5, 16056647531802, 10223403054137)))) (cond (Nat.ble r 166) (((2, 580644, 374237))) (((4, 42143431842, 27491569921))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 442450728, 292082029))) (((4, 168573727368, 112600244509)))) (cond (Nat.ble r 174) (((3, 221225364, 149497637))) (((2, 4645152, 3175349)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 42143431842, 29137795531))) (((7, 2330799012363910122, 1629714349014343489)))) (cond (Nat.ble r 182) (((3, 110612682, 78205393))) (((4, 42143431842, 30125534459))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((1, 24384, 17621))) (((4, 42143431842, 30784025617)))) (cond (Nat.ble r 190) (((3, 110612682, 81662111))) (((3, 884901456, 660210325)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 42143431842, 31771760021))) (((4, 84286863684, 64202015725)))) (cond (Nat.ble r 198) (((4, 42143431842, 32430237463))) (((2, 290322, 225677))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 221225364, 173694185))) (((5, 16056647531802, 12732254230957)))) (cond (Nat.ble r 206) (((4, 84286863684, 67494457657))) (((3, 442450728, 357758333)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 168573727368, 137622898045))) (((4, 337147454736, 277879778821)))) (cond (Nat.ble r 214) (((0, 256, 213))) (((4, 42143431842, 35393463439))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 110612682, 93760385))) (((5, 16056647531802, 13735794701647)))) (cond (Nat.ble r 222) (((2, 580644, 501253))) (((5, 16056647531802, 13986679814843))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 42143431842, 37039689001))) (((6, 6117582709616562, 5424512241030337)))) (cond (Nat.ble r 230) (((2, 290322, 259699))) (((2, 1161288, 1047869))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 84286863684, 76713342445))) (((5, 32113295063604, 29478670344865)))) (cond (Nat.ble r 238) (((3, 110612682, 102401989))) (((3, 221225364, 206532337)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 16056647531802, 15115661980261))) (((5, 64226590127208, 60964421631301)))) (cond (Nat.ble r 246) (((1, 3048, 2917))) (((5, 16056647531802, 15491990511829))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 580644, 564761))) (((2, 9290304, 9108757)))) (cond (Nat.ble r 254) (((4, 42143431842, 41649122251))) (((4, 84286863684, 83956749377)))))))))
private lemma check_mac_381m_k68 : checkMacTable 381 false mac_381m_k68 = true := by decide
private lemma hpow_381m_k68 : fastPowR 381 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_381m_k68 : List (ℕ × ℕ) := [(68, 33)]
private lemma ksB_381m_k68_sort : strictSorted (ksB_381m_k68.map Prod.fst) = true := by decide
private lemma ksB_381m_k68_ok : ksB_381m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 381 false kb.2 kb.1) = true := by decide
private def chk_381m_k68 (j : ℕ) : Bool := checkDRChunk 381 false mac_381m_k68 ksB_381m_k68 16 5 (j * 2 ^ 5)

private lemma dr_381m_k68_c_0 : allTree chk_381m_k68 0 0 = true := by decide
private lemma dr_381m_k68_chunks_ok : allTree chk_381m_k68 0 0 = true := dr_381m_k68_c_0
private lemma dr_381m_k68_empty : SyrOddCycleAny 381 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 381) (k_hi := 68) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_381m_k68) (ksB := ksB_381m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_381m_k68 check_mac_381m_k68 ksB_381m_k68_sort ksB_381m_k68_ok dr_381m_k68_chunks_ok (List.mem_cons_self) c

private def mac_405m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 132860250, 517691))) (((4, 53808401250, 630045641)))) (cond (Nat.ble r 6) (((1, 12960, 253))) (((3, 1062882000, 29052877))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 5248800, 184477))) (((5, 21792402506250, 936181063001)))) (cond (Nat.ble r 14) (((3, 132860250, 6745477))) (((2, 656100, 38437)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 21792402506250, 1446939443317))) (((4, 215233605000, 15972282877)))) (cond (Nat.ble r 22) (((4, 53808401250, 4413441127))) (((3, 531441000, 47741501))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 1062882000, 103786717))) (((6, 17651846030062500, 1861547037909817)))) (cond (Nat.ble r 30) (((2, 656100, 74317))) (((2, 2624400, 317773))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 656100, 84569))) (((4, 53808401250, 7356095797)))) (cond (Nat.ble r 38) (((3, 132860250, 19201151))) (((5, 21792402506250, 3319725081971))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 531441000, 85108421))) (((4, 107616802500, 18075216673)))) (cond (Nat.ble r 46) (((3, 265720500, 46706017))) (((4, 53808401250, 9878364517)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 2624400, 502301))) (((5, 21792402506250, 4341243954577)))) (cond (Nat.ble r 54) (((5, 21792402506250, 4511493969817))) (((3, 265720500, 57085813))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 21792402506250, 4852002345221))) (((5, 21792402506250, 5022256532923)))) (cond (Nat.ble r 62) (((1, 810, 193))) (((3, 531441000, 130779157)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 53808401250, 13661765167))) (((5, 21792402506250, 5703269111167)))) (cond (Nat.ble r 70) (((2, 656100, 176833))) (((4, 107616802500, 29845804421))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 265720500, 75769273))) (((6, 8825923015031250, 2585634084273217)))) (cond (Nat.ble r 78) (((1, 6480, 1949))) (((2, 328050, 101231)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 531441000, 168146077))) (((5, 43584805012500, 14130588535717)))) (cond (Nat.ble r 86) (((2, 2624400, 871357))) (((4, 107616802500, 36571854577))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 107616802500, 37412605721))) (((6, 8825923015031250, 3137254272712721)))) (cond (Nat.ble r 94) (((2, 328050, 119171))) (((3, 265720500, 98604641))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 328050, 124297))) (((2, 10497600, 4059517)))) (cond (Nat.ble r 102) (((4, 53808401250, 21228566467))) (((6, 8825923015031250, 3550969411956067))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 107616802500, 44138655877))) (((4, 53808401250, 22489708649)))) (cond (Nat.ble r 110) (((3, 132860250, 56568071))) (((2, 1312200, 568949)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 265720500, 117288101))) (((3, 1062882000, 477456221)))) (cond (Nat.ble r 118) (((3, 531441000, 242879917))) (((3, 132860250, 61757969))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((6, 8825923015031250, 4171541703572317))) (((6, 8825923015031250, 4240494649591627)))) (cond (Nat.ble r 126) (((2, 328050, 160177))) (((4, 107616802500, 53386979917))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 1312200, 661213))) (((3, 531441000, 271943173)))) (cond (Nat.ble r 134) (((2, 328050, 170429))) (((4, 53808401250, 28375002523))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 132860250, 71099699))) (((4, 215233605000, 116863035221)))) (cond (Nat.ble r 142) (((2, 656100, 361361))) (((3, 132860250, 74213617)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 107616802500, 60953781217))) (((5, 21792402506250, 12513394894421)))) (cond (Nat.ble r 150) (((3, 265720500, 154655021))) (((4, 53808401250, 31738027601))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 53808401250, 32158403173))) (((7, 3574498821087656250, 2164212685720566067)))) (cond (Nat.ble r 158) (((3, 132860250, 81479317))) (((3, 132860250, 82517383))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 132860250, 83555347))) (((3, 265720500, 169186649)))) (cond (Nat.ble r 166) (((2, 1312200, 845741))) (((4, 215233605000, 140404210717))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 53808401250, 35521428251))) (((5, 21792402506250, 14556432629407)))) (cond (Nat.ble r 174) (((4, 53808401250, 36362169067))) (((3, 265720500, 181642297)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 132860250, 91859113))) (((4, 107616802500, 75246643001)))) (cond (Nat.ble r 182) (((4, 107616802500, 76087383817))) (((4, 53808401250, 38464077757))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 215233605000, 155537813317))) (((4, 430467210000, 314438672317)))) (cond (Nat.ble r 190) (((0, 256, 189))) (((4, 53808401250, 40145590271)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 265720500, 200325757))) (((4, 107616802500, 81972693157)))) (cond (Nat.ble r 198) (((3, 132860250, 102238807))) (((5, 21792402506250, 16939976648377))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 53808401250, 42247478407))) (((5, 43584805012500, 34560965885377)))) (cond (Nat.ble r 206) (((2, 328050, 262693))) (((1, 51840, 41917)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 53808401250, 43928990921))) (((6, 8825923015031250, 7274405685998317)))) (cond (Nat.ble r 214) (((3, 132860250, 110542573))) (((5, 21792402506250, 18302001804967))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 21792402506250, 18472253911627))) (((5, 87169610025000, 74570032397317)))) (cond (Nat.ble r 222) (((1, 3240, 2797))) (((4, 53808401250, 46871640427))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((1, 25920, 22781))) (((3, 132860250, 117808387)))) (cond (Nat.ble r 230) (((3, 265720500, 237692677))) (((5, 43584805012500, 39328053923317))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 21792402506250, 19834279068217))) (((3, 2125764000, 1951364317)))) (cond (Nat.ble r 238) (((2, 1312200, 1214797))) (((3, 132860250, 124036211)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 53808401250, 50655041077))) (((4, 53808401250, 51075421813)))) (cond (Nat.ble r 246) (((4, 53808401250, 51495792221))) (((2, 5248800, 5064221))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 43584805012500, 42392608449817))) (((5, 43584805012500, 42733116825221)))) (cond (Nat.ble r 254) (((1, 1620, 1601))) (((5, 21792402506250, 21707064686317)))))))))
private lemma check_mac_405m_k68 : checkMacTable 405 false mac_405m_k68 = true := by decide
private lemma hpow_405m_k68 : fastPowR 405 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_405m_k68 : List (ℕ × ℕ) := [(68, 266)]
private lemma ksB_405m_k68_sort : strictSorted (ksB_405m_k68.map Prod.fst) = true := by decide
private lemma ksB_405m_k68_ok : ksB_405m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin4096 405 false kb.2 kb.1) = true := by decide
private def chk_405m_k68 (j : ℕ) : Bool := checkDRChunk 405 false mac_405m_k68 ksB_405m_k68 16 5 (j * 2 ^ 5)

private lemma dr_405m_k68_b2_0 : allTree chk_405m_k68 2 0 = true := by decide
private lemma dr_405m_k68_c_4 : allTree chk_405m_k68 0 4 = true := by decide
private lemma dr_405m_k68_emp_d0_5 : allTree chk_405m_k68 0 5 = true := by decide
private lemma dr_405m_k68_emp_d1_6 : allTree chk_405m_k68 1 6 = true := by decide
private lemma dr_405m_k68_chunks_ok : allTree chk_405m_k68 3 0 = true := by
  have n_d1_4 : allTree chk_405m_k68 1 4 = true := allTree_succ_intro dr_405m_k68_c_4 dr_405m_k68_emp_d0_5
  have n_d2_4 : allTree chk_405m_k68 2 4 = true := allTree_succ_intro n_d1_4 dr_405m_k68_emp_d1_6
  have n_d3_0 : allTree chk_405m_k68 3 0 = true := allTree_succ_intro dr_405m_k68_b2_0 n_d2_4
  exact n_d3_0
private lemma dr_405m_k68_empty : SyrOddCycleAny 405 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 405) (k_hi := 68) (dOdd := 5) (dChunks := 3)
    (b := (-1)) (macT := mac_405m_k68) (ksB := ksB_405m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_405m_k68 check_mac_405m_k68 ksB_405m_k68_sort ksB_405m_k68_ok dr_405m_k68_chunks_ok (List.mem_cons_self) c

private def mac_435m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 143224402500, 558178243))) (((2, 756900, 8863)))) (cond (Nat.ble r 6) (((3, 329251500, 6427723))) (((3, 1317006000, 35999947))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 31151307543750, 1094882128567))) (((1, 6960, 299)))) (cond (Nat.ble r 14) (((2, 1513800, 76859))) (((2, 3027600, 177371)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 124605230175000, 8273441957347))) (((4, 71612201250, 5314313111)))) (cond (Nat.ble r 22) (((5, 31151307543750, 2555099663767))) (((3, 658503000, 59156411))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 31151307543750, 3041838849997))) (((2, 378450, 39911)))) (cond (Nat.ble r 30) (((3, 329251500, 37295051))) (((3, 164625750, 19933657))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 31151307543750, 4015317210821))) (((3, 164625750, 22505921)))) (cond (Nat.ble r 38) (((5, 31151307543750, 4502056385197))) (((6, 13550818781531250, 2064259739844847))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 286448805000, 45873982267))) (((4, 71612201250, 12027945097)))) (cond (Nat.ble r 46) (((2, 378450, 66521))) (((3, 658503000, 120891067)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 62302615087500, 11924547864611))) (((4, 71612201250, 14265838267)))) (cond (Nat.ble r 54) (((4, 286448805000, 59301269947))) (((3, 329251500, 70734643))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 164625750, 36653467))) (((2, 378450, 87217)))) (cond (Nat.ble r 62) (((5, 31151307543750, 7422491455597))) (((2, 1513800, 372523)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 2634012000, 668768347))) (((1, 13920, 3643)))) (cond (Nat.ble r 70) (((3, 164625750, 44370299))) (((5, 31151307543750, 8639338132267))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 71612201250, 20420020723))) (((3, 164625750, 48228667)))) (cond (Nat.ble r 78) (((3, 329251500, 99029707))) (((3, 329251500, 101601971)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((7, 5894606169966093750, 1865037056086269847))) (((4, 143224402500, 46434726847)))) (cond (Nat.ble r 86) (((4, 71612201250, 23776842643))) (((5, 31151307543750, 10586294853697))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 71612201250, 24895783301))) (((2, 756900, 269047)))) (cond (Nat.ble r 94) (((3, 164625750, 59803963))) (((2, 378450, 140437))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((6, 13550818781531250, 5134367682089947))) (((4, 71612201250, 27693125947)))) (cond (Nat.ble r 102) (((4, 71612201250, 28252605221))) (((4, 286448805000, 115248290347))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 62302615087500, 25553244914947))) (((2, 1513800, 632707)))) (cond (Nat.ble r 110) (((2, 756900, 322267))) (((5, 31151307543750, 13506729924097)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 31151307543750, 13750100818243))) (((2, 3027600, 1360027)))) (cond (Nat.ble r 118) (((5, 62302615087500, 28473679985347))) (((3, 164625750, 76523759))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 71612201250, 33847308457))) (((0, 256, 123)))) (cond (Nat.ble r 126) (((4, 71612201250, 34966249061))) (((3, 329251500, 163336627))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 31151307543750, 15697057539727))) (((3, 164625750, 84240577)))) (cond (Nat.ble r 134) (((4, 71612201250, 37204130377))) (((4, 71612201250, 37763597743))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 143224402500, 76646142071))) (((2, 378450, 205483)))) (cond (Nat.ble r 142) (((3, 164625750, 90671291))) (((3, 164625750, 91957423)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((6, 13550818781531250, 7675146203627111))) (((3, 658503000, 378118747)))) (cond (Nat.ble r 150) (((4, 143224402500, 83359785911))) (((4, 71612201250, 42239360321))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 143224402500, 85597667227))) (((1, 3480, 2107)))) (cond (Nat.ble r 158) (((4, 71612201250, 43917774217))) (((2, 756900, 470099))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 286448805000, 180146859611))) (((2, 1513800, 963851)))) (cond (Nat.ble r 166) (((4, 143224402500, 92311311067))) (((5, 62302615087500, 40642156922347))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 31151307543750, 20564449343411))) (((3, 329251500, 219926647)))) (cond (Nat.ble r 174) (((1, 55680, 37627))) (((4, 71612201250, 48953004161)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((6, 13550818781531250, 9368998551318517))) (((3, 329251500, 230215811)))) (cond (Nat.ble r 182) (((5, 31151307543750, 22024666878611))) (((4, 71612201250, 51190885477))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 12110400, 8751547))) (((1, 1740, 1271)))) (cond (Nat.ble r 190) (((4, 143224402500, 105738598747))) (((3, 164625750, 122824751)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 71612201250, 53988240059))) (((2, 378450, 288269)))) (cond (Nat.ble r 198) (((2, 6055200, 4659611))) (((4, 143224402500, 111333296111))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 1317006000, 1034043611))) (((2, 756900, 600191)))) (cond (Nat.ble r 206) (((4, 71612201250, 57345061897))) (((4, 71612201250, 57904529317)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((6, 27101637563062500, 22125701798019847))) (((5, 31151307543750, 25675206861097)))) (cond (Nat.ble r 214) (((3, 1317006000, 1095778267))) (((4, 143224402500, 120284821267))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 658503000, 558178243))) (((3, 164625750, 140830597)))) (cond (Nat.ble r 222) (((2, 3027600, 2613643))) (((1, 27840, 24251))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 62302615087500, 54757595737267))) (((3, 329251500, 291950467)))) (cond (Nat.ble r 230) (((3, 658503000, 589045571))) (((5, 31151307543750, 28108905347111))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((6, 13550818781531250, 12333240159766597))) (((3, 164625750, 151119761)))) (cond (Nat.ble r 238) (((3, 164625750, 152405947))) (((4, 143224402500, 133712108947)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 572897610000, 539324222347))) (((3, 164625750, 156264343)))) (cond (Nat.ble r 246) (((6, 13550818781531250, 12968434787578597))) (((2, 6055200, 5842267))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 329251500, 320245559))) (((1, 870, 853)))) (cond (Nat.ble r 254) (((3, 658503000, 650780227))) (((4, 71612201250, 71331816997)))))))))
private lemma check_mac_435m_k68 : checkMacTable 435 false mac_435m_k68 = true := by decide
private lemma hpow_435m_k68 : fastPowR 435 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_435m_k68 : List (ℕ × ℕ) := [(68, 21)]
private lemma ksB_435m_k68_sort : strictSorted (ksB_435m_k68.map Prod.fst) = true := by decide
private lemma ksB_435m_k68_ok : ksB_435m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 435 false kb.2 kb.1) = true := by decide
private def chk_435m_k68 (j : ℕ) : Bool := checkDRChunk 435 false mac_435m_k68 ksB_435m_k68 16 5 (j * 2 ^ 5)

private lemma dr_435m_k68_c_0 : allTree chk_435m_k68 0 0 = true := by decide
private lemma dr_435m_k68_chunks_ok : allTree chk_435m_k68 0 0 = true := dr_435m_k68_c_0
private lemma dr_435m_k68_empty : SyrOddCycleAny 435 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 435) (k_hi := 68) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_435m_k68) (ksB := ksB_435m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_435m_k68 check_mac_435m_k68 ksB_435m_k68_sort ksB_435m_k68_ok dr_435m_k68_chunks_ok (List.mem_cons_self) c

private def mac_567m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 117204770855214, 457020805405))) (((2, 10287648, 120487)))) (cond (Nat.ble r 6) (((4, 206710354242, 4035882469))) (((1, 1134, 31))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 729137052, 25628683))) (((2, 1285956, 55247)))) (cond (Nat.ble r 14) (((4, 413420708484, 20991162079))) (((1, 18144, 1063)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 117204770855214, 7782318983927))) (((3, 2916548208, 216442327)))) (cond (Nat.ble r 22) (((4, 413420708484, 33910559219))) (((2, 642978, 57763))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 206710354242, 20185128841))) (((5, 117204770855214, 12360627477103)))) (cond (Nat.ble r 30) (((7, 37680044577471893646, 4268182040633984413))) (((4, 206710354242, 25029887699))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 364568526, 46992641))) (((3, 1458274104, 199363295)))) (cond (Nat.ble r 38) (((4, 413420708484, 59749353499))) (((2, 642978, 97949))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 364568526, 58385407))) (((2, 2571912, 431983)))) (cond (Nat.ble r 46) (((4, 826841416968, 145337501279))) (((3, 729137052, 133859911)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 206710354242, 39564224587))) (((5, 234409541710428, 46697149529887)))) (cond (Nat.ble r 54) (((4, 826841416968, 171176295559))) (((4, 206710354242, 44408963245))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 413420708484, 92047846243))) (((3, 364568526, 84019123)))) (cond (Nat.ble r 62) (((5, 117204770855214, 27926888984749))) (((4, 206710354242, 50868681979)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 206710354242, 52483621727))) (((3, 729137052, 190823779)))) (cond (Nat.ble r 70) (((2, 20575296, 5545543))) (((2, 642978, 178321))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 364568526, 103956473))) (((1, 36288, 10631)))) (cond (Nat.ble r 78) (((3, 5833096416, 1754445703))) (((3, 364568526, 112501021)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((6, 66455105074906338, 21026351132613193))) (((5, 117204770855214, 37999171121845)))) (cond (Nat.ble r 86) (((3, 2916548208, 968364983))) (((2, 1285956, 437015))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 5143824, 1788247))) (((4, 206710354242, 73477637021)))) (cond (Nat.ble r 94) (((6, 66455105074906338, 24141434188715975))) (((4, 413420708484, 153414952519))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 206710354242, 78322416007))) (((5, 117204770855214, 45324469300225)))) (cond (Nat.ble r 102) (((3, 1458274104, 575324623))) (((2, 1285956, 517387))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 642978, 263717))) (((3, 729137052, 304751443)))) (cond (Nat.ble r 110) (((5, 234409541710428, 99805567040203))) (((3, 364568526, 158072087)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 413420708484, 182483626295))) (((5, 117204770855214, 52649767478747)))) (cond (Nat.ble r 118) (((5, 234409541710428, 107130865218583))) (((2, 2571912, 1195519))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 1458274104, 689252287))) (((4, 206710354242, 99316431301)))) (cond (Nat.ble r 126) (((6, 66455105074906338, 32448322323079267))) (((2, 5143824, 2551783))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 413420708484, 208322420575))) (((3, 364568526, 186554021)))) (cond (Nat.ble r 134) (((3, 729137052, 378804443))) (((0, 256, 135))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 206710354242, 110620908751))) (((3, 364568526, 197946787)))) (cond (Nat.ble r 142) (((5, 117204770855214, 64553379877003))) (((2, 642978, 359159)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 826841416968, 468322429711))) (((4, 206710354242, 118695527047)))) (cond (Nat.ble r 150) (((5, 117204770855214, 68216028966193))) (((1, 9072, 5351))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 729137052, 435768275))) (((4, 413420708484, 250310451163)))) (cond (Nat.ble r 158) (((6, 132910210149812676, 81510420914885119))) (((3, 1458274104, 905714743))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((2, 10287648, 6469895))) (((4, 206710354242, 131614924187)))) (cond (Nat.ble r 166) (((5, 117204770855214, 75541327144573))) (((1, 4536, 2959))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 1285956, 848923))) (((3, 364568526, 243517853)))) (cond (Nat.ble r 174) (((5, 117204770855214, 79203976233905))) (((4, 206710354242, 141304461889)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 2916548208, 2016499495))) (((6, 66455105074906338, 46466194429176133)))) (cond (Nat.ble r 182) (((5, 117204770855214, 82866625323095))) (((3, 729137052, 521213899))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 117204770855214, 84697949837497))) (((2, 5143824, 3757367)))) (cond (Nat.ble r 190) (((4, 1653682833936, 1220871596647))) (((3, 729137052, 543999503)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 1458274104, 1099391879))) (((4, 206710354242, 157453718467)))) (cond (Nat.ble r 198) (((3, 364568526, 280544353))) (((1, 2268, 1763))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 2571912, 2019335))) (((2, 642978, 509857)))) (cond (Nat.ble r 206) (((4, 206710354242, 165528346721))) (((2, 1285956, 1039807)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((5, 234409541710428, 191371794250675))) (((4, 413420708484, 340746231215)))) (cond (Nat.ble r 214) (((4, 206710354242, 171988045291))) (((3, 364568526, 306178015))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 364568526, 309026269))) (((3, 1458274104, 1247497807)))) (cond (Nat.ble r 222) (((5, 468819083420856, 404719483077031))) (((5, 117204770855214, 102095524466743))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 729137052, 640838071))) (((4, 413420708484, 366585025495)))) (cond (Nat.ble r 230) (((4, 206710354242, 184907442431))) (((3, 364568526, 328963477))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((1, 72576, 66055))) (((4, 206710354242, 189752211211)))) (cond (Nat.ble r 238) (((6, 66455105074906338, 61522430793350719))) (((2, 2571912, 2401103)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 117204770855214, 110336493482239))) (((4, 826841416968, 784847639551)))) (cond (Nat.ble r 246) (((6, 66455105074906338, 63599152826921449))) (((3, 364568526, 351749081))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 206710354242, 201056688803))) (((3, 729137052, 714891035)))) (cond (Nat.ble r 254) (((5, 234409541710428, 231660934252319))) (((3, 364568526, 363141883)))))))))
private lemma check_mac_567m_k68 : checkMacTable 567 false mac_567m_k68 = true := by decide
private lemma hpow_567m_k68 : fastPowR 567 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_567m_k68 : List (ℕ × ℕ) := [(68, 18)]
private lemma ksB_567m_k68_sort : strictSorted (ksB_567m_k68.map Prod.fst) = true := by decide
private lemma ksB_567m_k68_ok : ksB_567m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 567 false kb.2 kb.1) = true := by decide
private def chk_567m_k68 (j : ℕ) : Bool := checkDRChunk 567 false mac_567m_k68 ksB_567m_k68 16 5 (j * 2 ^ 5)

private lemma dr_567m_k68_c_0 : allTree chk_567m_k68 0 0 = true := by decide
private lemma dr_567m_k68_chunks_ok : allTree chk_567m_k68 0 0 = true := dr_567m_k68_c_0
private lemma dr_567m_k68_empty : SyrOddCycleAny 567 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 567) (k_hi := 68) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_567m_k68) (ksB := ksB_567m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_567m_k68 check_mac_567m_k68 ksB_567m_k68_sort ksB_567m_k68_ok dr_567m_k68_chunks_ok (List.mem_cons_self) c

private def mac_739m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 881621521470796, 3439161294747))) (((3, 1614333676, 18909347)))) (cond (Nat.ble r 6) (((5, 881621521470796, 17214497533503))) (((4, 596496293282, 16307275411))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 807166838, 28372681))) (((1, 2956, 127)))) (cond (Nat.ble r 14) (((3, 3228667352, 163938651))) (((2, 4368968, 255971)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 12914669408, 857546315))) (((2, 1092242, 81059)))) (cond (Nat.ble r 22) (((4, 596496293282, 48928174983))) (((4, 1192992586564, 107176587483))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 596496293282, 58248429589))) (((2, 2184484, 230383)))) (cond (Nat.ble r 30) (((2, 4368968, 494899))) (((3, 1614333676, 195477139))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((7, 240736013463576291158, 31031100785671299403))) (((5, 440810760735398, 60264740838233)))) (cond (Nat.ble r 38) (((4, 1192992586564, 172418386627))) (((4, 1192992586564, 181738624143))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 596496293282, 95529447919))) (((3, 807166838, 135574353)))) (cond (Nat.ble r 46) (((3, 1614333676, 283761035))) (((2, 1092242, 200523)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((6, 325759152183459122, 62350611132807509))) (((3, 1614333676, 321596911)))) (cond (Nat.ble r 54) (((4, 1192992586564, 246980423287))) (((5, 440810760735398, 94703094166893))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 881621521470796, 196293869116391))) (((3, 807166838, 186022373)))) (cond (Nat.ble r 62) (((2, 1092242, 260255))) (((5, 440810760735398, 108478430405649)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 440810760735398, 111922270831223))) (((3, 807166838, 211246383)))) (cond (Nat.ble r 70) (((5, 440810760735398, 118809938950601))) (((2, 17475872, 4846731))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 596496293282, 170091484579))) (((1, 1478, 433)))) (cond (Nat.ble r 78) (((5, 440810760735398, 132585275189357))) (((3, 1614333676, 498164703)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 440810760735398, 139472943377185))) (((2, 2184484, 708239)))) (cond (Nat.ble r 86) (((2, 17475872, 5802443))) (((3, 6457334704, 2194450523))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 1192992586564, 414745005819))) (((1, 11824, 4203)))) (cond (Nat.ble r 94) (((3, 1614333676, 586448599))) (((3, 807166838, 299530279))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((6, 325759152183459122, 123430452167206187))) (((4, 596496293282, 230673113697)))) (cond (Nat.ble r 102) (((3, 6457334704, 2547586107))) (((3, 3228667352, 1299016971))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 1192992586564, 489307042479))) (((2, 1092242, 456517)))) (cond (Nat.ble r 110) (((3, 807166838, 343672227))) (((2, 2184484, 947167)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 2385985173128, 1053176121619))) (((3, 807166838, 362590165)))) (cond (Nat.ble r 118) (((3, 3228667352, 1475584763))) (((6, 325759152183459122, 151425374635198707))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 440810760735398, 208349624742045))) (((4, 596496293282, 286594606967)))) (cond (Nat.ble r 126) (((2, 2184484, 1066631))) (((4, 596496293282, 295914912841))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((6, 325759152183459122, 164150346190138577))) (((4, 596496293282, 305235150357)))) (cond (Nat.ble r 134) (((6, 325759152183459122, 169240332930358919))) (((3, 1614333676, 851300195))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 34951744, 18704459))) (((2, 1092242, 593047)))) (cond (Nat.ble r 142) (((4, 596496293282, 328535812413))) (((3, 807166838, 450874061)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 596496293282, 337856067065))) (((1, 23648, 13579)))) (cond (Nat.ble r 150) (((3, 1614333676, 939584091))) (((5, 440810760735398, 260007129442667))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 6457334704, 3859232219))) (((3, 807166838, 488709937)))) (cond (Nat.ble r 158) (((3, 807166838, 495016009))) (((4, 596496293282, 370476949501))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((6, 651518304366918244, 409740480426141935))) (((4, 1192992586564, 759594374035)))) (cond (Nat.ble r 166) (((5, 440810760735398, 284113974226375))) (((5, 440810760735398, 287557801988537))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 3228667352, 2131407819))) (((2, 2184484, 1459155)))) (cond (Nat.ble r 174) (((4, 596496293282, 403097849073))) (((1, 47296, 32331)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 881621521470796, 609553957305919))) (((4, 596496293282, 417078205255)))) (cond (Nat.ble r 182) (((5, 440810760735398, 311664646772245))) (((4, 2385985173128, 1705593908171))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((6, 325759152183459122, 235410160730236035))) (((2, 4368968, 3191371)))) (cond (Nat.ble r 190) (((1, 94592, 69835))) (((4, 1192992586564, 890077972323)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 4771970346256, 3597592976443))) (((2, 8737936, 6655803)))) (cond (Nat.ble r 198) (((4, 2385985173128, 1836077506459))) (((3, 807166838, 627441807))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 1614333676, 1267495619))) (((0, 256, 203)))) (cond (Nat.ble r 206) (((4, 1192992586564, 955319771467))) (((4, 596496293282, 482320004399)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 1192992586564, 973960280771))) (((3, 807166838, 665277729)))) (cond (Nat.ble r 214) (((3, 807166838, 671583755))) (((4, 596496293282, 500960513703))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 440810760735398, 373653660017819))) (((2, 1092242, 934373)))) (cond (Nat.ble r 222) (((4, 596496293282, 514940903971))) (((2, 8737936, 7611515))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 1763243042941592, 1549715985163387))) (((3, 3228667352, 2862902627)))) (cond (Nat.ble r 230) (((4, 596496293282, 533581413275))) (((4, 596496293282, 538241532033))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 440810760735398, 401204332563689))) (((1, 5912, 5427)))) (cond (Nat.ble r 238) (((2, 8737936, 8089371))) (((3, 807166838, 753561625)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 440810760735398, 414979668836809))) (((2, 4368968, 4147083)))) (cond (Nat.ble r 246) (((4, 596496293282, 570862431605))) (((5, 881621521470796, 850622329436883))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 2385985173128, 2320730744843))) (((3, 1614333676, 1582795003)))) (cond (Nat.ble r 254) (((3, 807166838, 797703573))) (((3, 3228667352, 3216038211)))))))))
private lemma check_mac_739m_k68 : checkMacTable 739 false mac_739m_k68 = true := by decide
private lemma hpow_739m_k68 : fastPowR 739 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_739m_k68 : List (ℕ × ℕ) := [(68, 104)]
private lemma ksB_739m_k68_sort : strictSorted (ksB_739m_k68.map Prod.fst) = true := by decide
private lemma ksB_739m_k68_ok : ksB_739m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin4096 739 false kb.2 kb.1) = true := by decide
private def chk_739m_k68 (j : ℕ) : Bool := checkDRChunk 739 false mac_739m_k68 ksB_739m_k68 16 5 (j * 2 ^ 5)

private lemma dr_739m_k68_b1_0 : allTree chk_739m_k68 1 0 = true := by decide
private lemma dr_739m_k68_chunks_ok : allTree chk_739m_k68 1 0 = true := by
  exact dr_739m_k68_b1_0
private lemma dr_739m_k68_empty : SyrOddCycleAny 739 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 739) (k_hi := 68) (dOdd := 5) (dChunks := 1)
    (b := (-1)) (macT := mac_739m_k68) (ksB := ksB_739m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_739m_k68 check_mac_739m_k68 ksB_739m_k68_sort ksB_739m_k68_ok dr_739m_k68_chunks_ok (List.mem_cons_self) c

private def mac_1463m_k68 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 18324717824644, 71531934435))) (((3, 6262719694, 73374479)))) (cond (Nat.ble r 6) (((3, 12525439388, 244603999))) (((0, 256, 7))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 9162358912322, 322089682953))) (((3, 6262719694, 269084469)))) (cond (Nat.ble r 14) (((5, 13404531088727086, 680663004890445))) (((2, 4280738, 250813)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 36649435649288, 2433653596951))) (((4, 9162358912322, 679994294797)))) (cond (Nat.ble r 22) (((5, 13404531088727086, 1099554601413075))) (((1, 23408, 2103))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 12525439388, 1223153951))) (((4, 18324717824644, 1932636021431)))) (cond (Nat.ble r 30) (((6, 39221657965615453636, 4442973575160409019))) (((3, 25050878776, 3033437599))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 68491808, 8828839))) (((4, 9162358912322, 1252641726817)))) (cond (Nat.ble r 38) (((5, 13404531088727086, 1937337794458335))) (((1, 11704, 1783))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 8561476, 1371151))) (((3, 6262719694, 1051924431)))) (cond (Nat.ble r 46) (((5, 13404531088727086, 2356229390981331))) (((4, 9162358912322, 1682127233671)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 50101757552, 9589655575))) (((6, 19610828982807726818, 3906792331611325579)))) (cond (Nat.ble r 54) (((5, 13404531088727086, 2775120987503961))) (((3, 12525439388, 2690978559))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 13404531088727086, 2984566785564479))) (((2, 34245904, 7892519)))) (cond (Nat.ble r 62) (((4, 73298871298576, 17465550698711))) (((3, 12525439388, 3082398723)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 25050878776, 6360507711))) (((4, 9162358912322, 2397936590857)))) (cond (Nat.ble r 70) (((3, 6262719694, 1687981923))) (((1, 5852, 1623))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((2, 17122952, 4882671))) (((2, 4280738, 1254111)))) (cond (Nat.ble r 78) (((4, 9162358912322, 2755841269359))) (((2, 8561476, 2641995)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 26809062177454172, 8482483150533199))) (((4, 18324717824644, 5941168045755)))) (cond (Nat.ble r 86) (((4, 9162358912322, 3042164985369))) (((3, 6262719694, 2128329241))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 6262719694, 2177256899))) (((3, 25050878776, 8904737495)))) (cond (Nat.ble r 94) (((5, 53618124354908344, 19478315880470639))) (((5, 13404531088727086, 4974301722264913))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 12525439388, 4745933779))) (((4, 18324717824644, 7086462909795)))) (cond (Nat.ble r 102) (((4, 9162358912322, 3614812417389))) (((3, 6262719694, 2519749039))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((1, 187264, 76807))) (((4, 9162358912322, 3829555170633)))) (cond (Nat.ble r 110) (((6, 19610828982807726818, 8349870844707618957))) (((2, 17122952, 7424359)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 13404531088727086, 5916807961357485))) (((4, 36649435649288, 16463515547671)))) (cond (Nat.ble r 118) (((6, 19610828982807726818, 8962709250420226647))) (((3, 6262719694, 2911169203))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 9162358912322, 4330621707277))) (((3, 12525439388, 6018048671)))) (cond (Nat.ble r 126) (((5, 26809062177454172, 13090290712417091))) (((3, 6262719694, 3106879285))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 13404531088727086, 6754591154402745))) (((2, 68491808, 35048359)))) (cond (Nat.ble r 134) (((4, 9162358912322, 4760107281429))) (((1, 2926, 1543))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 12525439388, 6703033683))) (((2, 8561476, 4648591)))) (cond (Nat.ble r 142) (((4, 18324717824644, 10092861994879))) (((1, 46816, 26151)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 13404531088727086, 7592374347448371))) (((3, 50101757552, 28769234455)))) (cond (Nat.ble r 150) (((4, 18324717824644, 10665509426899))) (((2, 4280738, 2524955))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 9162358912322, 5475916571317))) (((5, 13404531088727086, 8115988794040319)))) (cond (Nat.ble r 158) (((7, 28690642801847704334734, 17595356571153691364765))) (((4, 9162358912322, 5690659257995))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 6262719694, 3938646813))) (((3, 25050878776, 15950297151)))) (cond (Nat.ble r 166) (((4, 18324717824644, 11810804290939))) (((2, 4280738, 2792501))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 6262719694, 4134356803))) (((2, 17122952, 11437551)))) (cond (Nat.ble r 174) (((4, 36649435649288, 24766903445919))) (((3, 12525439388, 8562278455)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 9162358912322, 6334887719439))) (((5, 26809062177454172, 18745327167484879)))) (cond (Nat.ble r 182) (((4, 36649435649288, 25912198309959))) (((4, 9162358912322, 6549630272069))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 18324717824644, 13242422870715))) (((3, 6262719694, 4574704259)))) (cond (Nat.ble r 190) (((5, 13404531088727086, 9896278128390317))) (((4, 9162358912322, 6835954122035)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 9162358912322, 6907535151459))) (((3, 12525439388, 9540828499)))) (cond (Nat.ble r 198) (((2, 136983616, 105412807))) (((2, 4280738, 3327593))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 6262719694, 4917196765))) (((1, 93632, 74247)))) (cond (Nat.ble r 206) (((3, 100203515104, 80240828167))) (((3, 6262719694, 5063979189)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((6, 19610828982807726818, 16010350916018898477))) (((5, 13404531088727086, 11048229969833325)))) (cond (Nat.ble r 214) (((3, 50101757552, 41686094007))) (((2, 8561476, 7190279))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 34245904, 29028663))) (((4, 9162358912322, 7838087194957)))) (cond (Nat.ble r 222) (((6, 19610828982807726818, 16929608524685999623))) (((4, 18324717824644, 15962497972151))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 9162358912322, 8052830015499))) (((5, 13404531088727086, 11886013162878585)))) (cond (Nat.ble r 230) (((3, 25050878776, 22408726927))) (((2, 8561476, 7725371))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 4280738, 3896129))) (((3, 12525439388, 11497928403)))) (cond (Nat.ble r 238) (((5, 26809062177454172, 24819255415053291))) (((3, 6262719694, 5846819151)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 18324717824644, 17250954895039))) (((5, 13404531088727086, 12723796355924211)))) (cond (Nat.ble r 246) (((5, 26809062177454172, 25657038608098551))) (((2, 17122952, 16520927))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 25050878776, 24365826831))) (((4, 9162358912322, 8983382058997)))) (cond (Nat.ble r 254) (((6, 19610828982807726818, 19380962147536965475))) (((2, 34245904, 34112039)))))))))
private lemma check_mac_1463m_k68 : checkMacTable 1463 false mac_1463m_k68 = true := by decide
private lemma hpow_1463m_k68 : fastPowR 1463 10 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1463m_k68 : List (ℕ × ℕ) := [(68, 121)]
private lemma ksB_1463m_k68_sort : strictSorted (ksB_1463m_k68.map Prod.fst) = true := by decide
private lemma ksB_1463m_k68_ok : ksB_1463m_k68.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 68 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin4096 1463 false kb.2 kb.1) = true := by decide
private def chk_1463m_k68 (j : ℕ) : Bool := checkDRChunk 1463 false mac_1463m_k68 ksB_1463m_k68 16 5 (j * 2 ^ 5)

private lemma dr_1463m_k68_b1_0 : allTree chk_1463m_k68 1 0 = true := by decide
private lemma dr_1463m_k68_chunks_ok : allTree chk_1463m_k68 1 0 = true := by
  exact dr_1463m_k68_b1_0
private lemma dr_1463m_k68_empty : SyrOddCycleAny 1463 (-1) 68 → False := by
  intro c
  exact checkDRList4096_sound (a := 1463) (k_hi := 68) (dOdd := 5) (dChunks := 1)
    (b := (-1)) (macT := mac_1463m_k68) (ksB := ksB_1463m_k68) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_1463m_k68 check_mac_1463m_k68 ksB_1463m_k68_sort ksB_1463m_k68_ok dr_1463m_k68_chunks_ok (List.mem_cons_self) c

private lemma k68_185_1501_empty :
    ∀ a : ℕ, 185 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 68 → False := by
  have hpow : (1501 : ℕ) ^ 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 453 ∧ b = 1
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_453p_k68_empty c
  by_cases he1 : a = 1111 ∧ b = 1
  · rcases he1 with ⟨rfl, rfl⟩
    exact dr_1111p_k68_empty c
  by_cases he2 : a = 327 ∧ b = (-1)
  · rcases he2 with ⟨rfl, rfl⟩
    exact dr_327m_k68_empty c
  by_cases he3 : a = 381 ∧ b = (-1)
  · rcases he3 with ⟨rfl, rfl⟩
    exact dr_381m_k68_empty c
  by_cases he4 : a = 405 ∧ b = (-1)
  · rcases he4 with ⟨rfl, rfl⟩
    exact dr_405m_k68_empty c
  by_cases he5 : a = 435 ∧ b = (-1)
  · rcases he5 with ⟨rfl, rfl⟩
    exact dr_435m_k68_empty c
  by_cases he6 : a = 567 ∧ b = (-1)
  · rcases he6 with ⟨rfl, rfl⟩
    exact dr_567m_k68_empty c
  by_cases he7 : a = 739 ∧ b = (-1)
  · rcases he7 with ⟨rfl, rfl⟩
    exact dr_739m_k68_empty c
  by_cases he8 : a = 1463 ∧ b = (-1)
  · rcases he8 with ⟨rfl, rfl⟩
    exact dr_1463m_k68_empty c
  have hpa : a ^ 68 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 68) hpow
  let j := (a - 185) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 185 = a := by omega
  have hp := allTree_sound checkK68_185_1501 10 0 k68_185_1501_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK68_185_1501] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 68 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp1
      rcases hp1 with rfl | rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · exact False.elim (he1 ⟨rfl, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hok
      · exact False.elim (he2 ⟨rfl, rfl⟩)
      · exact False.elim (he3 ⟨rfl, rfl⟩)
      · exact False.elim (he4 ⟨rfl, rfl⟩)
      · exact False.elim (he5 ⟨rfl, rfl⟩)
      · exact False.elim (he6 ⟨rfl, rfl⟩)
      · exact False.elim (he7 ⟨rfl, rfl⟩)
      · exact False.elim (he8 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 68` empty across `[3..1,501]` (`1,500` sign-cases, `ZERO` PNT). -/
theorem unbounded_sixtyEight_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 68 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha_cut : a ≤ 183
  · exact unbounded_sixtyEight_odd_step_3_to_183_complete a ha3 ha_cut ha_odd b hb c
  · exact k68_185_1501_empty a (by omega) ha1501 ha_odd b hb c

private def checkK69_3_171 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 171 then checkFixedKSign a true 69 7 [] && checkFixedKSign a false 69 7 [] else true

private lemma k69_3_171_s0 : allTree checkK69_3_171 4 0 = true := by decide
private lemma k69_3_171_s1 : allTree checkK69_3_171 4 16 = true := by decide
private lemma k69_3_171_s2 : allTree checkK69_3_171 4 32 = true := by decide
private lemma k69_3_171_s3 : allTree checkK69_3_171 4 48 = true := by decide
private lemma k69_3_171_s4 : allTree checkK69_3_171 4 64 = true := by decide
private lemma k69_3_171_s5 : allTree checkK69_3_171 4 80 = true := by decide
private lemma k69_3_171_s6 : allTree checkK69_3_171 4 96 = true := by decide
private lemma k69_3_171_s7 : allTree checkK69_3_171 4 112 = true := by decide
private lemma k69_3_171_all_ok : allTree checkK69_3_171 7 0 = true := by
  have q_4_0 := allTree_succ_intro k69_3_171_s0 k69_3_171_s1
  have q_4_2 := allTree_succ_intro k69_3_171_s2 k69_3_171_s3
  have q_4_4 := allTree_succ_intro k69_3_171_s4 k69_3_171_s5
  have q_4_6 := allTree_succ_intro k69_3_171_s6 k69_3_171_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  exact allTree_succ_intro q_5_0 q_5_2

private lemma unbounded_sixtyNine_odd_step_3_to_171_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 171 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 69 → False := by
  have hpow : (171 : ℕ) ^ 69 < (2 ^ 256) ^ 2 := by decide
  apply empty_fixedK_of_range 3 171 69 7 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK69_3_171 7 0 k69_3_171_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK69_3_171] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

private def checkK69_173_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 173
  if a ≤ 1501 then ((a == 173 || a == 241 || a == 283 || a == 353 || a == 423 || a == 699 || a == 1343) || checkFixedKSign4096Fast a true 69) && ((a == 313 || a == 375 || a == 533 || a == 821 || a == 1227 || a == 1485) || checkFixedKSign4096Fast a false 69) else true

private lemma k69_173_1501_s0 : allTree checkK69_173_1501 5 0 = true := by decide
private lemma k69_173_1501_s1 : allTree checkK69_173_1501 5 32 = true := by decide
private lemma k69_173_1501_s2 : allTree checkK69_173_1501 5 64 = true := by decide
private lemma k69_173_1501_s3 : allTree checkK69_173_1501 5 96 = true := by decide
private lemma k69_173_1501_s4 : allTree checkK69_173_1501 5 128 = true := by decide
private lemma k69_173_1501_s5 : allTree checkK69_173_1501 5 160 = true := by decide
private lemma k69_173_1501_s6 : allTree checkK69_173_1501 5 192 = true := by decide
private lemma k69_173_1501_s7 : allTree checkK69_173_1501 5 224 = true := by decide
private lemma k69_173_1501_s8 : allTree checkK69_173_1501 5 256 = true := by decide
private lemma k69_173_1501_s9 : allTree checkK69_173_1501 5 288 = true := by decide
private lemma k69_173_1501_s10 : allTree checkK69_173_1501 5 320 = true := by decide
private lemma k69_173_1501_s11 : allTree checkK69_173_1501 5 352 = true := by decide
private lemma k69_173_1501_s12 : allTree checkK69_173_1501 5 384 = true := by decide
private lemma k69_173_1501_s13 : allTree checkK69_173_1501 5 416 = true := by decide
private lemma k69_173_1501_s14 : allTree checkK69_173_1501 5 448 = true := by decide
private lemma k69_173_1501_s15 : allTree checkK69_173_1501 5 480 = true := by decide
private lemma k69_173_1501_s16 : allTree checkK69_173_1501 5 512 = true := by decide
private lemma k69_173_1501_s17 : allTree checkK69_173_1501 5 544 = true := by decide
private lemma k69_173_1501_s18 : allTree checkK69_173_1501 5 576 = true := by decide
private lemma k69_173_1501_s19 : allTree checkK69_173_1501 5 608 = true := by decide
private lemma k69_173_1501_s20 : allTree checkK69_173_1501 5 640 = true := by decide
private lemma k69_173_1501_s21 : allTree checkK69_173_1501 5 672 = true := by decide
private lemma k69_173_1501_s22 : allTree checkK69_173_1501 5 704 = true := by decide
private lemma k69_173_1501_s23 : allTree checkK69_173_1501 5 736 = true := by decide
private lemma k69_173_1501_s24 : allTree checkK69_173_1501 5 768 = true := by decide
private lemma k69_173_1501_s25 : allTree checkK69_173_1501 5 800 = true := by decide
private lemma k69_173_1501_s26 : allTree checkK69_173_1501 5 832 = true := by decide
private lemma k69_173_1501_s27 : allTree checkK69_173_1501 5 864 = true := by decide
private lemma k69_173_1501_s28 : allTree checkK69_173_1501 5 896 = true := by decide
private lemma k69_173_1501_s29 : allTree checkK69_173_1501 5 928 = true := by decide
private lemma k69_173_1501_s30 : allTree checkK69_173_1501 5 960 = true := by decide
private lemma k69_173_1501_s31 : allTree checkK69_173_1501 5 992 = true := by decide
private lemma k69_173_1501_all_ok : allTree checkK69_173_1501 10 0 = true := by
  have q_5_0 := allTree_succ_intro k69_173_1501_s0 k69_173_1501_s1
  have q_5_2 := allTree_succ_intro k69_173_1501_s2 k69_173_1501_s3
  have q_5_4 := allTree_succ_intro k69_173_1501_s4 k69_173_1501_s5
  have q_5_6 := allTree_succ_intro k69_173_1501_s6 k69_173_1501_s7
  have q_5_8 := allTree_succ_intro k69_173_1501_s8 k69_173_1501_s9
  have q_5_10 := allTree_succ_intro k69_173_1501_s10 k69_173_1501_s11
  have q_5_12 := allTree_succ_intro k69_173_1501_s12 k69_173_1501_s13
  have q_5_14 := allTree_succ_intro k69_173_1501_s14 k69_173_1501_s15
  have q_5_16 := allTree_succ_intro k69_173_1501_s16 k69_173_1501_s17
  have q_5_18 := allTree_succ_intro k69_173_1501_s18 k69_173_1501_s19
  have q_5_20 := allTree_succ_intro k69_173_1501_s20 k69_173_1501_s21
  have q_5_22 := allTree_succ_intro k69_173_1501_s22 k69_173_1501_s23
  have q_5_24 := allTree_succ_intro k69_173_1501_s24 k69_173_1501_s25
  have q_5_26 := allTree_succ_intro k69_173_1501_s26 k69_173_1501_s27
  have q_5_28 := allTree_succ_intro k69_173_1501_s28 k69_173_1501_s29
  have q_5_30 := allTree_succ_intro k69_173_1501_s30 k69_173_1501_s31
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
  exact allTree_succ_intro q_8_0 q_8_2

private def mac_173p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 20710868, 81375))) (((3, 20710868, 243195)))) (cond (Nat.ble r 6) (((4, 7165960328, 140123859))) (((4, 1791490082, 49027465))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 10355434, 364295))) (((2, 119716, 5147)))) (cond (Nat.ble r 14) (((5, 309927784186, 15745600147))) (((3, 10355434, 607003)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 309927784186, 20588222721))) (((1, 5536, 411)))) (cond (Nat.ble r 22) (((4, 1791490082, 146999095))) (((4, 1791490082, 160995617))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 20710868, 2023019))) (((2, 59858, 6315)))) (cond (Nat.ble r 30) (((6, 53617506664178, 6075082991921))) (((6, 53617506664178, 6493983922447))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 41421736, 5340467))) (((3, 41421736, 5664107)))) (cond (Nat.ble r 38) (((4, 1791490082, 258967225))) (((3, 10355434, 1577825))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((1, 22144, 3547))) (((3, 10355434, 1739645)))) (cond (Nat.ble r 46) (((3, 165686944, 29128443))) (((4, 3582980164, 657895559)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 82843472, 15858651))) (((3, 20710868, 4126483)))) (cond (Nat.ble r 54) (((3, 10355434, 2144135))) (((2, 119716, 25723))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 41421736, 9223755))) (((2, 59858, 13797)))) (cond (Nat.ble r 62) (((6, 53617506664178, 12777271324943))) (((4, 3582980164, 881831819)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((2, 957728, 243195))) (((2, 478864, 125339)))) (cond (Nat.ble r 70) (((6, 53617506664178, 14452818410091))) (((4, 3582980164, 993799971))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 20710868, 5906307))) (((1, 2768, 811)))) (cond (Nat.ble r 78) (((5, 619855568372, 186455092387))) (((3, 20710868, 6391723)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 619855568372, 196140337535))) (((3, 10355434, 3357671)))) (cond (Nat.ble r 86) (((4, 3582980164, 1189743231))) (((3, 10355434, 3519469))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 478864, 166491))) (((1, 346, 123)))) (cond (Nat.ble r 94) (((5, 309927784186, 112598032705))) (((5, 309927784186, 115019425367))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((5, 309927784186, 117440655301))) (((5, 309927784186, 119862210691)))) (cond (Nat.ble r 102) (((4, 3582980164, 1413679491))) (((3, 20710868, 8333367))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 10355434, 4247583))) (((3, 20710868, 8657007)))) (cond (Nat.ble r 110) (((5, 309927784186, 131968519217))) (((3, 41421736, 17961163)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 309927784186, 136811141791))) (((2, 239432, 107563)))) (cond (Nat.ble r 118) (((3, 20710868, 9465987))) (((1, 11072, 5147))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 309927784186, 146496386939))) (((2, 119716, 57523)))) (cond (Nat.ble r 126) (((6, 107235013328356, 52363295981975))) (((3, 82843472, 41100043))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 1791490082, 902783979))) (((4, 1791490082, 916781409)))) (cond (Nat.ble r 134) (((5, 309927784186, 161024248995))) (((3, 41421736, 21844451))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 239432, 128139))) (((3, 10355434, 5622933)))) (cond (Nat.ble r 142) (((4, 7165960328, 3947040283))) (((2, 957728, 535003)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 7165960328, 4059008435))) (((2, 59858, 34373)))) (cond (Nat.ble r 150) (((3, 41421736, 24109691))) (((3, 20710868, 12216655))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 1791490082, 1070736185))) (((1, 692, 419)))) (cond (Nat.ble r 158) (((5, 619855568372, 380159957503))) (((5, 619855568372, 385002742827))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 1791490082, 1126720239))) (((4, 1791490082, 1140717669)))) (cond (Nat.ble r 166) (((3, 82843472, 53397099))) (((2, 478864, 312395))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 59858, 39517))) (((2, 239432, 159939)))) (cond (Nat.ble r 174) (((4, 1791490082, 1210696331))) (((5, 309927784186, 211871857947)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 1791490082, 1238688369))) (((4, 1791490082, 1252685821)))) (cond (Nat.ble r 182) (((2, 1915456, 1354331))) (((3, 10355434, 7402757))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 1791490082, 1294672445))) (((1, 1384, 1011)))) (cond (Nat.ble r 190) (((5, 1239711136744, 915283807099))) (((5, 309927784186, 231242344437)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 10355434, 7807263))) (((3, 10355434, 7888173)))) (cond (Nat.ble r 198) (((5, 619855568372, 477012390083))) (((5, 309927784186, 240927589585))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 1791490082, 1406640597))) (((2, 59858, 47467)))) (cond (Nat.ble r 206) (((6, 53617506664178, 42937118823565))) (((4, 1791490082, 1448629081)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((6, 53617506664178, 43774892528867))) (((2, 119716, 98675)))) (cond (Nat.ble r 214) (((5, 309927784186, 257876681575))) (((2, 239432, 201091))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 10355434, 8778085))) (((0, 256, 219)))) (cond (Nat.ble r 222) (((4, 14331920656, 12372805771))) (((4, 7165960328, 6242388843))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 3582980164, 3149185519))) (((4, 3582980164, 3177180379)))) (cond (Nat.ble r 230) (((5, 309927784186, 277247168065))) (((4, 1791490082, 1616581287))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 119716, 108963))) (((4, 1791490082, 1644576147)))) (cond (Nat.ble r 238) (((4, 3582980164, 3317137703))) (((4, 1791490082, 1672565341)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 3582980164, 3373121779))) (((3, 10355434, 9829817)))) (cond (Nat.ble r 246) (((4, 1791490082, 1714552917))) (((2, 59858, 57755))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 3582980164, 3485089931))) (((3, 10355434, 10153457)))) (cond (Nat.ble r 254) (((7, 9275828652902794, 9167339428892235))) (((4, 1791490082, 1784533471)))))))))
private lemma check_mac_173p_k69 : checkMacTable 173 true mac_173p_k69 = true := by decide
private lemma hpow_173p_k69 : fastPowR 173 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_173p_k69 : List (ℕ × ℕ) := [(69, 55)]
private lemma ksB_173p_k69_sort : strictSorted (ksB_173p_k69.map Prod.fst) = true := by decide
private lemma ksB_173p_k69_ok : ksB_173p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 173 true kb.2 kb.1) = true := by decide
private def chk_173p_k69 (j : ℕ) : Bool := checkDRChunk 173 true mac_173p_k69 ksB_173p_k69 16 5 (j * 2 ^ 5)

private lemma dr_173p_k69_c_0 : allTree chk_173p_k69 0 0 = true := by decide
private lemma dr_173p_k69_chunks_ok : allTree chk_173p_k69 0 0 = true := dr_173p_k69_c_0
private lemma dr_173p_k69_empty : SyrOddCycleAny 173 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 173) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_173p_k69) (ksB := ksB_173p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_173p_k69 check_mac_173p_k69 ksB_173p_k69_sort ksB_173p_k69_ok dr_173p_k69_chunks_ok (List.mem_cons_self) c

private def mac_241p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((6, 391861188290882, 1537112401799))) (((5, 1625980034402, 19081249349)))) (cond (Nat.ble r 6) (((3, 111980168, 2188943))) (((4, 6746805122, 184595999))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 1625980034402, 57189935879))) (((3, 55990084, 2406747)))) (cond (Nat.ble r 14) (((3, 27995042, 1422081))) (((3, 27995042, 1640849)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((6, 391861188290882, 26028436669949))) (((5, 1625980034402, 120705001469)))) (cond (Nat.ble r 22) (((3, 223960336, 18375407))) (((4, 6746805122, 606271289))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 1625980034402, 158813687999))) (((3, 55990084, 5906127)))) (cond (Nat.ble r 30) (((3, 27995042, 3171771))) (((3, 27995042, 3390509))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 1625980034402, 209625564059))) (((4, 6746805122, 922525949)))) (cond (Nat.ble r 38) (((2, 1858592, 268655))) (((3, 27995042, 4265339))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 6746805122, 1080653279))) (((2, 232324, 39027)))) (cond (Nat.ble r 46) (((2, 116162, 20421))) (((2, 116162, 21329)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((6, 391861188290882, 75011085206309))) (((5, 1625980034402, 323952505769)))) (cond (Nat.ble r 54) (((6, 391861188290882, 81133916714437))) (((4, 6746805122, 1449621929))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 1625980034402, 362061192299))) (((3, 111980168, 25809775)))) (cond (Nat.ble r 62) (((4, 13493610244, 3215494903))) (((3, 27995042, 6889889)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 1625980034402, 412873068359))) (((4, 6746805122, 1765876589)))) (cond (Nat.ble r 70) (((5, 1625980034402, 438279008257))) (((3, 27995042, 7764719))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 6746805122, 1924003919))) (((2, 464648, 136135)))) (cond (Nat.ble r 78) (((3, 55990084, 16841683))) (((2, 116162, 35849)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 1625980034402, 514496820509))) (((4, 6746805122, 2187551909)))) (cond (Nat.ble r 86) (((5, 1625980034402, 539902760377))) (((3, 27995042, 9514409))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 6746805122, 2345679239))) (((2, 929296, 330351)))) (cond (Nat.ble r 94) (((3, 55990084, 20341063))) (((2, 116162, 43109))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 6746805122, 2556516899))) (((3, 27995042, 10826669)))) (cond (Nat.ble r 102) (((4, 6746805122, 2661935737))) (((2, 116162, 46739))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 27995042, 11482799))) (((1, 15424, 6447)))) (cond (Nat.ble r 110) (((2, 232324, 98923))) (((1, 482, 209)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((6, 783722376581764, 345952764558059))) (((5, 3251960068804, 1460895028739)))) (cond (Nat.ble r 118) (((5, 1625980034402, 743150264677))) (((4, 13493610244, 6272646419))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 3251960068804, 1537112401799))) (((5, 1625980034402, 781259394105)))) (cond (Nat.ble r 126) (((3, 111980168, 54679647))) (((3, 55990084, 27777299))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 3251960068804, 1638736153919))) (((4, 13493610244, 6905155739)))) (cond (Nat.ble r 134) (((4, 6746805122, 3505286377))) (((3, 55990084, 29526959))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 13493610244, 7221410399))) (((4, 6746805122, 3663415575)))) (cond (Nat.ble r 142) (((2, 464648, 255927))) (((2, 232324, 129779)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 3251960068804, 1841983658219))) (((4, 13493610244, 7748506379)))) (cond (Nat.ble r 150) (((4, 6746805122, 3926961697))) (((3, 55990084, 33026339))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 13493610244, 8064761039))) (((4, 6746805122, 4085090865)))) (cond (Nat.ble r 158) (((2, 929296, 569935))) (((2, 232324, 144299))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 13493610244, 8486436359))) (((3, 55990084, 35650859)))) (cond (Nat.ble r 166) (((3, 27995042, 18044137))) (((2, 232324, 151559))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 55990084, 36963119))) (((3, 27995042, 18700275)))) (cond (Nat.ble r 174) (((1, 30848, 20847))) (((1, 964, 659)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 6503920137608, 4496957333639))) (((4, 26987220488, 18870415319)))) (cond (Nat.ble r 182) (((5, 3251960068804, 2299290546555))) (((3, 111980168, 80050199))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 26987220488, 19502924639))) (((4, 6746805122, 4928441505)))) (cond (Nat.ble r 190) (((5, 1625980034402, 1200457153013))) (((2, 464648, 346679)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 26987220488, 20346275279))) (((3, 111980168, 85299239)))) (cond (Nat.ble r 198) (((4, 13493610244, 10383975315))) (((2, 464648, 361199))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 111980168, 87923759))) (((3, 27995042, 22199655)))) (cond (Nat.ble r 206) (((4, 6746805122, 5402825363))) (((1, 1928, 1559)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 53974440976, 44065953119))) (((3, 223960336, 184595999)))) (cond (Nat.ble r 214) (((4, 13493610244, 11227325955))) (((2, 929296, 780479))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 223960336, 189845039))) (((3, 27995042, 23949345)))) (cond (Nat.ble r 222) (((4, 6746805122, 5824500653))) (((1, 3856, 3359))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 447920672, 393687599))) (((2, 1858592, 1648079)))) (cond (Nat.ble r 230) (((3, 55990084, 50085795))) (((1, 7712, 6959))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 3717184, 3383279))) (((2, 116162, 106635)))) (cond (Nat.ble r 238) (((3, 27995042, 25917743))) (((0, 256, 239)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((7, 94438546378102562, 88906581318297391))) (((6, 391861188290882, 371968445108491)))) (cond (Nat.ble r 246) (((4, 26987220488, 25828054471))) (((5, 1625980034402, 1568843910691))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((6, 391861188290882, 381152638562221))) (((4, 13493610244, 13230285571)))) (cond (Nat.ble r 254) (((4, 6746805122, 6667851293))) (((4, 6746805122, 6720567091)))))))))
private lemma check_mac_241p_k69 : checkMacTable 241 true mac_241p_k69 = true := by decide
private lemma hpow_241p_k69 : fastPowR 241 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_241p_k69 : List (ℕ × ℕ) := [(69, 39)]
private lemma ksB_241p_k69_sort : strictSorted (ksB_241p_k69.map Prod.fst) = true := by decide
private lemma ksB_241p_k69_ok : ksB_241p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 241 true kb.2 kb.1) = true := by decide
private def chk_241p_k69 (j : ℕ) : Bool := checkDRChunk 241 true mac_241p_k69 ksB_241p_k69 16 5 (j * 2 ^ 5)

private lemma dr_241p_k69_c_0 : allTree chk_241p_k69 0 0 = true := by decide
private lemma dr_241p_k69_chunks_ok : allTree chk_241p_k69 0 0 = true := dr_241p_k69_c_0
private lemma dr_241p_k69_empty : SyrOddCycleAny 241 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 241) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_241p_k69) (ksB := ksB_241p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_241p_k69 check_mac_241p_k69 ksB_241p_k69_sort ksB_241p_k69_ok dr_241p_k69_chunks_ok (List.mem_cons_self) c

private def mac_283p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 3630464323286, 14232325903))) (((4, 12828495842, 150512277)))) (cond (Nat.ble r 6) (((3, 90660748, 1772005))) (((4, 51313983368, 1403830061))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 45330374, 1594281))) (((5, 3630464323286, 156046989429)))) (cond (Nat.ble r 14) (((2, 320356, 16273))) (((4, 25656991684, 1503696021)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 25656991684, 1704143789))) (((5, 7260928646572, 538997988981)))) (cond (Nat.ble r 22) (((4, 25656991684, 2105039325))) (((5, 14521857293144, 1304899988085))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 45330374, 4427429))) (((1, 36224, 3821)))) (cond (Nat.ble r 30) (((3, 45330374, 5135743))) (((4, 25656991684, 3107258001))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 25656991684, 3307705769))) (((4, 12828495842, 1754074257)))) (cond (Nat.ble r 38) (((2, 160178, 23153))) (((5, 3630464323286, 553129017227))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 12828495842, 2054743433))) (((3, 90660748, 15229433)))) (cond (Nat.ble r 46) (((2, 160178, 28159))) (((4, 12828495842, 2355409991)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 12828495842, 2455633875))) (((4, 12828495842, 2555855247)))) (cond (Nat.ble r 54) (((4, 12828495842, 2656081643))) (((4, 102627966736, 22050403885))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 3630464323286, 808396401663))) (((3, 45330374, 10447865)))) (cond (Nat.ble r 62) (((4, 12828495842, 3056977179))) (((5, 7260928646572, 1786970095105)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 7260928646572, 1843696813449))) (((3, 45330374, 11864439)))) (cond (Nat.ble r 70) (((2, 640712, 172701))) (((6, 1027421403489938, 284963187311413))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((1, 18112, 5165))) (((3, 181321496, 53124053)))) (cond (Nat.ble r 78) (((2, 160178, 48181))) (((4, 12828495842, 3958971971)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 12828495842, 4059195855))) (((4, 51313983368, 16637668909)))) (cond (Nat.ble r 86) (((4, 12828495842, 4259643623))) (((6, 2054842806979876, 698354050058997))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 90660748, 31520045))) (((2, 320356, 113881)))) (cond (Nat.ble r 94) (((1, 4528, 1645))) (((4, 12828495842, 4760752961))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 12828495842, 4860976845))) (((5, 3630464323286, 1404019095553)))) (cond (Nat.ble r 102) (((3, 45330374, 17884893))) (((3, 725285984, 291824365))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 45330374, 18593171))) (((2, 1281424, 535613)))) (cond (Nat.ble r 110) (((1, 566, 241))) (((3, 45330374, 19655597)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 45330374, 20009745))) (((5, 3630464323286, 1630923115723)))) (cond (Nat.ble r 118) (((3, 45330374, 20718041))) (((6, 1027421403489938, 477604700465741))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 181321496, 85705277))) (((3, 90660748, 43560917)))) (cond (Nat.ble r 126) (((3, 45330374, 22134633))) (((4, 51313983368, 25457259765))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 51313983368, 25858155301))) (((3, 90660748, 46394065)))) (cond (Nat.ble r 134) (((4, 12828495842, 6664986629))) (((5, 3630464323286, 1914553138459))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 320356, 171445))) (((4, 25656991684, 13931301421)))) (cond (Nat.ble r 142) (((3, 45330374, 24967817))) (((5, 3630464323286, 2028005148615)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 3630464323286, 2056368507787))) (((6, 1027421403489938, 589978917185781)))) (cond (Nat.ble r 150) (((5, 3630464323286, 2113095226131))) (((6, 1027421403489938, 606032375901983))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 1281424, 765869))) (((2, 160178, 96985)))) (cond (Nat.ble r 158) (((2, 320356, 196473))) (((5, 3630464323286, 2254909168785))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 3630464323286, 2283272527957))) (((3, 181321496, 115453317)))) (cond (Nat.ble r 166) (((1, 9056, 5837))) (((4, 25656991684, 16737534833))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 90660748, 59851529))) (((4, 12828495842, 8569212691)))) (cond (Nat.ble r 174) (((1, 1132, 765))) (((3, 90660748, 61976381)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 90660748, 62684677))) (((3, 362642992, 253571821)))) (cond (Nat.ble r 182) (((3, 90660748, 64101269))) (((5, 3630464323286, 2595265199075))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 25656991684, 18541544617))) (((2, 640712, 468029)))) (cond (Nat.ble r 190) (((3, 90660748, 66934453))) (((6, 1027421403489938, 766566970202327)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((6, 1027421403489938, 774593800848003))) (((2, 2562848, 1952205)))) (cond (Nat.ble r 198) (((3, 45330374, 34883783))) (((5, 7260928646572, 5644338438561))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 160178, 125767))) (((4, 12828495842, 10172774671)))) (cond (Nat.ble r 206) (((1, 2264, 1813))) (((3, 181321496, 146617949)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 181321496, 148034541))) (((5, 3630464323286, 2992347236955)))) (cond (Nat.ble r 214) (((3, 181321496, 150867725))) (((7, 290760257187652454, 244197226677174303))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 12828495842, 10874334289))) (((3, 45330374, 38779349)))) (cond (Nat.ble r 222) (((2, 160178, 138281))) (((3, 362642992, 315901085))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 362642992, 318734269))) (((4, 25656991684, 22750892277)))) (cond (Nat.ble r 230) (((2, 320356, 286573))) (((4, 12828495842, 11575891377))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 640712, 583157))) (((3, 45330374, 41612497)))) (cond (Nat.ble r 238) (((0, 256, 237))) (((2, 5125696, 4785389)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 2562848, 2412717))) (((4, 25656991684, 24354454257)))) (cond (Nat.ble r 246) (((2, 1281424, 1226381))) (((5, 7260928646572, 7005762559793))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 12828495842, 12477896269))) (((4, 12828495842, 12578117677)))) (cond (Nat.ble r 254) (((2, 640712, 633213))) (((5, 3630464323286, 3616333290017)))))))))
private lemma check_mac_283p_k69 : checkMacTable 283 true mac_283p_k69 = true := by decide
private lemma hpow_283p_k69 : fastPowR 283 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_283p_k69 : List (ℕ × ℕ) := [(69, 19)]
private lemma ksB_283p_k69_sort : strictSorted (ksB_283p_k69.map Prod.fst) = true := by decide
private lemma ksB_283p_k69_ok : ksB_283p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 283 true kb.2 kb.1) = true := by decide
private def chk_283p_k69 (j : ℕ) : Bool := checkDRChunk 283 true mac_283p_k69 ksB_283p_k69 16 5 (j * 2 ^ 5)

private lemma dr_283p_k69_c_0 : allTree chk_283p_k69 0 0 = true := by decide
private lemma dr_283p_k69_chunks_ok : allTree chk_283p_k69 0 0 = true := dr_283p_k69_c_0
private lemma dr_283p_k69_empty : SyrOddCycleAny 283 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 283) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_283p_k69) (ksB := ksB_283p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_283p_k69 check_mac_283p_k69 ksB_283p_k69_sort ksB_283p_k69_ok dr_283p_k69_chunks_ok (List.mem_cons_self) c

private def mac_353p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 21924692867972, 85887329611))) (((4, 62109611524, 728542139)))) (cond (Nat.ble r 6) (((5, 10962346433986, 214230331753))) (((3, 175947908, 4813067))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 62109611524, 2184232243))) (((3, 175947908, 7562231)))) (cond (Nat.ble r 14) (((4, 31054805762, 1577347495))) (((2, 498436, 29211)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 62109611524, 4125157603))) (((3, 175947908, 13060603)))) (cond (Nat.ble r 22) (((4, 31054805762, 2547810153))) (((2, 498436, 44787))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 175947908, 17184371))) (((2, 498436, 52575)))) (cond (Nat.ble r 30) (((3, 87973954, 9966779))) (((1, 1412, 171))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 43849385735944, 5652947876215))) (((4, 124219223048, 16984487159)))) (cond (Nat.ble r 38) (((5, 10962346433986, 1584523636001))) (((3, 351895816, 53613111))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 124219223048, 19895867367))) (((3, 351895816, 59111439)))) (cond (Nat.ble r 46) (((4, 31054805762, 5459198215))) (((2, 996872, 183031)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 124219223048, 23777718087))) (((3, 351895816, 70108183)))) (cond (Nat.ble r 54) (((4, 31054805762, 6429660873))) (((2, 996872, 214183))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 351895816, 78355719))) (((2, 996872, 229759)))) (cond (Nat.ble r 62) (((3, 87973954, 20963523))) (((1, 2824, 695)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 248438446096, 63082839055))) (((3, 703791632, 184203343)))) (cond (Nat.ble r 70) (((4, 31054805762, 8370586233))) (((2, 1993744, 552975))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 703791632, 200698415))) (((2, 1993744, 584127)))) (cond (Nat.ble r 78) (((3, 87973954, 26461895))) (((1, 5648, 1743)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 1407583264, 445383807))) (((2, 3987488, 1292863)))) (cond (Nat.ble r 86) (((3, 87973954, 29211081))) (((1, 11296, 3839))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 7974976, 2772639))) (((1, 22592, 8031)))) (cond (Nat.ble r 94) (((2, 249218, 90539))) (((0, 256, 95))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((7, 1366007026792561474, 517603802174959191))) (((6, 3869708291197058, 1496532062898311)))) (cond (Nat.ble r 102) (((5, 21924692867972, 8650220488995))) (((5, 10962346433986, 4410755645735))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((6, 3869708291197058, 1587228106982979))) (((5, 10962346433986, 4582040934173)))) (cond (Nat.ble r 110) (((4, 62109611524, 26445799311))) (((4, 31054805762, 13465528999)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((6, 3869708291197058, 1708156491075099))) (((5, 10962346433986, 4924614252447)))) (cond (Nat.ble r 118) (((4, 62109611524, 28386724627))) (((4, 31054805762, 14435983891))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 10962346433986, 5181543555803))) (((4, 31054805762, 14921211337)))) (cond (Nat.ble r 126) (((3, 175947908, 85914023))) (((3, 87973954, 43644391))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((6, 3869708291197058, 1950013259274871))) (((5, 10962346433986, 5609760904527)))) (cond (Nat.ble r 134) (((4, 62109611524, 32268575347))) (((4, 31054805762, 16376909207))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((5, 10962346433986, 5866690207883))) (((4, 31054805762, 16862136653)))) (cond (Nat.ble r 142) (((3, 175947908, 96910767))) (((3, 87973954, 49142719)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 10962346433986, 6209263533923))) (((4, 31054805762, 17832599311)))) (cond (Nat.ble r 150) (((3, 175947908, 102409139))) (((3, 87973954, 51891883))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 31054805762, 18560444363))) (((3, 87973954, 53266465)))) (cond (Nat.ble r 158) (((2, 498436, 305687))) (((2, 249218, 154791))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((6, 3869708291197058, 2433726795674503))) (((5, 10962346433986, 6980054208775)))) (cond (Nat.ble r 166) (((4, 124219223048, 80064553575))) (((4, 31054805762, 20258759927))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((5, 10962346433986, 7236983512131))) (((4, 31054805762, 20743987373)))) (cond (Nat.ble r 174) (((3, 351895816, 237808511))) (((3, 87973954, 60139463)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 10962346433986, 7579556838171))) (((4, 31054805762, 21714450031)))) (cond (Nat.ble r 182) (((3, 351895816, 248805255))) (((3, 87973954, 62888627))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 31054805762, 22442295083))) (((3, 87973954, 64263209)))) (cond (Nat.ble r 190) (((2, 996872, 735983))) (((2, 249218, 185943)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 10962346433986, 8264703490295))) (((4, 31054805762, 23655375391)))) (cond (Nat.ble r 198) (((3, 703791632, 541597487))) (((3, 87973954, 68386999))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 31054805762, 24383220443))) (((3, 87973954, 69761581)))) (cond (Nat.ble r 206) (((2, 1993744, 1596575))) (((2, 249218, 201519)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 31054805762, 25353683123))) (((3, 87973954, 72510767)))) (cond (Nat.ble r 214) (((2, 3987488, 3317759))) (((2, 249218, 209307))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 87973954, 74572651))) (((2, 249218, 213201)))) (cond (Nat.ble r 222) (((1, 45184, 39007))) (((1, 706, 615))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((6, 7739416582394116, 6802307736947535))) (((5, 21924692867972, 19441281634543)))) (cond (Nat.ble r 230) (((6, 3869708291197058, 3461618061906147))) (((4, 62109611524, 56044922735))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 21924692867972, 19955140241255))) (((4, 62109611524, 57015377627)))) (cond (Nat.ble r 238) (((5, 10962346433986, 10148856795385))) (((3, 175947908, 164265903)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 21924692867972, 20640286893335))) (((4, 62109611524, 58956302943)))) (cond (Nat.ble r 246) (((5, 10962346433986, 10491430113659))) (((3, 175947908, 169764231))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 62109611524, 60411993047))) (((3, 175947908, 172513395)))) (cond (Nat.ble r 254) (((4, 31054805762, 30691227941))) (((2, 498436, 496495)))))))))
private lemma check_mac_353p_k69 : checkMacTable 353 true mac_353p_k69 = true := by decide
private lemma hpow_353p_k69 : fastPowR 353 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_353p_k69 : List (ℕ × ℕ) := [(69, 17)]
private lemma ksB_353p_k69_sort : strictSorted (ksB_353p_k69.map Prod.fst) = true := by decide
private lemma ksB_353p_k69_ok : ksB_353p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 353 true kb.2 kb.1) = true := by decide
private def chk_353p_k69 (j : ℕ) : Bool := checkDRChunk 353 true mac_353p_k69 ksB_353p_k69 16 5 (j * 2 ^ 5)

private lemma dr_353p_k69_c_0 : allTree chk_353p_k69 0 0 = true := by decide
private lemma dr_353p_k69_chunks_ok : allTree chk_353p_k69 0 0 = true := dr_353p_k69_c_0
private lemma dr_353p_k69_empty : SyrOddCycleAny 353 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 353) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_353p_k69) (ksB := ksB_353p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_353p_k69 check_mac_353p_k69 ksB_353p_k69_sort ksB_353p_k69_ok dr_353p_k69_chunks_ok (List.mem_cons_self) c

private def mac_423p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 151373934, 592729))) (((6, 11457033947318178, 134368420700489)))) (cond (Nat.ble r 6) (((4, 64031174082, 1251205871))) (((2, 715716, 19577))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 715716, 25169))) (((4, 64031174082, 2751933625)))) (cond (Nat.ble r 14) (((5, 27085186636686, 1375672132175))) (((3, 151373934, 8870971)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 128062348164, 8505345389))) (((5, 108340746546744, 8041920022769)))) (cond (Nat.ble r 22) (((3, 605495736, 49675217))) (((3, 302747868, 27202813))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((2, 715716, 69901))) (((4, 64031174082, 6753882005)))) (cond (Nat.ble r 30) (((5, 27085186636686, 3068496296915))) (((5, 27085186636686, 3280098134905))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 151373934, 19514471))) (((4, 64031174082, 8754856195)))) (cond (Nat.ble r 38) (((2, 357858, 51725))) (((4, 64031174082, 9755343383))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 357858, 57317))) (((3, 151373934, 25427495)))) (cond (Nat.ble r 46) (((3, 302747868, 53220221))) (((5, 27085186636686, 4972922299751)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 64031174082, 12256569455))) (((4, 512249392656, 102054436601)))) (cond (Nat.ble r 54) (((2, 2862864, 592729))) (((3, 605495736, 130092593))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 64031174082, 14257554881))) (((5, 27085186636686, 6242540417701)))) (cond (Nat.ble r 62) (((5, 54170373273372, 12908289253001))) (((5, 27085186636686, 6665746464491)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 302747868, 76872425))) (((5, 27085186636686, 7088952500071)))) (cond (Nat.ble r 70) (((3, 151373934, 40801417))) (((2, 357858, 99253))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((2, 357858, 102049))) (((5, 27085186636686, 7935364582547)))) (cond (Nat.ble r 78) (((3, 605495736, 182127409))) (((3, 302747868, 93428909)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 64031174082, 20260466215))) (((6, 22914067894636356, 7429383058474733)))) (cond (Nat.ble r 86) (((4, 128062348164, 42521895437))) (((2, 2862864, 972953))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 357858, 124415))) (((5, 27085186636686, 9628188747287)))) (cond (Nat.ble r 94) (((3, 1210991472, 439941785))) (((5, 54170373273372, 20102789588153))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((1, 13536, 5129))) (((5, 27085186636686, 10474600829657)))) (cond (Nat.ble r 102) (((3, 151373934, 59723159))) (((3, 151373934, 60905761))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((1, 846, 347))) (((3, 302747868, 126541957)))) (cond (Nat.ble r 110) (((2, 5725728, 2437961))) (((3, 605495736, 262544785)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 151373934, 66818825))) (((6, 11457033947318178, 5146820772652139)))) (cond (Nat.ble r 118) (((4, 64031174082, 29264844479))) (((4, 128062348164, 59530170461))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 151373934, 71549287))) (((5, 54170373273372, 26027674153745)))) (cond (Nat.ble r 126) (((4, 256124696328, 125063274569))) (((3, 1210991472, 600776537))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 1431432, 721321))) (((5, 54170373273372, 27720498318485)))) (cond (Nat.ble r 134) (((3, 302747868, 157289801))) (((3, 151373934, 79827503))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 151373934, 81010211))) (((3, 605495736, 328770881)))) (cond (Nat.ble r 142) (((4, 128062348164, 70535534045))) (((2, 5725728, 3198409)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 27085186636686, 15341473868117))) (((6, 11457033947318178, 6578950016066911)))) (cond (Nat.ble r 150) (((4, 64031174082, 37268741239))) (((4, 64031174082, 37768981991))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 151373934, 90471029))) (((3, 1210991472, 733228729)))) (cond (Nat.ble r 158) (((4, 128062348164, 78539430805))) (((4, 256124696328, 159079824617))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((2, 715716, 450125))) (((3, 2421982944, 1542144425)))) (cond (Nat.ble r 166) (((1, 27072, 17449))) (((3, 302747868, 197498489))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((1, 1692, 1117))) (((2, 11451456, 7649321)))) (cond (Nat.ble r 174) (((4, 64031174082, 43271663783))) (((4, 128062348164, 87543809069)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 302747868, 209324617))) (((5, 27085186636686, 18938721653621)))) (cond (Nat.ble r 182) (((3, 151373934, 107027513))) (((4, 64031174082, 45772878751))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 302747868, 218785541))) (((4, 256124696328, 187093463225)))) (cond (Nat.ble r 190) (((6, 11457033947318178, 8458620150668801))) (((4, 128062348164, 95547705829)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 64031174082, 48274104929))) (((4, 256124696328, 195097359985)))) (cond (Nat.ble r 198) (((2, 1431432, 1101545))) (((1, 54144, 42089))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((1, 3384, 2657))) (((4, 128062348164, 101550628373)))) (cond (Nat.ble r 206) (((4, 64031174082, 51275560543))) (((4, 64031174082, 51775801295)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 605495736, 494336201))) (((7, 4846325359715589294, 3994477196725200677)))) (cond (Nat.ble r 214) (((5, 27085186636686, 22535974203269))) (((3, 151373934, 127131857))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((1, 6768, 5737))) (((4, 128062348164, 109554525133)))) (cond (Nat.ble r 222) (((4, 64031174082, 55277508923))) (((6, 11457033947318178, 9980256971553449))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 357858, 314527))) (((4, 128062348164, 113556473513)))) (cond (Nat.ble r 230) (((2, 715716, 640237))) (((2, 1431432, 1291657))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((0, 256, 233))) (((4, 64031174082, 58779210947)))) (cond (Nat.ble r 238) (((3, 151373934, 140140561))) (((4, 64031174082, 59779698055)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 2862864, 2695145))) (((5, 54170373273372, 51420036625585)))) (cond (Nat.ble r 246) (((3, 302747868, 289741993))) (((5, 27085186636686, 26133224370845))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 1431432, 1392305))) (((6, 11457033947318178, 11233370057176157)))) (cond (Nat.ble r 254) (((5, 27085186636686, 26768034604015))) (((4, 64031174082, 63781646435)))))))))
private lemma check_mac_423p_k69 : checkMacTable 423 true mac_423p_k69 = true := by decide
private lemma hpow_423p_k69 : fastPowR 423 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_423p_k69 : List (ℕ × ℕ) := [(69, 28)]
private lemma ksB_423p_k69_sort : strictSorted (ksB_423p_k69.map Prod.fst) = true := by decide
private lemma ksB_423p_k69_ok : ksB_423p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 423 true kb.2 kb.1) = true := by decide
private def chk_423p_k69 (j : ℕ) : Bool := checkDRChunk 423 true mac_423p_k69 ksB_423p_k69 16 5 (j * 2 ^ 5)

private lemma dr_423p_k69_c_0 : allTree chk_423p_k69 0 0 = true := by decide
private lemma dr_423p_k69_chunks_ok : allTree chk_423p_k69 0 0 = true := dr_423p_k69_c_0
private lemma dr_423p_k69_empty : SyrOddCycleAny 423 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 423) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_423p_k69) (ksB := ksB_423p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_423p_k69 check_mac_423p_k69 ksB_423p_k69_sort ksB_423p_k69_ok dr_423p_k69_chunks_ok (List.mem_cons_self) c

private def mac_699p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 477461874402, 1867768979))) (((4, 954923748804, 11195864477)))) (cond (Nat.ble r 6) (((3, 683064198, 13344959))) (((3, 10929027168, 298901837))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 683064198, 24017815))) (((3, 683064198, 29354243)))) (cond (Nat.ble r 14) (((1, 1398, 71))) (((3, 683064198, 40027121)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 683064198, 45363571))) (((4, 954923748804, 70878598777)))) (cond (Nat.ble r 22) (((3, 683064198, 56036471))) (((6, 233288349294691602, 20960807567546717))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 2732256792, 266837309))) (((4, 477461874402, 50359983095)))) (cond (Nat.ble r 30) (((3, 683064198, 77382271))) (((4, 1909847497608, 231281298917))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 1909847497608, 246202013117))) (((4, 477461874402, 65280666539)))) (cond (Nat.ble r 38) (((4, 477461874402, 69010860467))) (((5, 333745850206998, 50845964804671))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 1954404, 313021))) (((5, 333745850206998, 56060743760093)))) (cond (Nat.ble r 46) (((3, 683064198, 120073871))) (((5, 333745850206998, 61275522623771)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 333745850206998, 63882917430221))) (((5, 667491700413996, 132980603096873)))) (cond (Nat.ble r 54) (((5, 333745850206998, 69097707043121))) (((6, 233288349294691602, 50121851229383167))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 7817616, 1740685))) (((1, 89472, 20621)))) (cond (Nat.ble r 62) (((2, 1954404, 465709))) (((5, 333745850206998, 82134638261621)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 333745850206998, 84742033068071))) (((4, 477461874402, 124963400839)))) (cond (Nat.ble r 70) (((1, 22368, 6029))) (((4, 954923748804, 264847485209))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 1366128396, 389567729))) (((3, 1366128396, 400240585)))) (cond (Nat.ble r 78) (((1, 2796, 841))) (((3, 1366128396, 421586341)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 1366128396, 432259241))) (((4, 477461874402, 154804767989)))) (cond (Nat.ble r 86) (((3, 1366128396, 453605041))) (((5, 333745850206998, 113423311718483))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 954923748804, 331990576697))) (((3, 683064198, 242811805)))) (cond (Nat.ble r 94) (((3, 1366128396, 496296641))) (((6, 233288349294691602, 86573155806709355))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((6, 233288349294691602, 88395724776417905))) (((3, 683064198, 264157561)))) (cond (Nat.ble r 102) (((3, 683064198, 269494033))) (((5, 667491700413996, 268564854712841))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 977202, 400811))) (((3, 2732256792, 1142013269)))) (cond (Nat.ble r 110) (((1, 5592, 2381))) (((3, 2732256792, 1184704781)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 2732256792, 1206050581))) (((4, 1909847497608, 857950009157)))) (cond (Nat.ble r 118) (((3, 2732256792, 1248742181))) (((7, 163068556156989429798, 75802313048586191183))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 477461874402, 225678022649))) (((2, 1954404, 939041)))) (cond (Nat.ble r 126) (((2, 977202, 477155))) (((3, 5464513584, 2710941661))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 5464513584, 2753633261))) (((5, 333745850206998, 170785879738211)))) (cond (Nat.ble r 134) (((2, 1954404, 1015385))) (((4, 477461874402, 251789211205))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 3908808, 2091845))) (((2, 7817616, 4244765)))) (cond (Nat.ble r 142) (((0, 256, 141))) (((2, 31270464, 17467661)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 15635232, 8855981))) (((5, 333745850206998, 191644995376061)))) (cond (Nat.ble r 150) (((2, 7817616, 4550141))) (((5, 667491700413996, 393719548540465))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 477461874402, 285360756949))) (((3, 1366128396, 827155709)))) (cond (Nat.ble r 158) (((2, 3908808, 2397221))) (((5, 333745850206998, 207289332089245))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 333745850206998, 209896726895695))) (((3, 1366128396, 869847221)))) (cond (Nat.ble r 166) (((3, 1366128396, 880520165))) (((4, 1909847497608, 1245887782021))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 683064198, 450932939))) (((4, 954923748804, 637864574717)))) (cond (Nat.ble r 174) (((2, 1954404, 1320761))) (((4, 954923748804, 652785258161)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 954923748804, 660245615261))) (((6, 233288349294691602, 163120895429702915)))) (cond (Nat.ble r 182) (((4, 954923748804, 675166329461))) (((5, 1334983400827992, 954312022184429))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 683064198, 493624451))) (((2, 977202, 713821)))) (cond (Nat.ble r 190) (((3, 683064198, 504297395))) (((4, 954923748804, 712467992461)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 954923748804, 719928349561))) (((3, 2732256792, 2081226541)))) (cond (Nat.ble r 198) (((2, 977202, 751993))) (((5, 333745850206998, 259437121184045))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 477461874402, 374884858487))) (((4, 477461874402, 378615021659)))) (cond (Nat.ble r 206) (((2, 977202, 782531))) (((4, 477461874402, 386075363381)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 477461874402, 389805541931))) (((3, 5464513584, 4503985181)))) (cond (Nat.ble r 214) (((4, 477461874402, 397265899031))) (((4, 3819694995216, 3207968375645))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 333745850206998, 282903631659101))) (((2, 3908808, 3343885)))) (cond (Nat.ble r 222) (((4, 477461874402, 412186613231))) (((5, 667491700413996, 581451589281989))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 667491700413996, 586666378894889))) (((2, 15635232, 13864141)))) (cond (Nat.ble r 230) (((2, 3908808, 3496573))) (((6, 233288349294691602, 210507591369483731))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((1, 44736, 40717))) (((4, 477461874402, 438297755959)))) (cond (Nat.ble r 238) (((2, 977202, 904681))) (((4, 477461874402, 445758097681)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 477461874402, 449488276231))) (((5, 333745850206998, 316799689203685)))) (cond (Nat.ble r 246) (((4, 477461874402, 456948633331))) (((6, 466576698589383204, 450176226400803737))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 1366128396, 1328781001))) (((3, 683064198, 669726929)))) (cond (Nat.ble r 254) (((1, 11184, 11053))) (((4, 477461874402, 475599464831)))))))))
private lemma check_mac_699p_k69 : checkMacTable 699 true mac_699p_k69 = true := by decide
private lemma hpow_699p_k69 : fastPowR 699 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_699p_k69 : List (ℕ × ℕ) := [(69, 17)]
private lemma ksB_699p_k69_sort : strictSorted (ksB_699p_k69.map Prod.fst) = true := by decide
private lemma ksB_699p_k69_ok : ksB_699p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 699 true kb.2 kb.1) = true := by decide
private def chk_699p_k69 (j : ℕ) : Bool := checkDRChunk 699 true mac_699p_k69 ksB_699p_k69 16 5 (j * 2 ^ 5)

private lemma dr_699p_k69_c_0 : allTree chk_699p_k69 0 0 = true := by decide
private lemma dr_699p_k69_chunks_ok : allTree chk_699p_k69 0 0 = true := dr_699p_k69_c_0
private lemma dr_699p_k69_empty : SyrOddCycleAny 699 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 699) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_699p_k69) (ksB := ksB_699p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_699p_k69 check_mac_699p_k69 ksB_699p_k69_sort ksB_699p_k69_ok dr_699p_k69_chunks_ok (List.mem_cons_self) c

private def mac_1343p_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((1, 5372, 21))) (((3, 9689202428, 113573565)))) (cond (Nat.ble r 6) (((3, 9689202428, 189270501))) (((3, 9689202428, 264967353))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 9689202428, 340664373))) (((5, 17475920270059772, 750969355378221)))) (cond (Nat.ble r 14) (((3, 9689202428, 492058077))) (((3, 9689202428, 567754929)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 9689202428, 643452117))) (((5, 17475920270059772, 1297091863817757)))) (cond (Nat.ble r 22) (((5, 17475920270059772, 1433622566737221))) (((5, 17475920270059772, 1570153118150169))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 9689202428, 946239525))) (((5, 17475920270059772, 1843214372256957)))) (cond (Nat.ble r 30) (((3, 9689202428, 1097633229))) (((3, 9689202428, 1173330081))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((1, 10744, 1385))) (((3, 19378404856, 2649447737)))) (cond (Nat.ble r 38) (((3, 19378404856, 2800841609))) (((3, 19378404856, 2952235313))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 19378404856, 3103629353))) (((5, 34951840540119544, 5870918778271385)))) (cond (Nat.ble r 46) (((3, 19378404856, 3406416761))) (((3, 19378404856, 3557810465)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((1, 21488, 4113))) (((3, 38756809712, 7721196081)))) (cond (Nat.ble r 54) (((3, 38756809712, 8023983825))) (((3, 38756809712, 8326771233))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((1, 42976, 9569))) (((3, 77513619424, 17864692769)))) (cond (Nat.ble r 62) (((1, 85952, 20481))) (((1, 171904, 42305)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((0, 256, 65))) (((2, 115433536, 30211457)))) (cond (Nat.ble r 70) (((2, 57716768, 15556641))) (((2, 57716768, 16007553))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((2, 28858384, 8229233))) (((4, 52050395443216, 15249290909585)))) (cond (Nat.ble r 78) (((2, 28858384, 8680145))) (((2, 28858384, 8905601)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 14429192, 4565529))) (((4, 26025197721608, 8437932883593)))) (cond (Nat.ble r 86) (((4, 26025197721608, 8641254853689))) (((4, 26025197721608, 8844576598161))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 14429192, 5016441))) (((4, 26025197721608, 9251220312393)))) (cond (Nat.ble r 94) (((2, 14429192, 5241897))) (((2, 14429192, 5354625))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 7214596, 2733677))) (((4, 13012598860804, 5032253870597)))) (cond (Nat.ble r 102) (((4, 13012598860804, 5133914855645))) (((4, 13012598860804, 5235575727881))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 13012598860804, 5337236825741))) (((6, 23470160922690273796, 9809862190281803477)))) (cond (Nat.ble r 110) (((4, 13012598860804, 5540558570213))) (((4, 13012598860804, 5642219442449)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((2, 7214596, 3184589))) (((4, 13012598860804, 5845541299397)))) (cond (Nat.ble r 118) (((4, 13012598860804, 5947202284445))) (((4, 13012598860804, 6048863156681))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((2, 7214596, 3410045))) (((4, 13012598860804, 6252185013797)))) (cond (Nat.ble r 126) (((2, 7214596, 3522773))) (((2, 7214596, 3579137))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 3607298, 1817751))) (((4, 6506299430402, 3329414364099)))) (cond (Nat.ble r 134) (((4, 6506299430402, 3380244856623))) (((4, 6506299430402, 3431075292741))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 6506299430402, 3481905841671))) (((6, 11735080461345136898, 6371816152809043851)))) (cond (Nat.ble r 142) (((4, 6506299430402, 3583566713907))) (((4, 6506299430402, 3634397150025)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 6506299430402, 3685227811767))) (((6, 11735080461345136898, 6738537417226192275)))) (cond (Nat.ble r 150) (((6, 11735080461345136898, 6830217784236612351))) (((6, 11735080461345136898, 6921898049510406933))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 6506299430402, 3888549556239))) (((6, 11735080461345136898, 7105258681643115075)))) (cond (Nat.ble r 158) (((4, 6506299430402, 3990210428475))) (((4, 6506299430402, 4041040864593))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((2, 3607298, 2268663))) (((4, 6506299430402, 4142701792899)))) (cond (Nat.ble r 166) (((4, 6506299430402, 4193532285423))) (((4, 6506299430402, 4244362721541))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 6506299430402, 4295193270471))) (((6, 11735080461345136898, 7838701210477185963)))) (cond (Nat.ble r 174) (((4, 6506299430402, 4396854142707))) (((4, 6506299430402, 4447684578825)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 3607298, 2494119))) (((4, 6506299430402, 4549345507299)))) (cond (Nat.ble r 182) (((4, 6506299430402, 4600175999823))) (((4, 6506299430402, 4651006435941))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 3607298, 2606847))) (((4, 6506299430402, 4752667364499)))) (cond (Nat.ble r 190) (((2, 3607298, 2663211))) (((2, 3607298, 2691393)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((1, 2686, 2025))) (((3, 4844601214, 3690237693)))) (cond (Nat.ble r 198) (((3, 4844601214, 3728086161))) (((3, 4844601214, 3765934587))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 4844601214, 3803783097))) (((5, 8737960135029886, 6928954778961525)))) (cond (Nat.ble r 206) (((3, 4844601214, 3879479949))) (((3, 4844601214, 3917328375)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 4844601214, 3955176969))) (((5, 8737960135029886, 7202016033181293)))) (cond (Nat.ble r 214) (((5, 8737960135029886, 7270281384641025))) (((5, 8737960135029886, 7338546660347499))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 4844601214, 4106570673))) (((5, 8737960135029886, 7475077287400893)))) (cond (Nat.ble r 222) (((3, 4844601214, 4182267525))) (((3, 4844601214, 4220115951))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 4844601214, 4257964713))) (((5, 8737960135029886, 7748138541620829)))) (cond (Nat.ble r 230) (((5, 8737960135029886, 7816403893080561))) (((5, 8737960135029886, 7884669168787035))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 8737960135029886, 7952934596000025))) (((7, 15760213059586518854014, 14467428990567490461813)))) (cond (Nat.ble r 238) (((5, 8737960135029886, 8089465147412973))) (((5, 8737960135029886, 8157730423119447)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 4844601214, 4560752121))) (((5, 8737960135029886, 8294261050060029)))) (cond (Nat.ble r 246) (((5, 8737960135029886, 8362526401519761))) (((5, 8737960135029886, 8430791677226235))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 4844601214, 4712145825))) (((5, 8737960135029886, 8567322304279629)))) (cond (Nat.ble r 254) (((3, 4844601214, 4787842677))) (((3, 4844601214, 4825691103)))))))))
private lemma check_mac_1343p_k69 : checkMacTable 1343 true mac_1343p_k69 = true := by decide
private lemma hpow_1343p_k69 : fastPowR 1343 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1343p_k69 : List (ℕ × ℕ) := [(69, 18)]
private lemma ksB_1343p_k69_sort : strictSorted (ksB_1343p_k69.map Prod.fst) = true := by decide
private lemma ksB_1343p_k69_ok : ksB_1343p_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 1343 true kb.2 kb.1) = true := by decide
private def chk_1343p_k69 (j : ℕ) : Bool := checkDRChunk 1343 true mac_1343p_k69 ksB_1343p_k69 16 5 (j * 2 ^ 5)

private lemma dr_1343p_k69_c_0 : allTree chk_1343p_k69 0 0 = true := by decide
private lemma dr_1343p_k69_chunks_ok : allTree chk_1343p_k69 0 0 = true := dr_1343p_k69_c_0
private lemma dr_1343p_k69_empty : SyrOddCycleAny 1343 1 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 1343) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := 1) (macT := mac_1343p_k69) (ksB := ksB_1343p_k69) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_1343p_k69 check_mac_1343p_k69 ksB_1343p_k69_sort ksB_1343p_k69_ok dr_1343p_k69_chunks_ok (List.mem_cons_self) c

private def mac_313m_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 6008301025586, 23393013249))) (((4, 19195849922, 224710251)))) (cond (Nat.ble r 6) (((6, 1880598221008418, 36706662214191))) (((6, 3761196442016836, 102797973495637))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((0, 256, 9))) (((3, 122657188, 5268885)))) (cond (Nat.ble r 14) (((3, 61328594, 3113567))) (((2, 6270016, 367305)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 195938, 13009))) (((4, 19195849922, 1424450871)))) (cond (Nat.ble r 22) (((2, 3135008, 257129))) (((3, 981257504, 88147529))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((1, 5008, 489))) (((5, 6008301025586, 633612523549)))) (cond (Nat.ble r 30) (((3, 122657188, 13893209))) (((3, 490628752, 59405913))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 1567504, 202041))) (((5, 6008301025586, 821371936761)))) (cond (Nat.ble r 38) (((3, 490628752, 70904985))) (((5, 6008301025586, 915251643367))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((1, 2504, 401))) (((2, 195938, 32909)))) (cond (Nat.ble r 46) (((4, 19195849922, 3374027789))) (((3, 245314376, 45035105)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 61328594, 11737891))) (((4, 19195849922, 3823932111)))) (cond (Nat.ble r 54) (((3, 245314376, 50784641))) (((4, 76783399688, 16495469105))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 783752, 174497))) (((2, 1567504, 361241)))) (cond (Nat.ble r 62) (((4, 38391699844, 9147536897))) (((4, 76783399688, 18894950345)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 245314376, 62283713))) (((5, 6008301025586, 1572409564959)))) (cond (Nat.ble r 70) (((4, 76783399688, 20694555113))) (((6, 1880598221008418, 521548541999923))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((1, 1252, 357))) (((3, 61328594, 17966591)))) (cond (Nat.ble r 78) (((1, 20032, 6025))) (((3, 122657188, 37849701)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 61328594, 19403965))) (((5, 6008301025586, 1947928379019)))) (cond (Nat.ble r 86) (((3, 122657188, 40724469))) (((4, 38391699844, 13046697033))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((2, 391876, 136233))) (((3, 245314376, 87198513)))) (cond (Nat.ble r 94) (((3, 61328594, 22278753))) (((4, 38391699844, 14246437653))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 122657188, 46474005))) (((6, 1880598221008418, 727238971458297)))) (cond (Nat.ble r 102) (((4, 38391699844, 15146240037))) (((6, 1880598221008418, 756623319625975))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 391876, 160725))) (((3, 61328594, 25632665)))) (cond (Nat.ble r 110) (((2, 783752, 333697))) (((4, 38391699844, 16645918893)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 19195849922, 8472922363))) (((2, 3135008, 1408265)))) (cond (Nat.ble r 118) (((4, 38391699844, 17545721277))) (((5, 12016602051172, 5585691427725))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 122657188, 57973077))) (((3, 122657188, 58931405)))) (cond (Nat.ble r 126) (((4, 19195849922, 9372730929))) (((5, 12016602051172, 5961210241785))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 38391699844, 19345326045))) (((3, 490628752, 251057769)))) (cond (Nat.ble r 134) (((5, 12016602051172, 6242848387977))) (((7, 588627243175634834, 310401504439884607))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((1, 626, 335))) (((4, 19195849922, 10422505463)))) (cond (Nat.ble r 142) (((2, 391876, 215833))) (((3, 61328594, 34256999)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((1, 10016, 5673))) (((3, 245314376, 140861033)))) (cond (Nat.ble r 150) (((3, 61328594, 35694383))) (((4, 19195849922, 11322310997))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((2, 195938, 117101))) (((4, 38391699844, 23244492245)))) (cond (Nat.ble r 158) (((4, 19195849922, 11772212169))) (((4, 19195849922, 11922181307))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 61328594, 38569151))) (((4, 76783399688, 48888465809)))) (cond (Nat.ble r 166) (((4, 19195849922, 12372082499))) (((4, 153566799376, 100176412937))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 195938, 129347))) (((1, 40064, 26761)))) (cond (Nat.ble r 174) (((3, 122657188, 82887877))) (((4, 19195849922, 13121921927)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 783752, 541881))) (((3, 122657188, 85762665)))) (cond (Nat.ble r 182) (((4, 19195849922, 13571823119))) (((5, 6008301025586, 4294920970259))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 61328594, 44318687))) (((3, 61328594, 44797851)))) (cond (Nat.ble r 190) (((5, 6008301025586, 4435740037173))) (((5, 6008301025586, 4482680377289)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 19195849922, 14471625503))) (((4, 38391699844, 29243195385)))) (cond (Nat.ble r 198) (((5, 6008301025586, 4623499450385))) (((5, 24033204102344, 18681759137433))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 195938, 153839))) (((2, 783752, 621481)))) (cond (Nat.ble r 206) (((2, 195938, 156901))) (((4, 19195849922, 15521403167)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((2, 391876, 319925))) (((4, 38391699844, 31642676625)))) (cond (Nat.ble r 214) (((4, 19195849922, 15971304359))) (((5, 6008301025586, 5045958598457))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 61328594, 51984761))) (((4, 19195849922, 16421208603)))) (cond (Nat.ble r 222) (((2, 1567504, 1353177))) (((5, 6008301025586, 5233718005487))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 19195849922, 16871106743))) (((5, 12016602051172, 10655195411901)))) (cond (Nat.ble r 230) (((5, 6008301025586, 5374537078583))) (((5, 12016602051172, 10842954825113))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 61328594, 55817759))) (((2, 391876, 359725)))) (cond (Nat.ble r 238) (((3, 61328594, 56776087))) (((5, 6008301025586, 5609236819547)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 122657188, 115468673))) (((3, 61328594, 58213481)))) (cond (Nat.ble r 246) (((5, 6008301025586, 5750055892643))) (((6, 1880598221008418, 1814459818943171))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 19195849922, 18670711511))) (((4, 19195849922, 18820689843)))) (cond (Nat.ble r 254) (((3, 245314376, 242436497))) (((6, 1880598221008418, 1873228513343561)))))))))
private lemma check_mac_313m_k69 : checkMacTable 313 false mac_313m_k69 = true := by decide
private lemma hpow_313m_k69 : fastPowR 313 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_313m_k69 : List (ℕ × ℕ) := [(69, 29)]
private lemma ksB_313m_k69_sort : strictSorted (ksB_313m_k69.map Prod.fst) = true := by decide
private lemma ksB_313m_k69_ok : ksB_313m_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 313 false kb.2 kb.1) = true := by decide
private def chk_313m_k69 (j : ℕ) : Bool := checkDRChunk 313 false mac_313m_k69 ksB_313m_k69 16 5 (j * 2 ^ 5)

private lemma dr_313m_k69_c_0 : allTree chk_313m_k69 0 0 = true := by decide
private lemma dr_313m_k69_chunks_ok : allTree chk_313m_k69 0 0 = true := dr_313m_k69_c_0
private lemma dr_313m_k69_empty : SyrOddCycleAny 313 (-1) 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 313) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_313m_k69) (ksB := ksB_313m_k69) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_313m_k69 check_mac_313m_k69 ksB_313m_k69_sort ksB_313m_k69_ok dr_313m_k69_chunks_ok (List.mem_cons_self) c

private def mac_375m_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 39550781250, 154081031))) (((3, 210937500, 2469703)))) (cond (Nat.ble r 6) (((2, 9000000, 175687))) (((2, 281250, 7687))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 105468750, 3706781))) (((1, 24000, 1031)))) (cond (Nat.ble r 14) (((3, 1687500000, 85675687))) (((3, 105468750, 6178687)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((6, 5561828613281250, 369281933331937))) (((5, 14831542968750, 1100622427687)))) (cond (Nat.ble r 22) (((3, 843750000, 69205031))) (((2, 562500, 50531))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((2, 2250000, 219703))) (((4, 39550781250, 4170955031)))) (cond (Nat.ble r 30) (((6, 5561828613281250, 629992651236281))) (((4, 79101562500, 9577863187))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 39550781250, 5097928687))) (((5, 14831542968750, 2027593863187)))) (cond (Nat.ble r 38) (((3, 421875000, 60969703))) (((2, 562500, 85687))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 281250, 45041))) (((3, 210937500, 35428687)))) (cond (Nat.ble r 46) (((5, 29663085937500, 5213903677687))) (((3, 105468750, 19362281)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 79101562500, 15139705031))) (((5, 14831542968750, 2954565298781)))) (cond (Nat.ble r 54) (((5, 29663085937500, 6140875113187))) (((2, 1125000, 241687))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 421875000, 93928687))) (((4, 39550781250, 9114802687)))) (cond (Nat.ble r 62) (((6, 5561828613281250, 1325221227896437))) (((2, 2250000, 553687)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 79101562500, 20083552687))) (((3, 105468750, 27602039)))) (cond (Nat.ble r 70) (((3, 210937500, 56852039))) (((0, 256, 71))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 39550781250, 11277738187))) (((3, 105468750, 30897937)))) (cond (Nat.ble r 78) (((5, 14831542968750, 4460894709937))) (((2, 281250, 86789)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 158203125000, 50054800687))) (((4, 39550781250, 12822688453)))) (cond (Nat.ble r 86) (((5, 14831542968750, 4924380427687))) (((1, 6000, 2039))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 210937500, 73331531))) (((4, 79101562500, 28117300687)))) (cond (Nat.ble r 94) (((6, 11123657226562500, 4040899609113187))) (((3, 421875000, 156550687))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 4500000, 1705031))) (((4, 39550781250, 15294612281)))) (cond (Nat.ble r 102) (((5, 14831542968750, 5851351863187))) (((1, 3000, 1207))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 562500, 230707))) (((3, 105468750, 44081531)))) (cond (Nat.ble r 110) (((5, 14831542968750, 6314837581031))) (((4, 39550781250, 17148550687)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 843750000, 372427687))) (((6, 5561828613281250, 2498419140363187)))) (cond (Nat.ble r 118) (((5, 14831542968750, 6778323298781))) (((3, 210937500, 98050687))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 14831542968750, 7010066144437))) (((2, 2250000, 1081031)))) (cond (Nat.ble r 126) (((4, 316406250000, 154491925687))) (((3, 210937500, 104642531))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 421875000, 212581031))) (((4, 39550781250, 20238459937)))) (cond (Nat.ble r 134) (((3, 105468750, 54793207))) (((1, 1500, 791))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 1125000, 602039))) (((2, 281250, 152707)))) (cond (Nat.ble r 142) (((4, 39550781250, 21783414539))) (((2, 562500, 314203)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 29663085937500, 16801046613187))) (((4, 79101562500, 45420767531)))) (cond (Nat.ble r 150) (((4, 39550781250, 23019376453))) (((3, 105468750, 62208937))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 105468750, 63032953))) (((3, 421875000, 255427687)))) (cond (Nat.ble r 158) (((5, 59326171875000, 36383007550687))) (((5, 14831542968750, 9211620831937))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 210937500, 132657703))) (((4, 79101562500, 50364615187)))) (cond (Nat.ble r 166) (((4, 39550781250, 25491300281))) (((3, 105468750, 68800687))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((1, 48000, 31687))) (((4, 39550781250, 26418269437)))) (cond (Nat.ble r 174) (((6, 5561828613281250, 3758521246206937))) (((2, 1125000, 769031)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 14831542968750, 10254466177687))) (((4, 158203125000, 110616925687)))) (cond (Nat.ble r 182) (((6, 5561828613281250, 3932328390363187))) (((3, 105468750, 75392531))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 39550781250, 28581205031))) (((3, 210937500, 154081031)))) (cond (Nat.ble r 190) (((5, 29663085937500, 21899389517531))) (((3, 105468750, 78688453)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 14831542968750, 11181437613187))) (((2, 4500000, 3427687)))) (cond (Nat.ble r 198) (((4, 39550781250, 30435147937))) (((1, 750, 583))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 210937500, 165616687))) (((2, 562500, 446039)))) (cond (Nat.ble r 206) (((4, 79101562500, 63342219703))) (((1, 12000, 9703)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((5, 14831542968750, 12108409048781))) (((3, 843750000, 695425687)))) (cond (Nat.ble r 214) (((4, 79101562500, 65814143531))) (((2, 281250, 236203))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 39550781250, 33525052687))) (((5, 14831542968750, 12687765363187)))) (cond (Nat.ble r 222) (((7, 2085685729980468750, 1800511541698956937))) (((4, 39550781250, 34452017531))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 105468750, 92696039))) (((3, 421875000, 374080031)))) (cond (Nat.ble r 230) (((4, 79101562500, 70757991187))) (((2, 281250, 253781))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 105468750, 95991937))) (((2, 1125000, 1032703)))) (cond (Nat.ble r 238) (((4, 158203125000, 146459830031))) (((3, 210937500, 196927687)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 39550781250, 37232938453))) (((5, 29663085937500, 28156445050687)))) (cond (Nat.ble r 246) (((4, 158203125000, 151403677687))) (((4, 39550781250, 38159894437))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 79101562500, 76937800687))) (((3, 105468750, 103407703)))) (cond (Nat.ble r 254) (((5, 14831542968750, 14657580500953))) (((4, 39550781250, 39395865187)))))))))
private lemma check_mac_375m_k69 : checkMacTable 375 false mac_375m_k69 = true := by decide
private lemma hpow_375m_k69 : fastPowR 375 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_375m_k69 : List (ℕ × ℕ) := [(69, 174)]
private lemma ksB_375m_k69_sort : strictSorted (ksB_375m_k69.map Prod.fst) = true := by decide
private lemma ksB_375m_k69_ok : ksB_375m_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 375 false kb.2 kb.1) = true := by decide
private def chk_375m_k69 (j : ℕ) : Bool := checkDRChunk 375 false mac_375m_k69 ksB_375m_k69 16 5 (j * 2 ^ 5)

private lemma dr_375m_k69_b1_0 : allTree chk_375m_k69 1 0 = true := by decide
private lemma dr_375m_k69_c_2 : allTree chk_375m_k69 0 2 = true := by decide
private lemma dr_375m_k69_emp_d0_3 : allTree chk_375m_k69 0 3 = true := by decide
private lemma dr_375m_k69_chunks_ok : allTree chk_375m_k69 2 0 = true := by
  have n_d1_2 : allTree chk_375m_k69 1 2 = true := allTree_succ_intro dr_375m_k69_c_2 dr_375m_k69_emp_d0_3
  have n_d2_0 : allTree chk_375m_k69 2 0 = true := allTree_succ_intro dr_375m_k69_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_375m_k69_empty : SyrOddCycleAny 375 (-1) 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 375) (k_hi := 69) (dOdd := 5) (dChunks := 2)
    (b := (-1)) (macT := mac_375m_k69) (ksB := ksB_375m_k69) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_375m_k69 check_mac_375m_k69 ksB_375m_k69_sort ksB_375m_k69_ok dr_375m_k69_chunks_ok (List.mem_cons_self) c

private def mac_533m_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 2272712, 8861))) (((3, 1211355496, 14186661)))) (cond (Nat.ble r 6) (((2, 568178, 11093))) (((4, 161413119842, 4412452559))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 302838874, 10644443))) (((4, 645652479368, 27738130293)))) (cond (Nat.ble r 14) (((2, 1136356, 57697))) (((3, 302838874, 17742237)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 322826239684, 21435296161))) (((5, 86033192875786, 6384643138877)))) (cond (Nat.ble r 22) (((3, 605677748, 49679997))) (((4, 161413119842, 14500772549))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 161413119842, 15761808109))) (((7, 24441083730889168954, 2577590751280213675)))) (cond (Nat.ble r 30) (((3, 302838874, 34303613))) (((3, 302838874, 36669667))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 302838874, 39035587))) (((3, 605677748, 82803049)))) (cond (Nat.ble r 38) (((2, 2272712, 328461))) (((4, 645652479368, 98356370157))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 161413119842, 25850128099))) (((5, 86033192875786, 14450254971015)))) (cond (Nat.ble r 46) (((4, 161413119842, 28372181363))) (((3, 605677748, 111194193)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 302838874, 57963017))) (((4, 322826239684, 64310665097)))) (cond (Nat.ble r 54) (((4, 322826239684, 66832718361))) (((4, 161413119842, 34677412529))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 645652479368, 143753792357))) (((4, 1291304958736, 297595940349)))) (cond (Nat.ble r 62) (((0, 256, 61))) (((4, 161413119842, 39721572491)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 605677748, 153780893))) (((4, 322826239684, 84487305077)))) (cond (Nat.ble r 70) (((3, 302838874, 81622287))) (((5, 86033192875786, 23860135432893))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 161413119842, 46026768079))) (((5, 172066385751572, 50408808160977)))) (cond (Nat.ble r 78) (((2, 568178, 170893))) (((1, 68224, 21053)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 161413119842, 51070928041))) (((6, 45855691802793938, 14866937743719925)))) (cond (Nat.ble r 86) (((3, 302838874, 100549717))) (((5, 86033192875786, 29237209987563))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 86033192875786, 29909341941043))) (((5, 344132771503144, 122325914540901)))) (cond (Nat.ble r 94) (((1, 4264, 1549))) (((4, 161413119842, 59898212471))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((1, 34112, 12925))) (((3, 302838874, 117111243)))) (cond (Nat.ble r 102) (((3, 605677748, 238954293))) (((5, 172066385751572, 69228569084733))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 86033192875786, 35286416495713))) (((3, 4845421984, 2025199325)))) (cond (Nat.ble r 110) (((2, 2272712, 967661))) (((3, 302838874, 131306815)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 161413119842, 71247568021))) (((4, 161413119842, 72508612509)))) (cond (Nat.ble r 118) (((4, 161413119842, 73769639141))) (((2, 9090848, 4225757))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 172066385751572, 81326982101033))) (((5, 172066385751572, 82671255489397)))) (cond (Nat.ble r 126) (((1, 2132, 1041))) (((5, 86033192875786, 42679896356649))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 302838874, 152600165))) (((4, 161413119842, 82596932499)))) (cond (Nat.ble r 134) (((1, 17056, 8861))) (((3, 2422710992, 1277583677))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((2, 9090848, 4864957))) (((5, 86033192875786, 46712702299435)))) (cond (Nat.ble r 142) (((3, 302838874, 166795687))) (((2, 1136356, 634753)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 86033192875786, 48729102864799))) (((4, 645652479368, 370741009957)))) (cond (Nat.ble r 150) (((4, 161413119842, 93946279121))) (((3, 1211355496, 714501557))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 2422710992, 1447930477))) (((6, 91711383605587876, 55527702126547085)))) (cond (Nat.ble r 158) (((2, 1136356, 696897))) (((2, 4545424, 2823101))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((2, 1136356, 714653))) (((4, 161413119842, 102773572479)))) (cond (Nat.ble r 166) (((3, 302838874, 195186865))) (((5, 86033192875786, 56122582761313))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 1211355496, 799674957))) (((4, 322826239684, 215635464949)))) (cond (Nat.ble r 174) (((3, 605677748, 409301093))) (((4, 161413119842, 110339812355)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 4545424, 3142701))) (((5, 86033192875786, 60155388686243)))) (cond (Nat.ble r 182) (((5, 86033192875786, 60827515881099))) (((3, 605677748, 432960497))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 86033192875786, 62171789269463))) (((5, 86033192875786, 62843925963645)))) (cond (Nat.ble r 190) (((1, 1066, 787))) (((3, 1211355496, 903775853)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 161413119842, 121689167905))) (((5, 86033192875786, 65532463240913)))) (cond (Nat.ble r 198) (((2, 1136356, 874453))) (((4, 322826239684, 250944584881))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 605677748, 475547197))) (((6, 45855691802793938, 36361793276297339)))) (cond (Nat.ble r 206) (((1, 8528, 6829))) (((2, 568178, 459421)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 1211355496, 988949253))) (((5, 172066385751572, 141819075591433)))) (cond (Nat.ble r 214) (((2, 4545424, 3781901))) (((4, 322826239684, 271121224861))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 322826239684, 273643295981))) (((6, 45855691802793938, 39227774013972027)))) (cond (Nat.ble r 222) (((2, 568178, 490493))) (((3, 605677748, 527597645))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 568178, 499371))) (((2, 18181696, 16121917)))) (cond (Nat.ble r 230) (((4, 161413119842, 144387879005))) (((6, 45855691802793938, 41377259562478313))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 322826239684, 293819935961))) (((4, 161413119842, 148171012435)))) (cond (Nat.ble r 238) (((3, 302838874, 280360265))) (((2, 2272712, 2121773)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((3, 605677748, 570184345))) (((3, 2422710992, 2299664877)))) (cond (Nat.ble r 246) (((3, 1211355496, 1159296053))) (((3, 302838874, 292189967))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((6, 45855691802793938, 44601486631322263))) (((6, 45855691802793938, 44959735489321269)))) (cond (Nat.ble r 254) (((2, 568178, 561515))) (((4, 322826239684, 321562824745)))))))))
private lemma check_mac_533m_k69 : checkMacTable 533 false mac_533m_k69 = true := by decide
private lemma hpow_533m_k69 : fastPowR 533 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_533m_k69 : List (ℕ × ℕ) := [(69, 131)]
private lemma ksB_533m_k69_sort : strictSorted (ksB_533m_k69.map Prod.fst) = true := by decide
private lemma ksB_533m_k69_ok : ksB_533m_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 533 false kb.2 kb.1) = true := by decide
private def chk_533m_k69 (j : ℕ) : Bool := checkDRChunk 533 false mac_533m_k69 ksB_533m_k69 16 5 (j * 2 ^ 5)

private lemma dr_533m_k69_b1_0 : allTree chk_533m_k69 1 0 = true := by decide
private lemma dr_533m_k69_c_2 : allTree chk_533m_k69 0 2 = true := by decide
private lemma dr_533m_k69_emp_d0_3 : allTree chk_533m_k69 0 3 = true := by decide
private lemma dr_533m_k69_chunks_ok : allTree chk_533m_k69 2 0 = true := by
  have n_d1_2 : allTree chk_533m_k69 1 2 = true := allTree_succ_intro dr_533m_k69_c_2 dr_533m_k69_emp_d0_3
  have n_d2_0 : allTree chk_533m_k69 2 0 = true := allTree_succ_intro dr_533m_k69_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_533m_k69_empty : SyrOddCycleAny 533 (-1) 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 533) (k_hi := 69) (dOdd := 5) (dChunks := 2)
    (b := (-1)) (macT := mac_533m_k69) (ksB := ksB_533m_k69) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_533m_k69 check_mac_533m_k69 ksB_533m_k69_sort ksB_533m_k69_ok dr_533m_k69_chunks_ok (List.mem_cons_self) c

private def mac_821m_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 1106775322, 4318049))) (((3, 2213550644, 25929489)))) (cond (Nat.ble r 6) (((2, 5392328, 105293))) (((5, 746011944816202, 20395205964111))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 908662539362, 31940822943))) (((5, 746011944816202, 32051642622979)))) (cond (Nat.ble r 14) (((4, 908662539362, 46138611775))) (((4, 908662539362, 53237611587)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 1106775322, 73491507))) (((4, 1817325078724, 134870927889)))) (cond (Nat.ble r 22) (((4, 1817325078724, 149068716721))) (((3, 2213550644, 198863133))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 3634650157448, 354928926613))) (((4, 7269300314896, 766649346397)))) (cond (Nat.ble r 30) (((0, 256, 29))) (((3, 4427101288, 536073181))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 2213550644, 285329929))) (((4, 1817325078724, 248453745309)))) (cond (Nat.ble r 38) (((3, 1106775322, 159958303))) (((4, 1817325078724, 276849449613))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 908662539362, 145523640363))) (((5, 1492023889632404, 250606271450009)))) (cond (Nat.ble r 46) (((2, 1348082, 236961))) (((2, 1348082, 247493)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 908662539362, 173919344667))) (((6, 612475806694101842, 122013743389377249)))) (cond (Nat.ble r 54) (((3, 1106775322, 229131761))) (((4, 1817325078724, 390432267033))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 746011944816202, 166100655289343))) (((5, 2984047779264808, 687715529104069)))) (cond (Nat.ble r 62) (((1, 6568, 1565))) (((3, 2213550644, 544730421)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((1, 52544, 13341))) (((3, 1106775322, 289658575)))) (cond (Nat.ble r 70) (((3, 2213550644, 596610437))) (((6, 612475806694101842, 169863415770060591))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 746011944816202, 212726401840253))) (((3, 17708405152, 5187924861)))) (cond (Nat.ble r 78) (((2, 5392328, 1621885))) (((2, 5392328, 1664013)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 908662539362, 287502162087))) (((4, 908662539362, 294601098785)))) (cond (Nat.ble r 86) (((4, 908662539362, 301699993201))) (((3, 1106775322, 376125397))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 1492023889632404, 518704296782737))) (((5, 1492023889632404, 530360750756085)))) (cond (Nat.ble r 94) (((1, 3284, 1193))) (((4, 1817325078724, 674389310481))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 1106775322, 419358795))) (((4, 908662539362, 351392507495)))) (cond (Nat.ble r 102) (((1, 26272, 10365))) (((4, 908662539362, 365590359647))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 21569312, 8846685))) (((5, 746011944816202, 311806121929055)))) (cond (Nat.ble r 110) (((3, 1106775322, 471238811))) (((3, 1106775322, 479885583)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 746011944816202, 329290768175657))) (((4, 3634650157448, 1632735664821)))) (cond (Nat.ble r 118) (((4, 908662539362, 415282810621))) (((4, 908662539362, 422381768357))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 8854202576, 4184951853))) (((6, 1224951613388203684, 588545128044271245)))) (cond (Nat.ble r 126) (((2, 2696164, 1316473))) (((3, 1106775322, 549059041))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 2696164, 1358601))) (((4, 908662539362, 464975324915)))) (cond (Nat.ble r 134) (((3, 1106775322, 574999049))) (((4, 3634650157448, 1916692708269))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 4427101288, 2369169757))) (((4, 1817325078724, 986742058541)))) (cond (Nat.ble r 142) (((3, 2213550644, 1219171453))) (((3, 2213550644, 1236464997)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 10784656, 6108445))) (((5, 746011944816202, 428370488306535)))) (cond (Nat.ble r 150) (((5, 746011944816202, 434198680622071))) (((4, 908662539362, 535964585777))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 746011944816202, 445855134595419))) (((5, 746011944816202, 451683361582093)))) (cond (Nat.ble r 158) (((1, 1642, 1007))) (((4, 908662539362, 564360290081))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 908662539362, 571459205535))) (((5, 746011944816202, 474996234857445)))) (cond (Nat.ble r 166) (((2, 2696164, 1737749))) (((5, 746011944816202, 486652671474237))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 2213550644, 1461278709))) (((6, 612475806694101842, 409111777777279615)))) (cond (Nat.ble r 174) (((1, 13136, 8877))) (((1, 105088, 71837)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 4427101288, 3060904333))) (((5, 1492023889632404, 1043243962817121)))) (cond (Nat.ble r 182) (((2, 10784656, 7625037))) (((5, 746011944816202, 533278418025147))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 1817325078724, 1313292637509))) (((6, 612475806694101842, 447391515695661083)))) (cond (Nat.ble r 190) (((2, 1348082, 995257))) (((4, 908662539362, 677943107501)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 1348082, 1016321))) (((2, 43138624, 32859293)))) (cond (Nat.ble r 198) (((4, 908662539362, 699239854069))) (((5, 1492023889632404, 1159808329152525))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 1817325078724, 1426875454929))) (((4, 908662539362, 720536664111)))) (cond (Nat.ble r 206) (((3, 1106775322, 886279557))) (((3, 1106775322, 894926329)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 2213550644, 1807145997))) (((3, 8854202576, 7297757549)))) (cond (Nat.ble r 214) (((3, 4427101288, 3683465349))) (((2, 21569312, 18114749))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((6, 612475806694101842, 519166017176364459))) (((6, 612475806694101842, 523950991532423813)))) (cond (Nat.ble r 222) (((2, 1348082, 1163767))) (((5, 746011944816202, 649842784360551))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 5392328, 4739325))) (((3, 4427101288, 3925572605)))) (cond (Nat.ble r 230) (((2, 1348082, 1205895))) (((3, 8854202576, 7989492125))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 1106775322, 1007333185))) (((4, 3634650157448, 3336477926125)))) (cond (Nat.ble r 238) (((2, 2696164, 2496045))) (((2, 2696164, 2517109)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 1817325078724, 1710832498377))) (((5, 746011944816202, 708124967612611)))) (cond (Nat.ble r 246) (((3, 2213550644, 2118426505))) (((3, 4427101288, 4271439893))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 908662539362, 883811953595))) (((7, 502842637295857612282, 493019093710102152213)))) (cond (Nat.ble r 254) (((3, 1106775322, 1093799827))) (((2, 10784656, 10742477)))))))))
private lemma check_mac_821m_k69 : checkMacTable 821 false mac_821m_k69 = true := by decide
private lemma hpow_821m_k69 : fastPowR 821 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_821m_k69 : List (ℕ × ℕ) := [(69, 23)]
private lemma ksB_821m_k69_sort : strictSorted (ksB_821m_k69.map Prod.fst) = true := by decide
private lemma ksB_821m_k69_ok : ksB_821m_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 821 false kb.2 kb.1) = true := by decide
private def chk_821m_k69 (j : ℕ) : Bool := checkDRChunk 821 false mac_821m_k69 ksB_821m_k69 16 5 (j * 2 ^ 5)

private lemma dr_821m_k69_c_0 : allTree chk_821m_k69 0 0 = true := by decide
private lemma dr_821m_k69_chunks_ok : allTree chk_821m_k69 0 0 = true := dr_821m_k69_c_0
private lemma dr_821m_k69_empty : SyrOddCycleAny 821 (-1) 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 821) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_821m_k69) (ksB := ksB_821m_k69) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_821m_k69 check_mac_821m_k69 ksB_821m_k69_sort ksB_821m_k69_ok dr_821m_k69_chunks_ok (List.mem_cons_self) c

private def mac_1227m_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 4533235139682, 17693494295))) (((1, 9816, 115)))) (cond (Nat.ble r 6) (((4, 9066470279364, 177050586475))) (((1, 78528, 2147))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((6, 6824916966610301778, 239916723979310965))) (((3, 3694568166, 158739137)))) (cond (Nat.ble r 14) (((4, 4533235139682, 230188891429))) (((6, 6824916966610301778, 399875679910518661)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 11124559032779628, 738704774548963))) (((3, 7389136332, 548388631)))) (cond (Nat.ble r 22) (((3, 7389136332, 606116527))) (((5, 5562279516389814, 499718284434757))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 36265881117456, 3541474309123))) (((3, 7389136332, 779299295)))) (cond (Nat.ble r 30) (((4, 9066470279364, 1027032175319))) (((3, 7389136332, 894754627))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 4533235139682, 584347886755))) (((1, 4908, 671)))) (cond (Nat.ble r 38) (((2, 24088464, 3481459))) (((4, 4533235139682, 690595561549))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 5562279516389814, 890816091936103))) (((1, 39264, 6595)))) (cond (Nat.ble r 46) (((4, 9066470279364, 1593686567779))) (((5, 5562279516389814, 1021181989190551)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 9066470279364, 1735350165971))) (((2, 6022116, 1199699)))) (cond (Nat.ble r 54) (((2, 6022116, 1246747))) (((3, 3694568166, 793743079))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 22249118065559256, 4953834246841867))) (((5, 5562279516389814, 1281913783699447)))) (cond (Nat.ble r 62) (((5, 5562279516389814, 1325369179106933))) (((5, 5562279516389814, 1368824458964761)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 9066470279364, 2302004558431))) (((3, 3694568166, 966925693)))) (cond (Nat.ble r 70) (((3, 14778272664, 3983159179))) (((3, 3694568166, 1024653589))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 18132940558728, 5170663509323))) (((4, 4533235139682, 1328081706019)))) (cond (Nat.ble r 78) (((2, 48176928, 14490563))) (((4, 18132940558728, 5595654209419)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 5562279516389814, 1759922266371935))) (((3, 3694568166, 1197836357)))) (cond (Nat.ble r 86) (((3, 3694568166, 1226700305))) (((4, 4533235139682, 1540577150393))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 11124559032779628, 3867487002518387))) (((3, 3694568166, 1313291689)))) (cond (Nat.ble r 94) (((3, 29556545328, 10737244483))) (((3, 3694568166, 1371019355))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 96353856, 36508771))) (((1, 2454, 949)))) (cond (Nat.ble r 102) (((3, 7389136332, 2915221631))) (((2, 12044232, 4845883))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 4533235139682, 1859320269791))) (((3, 3694568166, 1544202199)))) (cond (Nat.ble r 110) (((3, 14778272664, 6292264283))) (((4, 4533235139682, 1965567944815)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 29556545328, 13046349587))) (((1, 19632, 8819)))) (cond (Nat.ble r 118) (((1, 157056, 71779))) (((4, 4533235139682, 2107231542853))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((7, 8374173118030840281606, 3958078559461107365755))) (((4, 4533235139682, 2178063294863)))) (cond (Nat.ble r 126) (((6, 6824916966610301778, 3332457224416782235))) (((4, 4533235139682, 2248895141045))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 14778272664, 7446816835))) (((2, 3011058, 1540805)))) (cond (Nat.ble r 134) (((5, 5562279516389814, 2889760292997319))) (((2, 3011058, 1587853))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((5, 11124559032779628, 5953341821164567))) (((2, 12044232, 6539603)))) (cond (Nat.ble r 142) (((3, 7389136332, 4069774183))) (((5, 11124559032779628, 6214073615673463)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((6, 6824916966610301778, 3865653862490939689))) (((4, 4533235139682, 2603053994959)))) (cond (Nat.ble r 150) (((4, 4533235139682, 2638470059155))) (((4, 9066470279364, 5347771870627))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 5562279516389814, 3324313380356647))) (((4, 4533235139682, 2744717687323)))) (cond (Nat.ble r 158) (((5, 5562279516389814, 3411223997753113))) (((4, 4533235139682, 2815549533505))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 7389136332, 4647050459))) (((2, 3011058, 1917187)))) (cond (Nat.ble r 166) (((3, 3694568166, 2381252857))) (((3, 7389136332, 4820233303))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 9066470279364, 5985258109423))) (((2, 3011058, 2011283)))) (cond (Nat.ble r 174) (((5, 5562279516389814, 3758866467527323))) (((4, 9066470279364, 6197753459471)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 5562279516389814, 3845777085018115))) (((3, 3694568166, 2583299419)))) (cond (Nat.ble r 182) (((3, 3694568166, 2612163367))) (((2, 24088464, 17219411))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((6, 6824916966610301778, 4932047138523893591))) (((4, 9066470279364, 6622744159567)))) (cond (Nat.ble r 190) (((4, 18132940558728, 13387152199843))) (((4, 9066470279364, 6764407851931)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 5562279516389814, 4193419554792325))) (((2, 6022116, 4587139)))) (cond (Nat.ble r 198) (((4, 4533235139682, 3488451647999))) (((2, 6022116, 4681235))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((5, 5562279516389814, 4367240789679737))) (((3, 7389136332, 5859330523)))) (cond (Nat.ble r 206) (((3, 3694568166, 2958529133))) (((5, 5562279516389814, 4497606686934185)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 18132940558728, 14803788181147))) (((2, 12044232, 9927043)))) (cond (Nat.ble r 214) (((2, 12044232, 10021139))) (((3, 14778272664, 12411392731))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((6, 6824916966610301778, 5785161759350181313))) (((2, 24088464, 20606851)))) (cond (Nat.ble r 222) (((4, 4533235139682, 3913442442421))) (((2, 48176928, 41966467))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 3694568166, 3247167271))) (((0, 256, 227)))) (cond (Nat.ble r 230) (((4, 4533235139682, 4055106040459))) (((3, 3694568166, 3333758693))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 59113090656, 53801960419))) (((2, 6022116, 5528095)))) (cond (Nat.ble r 238) (((4, 4533235139682, 4196769638651))) (((3, 29556545328, 27593711587)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 4533235139682, 4267601437747))) (((2, 3011058, 2858143)))) (cond (Nat.ble r 246) (((2, 3011058, 2881667))) (((3, 7389136332, 7129338407))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((6, 13649833933220603556, 13276552760352938071))) (((3, 14778272664, 14489587171)))) (cond (Nat.ble r 254) (((5, 11124559032779628, 10994157632798587))) (((3, 14778272664, 14720497835)))))))))
private lemma check_mac_1227m_k69 : checkMacTable 1227 false mac_1227m_k69 = true := by decide
private lemma hpow_1227m_k69 : fastPowR 1227 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1227m_k69 : List (ℕ × ℕ) := [(69, 24)]
private lemma ksB_1227m_k69_sort : strictSorted (ksB_1227m_k69.map Prod.fst) = true := by decide
private lemma ksB_1227m_k69_ok : ksB_1227m_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 1227 false kb.2 kb.1) = true := by decide
private def chk_1227m_k69 (j : ℕ) : Bool := checkDRChunk 1227 false mac_1227m_k69 ksB_1227m_k69 16 5 (j * 2 ^ 5)

private lemma dr_1227m_k69_c_0 : allTree chk_1227m_k69 0 0 = true := by decide
private lemma dr_1227m_k69_chunks_ok : allTree chk_1227m_k69 0 0 = true := dr_1227m_k69_c_0
private lemma dr_1227m_k69_empty : SyrOddCycleAny 1227 (-1) 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 1227) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_1227m_k69) (ksB := ksB_1227m_k69) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_1227m_k69 check_mac_1227m_k69 ksB_1227m_k69_sort ksB_1227m_k69_ok dr_1227m_k69_chunks_ok (List.mem_cons_self) c

private def mac_1485m_k69 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 38904138405000, 151866678397))) (((4, 77808276810000, 911610795397)))) (cond (Nat.ble r 6) (((0, 256, 5))) (((2, 35283600, 964693))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 17641800, 620173))) (((5, 14443161382856250, 620566547109547)))) (cond (Nat.ble r 14) (((2, 8820900, 447913))) (((5, 28886322765712500, 1692481887295897)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 9726034601250, 645843832177))) (((6, 21448094653541531250, 1591794280381263997)))) (cond (Nat.ble r 22) (((2, 4410450, 361783))) (((3, 13099036500, 1176832057))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 14443161382856250, 1410426883859647))) (((5, 28886322765712500, 3046528267076497)))) (cond (Nat.ble r 30) (((3, 6549518250, 741920293))) (((2, 70567200, 8545061))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 14443161382856250, 1861775677211917))) (((5, 57772645531425000, 7898451707010397)))) (cond (Nat.ble r 38) (((1, 11880, 1717))) (((3, 26198073000, 3991043677))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 6549518250, 1048929007))) (((2, 141134400, 23705797)))) (cond (Nat.ble r 46) (((4, 9726034601250, 1709628797497))) (((3, 52396146000, 9619466917)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 14443161382856250, 2764473263640247))) (((4, 9726034601250, 1937582837159)))) (cond (Nat.ble r 54) (((2, 17641800, 3652357))) (((1, 190080, 40837))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 35283600, 7856021))) (((3, 52396146000, 12075536261)))) (cond (Nat.ble r 62) (((4, 9726034601250, 2317505960261))) (((3, 26198073000, 6447113021)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 28886322765712500, 7334341700137897))) (((5, 28886322765712500, 7560016199219261)))) (cond (Nat.ble r 70) (((1, 5940, 1601))) (((3, 13099036500, 3632901401))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 13099036500, 3735237577))) (((3, 26198073000, 7675147693)))) (cond (Nat.ble r 78) (((2, 4410450, 1326569))) (((5, 14443161382856250, 4457031289362011)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 70567200, 22327717))) (((4, 38904138405000, 12613348649261)))) (cond (Nat.ble r 86) (((3, 6549518250, 2174627317))) (((3, 6549518250, 2225795591))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 26198073000, 9107854717))) (((5, 14443161382856250, 5134054479252311)))) (cond (Nat.ble r 94) (((4, 9726034601250, 3533260285417))) (((3, 13099036500, 4860936073))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 52396146000, 19853088997))) (((6, 42896189307083062500, 16588647719225985397)))) (cond (Nat.ble r 102) (((2, 8820900, 3480097))) (((4, 19452069202500, 7826367230797))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((1, 95040, 38981))) (((3, 13099036500, 5474953409)))) (cond (Nat.ble r 110) (((2, 17641800, 7511501))) (((4, 19452069202500, 8434244393561)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 26198073000, 11563924061))) (((5, 14443161382856250, 6488100858895177)))) (cond (Nat.ble r 118) (((3, 13099036500, 5986634197))) (((2, 8820900, 4100317))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 13099036500, 6191306921))) (((4, 19452069202500, 9346060137521)))) (cond (Nat.ble r 126) (((5, 14443161382856250, 7052286696701647))) (((4, 19452069202500, 9649998718717))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 14443161382856250, 7277961195783011))) (((5, 14443161382856250, 7390798445323693)))) (cond (Nat.ble r 134) (((1, 2970, 1543))) (((3, 6549518250, 3453830263))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 6549518250, 3504998351))) (((4, 19452069202500, 10561814462677)))) (cond (Nat.ble r 142) (((3, 6549518250, 3607334527))) (((6, 21448094653541531250, 11980715128087969147)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 13099036500, 7419341593))) (((5, 28886322765712500, 16586992063504417)))) (cond (Nat.ble r 150) (((1, 23760, 13829))) (((4, 9726034601250, 5736815102947))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 19452069202500, 11625599427997))) (((6, 21448094653541531250, 12986094565075064647)))) (cond (Nat.ble r 158) (((2, 35283600, 21638677))) (((3, 6549518250, 4067847599))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 19452069202500, 12233476590761))) (((6, 21448094653541531250, 13656347522998375511)))) (cond (Nat.ble r 166) (((2, 4410450, 2842661))) (((4, 9726034601250, 6344692265711))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 8820900, 5823149))) (((3, 6549518250, 4374856267)))) (cond (Nat.ble r 174) (((3, 13099036500, 8852048617))) (((4, 9726034601250, 6648630847093)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 19452069202500, 13449230915917))) (((3, 104792292000, 73272459397)))) (cond (Nat.ble r 182) (((3, 6549518250, 4630696661))) (((2, 4410450, 3152771))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 6549518250, 4733033023))) (((4, 9726034601250, 7104538719073)))) (cond (Nat.ble r 190) (((3, 26198073000, 19341476797))) (((4, 9726034601250, 7256508009671)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((6, 21448094653541531250, 16169796039123154147))) (((6, 21448094653541531250, 16337359354691066917)))) (cond (Nat.ble r 198) (((2, 4410450, 3393967))) (((4, 9726034601250, 7560446590867))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 9726034601250, 7636431201547))) (((4, 9726034601250, 7712415881651)))) (cond (Nat.ble r 206) (((1, 47520, 38053))) (((4, 38904138405000, 31457540688997)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 6549518250, 5347050359))) (((5, 14443161382856250, 11904286377466271)))) (cond (Nat.ble r 214) (((2, 8820900, 7339241))) (((2, 17641800, 14816309))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 9726034601250, 8244308364311))) (((4, 38904138405000, 33281172176917)))) (cond (Nat.ble r 222) (((3, 13099036500, 11308117961))) (((4, 9726034601250, 8472262334827))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 9726034601250, 8548246945693))) (((7, 31850420560509173906250, 28242281211779881110397)))) (cond (Nat.ble r 230) (((3, 6549518250, 5858731147))) (((5, 14443161382856250, 13032658360294897))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 4410450, 4014187))) (((4, 9726034601250, 8928170206807)))) (cond (Nat.ble r 238) (((3, 6549518250, 6063403871))) (((5, 14443161382856250, 13484007153647167)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 9726034601250, 9156124108271))) (((4, 19452069202500, 18464217576193)))) (cond (Nat.ble r 246) (((4, 9726034601250, 9308093191897))) (((3, 6549518250, 6319244497))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 9726034601250, 9460062689467))) (((5, 14443161382856250, 14161030343537467)))) (cond (Nat.ble r 254) (((4, 19452069202500, 19224063822397))) (((5, 14443161382856250, 14386704740075497)))))))))
private lemma check_mac_1485m_k69 : checkMacTable 1485 false mac_1485m_k69 = true := by decide
private lemma hpow_1485m_k69 : fastPowR 1485 10 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_1485m_k69 : List (ℕ × ℕ) := [(69, 64)]
private lemma ksB_1485m_k69_sort : strictSorted (ksB_1485m_k69.map Prod.fst) = true := by decide
private lemma ksB_1485m_k69_ok : ksB_1485m_k69.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 69 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 1485 false kb.2 kb.1) = true := by decide
private def chk_1485m_k69 (j : ℕ) : Bool := checkDRChunk 1485 false mac_1485m_k69 ksB_1485m_k69 16 5 (j * 2 ^ 5)

private lemma dr_1485m_k69_c_0 : allTree chk_1485m_k69 0 0 = true := by decide
private lemma dr_1485m_k69_chunks_ok : allTree chk_1485m_k69 0 0 = true := dr_1485m_k69_c_0
private lemma dr_1485m_k69_empty : SyrOddCycleAny 1485 (-1) 69 → False := by
  intro c
  exact checkDRList4096_sound (a := 1485) (k_hi := 69) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_1485m_k69) (ksB := ksB_1485m_k69) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_1485m_k69 check_mac_1485m_k69 ksB_1485m_k69_sort ksB_1485m_k69_ok dr_1485m_k69_chunks_ok (List.mem_cons_self) c

private lemma k69_173_1501_empty :
    ∀ a : ℕ, 173 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 69 → False := by
  have hpow : (1501 : ℕ) ^ 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 173 ∧ b = 1
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_173p_k69_empty c
  by_cases he1 : a = 241 ∧ b = 1
  · rcases he1 with ⟨rfl, rfl⟩
    exact dr_241p_k69_empty c
  by_cases he2 : a = 283 ∧ b = 1
  · rcases he2 with ⟨rfl, rfl⟩
    exact dr_283p_k69_empty c
  by_cases he3 : a = 353 ∧ b = 1
  · rcases he3 with ⟨rfl, rfl⟩
    exact dr_353p_k69_empty c
  by_cases he4 : a = 423 ∧ b = 1
  · rcases he4 with ⟨rfl, rfl⟩
    exact dr_423p_k69_empty c
  by_cases he5 : a = 699 ∧ b = 1
  · rcases he5 with ⟨rfl, rfl⟩
    exact dr_699p_k69_empty c
  by_cases he6 : a = 1343 ∧ b = 1
  · rcases he6 with ⟨rfl, rfl⟩
    exact dr_1343p_k69_empty c
  by_cases he7 : a = 313 ∧ b = (-1)
  · rcases he7 with ⟨rfl, rfl⟩
    exact dr_313m_k69_empty c
  by_cases he8 : a = 375 ∧ b = (-1)
  · rcases he8 with ⟨rfl, rfl⟩
    exact dr_375m_k69_empty c
  by_cases he9 : a = 533 ∧ b = (-1)
  · rcases he9 with ⟨rfl, rfl⟩
    exact dr_533m_k69_empty c
  by_cases he10 : a = 821 ∧ b = (-1)
  · rcases he10 with ⟨rfl, rfl⟩
    exact dr_821m_k69_empty c
  by_cases he11 : a = 1227 ∧ b = (-1)
  · rcases he11 with ⟨rfl, rfl⟩
    exact dr_1227m_k69_empty c
  by_cases he12 : a = 1485 ∧ b = (-1)
  · rcases he12 with ⟨rfl, rfl⟩
    exact dr_1485m_k69_empty c
  have hpa : a ^ 69 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 69) hpow
  let j := (a - 173) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 173 = a := by omega
  have hp := allTree_sound checkK69_173_1501 10 0 k69_173_1501_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK69_173_1501] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 69 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · exact False.elim (he1 ⟨rfl, rfl⟩)
      · exact False.elim (he2 ⟨rfl, rfl⟩)
      · exact False.elim (he3 ⟨rfl, rfl⟩)
      · exact False.elim (he4 ⟨rfl, rfl⟩)
      · exact False.elim (he5 ⟨rfl, rfl⟩)
      · exact False.elim (he6 ⟨rfl, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | hok
      · exact False.elim (he7 ⟨rfl, rfl⟩)
      · exact False.elim (he8 ⟨rfl, rfl⟩)
      · exact False.elim (he9 ⟨rfl, rfl⟩)
      · exact False.elim (he10 ⟨rfl, rfl⟩)
      · exact False.elim (he11 ⟨rfl, rfl⟩)
      · exact False.elim (he12 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 69` empty across `[3..1,501]` (`1,500` sign-cases, `ZERO` PNT). -/
theorem unbounded_sixtyNine_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 69 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha_cut : a ≤ 171
  · exact unbounded_sixtyNine_odd_step_3_to_171_complete a ha3 ha_cut ha_odd b hb c
  · exact k69_173_1501_empty a (by omega) ha1501 ha_odd b hb c

private def checkK70_3_159 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 159 then ((a == 3 || a == 105) || checkFixedKSign a true 70 7 []) && checkFixedKSign a false 70 7 [] else true

private lemma k70_3_159_s0 : allTree checkK70_3_159 4 0 = true := by decide
private lemma k70_3_159_s1 : allTree checkK70_3_159 4 16 = true := by decide
private lemma k70_3_159_s2 : allTree checkK70_3_159 4 32 = true := by decide
private lemma k70_3_159_s3 : allTree checkK70_3_159 4 48 = true := by decide
private lemma k70_3_159_s4 : allTree checkK70_3_159 4 64 = true := by decide
private lemma k70_3_159_s5 : allTree checkK70_3_159 4 80 = true := by decide
private lemma k70_3_159_s6 : allTree checkK70_3_159 4 96 = true := by decide
private lemma k70_3_159_s7 : allTree checkK70_3_159 4 112 = true := by decide
private lemma k70_3_159_all_ok : allTree checkK70_3_159 7 0 = true := by
  have q_4_0 := allTree_succ_intro k70_3_159_s0 k70_3_159_s1
  have q_4_2 := allTree_succ_intro k70_3_159_s2 k70_3_159_s3
  have q_4_4 := allTree_succ_intro k70_3_159_s4 k70_3_159_s5
  have q_4_6 := allTree_succ_intro k70_3_159_s6 k70_3_159_s7
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  have q_5_2 := allTree_succ_intro q_4_4 q_4_6
  exact allTree_succ_intro q_5_0 q_5_2

private def mac_3p_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 108, 1))) (((3, 54, 1)))) (cond (Nat.ble r 6) (((2, 36, 1))) (((4, 162, 5))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 324, 13))) (((3, 108, 5)))) (cond (Nat.ble r 14) (((2, 18, 1))) (((3, 864, 53)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 72, 5))) (((4, 162, 13)))) (cond (Nat.ble r 22) (((1, 12, 1))) (((3, 54, 5))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 162, 17))) (((6, 1458, 161)))) (cond (Nat.ble r 30) (((3, 108, 13))) (((5, 972, 121))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 216, 29))) (((2, 36, 5)))) (cond (Nat.ble r 38) (((3, 108, 17))) (((4, 648, 101))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 972, 161))) (((3, 216, 37)))) (cond (Nat.ble r 46) (((2, 72, 13))) (((5, 486, 91)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 54, 11))) (((3, 54, 11)))) (cond (Nat.ble r 54) (((1, 24, 5))) (((5, 486, 107))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 162, 37))) (((3, 432, 101)))) (cond (Nat.ble r 62) (((3, 216, 53))) (((5, 1944, 485)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((2, 144, 37))) (((3, 108, 29)))) (cond (Nat.ble r 70) (((2, 18, 5))) (((5, 486, 137))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 162, 47))) (((2, 288, 85)))) (cond (Nat.ble r 78) (((3, 54, 17))) (((4, 324, 101)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 162, 53))) (((5, 486, 161)))) (cond (Nat.ble r 86) (((0, 256, 85))) (((3, 108, 37))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 54, 19))) (((5, 486, 175)))) (cond (Nat.ble r 94) (((2, 144, 53))) (((4, 1296, 485))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 324, 125))) (((2, 18, 7)))) (cond (Nat.ble r 102) (((2, 72, 29))) (((6, 1458, 593))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 648, 269))) (((4, 324, 137)))) (cond (Nat.ble r 110) (((4, 162, 71))) (((5, 972, 425)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((1, 192, 85))) (((3, 108, 49)))) (cond (Nat.ble r 118) (((2, 36, 17))) (((3, 216, 101))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 486, 233))) (((4, 324, 157)))) (cond (Nat.ble r 126) (((4, 324, 161))) (((6, 2916, 1457))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 162, 83))) (((2, 72, 37)))) (cond (Nat.ble r 134) (((3, 54, 29))) (((3, 432, 229))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((5, 486, 263))) (((4, 162, 89)))) (cond (Nat.ble r 142) (((1, 96, 53))) (((4, 162, 91)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 54, 31))) (((3, 216, 125)))) (cond (Nat.ble r 150) (((2, 18, 11))) (((2, 576, 341))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 108, 65))) (((5, 972, 593)))) (cond (Nat.ble r 158) (((4, 162, 101))) (((6, 1458, 911))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 162, 103))) (((3, 54, 35)))) (cond (Nat.ble r 166) (((4, 162, 107))) (((5, 486, 319))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((6, 1458, 971))) (((4, 162, 109)))) (cond (Nat.ble r 174) (((3, 54, 37))) (((4, 648, 445)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 36, 25))) (((2, 144, 101)))) (cond (Nat.ble r 182) (((2, 18, 13))) (((4, 324, 233))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 216, 157))) (((4, 162, 119)))) (cond (Nat.ble r 190) (((4, 162, 121))) (((6, 1458, 1093)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 54, 41))) (((4, 162, 125)))) (cond (Nat.ble r 198) (((1, 48, 37))) (((4, 324, 253))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 432, 341))) (((3, 54, 43)))) (cond (Nat.ble r 206) (((2, 36, 29))) (((5, 486, 395)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 108, 89))) (((4, 324, 269)))) (cond (Nat.ble r 214) (((1, 6, 5))) (((4, 162, 137))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 288, 245))) (((4, 648, 557)))) (cond (Nat.ble r 222) (((3, 54, 47))) (((5, 486, 425))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 486, 431))) (((1, 384, 341)))) (cond (Nat.ble r 230) (((3, 54, 49))) (((5, 972, 881))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 486, 445))) (((5, 486, 449)))) (cond (Nat.ble r 238) (((3, 108, 101))) (((6, 1458, 1367)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 18, 17))) (((4, 162, 155)))) (cond (Nat.ble r 246) (((3, 54, 53))) (((4, 162, 157))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 324, 317))) (((5, 486, 479)))) (cond (Nat.ble r 254) (((5, 486, 485))) (((7, 4374, 4373)))))))))
private lemma check_mac_3p_k70 : checkMacTable 3 true mac_3p_k70 = true := by decide
private lemma hpow_3p_k70 : fastPowR 3 10 70 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_3p_k70 : List (ℕ × ℕ) := [(70, 640)]
private lemma ksB_3p_k70_sort : strictSorted (ksB_3p_k70.map Prod.fst) = true := by decide
private lemma ksB_3p_k70_ok : ksB_3p_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 3 true kb.2 kb.1) = true := by decide
private def chk_3p_k70 (j : ℕ) : Bool := checkDRChunk 3 true mac_3p_k70 ksB_3p_k70 16 5 (j * 2 ^ 5)

private lemma dr_3p_k70_b2_0 : allTree chk_3p_k70 2 0 = true := by decide
private lemma dr_3p_k70_b2_4 : allTree chk_3p_k70 2 4 = true := by decide
private lemma dr_3p_k70_b1_8 : allTree chk_3p_k70 1 8 = true := by decide
private lemma dr_3p_k70_emp_d1_10 : allTree chk_3p_k70 1 10 = true := by decide
private lemma dr_3p_k70_emp_d2_12 : allTree chk_3p_k70 2 12 = true := by decide
private lemma dr_3p_k70_chunks_ok : allTree chk_3p_k70 4 0 = true := by
  have n_d3_0 : allTree chk_3p_k70 3 0 = true := allTree_succ_intro dr_3p_k70_b2_0 dr_3p_k70_b2_4
  have n_d2_8 : allTree chk_3p_k70 2 8 = true := allTree_succ_intro dr_3p_k70_b1_8 dr_3p_k70_emp_d1_10
  have n_d3_8 : allTree chk_3p_k70 3 8 = true := allTree_succ_intro n_d2_8 dr_3p_k70_emp_d2_12
  have n_d4_0 : allTree chk_3p_k70 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0
private lemma dr_3p_k70_empty : SyrOddCycleAny 3 1 70 → False := by
  intro c
  exact checkDRList_sound (a := 3) (k_hi := 70) (dOdd := 5) (dChunks := 4)
    (b := 1) (macT := mac_3p_k70) (ksB := ksB_3p_k70) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_3p_k70 check_mac_3p_k70 ksB_3p_k70_sort ksB_3p_k70_ok dr_3p_k70_chunks_ok (List.mem_cons_self) c

private def mac_105p_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 9261000, 36527))) (((3, 4630500, 54443)))) (cond (Nat.ble r 6) (((2, 44100, 863))) (((1, 840, 23))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 25525631250, 898353527))) (((3, 18522000, 796583)))) (cond (Nat.ble r 14) (((6, 2680191281250, 136205145983))) (((2, 176400, 10343)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 18522000, 1230679))) (((4, 243101250, 18052073)))) (cond (Nat.ble r 22) (((4, 243101250, 19951129))) (((1, 1680, 151))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 37044000, 3618983))) (((2, 352800, 37223)))) (cond (Nat.ble r 30) (((5, 25525631250, 2892543833))) (((2, 22050, 2671))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 705600, 90983))) (((2, 44100, 6031)))) (cond (Nat.ble r 38) (((2, 88200, 12751))) (((0, 256, 39))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((6, 5360382562500, 858702060983))) (((6, 2680191281250, 450291960983)))) (cond (Nat.ble r 46) (((5, 25525631250, 4487895773))) (((5, 25525631250, 4687369733)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((6, 2680191281250, 513107008733))) (((4, 243101250, 48439729)))) (cond (Nat.ble r 54) (((3, 2315250, 479417))) (((4, 243101250, 52239233))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((6, 2680191281250, 596862985583))) (((5, 25525631250, 5883846833)))) (cond (Nat.ble r 62) (((4, 243101250, 57935693))) (((3, 4630500, 1139723)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 25525631250, 6482085383))) (((2, 88200, 23087)))) (cond (Nat.ble r 70) (((1, 13440, 3623))) (((3, 2315250, 642233))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 51051262500, 14559522679))) (((5, 25525631250, 7479198773)))) (cond (Nat.ble r 78) (((5, 25525631250, 7678599679))) (((4, 243101250, 75029273)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 25525631250, 8077437323))) (((3, 2315250, 750737)))) (cond (Nat.ble r 86) (((4, 486202500, 161452883))) (((3, 2315250, 786923))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 25525631250, 8875113293))) (((4, 243101250, 86424293)))) (cond (Nat.ble r 94) (((4, 243101250, 88323349))) (((2, 44100, 16367))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 243101250, 92121803))) (((1, 6720, 2599)))) (cond (Nat.ble r 102) (((4, 243101250, 95920283))) (((2, 22050, 8873))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 102102525000, 41881860983))) (((5, 25525631250, 10669902679)))) (cond (Nat.ble r 110) (((4, 243101250, 103517177))) (((4, 243101250, 105416929)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 25525631250, 11268141229))) (((4, 486202500, 218430083)))) (cond (Nat.ble r 118) (((3, 4630500, 2116459))) (((3, 2315250, 1076329))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 25525631250, 12065817199))) (((4, 243101250, 116811949)))) (cond (Nat.ble r 126) (((3, 2315250, 1130581))) (((2, 88200, 43759))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 243101250, 122509459))) (((4, 243101250, 124408883)))) (cond (Nat.ble r 134) (((3, 2315250, 1202933))) (((2, 22050, 11629))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 1944810000, 1040850983))) (((4, 243101250, 132005777)))) (cond (Nat.ble r 142) (((5, 51051262500, 28120014983))) (((3, 2315250, 1293377)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 243101250, 137703287))) (((3, 4630500, 2659099)))) (cond (Nat.ble r 150) (((3, 9261000, 5390543))) (((2, 22050, 13007))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 243101250, 145300201))) (((3, 2315250, 1401901)))) (cond (Nat.ble r 158) (((4, 486202500, 298197323))) (((1, 3360, 2087))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 2315250, 1456163))) (((3, 2315250, 1474253)))) (cond (Nat.ble r 166) (((3, 2315250, 1492339))) (((1, 210, 137))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((7, 281420084531250, 185791900467233))) (((5, 51051262500, 34102620983)))) (cond (Nat.ble r 174) (((4, 486202500, 328584979))) (((4, 486202500, 332384483)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 51051262500, 35299098083))) (((3, 9261000, 6475823)))) (cond (Nat.ble r 182) (((2, 176400, 124727))) (((3, 4630500, 3310283))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 51051262500, 36894450023))) (((4, 486202500, 355174523)))) (cond (Nat.ble r 190) (((3, 4630500, 3418787))) (((4, 243101250, 181386083)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 486202500, 366569543))) (((3, 2315250, 1763659)))) (cond (Nat.ble r 198) (((2, 22050, 16969))) (((2, 44100, 34283))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((6, 2680191281250, 2104470581273))) (((4, 486202500, 385562179)))) (cond (Nat.ble r 206) (((4, 972405000, 778720583))) (((3, 4630500, 3744379)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 486202500, 396957199))) (((2, 176400, 145399)))) (cond (Nat.ble r 214) (((5, 25525631250, 21239091983))) (((2, 44100, 37039))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 486202500, 412151027))) (((3, 4630500, 3961427)))) (cond (Nat.ble r 222) (((3, 9261000, 7995199))) (((3, 2315250, 2016893))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 4630500, 4069951))) (((2, 22050, 19553)))) (cond (Nat.ble r 230) (((3, 4630500, 4142303))) (((1, 420, 379))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((6, 2680191281250, 2439494491429))) (((4, 972405000, 892674983)))) (cond (Nat.ble r 238) (((3, 18522000, 17148023))) (((3, 9261000, 8646383)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 972405000, 915465023))) (((5, 25525631250, 24230394983)))) (cond (Nat.ble r 246) (((4, 243101250, 232664723))) (((2, 88200, 85103))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 972405000, 945852679))) (((3, 9261000, 9080479)))) (cond (Nat.ble r 254) (((2, 352800, 348679))) (((3, 2315250, 2306299)))))))))
private lemma check_mac_105p_k70 : checkMacTable 105 true mac_105p_k70 = true := by decide
private lemma hpow_105p_k70 : fastPowR 105 10 70 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_105p_k70 : List (ℕ × ℕ) := [(70, 342)]
private lemma ksB_105p_k70_sort : strictSorted (ksB_105p_k70.map Prod.fst) = true := by decide
private lemma ksB_105p_k70_ok : ksB_105p_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 105 true kb.2 kb.1) = true := by decide
private def chk_105p_k70 (j : ℕ) : Bool := checkDRChunk 105 true mac_105p_k70 ksB_105p_k70 16 5 (j * 2 ^ 5)

private lemma dr_105p_k70_b2_0 : allTree chk_105p_k70 2 0 = true := by decide
private lemma dr_105p_k70_b1_4 : allTree chk_105p_k70 1 4 = true := by decide
private lemma dr_105p_k70_emp_d1_6 : allTree chk_105p_k70 1 6 = true := by decide
private lemma dr_105p_k70_chunks_ok : allTree chk_105p_k70 3 0 = true := by
  have n_d2_4 : allTree chk_105p_k70 2 4 = true := allTree_succ_intro dr_105p_k70_b1_4 dr_105p_k70_emp_d1_6
  have n_d3_0 : allTree chk_105p_k70 3 0 = true := allTree_succ_intro dr_105p_k70_b2_0 n_d2_4
  exact n_d3_0
private lemma dr_105p_k70_empty : SyrOddCycleAny 105 1 70 → False := by
  intro c
  exact checkDRList_sound (a := 105) (k_hi := 70) (dOdd := 5) (dChunks := 3)
    (b := 1) (macT := mac_105p_k70) (ksB := ksB_105p_k70) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_105p_k70 check_mac_105p_k70 ksB_105p_k70_sort ksB_105p_k70_ok dr_105p_k70_chunks_ok (List.mem_cons_self) c

private lemma unbounded_seventy_odd_step_3_to_159_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 159 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 70 → False := by
  have hpow : (159 : ℕ) ^ 70 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 3 ∧ b = 1
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_3p_k70_empty c
  by_cases he1 : a = 105 ∧ b = 1
  · rcases he1 with ⟨rfl, rfl⟩
    exact dr_105p_k70_empty c
  have hpa : a ^ 70 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 70) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK70_3_159 7 0 k70_3_159_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK70_3_159] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign a (decide (b = 1)) 70 7 [] = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp1
      rcases hp1 with rfl | rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · exact False.elim (he1 ⟨rfl, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  obtain ⟨_, _, hmem⟩ := checkFixedKSign_sound (by omega) hb (by decide) (by decide) hpa hchk c
  simp at hmem

private def checkK70_161_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 161
  if a ≤ 1501 then ((a == 181 || a == 473 || a == 497) || checkFixedKSign4096Fast a true 70) && ((a == 251 || a == 269 || a == 297 || a == 309 || a == 355 || a == 373 || a == 437 || a == 507 || a == 643 || a == 717) || checkFixedKSign4096Fast a false 70) else true

private lemma k70_161_1501_s0 : allTree checkK70_161_1501 5 0 = true := by decide
private lemma k70_161_1501_s1 : allTree checkK70_161_1501 5 32 = true := by decide
private lemma k70_161_1501_s2 : allTree checkK70_161_1501 5 64 = true := by decide
private lemma k70_161_1501_s3 : allTree checkK70_161_1501 5 96 = true := by decide
private lemma k70_161_1501_s4 : allTree checkK70_161_1501 5 128 = true := by decide
private lemma k70_161_1501_s5 : allTree checkK70_161_1501 5 160 = true := by decide
private lemma k70_161_1501_s6 : allTree checkK70_161_1501 5 192 = true := by decide
private lemma k70_161_1501_s7 : allTree checkK70_161_1501 5 224 = true := by decide
private lemma k70_161_1501_s8 : allTree checkK70_161_1501 5 256 = true := by decide
private lemma k70_161_1501_s9 : allTree checkK70_161_1501 5 288 = true := by decide
private lemma k70_161_1501_s10 : allTree checkK70_161_1501 5 320 = true := by decide
private lemma k70_161_1501_s11 : allTree checkK70_161_1501 5 352 = true := by decide
private lemma k70_161_1501_s12 : allTree checkK70_161_1501 5 384 = true := by decide
private lemma k70_161_1501_s13 : allTree checkK70_161_1501 5 416 = true := by decide
private lemma k70_161_1501_s14 : allTree checkK70_161_1501 5 448 = true := by decide
private lemma k70_161_1501_s15 : allTree checkK70_161_1501 5 480 = true := by decide
private lemma k70_161_1501_s16 : allTree checkK70_161_1501 5 512 = true := by decide
private lemma k70_161_1501_s17 : allTree checkK70_161_1501 5 544 = true := by decide
private lemma k70_161_1501_s18 : allTree checkK70_161_1501 5 576 = true := by decide
private lemma k70_161_1501_s19 : allTree checkK70_161_1501 5 608 = true := by decide
private lemma k70_161_1501_s20 : allTree checkK70_161_1501 5 640 = true := by decide
private lemma k70_161_1501_s21 : allTree checkK70_161_1501 5 672 = true := by decide
private lemma k70_161_1501_s22 : allTree checkK70_161_1501 5 704 = true := by decide
private lemma k70_161_1501_s23 : allTree checkK70_161_1501 5 736 = true := by decide
private lemma k70_161_1501_s24 : allTree checkK70_161_1501 5 768 = true := by decide
private lemma k70_161_1501_s25 : allTree checkK70_161_1501 5 800 = true := by decide
private lemma k70_161_1501_s26 : allTree checkK70_161_1501 5 832 = true := by decide
private lemma k70_161_1501_s27 : allTree checkK70_161_1501 5 864 = true := by decide
private lemma k70_161_1501_s28 : allTree checkK70_161_1501 5 896 = true := by decide
private lemma k70_161_1501_s29 : allTree checkK70_161_1501 5 928 = true := by decide
private lemma k70_161_1501_s30 : allTree checkK70_161_1501 5 960 = true := by decide
private lemma k70_161_1501_s31 : allTree checkK70_161_1501 5 992 = true := by decide
private lemma k70_161_1501_all_ok : allTree checkK70_161_1501 10 0 = true := by
  have q_5_0 := allTree_succ_intro k70_161_1501_s0 k70_161_1501_s1
  have q_5_2 := allTree_succ_intro k70_161_1501_s2 k70_161_1501_s3
  have q_5_4 := allTree_succ_intro k70_161_1501_s4 k70_161_1501_s5
  have q_5_6 := allTree_succ_intro k70_161_1501_s6 k70_161_1501_s7
  have q_5_8 := allTree_succ_intro k70_161_1501_s8 k70_161_1501_s9
  have q_5_10 := allTree_succ_intro k70_161_1501_s10 k70_161_1501_s11
  have q_5_12 := allTree_succ_intro k70_161_1501_s12 k70_161_1501_s13
  have q_5_14 := allTree_succ_intro k70_161_1501_s14 k70_161_1501_s15
  have q_5_16 := allTree_succ_intro k70_161_1501_s16 k70_161_1501_s17
  have q_5_18 := allTree_succ_intro k70_161_1501_s18 k70_161_1501_s19
  have q_5_20 := allTree_succ_intro k70_161_1501_s20 k70_161_1501_s21
  have q_5_22 := allTree_succ_intro k70_161_1501_s22 k70_161_1501_s23
  have q_5_24 := allTree_succ_intro k70_161_1501_s24 k70_161_1501_s25
  have q_5_26 := allTree_succ_intro k70_161_1501_s26 k70_161_1501_s27
  have q_5_28 := allTree_succ_intro k70_161_1501_s28 k70_161_1501_s29
  have q_5_30 := allTree_succ_intro k70_161_1501_s30 k70_161_1501_s31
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
  exact allTree_succ_intro q_8_0 q_8_2

private lemma bmin_181p_k70 : checkBmin4096 181 true 52 70 = true := by decide
private lemma hpow_181p_k70 : (181 : ℕ) ^ 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private lemma chk_181p_k70_ok : allTree (fun i => let x₀ := 2 * i + 1; if x₀ < 52 then directExactKChunk 181 true x₀ 70 else true) 5 0 = true := by decide
private lemma dr_181p_k70_empty : SyrOddCycleAny 181 1 70 → False := by
  intro c
  exact checkExactK4096_B_empty (a := 181) (K := 70) (B := 52) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    hpow_181p_k70 (by simpa using bmin_181p_k70) (by simpa using chk_181p_k70_ok) c

private def mac_473p_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 100109330882, 391882333))) (((4, 100109330882, 1173990021)))) (cond (Nat.ble r 6) (((5, 47351713507186, 925230888093))) (((2, 447458, 12239))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 100109330882, 3520298923))) (((3, 211647634, 9095997)))) (cond (Nat.ble r 14) (((4, 100109330882, 5084507233))) (((1, 15136, 887)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 211647634, 14056481))) (((2, 894916, 66427)))) (cond (Nat.ble r 22) (((3, 423295268, 34726951))) (((1, 946, 85))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((7, 10593951511249216594, 1034653438465953213))) (((5, 94703427014372, 9989040814143)))) (cond (Nat.ble r 30) (((4, 100109330882, 11341340413))) (((4, 200218661764, 24246910155))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 94703427014372, 12208649063815))) (((4, 100109330882, 13687656381)))) (cond (Nat.ble r 38) (((4, 100109330882, 14469757033))) (((3, 423295268, 64490003))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 94703427014372, 15168131157955))) (((4, 200218661764, 33632145883)))) (cond (Nat.ble r 46) (((3, 211647634, 37205441))) (((4, 100109330882, 18380288317)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 200218661764, 38324763747))) (((2, 1789832, 356583)))) (cond (Nat.ble r 54) (((2, 894916, 185283))) (((2, 894916, 192275))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((6, 22397360488898978, 4987098049412485))) (((4, 200218661764, 46145812243)))) (cond (Nat.ble r 62) (((5, 94703427014372, 22566836407495))) (((3, 423295268, 104173875)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 200218661764, 50838430107))) (((3, 211647634, 55393917)))) (cond (Nat.ble r 70) (((4, 100109330882, 26983423393))) (((2, 894916, 248207))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 200218661764, 57095263287))) (((3, 423295268, 124015811)))) (cond (Nat.ble r 78) (((4, 200218661764, 60223679907))) (((3, 211647634, 65314915)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 423295268, 133936779))) (((1, 30272, 9815)))) (cond (Nat.ble r 86) (((2, 1789832, 594295))) (((1, 1892, 643))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((6, 22397360488898978, 7786768110524857))) (((4, 400437323528, 142346289927)))) (cond (Nat.ble r 94) (((4, 200218661764, 72737346267))) (((3, 846590536, 314171567))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 400437323528, 151731525655))) (((4, 200218661764, 77429978203)))) (cond (Nat.ble r 102) (((3, 211647634, 83503361))) (((2, 1789832, 720143))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 400437323528, 164245192015))) (((3, 846590536, 353855439)))) (cond (Nat.ble r 110) (((3, 423295268, 180234699))) (((3, 211647634, 91770869)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 846590536, 373697375))) (((4, 100109330882, 44971822341)))) (cond (Nat.ble r 118) (((1, 60544, 27671))) (((1, 3784, 1759))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 47351713507186, 22381476049973))) (((3, 1693181072, 813534695)))) (cond (Nat.ble r 126) (((4, 400437323528, 195529357975))) (((2, 3579664, 1775879))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 1693181072, 853218567))) (((3, 423295268, 216611651)))) (cond (Nat.ble r 134) (((4, 200218661764, 104021512227))) (((1, 7568, 3991))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 3386362144, 1812260951))) (((2, 7159328, 3887351)))) (cond (Nat.ble r 142) (((3, 846590536, 466293215))) (((2, 447458, 249951)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 14318656, 8110295))) (((3, 211647634, 121533803)))) (cond (Nat.ble r 150) (((4, 100109330882, 58267589353))) (((0, 256, 151))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((6, 44794720977797956, 26772216465499203))) (((6, 22397360488898978, 13561088396994309)))) (cond (Nat.ble r 158) (((3, 1693181072, 1038410247))) (((5, 47351713507186, 29410251005251))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((6, 22397360488898978, 14086025748041737))) (((3, 846590536, 539047119)))) (cond (Nat.ble r 166) (((3, 423295268, 272830539))) (((4, 100109330882, 65306551151))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((6, 22397360488898978, 14785943263305847))) (((5, 47351713507186, 31629859254923)))) (cond (Nat.ble r 174) (((2, 7159328, 4838199))) (((3, 423295268, 289365555)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 47351713507186, 32739663379759))) (((3, 211647634, 147989757)))) (cond (Nat.ble r 182) (((3, 211647634, 149643247))) (((3, 211647634, 151296855))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 94703427014372, 68438808853539))) (((5, 47351713507186, 34589341349063)))) (cond (Nat.ble r 190) (((6, 22397360488898978, 16535737054822057))) (((4, 100109330882, 74691786879)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 47351713507186, 35699145473899))) (((2, 3579664, 2726727)))) (cond (Nat.ble r 198) (((3, 846590536, 651484895))) (((3, 211647634, 164524773))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((5, 47351713507186, 37178886520969))) (((4, 100109330882, 79384404743)))) (cond (Nat.ble r 206) (((5, 47351713507186, 37918757051599))) (((2, 894916, 723631)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 100109330882, 81730713675))) (((2, 447458, 368807)))) (cond (Nat.ble r 214) (((3, 211647634, 176099201))) (((2, 447458, 375799))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 189406854028744, 160553474460671))) (((5, 47351713507186, 40508305537461)))) (cond (Nat.ble r 222) (((5, 47351713507186, 40878239145739))) (((4, 100109330882, 87205453239))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 47351713507186, 41618109662297))) (((5, 47351713507186, 41988046598603)))) (cond (Nat.ble r 230) (((2, 3579664, 3202151))) (((3, 211647634, 190980727))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 47351713507186, 43097850709367))) (((4, 100109330882, 91898071103)))) (cond (Nat.ble r 238) (((4, 100109330882, 92680171755))) (((2, 1789832, 1670991)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 100109330882, 94244380035))) (((3, 423295268, 401803331)))) (cond (Nat.ble r 246) (((2, 447458, 428235))) (((2, 447458, 431731))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 800874647056, 778982372999))) (((4, 100109330882, 98154904283)))) (cond (Nat.ble r 254) (((5, 47351713507186, 46797203334137))) (((3, 211647634, 210822663)))))))))
private lemma check_mac_473p_k70 : checkMacTable 473 true mac_473p_k70 = true := by decide
private lemma hpow_473p_k70 : fastPowR 473 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_473p_k70 : List (ℕ × ℕ) := [(70, 171)]
private lemma ksB_473p_k70_sort : strictSorted (ksB_473p_k70.map Prod.fst) = true := by decide
private lemma ksB_473p_k70_ok : ksB_473p_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 473 true kb.2 kb.1) = true := by decide
private def chk_473p_k70 (j : ℕ) : Bool := checkDRChunk 473 true mac_473p_k70 ksB_473p_k70 16 5 (j * 2 ^ 5)

private lemma dr_473p_k70_b1_0 : allTree chk_473p_k70 1 0 = true := by decide
private lemma dr_473p_k70_c_2 : allTree chk_473p_k70 0 2 = true := by decide
private lemma dr_473p_k70_emp_d0_3 : allTree chk_473p_k70 0 3 = true := by decide
private lemma dr_473p_k70_chunks_ok : allTree chk_473p_k70 2 0 = true := by
  have n_d1_2 : allTree chk_473p_k70 1 2 = true := allTree_succ_intro dr_473p_k70_c_2 dr_473p_k70_emp_d0_3
  have n_d2_0 : allTree chk_473p_k70 2 0 = true := allTree_succ_intro dr_473p_k70_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_473p_k70_empty : SyrOddCycleAny 473 1 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 473) (k_hi := 70) (dOdd := 5) (dChunks := 2)
    (b := 1) (macT := mac_473p_k70) (ksB := ksB_473p_k70) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_473p_k70 check_mac_473p_k70 ksB_473p_k70_sort ksB_473p_k70_ok dr_473p_k70_chunks_ok (List.mem_cons_self) c

private def mac_497p_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((6, 30141740606043458, 117979035200485))) (((5, 60647365404514, 711191832803)))) (cond (Nat.ble r 6) (((3, 982107784, 19189543))) (((4, 122026892162, 3337647485))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 60647365404514, 2132612533573))) (((3, 491053892, 21103863)))) (cond (Nat.ble r 14) (((3, 245526946, 12470103))) (((3, 245526946, 14388399)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((6, 30141740606043458, 2001837823078139))) (((5, 60647365404514, 4501652170523)))) (cond (Nat.ble r 22) (((3, 1964215568, 161142559))) (((4, 122026892162, 10964328183))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 60647365404514, 5923072871293))) (((3, 491053892, 51794731)))) (cond (Nat.ble r 30) (((3, 245526946, 27815537))) (((3, 245526946, 29733771))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 60647365404514, 7818303040153))) (((4, 122026892162, 16684331003)))) (cond (Nat.ble r 38) (((2, 7904288, 1142479))) (((3, 245526946, 37406457))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 122026892162, 19544332413))) (((2, 988036, 165967)))) (cond (Nat.ble r 46) (((2, 494018, 86843))) (((2, 494018, 90703)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((6, 30141740606043458, 5769555398833571))) (((5, 60647365404514, 12082572846087)))) (cond (Nat.ble r 54) (((6, 30141740606043458, 6240520099654859))) (((4, 122026892162, 26217689703))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 60647365404514, 13503993546857))) (((3, 982107784, 226352935)))) (cond (Nat.ble r 62) (((4, 244053784324, 58155366819))) (((3, 245526946, 60424639)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 60647365404514, 15399223715717))) (((4, 122026892162, 31937692523)))) (cond (Nat.ble r 70) (((5, 60647365404514, 16346838807975))) (((3, 245526946, 68097325))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 122026892162, 34797693933))) (((2, 1976072, 578943)))) (cond (Nat.ble r 78) (((3, 491053892, 147703679))) (((2, 494018, 152455)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 60647365404514, 19189684053499))) (((4, 122026892162, 39564373283)))) (cond (Nat.ble r 86) (((5, 60647365404514, 20137299145695))) (((3, 245526946, 83442759))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 122026892162, 42424374693))) (((2, 3952144, 1404895)))) (cond (Nat.ble r 94) (((3, 491053892, 178394547))) (((2, 494018, 183331))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 122026892162, 46237715073))) (((3, 245526946, 94951819)))) (cond (Nat.ble r 102) (((4, 122026892162, 48144385279))) (((2, 494018, 198769))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 245526946, 100706349))) (((1, 31808, 13295)))) (cond (Nat.ble r 110) (((2, 988036, 420695))) (((1, 994, 431)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((6, 60283481212086916, 26609981100688871))) (((5, 121294730809028, 54488828394431)))) (cond (Nat.ble r 118) (((5, 60647365404514, 27718219821259))) (((4, 244053784324, 113448825487))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((5, 121294730809028, 57331669795971))) (((5, 60647365404514, 29139644381607)))) (cond (Nat.ble r 126) (((3, 982107784, 479552567))) (((3, 491053892, 243612751))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 121294730809028, 61122130133691))) (((4, 244053784324, 124888831127)))) (cond (Nat.ble r 134) (((4, 122026892162, 63397746799))) (((3, 491053892, 258958123))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 244053784324, 130608833947))) (((4, 122026892162, 66257756037)))) (cond (Nat.ble r 142) (((2, 1976072, 1088399))) (((2, 988036, 551919)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 121294730809028, 68703050809255))) (((4, 244053784324, 140142192647)))) (cond (Nat.ble r 150) (((4, 122026892162, 71024427559))) (((3, 491053892, 289648991))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 244053784324, 145862195467))) (((4, 122026892162, 73884436735)))) (cond (Nat.ble r 158) (((2, 3952144, 2423807))) (((2, 988036, 613671))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 244053784324, 153488876227))) (((3, 491053892, 312667111)))) (cond (Nat.ble r 166) (((3, 245526946, 158251727))) (((2, 988036, 644547))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 491053892, 324176171))) (((3, 245526946, 164006273)))) (cond (Nat.ble r 174) (((1, 63616, 42991))) (((1, 1988, 1359)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 242589461618056, 167729784320767))) (((4, 488107568648, 341297831375)))) (cond (Nat.ble r 182) (((5, 121294730809028, 85760122344775))) (((3, 982107784, 702061455))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 488107568648, 352737837015))) (((4, 122026892162, 89137798255)))) (cond (Nat.ble r 190) (((5, 60647365404514, 44775291356779))) (((2, 1976072, 1474351)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 488107568648, 367991198535))) (((3, 982107784, 748097695)))) (cond (Nat.ble r 198) (((4, 244053784324, 187808939679))) (((2, 1976072, 1536103))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 982107784, 771115815))) (((3, 245526946, 194697141)))) (cond (Nat.ble r 206) (((4, 122026892162, 97717810313))) (((1, 3976, 3215)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 976215137296, 796995843151))) (((3, 1964215568, 1618958863)))) (cond (Nat.ble r 214) (((4, 244053784324, 203062301199))) (((2, 3952144, 3319215))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((3, 1964215568, 1664995103))) (((3, 245526946, 210042575)))) (cond (Nat.ble r 222) (((4, 122026892162, 105344491011))) (((1, 7952, 6927))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 3928431136, 3452753679))) (((2, 7904288, 7008943)))) (cond (Nat.ble r 230) (((3, 491053892, 439266927))) (((1, 15904, 14351))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 15808576, 14388399))) (((2, 494018, 453497)))) (cond (Nat.ble r 238) (((3, 245526946, 227306181))) (((0, 256, 239)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((7, 14980445081203598626, 14102802844122983757))) (((6, 30141740606043458, 28611344159037833)))) (cond (Nat.ble r 246) (((4, 488107568648, 467138048479))) (((5, 60647365404514, 58515715835777))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((6, 30141740606043458, 29317790247320523))) (((4, 244053784324, 239289042591)))) (cond (Nat.ble r 254) (((4, 122026892162, 120597852531))) (((4, 122026892162, 121551214705)))))))))
private lemma check_mac_497p_k70 : checkMacTable 497 true mac_497p_k70 = true := by decide
private lemma hpow_497p_k70 : fastPowR 497 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_497p_k70 : List (ℕ × ℕ) := [(70, 72)]
private lemma ksB_497p_k70_sort : strictSorted (ksB_497p_k70.map Prod.fst) = true := by decide
private lemma ksB_497p_k70_ok : ksB_497p_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin4096 497 true kb.2 kb.1) = true := by decide
private def chk_497p_k70 (j : ℕ) : Bool := checkDRChunk 497 true mac_497p_k70 ksB_497p_k70 16 5 (j * 2 ^ 5)

private lemma dr_497p_k70_b1_0 : allTree chk_497p_k70 1 0 = true := by decide
private lemma dr_497p_k70_chunks_ok : allTree chk_497p_k70 1 0 = true := by
  exact dr_497p_k70_b1_0
private lemma dr_497p_k70_empty : SyrOddCycleAny 497 1 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 497) (k_hi := 70) (dOdd := 5) (dChunks := 1)
    (b := 1) (macT := mac_497p_k70) (ksB := ksB_497p_k70) (blocks := 16)
    (by decide) (by decide) (Or.inl rfl) (by decide)
    hpow_497p_k70 check_mac_497p_k70 ksB_497p_k70_sort ksB_497p_k70_ok dr_497p_k70_chunks_ok (List.mem_cons_self) c

private def mac_251m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 15876504004, 61768527))) (((3, 31626502, 370099)))) (cond (Nat.ble r 6) (((2, 126002, 2459))) (((3, 31626502, 864287))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 7970005010008, 280070457179))) (((4, 15876504004, 681938511)))) (cond (Nat.ble r 14) (((6, 500117814378002, 25388761539505))) (((4, 15876504004, 930012855)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 15876504004, 1054050027))) (((2, 252004, 18699)))) (cond (Nat.ble r 22) (((4, 15876504004, 1302120355))) (((3, 31626502, 2840943))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 31753008008, 3100381555))) (((3, 63253004, 6670199)))) (cond (Nat.ble r 30) (((3, 63253004, 7164387))) (((5, 1992501252502, 241247941615))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 1992501252502, 256814606701))) (((2, 504008, 68899)))) (cond (Nat.ble r 38) (((3, 63253004, 9141043))) (((4, 7938252002, 1209217537))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 3985002505004, 638160541715))) (((2, 1008016, 169299)))) (cond (Nat.ble r 46) (((5, 1992501252502, 350213100943))) (((2, 2016032, 370099)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 4032064, 771699))) (((0, 256, 51)))) (cond (Nat.ble r 54) (((2, 1008016, 208675))) (((2, 504008, 108275))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 7938252002, 1767376889))) (((2, 252004, 58075)))) (cond (Nat.ble r 62) (((5, 1992501252502, 474744429193))) (((3, 253012016, 62260675)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 253012016, 64237363))) (((2, 126002, 32975)))) (cond (Nat.ble r 70) (((2, 252004, 67919))) (((4, 7938252002, 2201499037))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((7, 125529571408878502, 35793572570403107))) (((3, 126506008, 37060275)))) (cond (Nat.ble r 78) (((4, 31753008008, 9550211275))) (((3, 126506008, 39036963)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 126506008, 40025307))) (((1, 2008, 651)))) (cond (Nat.ble r 86) (((3, 126506008, 42001963))) (((2, 126002, 42819))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 3985002505004, 1385348511403))) (((3, 31626502, 11241725)))) (cond (Nat.ble r 94) (((3, 31626502, 11488819))) (((6, 500117814378002, 185582686939865))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((6, 500117814378002, 189489919876451))) (((3, 63253004, 24460075)))) (cond (Nat.ble r 102) (((3, 31626502, 12477147))) (((4, 15876504004, 6387561075))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 1992501252502, 817205583983))) (((3, 63253004, 26436763)))) (cond (Nat.ble r 110) (((4, 7938252002, 3379834319))) (((3, 63253004, 27425107)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 63253004, 27919279))) (((1, 1004, 451)))) (cond (Nat.ble r 118) (((3, 63253004, 28907607))) (((3, 63253004, 29401763))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 15876504004, 7503879779))) (((1, 8032, 3859)))) (cond (Nat.ble r 126) (((4, 7938252002, 3875975069))) (((5, 1992501252502, 988435911303))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 1992501252502, 1004002576389))) (((2, 252004, 128951)))) (cond (Nat.ble r 134) (((1, 32128, 16691))) (((2, 1008016, 531555))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((6, 500117814378002, 267633328376983))) (((5, 1992501252502, 1081833909381)))) (cond (Nat.ble r 142) (((5, 3985002505004, 2194802141263))) (((5, 1992501252502, 1112967239553)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 1992501252502, 1128533904639))) (((3, 31626502, 18159975)))) (cond (Nat.ble r 150) (((5, 1992501252502, 1159666730803))) (((2, 252004, 148639))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 1992501252502, 1190799568827))) (((4, 7938252002, 4806235975)))) (cond (Nat.ble r 158) (((4, 7938252002, 4868256569))) (((4, 31753008008, 19721092715))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 31753008008, 19969167059))) (((3, 31626502, 20136663)))) (cond (Nat.ble r 166) (((4, 7938252002, 5116326897))) (((3, 126506008, 82523403))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((6, 500117814378002, 330148055174233))) (((3, 31626502, 21125007)))) (cond (Nat.ble r 174) (((4, 15876504004, 10728794639))) (((3, 31626502, 21619179)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 31626502, 21866265))) (((1, 502, 351)))) (cond (Nat.ble r 182) (((3, 31626502, 22360429))) (((3, 31626502, 22607507))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 506024032, 365673491))) (((3, 31626502, 23101663)))) (cond (Nat.ble r 190) (((4, 15876504004, 11721076139))) (((4, 7938252002, 5922554679)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 7938252002, 5984573265))) (((1, 4016, 3059)))) (cond (Nat.ble r 198) (((3, 31626502, 24337085))) (((3, 63253004, 49168327))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((6, 1000235628756004, 785325563942967))) (((4, 7938252002, 6294658257)))) (cond (Nat.ble r 206) (((5, 1992501252502, 1595526383757))) (((4, 7938252002, 6418695429)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 7938252002, 6480714015))) (((2, 126002, 103851)))) (cond (Nat.ble r 214) (((4, 7938252002, 6604749179))) (((1, 16064, 13491))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((6, 500117814378002, 423920145370077))) (((2, 504008, 431155)))) (cond (Nat.ble r 222) (((2, 2016032, 1740371))) (((5, 3985002505004, 3471247761983))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 3985002505004, 3502381092155))) (((4, 7938252002, 7038865413)))) (cond (Nat.ble r 230) (((2, 504008, 450843))) (((5, 1992501252502, 1797889541163))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 63506016016, 57799401123))) (((4, 7938252002, 7286939757)))) (cond (Nat.ble r 238) (((3, 253012016, 234229811))) (((4, 7938252002, 7410976929)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 7938252002, 7472995515))) (((2, 126002, 119601)))) (cond (Nat.ble r 246) (((4, 7938252002, 7597030679))) (((4, 7938252002, 7659047257))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 1992501252502, 1937987538515))) (((2, 126002, 123539)))) (cond (Nat.ble r 254) (((3, 126506008, 125021531))) (((4, 15876504004, 15814235359)))))))))
private lemma check_mac_251m_k70 : checkMacTable 251 false mac_251m_k70 = true := by decide
private lemma hpow_251m_k70 : fastPowR 251 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_251m_k70 : List (ℕ × ℕ) := [(70, 50)]
private lemma ksB_251m_k70_sort : strictSorted (ksB_251m_k70.map Prod.fst) = true := by decide
private lemma ksB_251m_k70_ok : ksB_251m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 251 false kb.2 kb.1) = true := by decide
private def chk_251m_k70 (j : ℕ) : Bool := checkDRChunk 251 false mac_251m_k70 ksB_251m_k70 16 5 (j * 2 ^ 5)

private lemma dr_251m_k70_c_0 : allTree chk_251m_k70 0 0 = true := by decide
private lemma dr_251m_k70_chunks_ok : allTree chk_251m_k70 0 0 = true := dr_251m_k70_c_0
private lemma dr_251m_k70_empty : SyrOddCycleAny 251 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 251) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_251m_k70) (ksB := ksB_251m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_251m_k70 check_mac_251m_k70 ksB_251m_k70_sort ksB_251m_k70_ok dr_251m_k70_chunks_ok (List.mem_cons_self) c

private def mac_269m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 5634059009396, 21925003037))) (((5, 5634059009396, 65941701889)))) (cond (Nat.ble r 6) (((1, 1076, 21))) (((3, 77860436, 2127857))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 77860436, 2736133))) (((3, 155720872, 6688853)))) (cond (Nat.ble r 14) (((2, 144722, 7347))) (((5, 2817029504698, 165019106699)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 2315552, 153733))) (((4, 41888914568, 3108330037)))) (cond (Nat.ble r 22) (((3, 38930218, 3192895))) (((3, 38930218, 3497067))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 155720872, 15204821))) (((5, 2817029504698, 297067366993)))) (cond (Nat.ble r 30) (((4, 10472228642, 1186150523))) (((3, 77860436, 9427273))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 311441744, 40142197))) (((6, 1515561873527524, 207183551999081)))) (cond (Nat.ble r 38) (((2, 289444, 41829))) (((4, 20944457284, 3190450693))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((1, 17216, 2757))) (((3, 77860436, 13076981)))) (cond (Nat.ble r 46) (((2, 578888, 101749))) (((4, 20944457284, 3844965017)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 155720872, 29803653))) (((5, 2817029504698, 561163883075)))) (cond (Nat.ble r 54) (((3, 77860436, 16118345))) (((2, 289444, 62181))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 77860436, 17334965))) (((4, 20944457284, 4826736469)))) (cond (Nat.ble r 62) (((5, 2817029504698, 671203178841))) (((4, 20944457284, 5153993597)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 2817029504698, 715219877693))) (((5, 2817029504698, 737228227119)))) (cond (Nat.ble r 70) (((1, 538, 145))) (((3, 38930218, 10796483))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 38930218, 11100621))) (((4, 20944457284, 6135765049)))) (cond (Nat.ble r 78) (((3, 38930218, 11708897))) (((6, 757780936763762, 233835373892971)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 77860436, 24634381))) (((5, 5634059009396, 1826585142325)))) (cond (Nat.ble r 86) (((1, 4304, 1429))) (((4, 10472228642, 3558768183))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 20944457284, 7281162745))) (((6, 757780936763762, 269356355912057)))) (cond (Nat.ble r 94) (((2, 1157776, 420581))) (((3, 38930218, 14446191))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 20944457284, 7935677069))) (((6, 757780936763762, 293037010190481)))) (cond (Nat.ble r 102) (((2, 144722, 57095))) (((4, 10472228642, 4213282507))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 289444, 118713))) (((3, 38930218, 16271045)))) (cond (Nat.ble r 110) (((3, 77860436, 33150349))) (((4, 10472228642, 4540539669)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 20944457284, 9244705649))) (((3, 622883488, 279801829)))) (cond (Nat.ble r 118) (((3, 38930218, 17791727))) (((2, 144722, 67271))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 38930218, 18400037))) (((4, 10472228642, 5031425395)))) (cond (Nat.ble r 126) (((3, 155720872, 76033253))) (((4, 10472228642, 5195053959))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((6, 757780936763762, 381839381290357))) (((6, 757780936763762, 387759627285951)))) (cond (Nat.ble r 134) (((2, 144722, 75185))) (((4, 10472228642, 5522311087))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 10472228642, 5604124209))) (((4, 10472228642, 5685939685)))) (cond (Nat.ble r 142) (((1, 8608, 4741))) (((4, 41888914568, 23398272997)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 38930218, 22049745))) (((5, 2817029504698, 1617549947337)))) (cond (Nat.ble r 150) (((2, 289444, 168461))) (((2, 578888, 341445))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 10472228642, 6258638533))) (((4, 41888914568, 25361815901)))) (cond (Nat.ble r 158) (((3, 77860436, 47749181))) (((4, 10472228642, 6504082539))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 10472228642, 6585895695))) (((7, 203843071989451978, 129787723738602383)))) (cond (Nat.ble r 166) (((3, 38930218, 25091109))) (((5, 2817029504698, 1837630370557))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 144722, 95537))) (((4, 10472228642, 6994968265)))) (cond (Nat.ble r 174) (((3, 38930218, 26307729))) (((5, 2817029504698, 1925662547135)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 10472228642, 7240409985))) (((4, 20944457284, 14644450821)))) (cond (Nat.ble r 182) (((4, 10472228642, 7404031723))) (((3, 38930218, 27828453))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 10472228642, 7567667113))) (((5, 2817029504698, 2057710807429)))) (cond (Nat.ble r 190) (((4, 20944457284, 15462586849))) (((5, 2817029504698, 2101726891145)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 41888914568, 31579697101))) (((4, 83777829136, 63813917605)))) (cond (Nat.ble r 198) (((0, 256, 197))) (((2, 1157776, 899973))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 578888, 454509))) (((5, 2817029504698, 2233775151439)))) (cond (Nat.ble r 206) (((2, 289444, 231777))) (((5, 5634059009396, 4555582470445)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 10472228642, 8549438565))) (((6, 757780936763762, 624566170024593)))) (cond (Nat.ble r 214) (((2, 144722, 120411))) (((3, 77860436, 65389461))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 2817029504698, 2387831141551))) (((5, 5634059009396, 4819678991033)))) (cond (Nat.ble r 222) (((3, 38930218, 33607145))) (((2, 2315552, 2017029))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 2817029504698, 2475863318129))) (((5, 11268118018792, 9991486670221)))) (cond (Nat.ble r 230) (((1, 2152, 1925))) (((3, 155720872, 140511477))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 38930218, 35432007))) (((2, 4631104, 4251141)))) (cond (Nat.ble r 238) (((4, 10472228642, 9694836261))) (((3, 311441744, 290755509)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 2817029504698, 2651927662139))) (((4, 10472228642, 9940282571)))) (cond (Nat.ble r 246) (((2, 578888, 554005))) (((1, 34432, 33221))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((2, 1157776, 1126101))) (((3, 311441744, 305354341)))) (cond (Nat.ble r 254) (((4, 10472228642, 10349350585))) (((3, 155720872, 155110309)))))))))
private lemma check_mac_269m_k70 : checkMacTable 269 false mac_269m_k70 = true := by decide
private lemma hpow_269m_k70 : fastPowR 269 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_269m_k70 : List (ℕ × ℕ) := [(70, 159)]
private lemma ksB_269m_k70_sort : strictSorted (ksB_269m_k70.map Prod.fst) = true := by decide
private lemma ksB_269m_k70_ok : ksB_269m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 269 false kb.2 kb.1) = true := by decide
private def chk_269m_k70 (j : ℕ) : Bool := checkDRChunk 269 false mac_269m_k70 ksB_269m_k70 16 5 (j * 2 ^ 5)

private lemma dr_269m_k70_b1_0 : allTree chk_269m_k70 1 0 = true := by decide
private lemma dr_269m_k70_c_2 : allTree chk_269m_k70 0 2 = true := by decide
private lemma dr_269m_k70_emp_d0_3 : allTree chk_269m_k70 0 3 = true := by decide
private lemma dr_269m_k70_chunks_ok : allTree chk_269m_k70 2 0 = true := by
  have n_d1_2 : allTree chk_269m_k70 1 2 = true := allTree_succ_intro dr_269m_k70_c_2 dr_269m_k70_emp_d0_3
  have n_d2_0 : allTree chk_269m_k70 2 0 = true := allTree_succ_intro dr_269m_k70_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_269m_k70_empty : SyrOddCycleAny 269 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 269) (k_hi := 70) (dOdd := 5) (dChunks := 2)
    (b := (-1)) (macT := mac_269m_k70) (ksB := ksB_269m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_269m_k70 check_mac_269m_k70 ksB_269m_k70_sort ksB_269m_k70_ok dr_269m_k70_chunks_ok (List.mem_cons_self) c

private def mac_297m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 104792292, 407929))) (((4, 15561655362, 182157079)))) (cond (Nat.ble r 6) (((5, 4621811642514, 90208146649))) (((6, 1372678057826658, 37515989292259))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 15561655362, 546873673))) (((3, 52396146, 2250703)))) (cond (Nat.ble r 14) (((4, 15561655362, 790032845))) (((6, 1372678057826658, 80412178593829)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 4621811642514, 306854743189))) (((5, 4621811642514, 342963880231)))) (cond (Nat.ble r 22) (((6, 1372678057826658, 112584198180019))) (((6, 2745356115653316, 246616735812925))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((0, 256, 25))) (((2, 705672, 74417)))) (cond (Nat.ble r 30) (((2, 352836, 39965))) (((2, 5645376, 683545))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((2, 176418, 22739))) (((5, 4621811642514, 631827107851)))) (cond (Nat.ble r 38) (((2, 2822688, 407929))) (((3, 838338336, 127704505))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((1, 4752, 761))) (((4, 15561655362, 2613665711)))) (cond (Nat.ble r 46) (((4, 15561655362, 2735239765))) (((3, 419169168, 76951289)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 1411344, 270121))) (((6, 1372678057826658, 273445029657013)))) (cond (Nat.ble r 54) (((3, 419169168, 86775529))) (((5, 4621811642514, 992906145235))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((1, 2376, 529))) (((2, 352836, 81313)))) (cond (Nat.ble r 62) (((3, 104792292, 24968641))) (((3, 209584584, 51574681)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 52396146, 13303001))) (((2, 2822688, 738713)))) (cond (Nat.ble r 70) (((3, 209584584, 56486801))) (((4, 62246621448, 17262887177))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((2, 705672, 201217))) (((4, 15561655362, 4558872631)))) (cond (Nat.ble r 78) (((5, 4621811642514, 1390092665593))) (((4, 62246621448, 19208094097)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 209584584, 66311041))) (((3, 419169168, 135896953)))) (cond (Nat.ble r 86) (((4, 62246621448, 20666993737))) (((6, 1372678057826658, 466477882363127))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((1, 1188, 413))) (((3, 104792292, 37248997)))) (cond (Nat.ble r 94) (((2, 176418, 64087))) (((3, 104792292, 38886377))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 52396146, 19852519))) (((3, 209584584, 81047513)))) (cond (Nat.ble r 102) (((3, 104792292, 41342437))) (((4, 31123310724, 12521857429))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 352836, 144713))) (((5, 4621811642514, 1931711626795)))) (cond (Nat.ble r 110) (((2, 1411344, 600905))) (((4, 31123310724, 13494460889)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 104792292, 46254557))) (((4, 62246621448, 27961525201)))) (cond (Nat.ble r 118) (((4, 31123310724, 14223910709))) (((6, 1372678057826658, 638062639591459))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((2, 352836, 166765))) (((2, 176418, 84761)))) (cond (Nat.ble r 126) (((3, 52396146, 25583357))) (((4, 31123310724, 15439667809))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 15561655362, 7841405137))) (((3, 104792292, 53622793)))) (cond (Nat.ble r 134) (((4, 31123310724, 16169117629))) (((5, 9243623285028, 4874444567041))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 104792292, 56078797))) (((2, 1411344, 766297)))) (cond (Nat.ble r 142) (((3, 209584584, 115432465))) (((5, 9243623285028, 5163307794661)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((4, 31123310724, 17628017269))) (((4, 31123310724, 17871176441)))) (cond (Nat.ble r 150) (((5, 9243623285028, 5379954391201))) (((7, 407685383174517426, 240465276855478075))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((1, 594, 355))) (((3, 52396146, 31723535)))) (cond (Nat.ble r 158) (((3, 52396146, 32132875))) (((3, 52396146, 32542225))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((1, 9504, 5977))) (((4, 31123310724, 19816383361)))) (cond (Nat.ble r 166) (((3, 52396146, 33770255))) (((4, 15561655362, 10151342555))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 176418, 116461))) (((3, 209584584, 139993177)))) (cond (Nat.ble r 174) (((3, 104792292, 70815269))) (((4, 15561655362, 10637644285)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 52396146, 36226315))) (((5, 9243623285028, 6463192313605)))) (cond (Nat.ble r 182) (((4, 15561655362, 11002369195))) (((4, 124493242896, 88991568121))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((2, 176418, 127487))) (((3, 52396146, 38273053)))) (cond (Nat.ble r 190) (((4, 15561655362, 11488670869))) (((4, 15561655362, 11610247745)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 705672, 532001))) (((3, 52396146, 39910433)))) (cond (Nat.ble r 198) (((4, 15561655362, 11974972655))) (((5, 4621811642514, 3592675194149))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((3, 52396146, 41138435))) (((3, 104792292, 83095625)))) (cond (Nat.ble r 206) (((4, 31123310724, 24922548733))) (((5, 4621811642514, 3737106807959)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 15561655362, 12704422475))) (((4, 15561655362, 12826002061)))) (cond (Nat.ble r 214) (((5, 4621811642514, 3845430106229))) (((5, 18487246570056, 15526153687225))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 176418, 149539))) (((4, 15561655362, 13312303735)))) (cond (Nat.ble r 222) (((1, 19008, 16409))) (((4, 15561655362, 13555454665))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 352836, 310105))) (((4, 15561655362, 13798605521)))) (cond (Nat.ble r 230) (((4, 15561655362, 13920179575))) (((5, 4621811642514, 4170401649463))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 52396146, 47687953))) (((4, 31123310724, 28569814465)))) (cond (Nat.ble r 238) (((3, 52396146, 48506671))) (((5, 4621811642514, 4314833263273)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 15561655362, 14649629395))) (((5, 4621811642514, 4387049067431)))) (cond (Nat.ble r 246) (((5, 4621811642514, 4423156561543))) (((5, 9243623285028, 8918529754241))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 52396146, 50962675))) (((1, 38016, 37273)))) (cond (Nat.ble r 254) (((2, 705672, 697393))) (((5, 4621811642514, 4603696490893)))))))))
private lemma check_mac_297m_k70 : checkMacTable 297 false mac_297m_k70 = true := by decide
private lemma hpow_297m_k70 : fastPowR 297 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_297m_k70 : List (ℕ × ℕ) := [(70, 146)]
private lemma ksB_297m_k70_sort : strictSorted (ksB_297m_k70.map Prod.fst) = true := by decide
private lemma ksB_297m_k70_ok : ksB_297m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 297 false kb.2 kb.1) = true := by decide
private def chk_297m_k70 (j : ℕ) : Bool := checkDRChunk 297 false mac_297m_k70 ksB_297m_k70 16 5 (j * 2 ^ 5)

private lemma dr_297m_k70_b1_0 : allTree chk_297m_k70 1 0 = true := by decide
private lemma dr_297m_k70_c_2 : allTree chk_297m_k70 0 2 = true := by decide
private lemma dr_297m_k70_emp_d0_3 : allTree chk_297m_k70 0 3 = true := by decide
private lemma dr_297m_k70_chunks_ok : allTree chk_297m_k70 2 0 = true := by
  have n_d1_2 : allTree chk_297m_k70 1 2 = true := allTree_succ_intro dr_297m_k70_c_2 dr_297m_k70_emp_d0_3
  have n_d2_0 : allTree chk_297m_k70 2 0 = true := allTree_succ_intro dr_297m_k70_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_297m_k70_empty : SyrOddCycleAny 297 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 297) (k_hi := 70) (dOdd := 5) (dChunks := 2)
    (b := (-1)) (macT := mac_297m_k70) (ksB := ksB_297m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_297m_k70 check_mac_297m_k70 ksB_297m_k70_sort ksB_297m_k70_ok dr_297m_k70_chunks_ok (List.mem_cons_self) c

private def mac_309m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 59007258, 229741))) (((3, 118014516, 1381481)))) (cond (Nat.ble r 6) (((2, 763848, 14909))) (((5, 5634072001098, 153984965675))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((4, 18233242722, 640778939))) (((5, 5634072001098, 242017343695)))) (cond (Nat.ble r 14) (((4, 18233242722, 925664347))) (((4, 18233242722, 1068121999)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 59007258, 3917695))) (((4, 36466485444, 2706032969)))) (cond (Nat.ble r 22) (((4, 36466485444, 2990918377))) (((3, 118014516, 10601365))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 72932970888, 7121426437))) (((4, 145865941776, 15382442557)))) (cond (Nat.ble r 30) (((0, 256, 29))) (((3, 236029032, 28578637))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 118014516, 15211297))) (((4, 36466485444, 4985188309)))) (cond (Nat.ble r 38) (((3, 59007258, 8527627))) (((4, 36466485444, 5554977125))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((4, 18233242722, 2919934279))) (((5, 11268144002196, 1892552687665)))) (cond (Nat.ble r 46) (((2, 190962, 33565))) (((2, 190962, 35057)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 18233242722, 3489723095))) (((6, 1740928248339282, 346803397998877)))) (cond (Nat.ble r 54) (((3, 59007258, 12215581))) (((4, 36466485444, 7834132465))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 5634072001098, 1254389192395))) (((5, 22536288004392, 5193623375605)))) (cond (Nat.ble r 62) (((1, 2472, 589))) (((3, 118014516, 29041133)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((1, 19776, 5021))) (((3, 59007258, 15442555)))) (cond (Nat.ble r 70) (((3, 118014516, 31807069))) (((6, 1740928248339282, 482813416478395))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 5634072001098, 1606518692425))) (((3, 944116128, 276584509)))) (cond (Nat.ble r 78) (((2, 763848, 229741))) (((2, 763848, 235709)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 18233242722, 5768878435))) (((4, 18233242722, 5911327165)))) (cond (Nat.ble r 86) (((4, 18233242722, 6053769869))) (((3, 59007258, 20052497))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 11268144002196, 3917296385065))) (((5, 11268144002196, 4005329688077)))) (cond (Nat.ble r 94) (((1, 1236, 449))) (((4, 36466485444, 13532020777))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 59007258, 22357463))) (((4, 18233242722, 7050904835)))) (cond (Nat.ble r 102) (((1, 9888, 3901))) (((4, 18233242722, 7335799243))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((2, 3055392, 1253149))) (((5, 5634072001098, 2354794344107)))) (cond (Nat.ble r 110) (((3, 59007258, 25123399))) (((3, 59007258, 25584427)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 5634072001098, 2486842436629))) (((4, 72932970888, 32761930021)))) (cond (Nat.ble r 118) (((4, 18233242722, 8332925209))) (((4, 18233242722, 8475376913))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 472058064, 223115149))) (((6, 3481856496678564, 1672878935700613)))) (cond (Nat.ble r 126) (((2, 381924, 186481))) (((3, 59007258, 29272381))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 381924, 192449))) (((4, 18233242722, 9330060175)))) (cond (Nat.ble r 134) (((3, 59007258, 30655349))) (((4, 72932970888, 38459818333))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 236029032, 126309389))) (((4, 36466485444, 19799698021)))) (cond (Nat.ble r 142) (((3, 118014516, 64998613))) (((3, 118014516, 65920669)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 1527696, 865277))) (((5, 5634072001098, 3235118094259)))) (cond (Nat.ble r 150) (((5, 5634072001098, 3279132889795))) (((4, 18233242722, 10754532253))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 5634072001098, 3367166192807))) (((5, 5634072001098, 3411182844313)))) (cond (Nat.ble r 158) (((1, 618, 379))) (((4, 18233242722, 11324321069))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 18233242722, 11466766747))) (((5, 5634072001098, 3587247594289)))) (cond (Nat.ble r 166) (((2, 381924, 246157))) (((5, 5634072001098, 3675279966361))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 118014516, 77906509))) (((6, 1740928248339282, 1162863514413883)))) (cond (Nat.ble r 174) (((1, 4944, 3341))) (((1, 39552, 27037)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 236029032, 163188925))) (((5, 11268144002196, 7878754188793)))) (cond (Nat.ble r 182) (((2, 1527696, 1080109))) (((5, 5634072001098, 4027409466391))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 36466485444, 26352266621))) (((6, 1740928248339282, 1271671529935127)))) (cond (Nat.ble r 190) (((2, 190962, 140981))) (((4, 18233242722, 13603476409)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 190962, 143965))) (((2, 6110784, 4654621)))) (cond (Nat.ble r 198) (((4, 18233242722, 14030813521))) (((5, 11268144002196, 8759077932997))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 36466485444, 28631421961))) (((4, 18233242722, 14458159691)))) (cond (Nat.ble r 206) (((3, 59007258, 47251121))) (((3, 59007258, 47712149)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 118014516, 96346277))) (((3, 472058064, 389073101)))) (cond (Nat.ble r 214) (((3, 236029032, 196380469))) (((2, 3055392, 2566013))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((6, 1740928248339282, 1475686415662183))) (((6, 1740928248339282, 1489287560977537)))) (cond (Nat.ble r 222) (((2, 190962, 164851))) (((5, 5634072001098, 4907733210595))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((2, 763848, 671341))) (((3, 236029032, 209288365)))) (cond (Nat.ble r 230) (((2, 190962, 170819))) (((3, 472058064, 425952637))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 59007258, 53705069))) (((4, 72932970888, 66949260125)))) (cond (Nat.ble r 238) (((2, 381924, 353573))) (((2, 381924, 356557)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 36466485444, 34329310273))) (((5, 5634072001098, 5347895094671)))) (cond (Nat.ble r 246) (((3, 118014516, 112942049))) (((3, 236029032, 227728133))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 18233242722, 17734443991))) (((7, 537946828736838138, 527433209934163777)))) (cond (Nat.ble r 254) (((3, 59007258, 58314943))) (((2, 1527696, 1521709)))))))))
private lemma check_mac_309m_k70 : checkMacTable 309 false mac_309m_k70 = true := by decide
private lemma hpow_309m_k70 : fastPowR 309 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_309m_k70 : List (ℕ × ℕ) := [(70, 136)]
private lemma ksB_309m_k70_sort : strictSorted (ksB_309m_k70.map Prod.fst) = true := by decide
private lemma ksB_309m_k70_ok : ksB_309m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin4096 309 false kb.2 kb.1) = true := by decide
private def chk_309m_k70 (j : ℕ) : Bool := checkDRChunk 309 false mac_309m_k70 ksB_309m_k70 16 5 (j * 2 ^ 5)

private lemma dr_309m_k70_b1_0 : allTree chk_309m_k70 1 0 = true := by decide
private lemma dr_309m_k70_c_2 : allTree chk_309m_k70 0 2 = true := by decide
private lemma dr_309m_k70_emp_d0_3 : allTree chk_309m_k70 0 3 = true := by decide
private lemma dr_309m_k70_chunks_ok : allTree chk_309m_k70 2 0 = true := by
  have n_d1_2 : allTree chk_309m_k70 1 2 = true := allTree_succ_intro dr_309m_k70_c_2 dr_309m_k70_emp_d0_3
  have n_d2_0 : allTree chk_309m_k70 2 0 = true := allTree_succ_intro dr_309m_k70_b1_0 n_d1_2
  exact n_d2_0
private lemma dr_309m_k70_empty : SyrOddCycleAny 309 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 309) (k_hi := 70) (dOdd := 5) (dChunks := 2)
    (b := (-1)) (macT := mac_309m_k70) (ksB := ksB_309m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_309m_k70 check_mac_309m_k70 ksB_309m_k70_sort ksB_309m_k70_ok dr_309m_k70_chunks_ok (List.mem_cons_self) c

private def mac_355m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((6, 4003133872531250, 15592943554477))) (((4, 31764601250, 371883977)))) (cond (Nat.ble r 6) (((6, 4003133872531250, 78141908906767))) (((3, 178955500, 4891323))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 8065600, 283467))) (((2, 252050, 10827)))) (cond (Nat.ble r 14) (((4, 31764601250, 1612694621))) (((3, 89477750, 5241841)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 31764601250, 2109016549))) (((1, 11360, 843)))) (cond (Nat.ble r 22) (((3, 178955500, 14677963))) (((5, 11276433443750, 1012991580727))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((3, 715822000, 69896571))) (((3, 89477750, 9436077)))) (cond (Nat.ble r 30) (((3, 89477750, 10135161))) (((4, 31764601250, 3846141177))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((6, 8006267745062500, 1031969355241767))) (((4, 63529202500, 8684918267)))) (cond (Nat.ble r 38) (((5, 11276433443750, 1629672233727))) (((5, 11276433443750, 1717768670917))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 357911000, 57317723))) (((2, 504100, 84667)))) (cond (Nat.ble r 46) (((4, 31764601250, 5583269777))) (((1, 22720, 4171)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 22552866887500, 4316510110727))) (((4, 31764601250, 6327746667)))) (cond (Nat.ble r 54) (((5, 11276433443750, 2334449323917))) (((4, 127058405000, 27296290267))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((6, 4003133872531250, 891278478162767))) (((2, 1008200, 232347)))) (cond (Nat.ble r 62) (((1, 45440, 10827))) (((4, 63529202500, 15633432667)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((4, 254116810000, 64519034267))) (((2, 2016400, 527707)))) (cond (Nat.ble r 70) (((4, 127058405000, 34244804667))) (((3, 89477750, 24815099))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 178955500, 51028299))) (((0, 256, 75)))) (cond (Nat.ble r 78) (((4, 63529202500, 19107689867))) (((4, 31764601250, 9802003867)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 63529202500, 20100333723))) (((3, 89477750, 29009357)))) (cond (Nat.ble r 86) (((3, 89477750, 29708419))) (((4, 31764601250, 10794647723))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 11276433443750, 3920197780927))) (((2, 252050, 89593)))) (cond (Nat.ble r 94) (((4, 31764601250, 11539132467))) (((2, 2016400, 748251))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((5, 45105733775000, 17090345304267))) (((3, 357911000, 138406867)))) (cond (Nat.ble r 102) (((4, 31764601250, 12531776323))) (((4, 31764601250, 12779935301))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 11276433443750, 4624974871117))) (((1, 2840, 1187)))) (cond (Nat.ble r 110) (((2, 2016400, 858523))) (((3, 89477750, 38795997)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((5, 11276433443750, 4977363416301))) (((2, 1008200, 452891)))) (cond (Nat.ble r 118) (((4, 31764601250, 14517063901))) (((5, 22552866887500, 10483308244267))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 127058405000, 60053543227))) (((3, 178955500, 85980467)))) (cond (Nat.ble r 126) (((3, 89477750, 43689317))) (((3, 357911000, 177553427))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 22552866887500, 11364281013071))) (((3, 178955500, 91572871)))) (cond (Nat.ble r 134) (((5, 22552866887500, 11716669550267))) (((4, 31764601250, 16750510457))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 89477750, 47883587))) (((1, 1420, 771)))) (cond (Nat.ble r 142) (((3, 357911000, 197126707))) (((2, 1008200, 563163)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 1431644000, 810876267))) (((2, 252050, 144729)))) (cond (Nat.ble r 150) (((4, 31764601250, 18487639057))) (((4, 63529202500, 37471596071))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 31764601250, 18983960963))) (((2, 504100, 305211)))) (cond (Nat.ble r 158) (((2, 1008200, 618299))) (((3, 178955500, 111146151))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((7, 1421112524748593750, 893730822929710517))) (((5, 11276433443750, 7179789714267)))) (cond (Nat.ble r 166) (((4, 63529202500, 40945853271))) (((4, 63529202500, 41442171227))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 31764601250, 20969248541))) (((3, 89477750, 59767267)))) (cond (Nat.ble r 174) (((3, 178955500, 120932791))) (((2, 252050, 172297)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((6, 4003133872531250, 2767747480919667))) (((3, 178955500, 125127027)))) (cond (Nat.ble r 182) (((4, 63529202500, 44916428427))) (((5, 11276433443750, 8060762483071))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 22552866887500, 16297720644667))) (((3, 89477750, 65359671)))) (cond (Nat.ble r 190) (((2, 252050, 186081))) (((5, 11276433443750, 8413151020267)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 11276433443750, 8501248867473))) (((3, 89477750, 68155873)))) (cond (Nat.ble r 198) (((5, 11276433443750, 8677443136071))) (((2, 4032800, 3134827))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 31764601250, 24939823697))) (((1, 710, 563)))) (cond (Nat.ble r 206) (((5, 11276433443750, 9029831673267))) (((3, 178955500, 144700307)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((5, 11276433443750, 9206025957707))) (((2, 504100, 415483)))) (cond (Nat.ble r 214) (((2, 4032800, 3355371))) (((3, 715822000, 601170667))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 63529202500, 53850222551))) (((1, 5680, 4859)))) (cond (Nat.ble r 222) (((3, 178955500, 154486947))) (((3, 89477750, 77942513))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((6, 4003133872531250, 3518335082019321))) (((4, 31764601250, 28165910071)))) (cond (Nat.ble r 230) (((3, 715822000, 640317227))) (((3, 357911000, 322954771))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 63529202500, 57820797707))) (((2, 252050, 231371)))) (cond (Nat.ble r 238) (((3, 89477750, 82835833))) (((2, 504100, 470619)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 127058405000, 119612170571))) (((3, 89477750, 84932951)))) (cond (Nat.ble r 246) (((3, 357911000, 342528051))) (((6, 4003133872531250, 3862354149623017))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 11276433443750, 10967968683271))) (((4, 31764601250, 31143833517)))) (cond (Nat.ble r 254) (((2, 504100, 498187))) (((4, 31764601250, 31640167271)))))))))
private lemma check_mac_355m_k70 : checkMacTable 355 false mac_355m_k70 = true := by decide
private lemma hpow_355m_k70 : fastPowR 355 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_355m_k70 : List (ℕ × ℕ) := [(70, 17)]
private lemma ksB_355m_k70_sort : strictSorted (ksB_355m_k70.map Prod.fst) = true := by decide
private lemma ksB_355m_k70_ok : ksB_355m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 355 false kb.2 kb.1) = true := by decide
private def chk_355m_k70 (j : ℕ) : Bool := checkDRChunk 355 false mac_355m_k70 ksB_355m_k70 16 5 (j * 2 ^ 5)

private lemma dr_355m_k70_c_0 : allTree chk_355m_k70 0 0 = true := by decide
private lemma dr_355m_k70_chunks_ok : allTree chk_355m_k70 0 0 = true := dr_355m_k70_c_0
private lemma dr_355m_k70_empty : SyrOddCycleAny 355 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 355) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_355m_k70) (ksB := ksB_355m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_355m_k70 check_mac_355m_k70 ksB_355m_k70_sort ksB_355m_k70_ok dr_355m_k70_chunks_ok (List.mem_cons_self) c

private def mac_373m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((1, 23872, 93))) (((3, 103790234, 1215199)))) (cond (Nat.ble r 6) (((3, 207580468, 4052085))) (((6, 5386206336887378, 147222366657941))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 14440231466186, 507511531357))) (((3, 1660643744, 71338301)))) (cond (Nat.ble r 14) (((2, 1113032, 56509))) (((2, 1113032, 65205)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 38713757282, 2570425619))) (((4, 38713757282, 2872879057)))) (cond (Nat.ble r 22) (((4, 38713757282, 3175323729))) (((3, 103790234, 9323811))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 28880462932372, 2820051996081))) (((5, 28880462932372, 3045682243205)))) (cond (Nat.ble r 30) (((1, 1492, 169))) (((4, 77427514564, 9375172789))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((3, 103790234, 13378111))) (((4, 38713757282, 5292488887)))) (cond (Nat.ble r 38) (((1, 11936, 1725))) (((4, 38713757282, 5897391333))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((2, 4452128, 712989))) (((5, 14440231466186, 2425355588239)))) (cond (Nat.ble r 46) (((3, 103790234, 18243243))) (((3, 103790234, 19054145)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 14440231466186, 2763797689253))) (((4, 154855029128, 30848394869)))) (cond (Nat.ble r 54) (((4, 38713757282, 8014543389))) (((4, 38713757282, 8317001163))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 830321872, 184867565))) (((6, 10772412673774756, 2482591060937309)))) (cond (Nat.ble r 62) (((2, 556516, 132601))) (((3, 103790234, 25541035)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((2, 556516, 141297))) (((4, 38713757282, 10131708547)))) (cond (Nat.ble r 70) (((3, 103790234, 27973601))) (((4, 154855029128, 42946443973))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 415160936, 118381341))) (((4, 77427514564, 22683026925)))) (cond (Nat.ble r 78) (((3, 207580468, 62434045))) (((3, 207580468, 64055849)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 2226064, 704317))) (((5, 14440231466186, 4681641754807)))) (cond (Nat.ble r 86) (((5, 14440231466186, 4794453617463))) (((4, 38713757282, 13156220823))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 14440231466186, 5020083864587))) (((5, 14440231466186, 5132898988149)))) (cond (Nat.ble r 94) (((1, 746, 271))) (((4, 38713757282, 14366025715))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 38713757282, 14668474723))) (((5, 14440231466186, 5584156221397)))) (cond (Nat.ble r 102) (((2, 556516, 219557))) (((5, 14440231466186, 5809784833755))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 207580468, 85138229))) (((6, 5386206336887378, 2251209218634991)))) (cond (Nat.ble r 110) (((1, 5968, 2541))) (((1, 47744, 20701)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 415160936, 183250237))) (((5, 28880462932372, 12973341376161)))) (cond (Nat.ble r 118) (((2, 2226064, 1017357))) (((5, 14440231466186, 6712299300345))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 77427514564, 36595779077))) (((6, 5386206336887378, 2587847114690499)))) (cond (Nat.ble r 126) (((2, 278258, 135865))) (((4, 38713757282, 19205245375))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((2, 278258, 140213))) (((2, 8904256, 4556381)))) (cond (Nat.ble r 134) (((4, 38713757282, 20112592493))) (((5, 28880462932372, 15229627534057))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 77427514564, 41434998737))) (((4, 38713757282, 21019952783)))) (cond (Nat.ble r 142) (((3, 103790234, 57164581))) (((3, 103790234, 57975483)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 207580468, 117572677))) (((3, 830321872, 476777645)))) (cond (Nat.ble r 150) (((3, 415160936, 241632197))) (((2, 4452128, 2626013))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((6, 5386206336887378, 3219042865712795))) (((6, 5386206336887378, 3261122906801421)))) (cond (Nat.ble r 158) (((2, 278258, 170647))) (((5, 14440231466186, 8968585458241))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((2, 1113032, 699981))) (((3, 415160936, 264336381)))) (cond (Nat.ble r 166) (((2, 278258, 179343))) (((3, 830321872, 541646541))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((3, 103790234, 68516673))) (((4, 154855029128, 103436689773)))) (cond (Nat.ble r 174) (((2, 556516, 376077))) (((2, 556516, 380425)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 77427514564, 53533047841))) (((5, 14440231466186, 10096728554627)))) (cond (Nat.ble r 182) (((3, 207580468, 146763657))) (((3, 415160936, 296770829))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 38713757282, 27976328859))) (((7, 2009054963658991994, 1467530714694304125)))) (cond (Nat.ble r 190) (((3, 103790234, 76625203))) (((2, 2226064, 1660829)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((3, 103790234, 78247007))) (((3, 207580468, 158115749)))) (cond (Nat.ble r 198) (((2, 1113032, 856501))) (((5, 14440231466186, 11224871633575))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 38713757282, 30395938689))) (((5, 14440231466186, 11450500254605)))) (cond (Nat.ble r 206) (((4, 38713757282, 31000828033))) (((4, 38713757282, 31303294479)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 103790234, 84733897))) (((4, 77427514564, 63816394037)))) (cond (Nat.ble r 214) (((4, 77427514564, 64421283381))) (((3, 207580468, 174332973))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 154855029128, 131262194077))) (((4, 309710058256, 264944015469)))) (cond (Nat.ble r 222) (((0, 256, 221))) (((3, 415160936, 361639725))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 207580468, 182441573))) (((4, 77427514564, 68655613697)))) (cond (Nat.ble r 230) (((3, 103790234, 92842497))) (((4, 77427514564, 69865418589))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 38713757282, 35235158349))) (((5, 28880462932372, 26511058375757)))) (cond (Nat.ble r 238) (((2, 278258, 257603))) (((2, 278258, 259777)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 38713757282, 36444963241))) (((6, 5386206336887378, 5112631335097715)))) (cond (Nat.ble r 246) (((3, 103790234, 99329387))) (((4, 77427514564, 74704638249))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 14440231466186, 14045228530953))) (((5, 57760925864744, 56632174618061)))) (cond (Nat.ble r 254) (((1, 2984, 2949))) (((3, 207580468, 206767421)))))))))
private lemma check_mac_373m_k70 : checkMacTable 373 false mac_373m_k70 = true := by decide
private lemma hpow_373m_k70 : fastPowR 373 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_373m_k70 : List (ℕ × ℕ) := [(70, 23)]
private lemma ksB_373m_k70_sort : strictSorted (ksB_373m_k70.map Prod.fst) = true := by decide
private lemma ksB_373m_k70_ok : ksB_373m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 373 false kb.2 kb.1) = true := by decide
private def chk_373m_k70 (j : ℕ) : Bool := checkDRChunk 373 false mac_373m_k70 ksB_373m_k70 16 5 (j * 2 ^ 5)

private lemma dr_373m_k70_c_0 : allTree chk_373m_k70 0 0 = true := by decide
private lemma dr_373m_k70_chunks_ok : allTree chk_373m_k70 0 0 = true := dr_373m_k70_c_0
private lemma dr_373m_k70_empty : SyrOddCycleAny 373 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 373) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_373m_k70) (ksB := ksB_373m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_373m_k70 check_mac_373m_k70 ksB_373m_k70_sort ksB_373m_k70_ok dr_373m_k70_chunks_ok (List.mem_cons_self) c

private def mac_437m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((2, 763876, 2977))) (((4, 72938317922, 854090935)))) (cond (Nat.ble r 6) (((3, 166906906, 3258381))) (((4, 291753271688, 7975008557))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 667627624, 23465261))) (((4, 145876635844, 6266826741)))) (cond (Nat.ble r 14) (((3, 333813812, 16948389))) (((3, 333813812, 19556405)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 3055504, 202877))) (((5, 31874044931914, 2365365547003)))) (cond (Nat.ble r 22) (((5, 31874044931914, 2614377593195))) (((4, 72938317922, 6552397009))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 31874044931914, 3112412165167))) (((5, 31874044931914, 3361429451153)))) (cond (Nat.ble r 30) (((1, 874, 99))) (((4, 72938317922, 8831719417))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 72938317922, 9401546987))) (((5, 31874044931914, 4357493355193)))) (cond (Nat.ble r 38) (((2, 763876, 110397))) (((5, 31874044931914, 4855525301341))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 333813812, 53459357))) (((6, 13928957635246418, 2339504522356707)))) (cond (Nat.ble r 46) (((1, 6992, 1229))) (((1, 55936, 10269)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 667627624, 127782077))) (((5, 63748089863828, 12699242326985)))) (cond (Nat.ble r 54) (((2, 3055504, 632557))) (((5, 31874044931914, 6847653109531))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 145876635844, 32479028749))) (((6, 13928957635246418, 3210064374559663)))) (cond (Nat.ble r 62) (((2, 381938, 91005))) (((4, 72938317922, 17949009157)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((2, 381938, 96973))) (((2, 12222016, 3198621)))) (cond (Nat.ble r 70) (((4, 72938317922, 19658491977))) (((5, 63748089863828, 17679561835661))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((4, 145876635844, 41596318489))) (((4, 72938317922, 21367992851)))) (cond (Nat.ble r 78) (((3, 166906906, 50200921))) (((3, 166906906, 51504929)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 333813812, 105617765))) (((3, 1335255248, 432902797)))) (cond (Nat.ble r 86) (((3, 667627624, 221667157))) (((2, 6111008, 2076733))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((6, 13928957635246418, 4842363524989583))) (((6, 13928957635246418, 4951184078965465)))) (cond (Nat.ble r 94) (((2, 381938, 138747))) (((5, 31874044931914, 11827972618207))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((2, 1527752, 578861))) (((3, 667627624, 258178125)))) (cond (Nat.ble r 102) (((2, 381938, 150683))) (((3, 1335255248, 537219613))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 166906906, 68456405))) (((4, 291753271688, 121941130365)))) (cond (Nat.ble r 110) (((2, 763876, 325237))) (((2, 763876, 331205)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 145876635844, 64389542785))) (((5, 31874044931914, 14318132396471)))) (cond (Nat.ble r 118) (((3, 333813812, 152560305))) (((3, 667627624, 310336533))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 72938317922, 34474093855))) (((7, 6086954486602684666, 2924536753333243897)))) (cond (Nat.ble r 126) (((3, 166906906, 81495911))) (((2, 3055504, 1515789))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((3, 166906906, 84103927))) (((3, 333813812, 170815789)))) (cond (Nat.ble r 134) (((2, 1527752, 793701))) (((5, 31874044931914, 16808292150809))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 72938317922, 39032738725))) (((5, 31874044931914, 17306324108865)))) (cond (Nat.ble r 142) (((4, 72938317922, 40172381957))) (((4, 72938317922, 40742233453)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 166906906, 94535609))) (((4, 145876635844, 83763789533)))) (cond (Nat.ble r 150) (((4, 145876635844, 84903432765))) (((3, 333813812, 196894993))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 291753271688, 174365534381))) (((4, 583506543376, 353289737613)))) (cond (Nat.ble r 158) (((0, 256, 157))) (((3, 667627624, 414653349))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 333813812, 209934581))) (((4, 145876635844, 92881079273)))) (cond (Nat.ble r 166) (((3, 166906906, 107575197))) (((4, 145876635844, 95160401681))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 72938317922, 48150028465))) (((5, 63748089863828, 42581159450709)))) (cond (Nat.ble r 174) (((2, 381938, 258103))) (((2, 381938, 261087)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 72938317922, 50429350873))) (((6, 13928957635246418, 9739263266069431)))) (cond (Nat.ble r 182) (((3, 166906906, 118006879))) (((4, 145876635844, 104277691421))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((5, 31874044931914, 23033690247613))) (((5, 127496179727656, 93130830134397)))) (cond (Nat.ble r 190) (((1, 3496, 2581))) (((3, 333813812, 249053401)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((1, 27968, 21085))) (((3, 166906906, 127134621)))) (cond (Nat.ble r 198) (((3, 333813812, 256877121))) (((6, 13928957635246418, 10827463078715137))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((5, 31874044931914, 25025818055803))) (((3, 2670510496, 2117607389)))) (cond (Nat.ble r 206) (((2, 1527752, 1223381))) (((2, 1527752, 1235317)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 72938317922, 59546640613))) (((4, 72938317922, 60116474247)))) (cond (Nat.ble r 214) (((4, 72938317922, 60686295863))) (((3, 166906906, 140174223))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 63748089863828, 54035891728205))) (((5, 63748089863828, 54533926300177)))) (cond (Nat.ble r 222) (((1, 1748, 1509))) (((4, 145876635844, 127070915717))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 166906906, 146694017))) (((4, 72938317922, 64675119117)))) (cond (Nat.ble r 230) (((1, 13984, 12509))) (((4, 72938317922, 65814780321))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 6111008, 5561917))) (((5, 31874044931914, 29259090958333)))) (cond (Nat.ble r 238) (((3, 166906906, 154517737))) (((3, 166906906, 155821745)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 31874044931914, 30006137564479))) (((4, 291753271688, 276935055949)))) (cond (Nat.ble r 246) (((4, 72938317922, 69803585603))) (((4, 72938317922, 70373425191))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 1335255248, 1298732317))) (((6, 27857915270492836, 27313565201988953)))) (cond (Nat.ble r 254) (((2, 763876, 754917))) (((3, 166906906, 166253427)))))))))
private lemma check_mac_437m_k70 : checkMacTable 437 false mac_437m_k70 = true := by decide
private lemma hpow_437m_k70 : fastPowR 437 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_437m_k70 : List (ℕ × ℕ) := [(70, 55)]
private lemma ksB_437m_k70_sort : strictSorted (ksB_437m_k70.map Prod.fst) = true := by decide
private lemma ksB_437m_k70_ok : ksB_437m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 437 false kb.2 kb.1) = true := by decide
private def chk_437m_k70 (j : ℕ) : Bool := checkDRChunk 437 false mac_437m_k70 ksB_437m_k70 16 5 (j * 2 ^ 5)

private lemma dr_437m_k70_c_0 : allTree chk_437m_k70 0 0 = true := by decide
private lemma dr_437m_k70_chunks_ok : allTree chk_437m_k70 0 0 = true := dr_437m_k70_c_0
private lemma dr_437m_k70_empty : SyrOddCycleAny 437 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 437) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_437m_k70) (ksB := ksB_437m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_437m_k70 check_mac_437m_k70 ksB_437m_k70_sort ksB_437m_k70_ok dr_437m_k70_chunks_ok (List.mem_cons_self) c

private def mac_507m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 264296753604, 1030364819))) (((3, 260647686, 3052393)))) (cond (Nat.ble r 6) (((2, 514098, 10037))) (((3, 260647686, 7125061))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 267996908154456, 9419693306419))) (((4, 264296753604, 11354432563)))) (cond (Nat.ble r 14) (((6, 33968608108577298, 1724705624196379))) (((4, 264296753604, 15484085467)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 264296753604, 17548911919))) (((2, 1028196, 76303)))) (cond (Nat.ble r 22) (((4, 264296753604, 21678548599))) (((3, 260647686, 23415541))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((4, 528593507208, 51616370939))) (((3, 521295372, 54976291)))) (cond (Nat.ble r 30) (((3, 521295372, 59048959))) (((5, 66999227038614, 8112667355861))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 66999227038614, 8636100861443))) (((2, 2056392, 281131)))) (cond (Nat.ble r 38) (((3, 521295372, 75339439))) (((4, 132148376802, 20130953027))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 133998454077228, 21459653412863))) (((2, 4112784, 690787)))) (cond (Nat.ble r 46) (((5, 66999227038614, 11776689620845))) (((2, 8225568, 1510099)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((2, 16451136, 3148723))) (((0, 256, 51)))) (cond (Nat.ble r 54) (((2, 4112784, 851443))) (((2, 2056392, 441787))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((4, 132148376802, 29422639835))) (((2, 1028196, 236959)))) (cond (Nat.ble r 62) (((5, 66999227038614, 15964141310695))) (((3, 2085181488, 513133939)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 2085181488, 529424483))) (((2, 514098, 134545)))) (cond (Nat.ble r 70) (((2, 1028196, 277123))) (((4, 132148376802, 36649500127))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((7, 17222084311048690086, 4910851763942596777))) (((3, 1042590744, 305438347)))) (cond (Nat.ble r 78) (((4, 528593507208, 158986927027))) (((3, 1042590744, 321728891)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 1042590744, 329874163))) (((1, 4056, 1315)))) (cond (Nat.ble r 86) (((3, 1042590744, 346164643))) (((2, 514098, 174709))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((5, 133998454077228, 46584363552343))) (((3, 260647686, 92650067)))) (cond (Nat.ble r 94) (((3, 260647686, 94686401))) (((6, 33968608108577298, 12605274376565851))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((6, 33968608108577298, 12870655163895925))) (((3, 521295372, 201590551)))) (cond (Nat.ble r 102) (((3, 260647686, 102831641))) (((4, 264296753604, 106336094455))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((5, 66999227038614, 27479633466085))) (((3, 521295372, 217881095)))) (cond (Nat.ble r 110) (((4, 132148376802, 56265278857))) (((3, 521295372, 226026367)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 521295372, 230099003))) (((1, 2028, 911)))) (cond (Nat.ble r 118) (((3, 521295372, 238244243))) (((3, 521295372, 242316847))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 264296753604, 124919468071))) (((1, 16224, 7795)))) (cond (Nat.ble r 126) (((4, 132148376802, 64524552407))) (((5, 66999227038614, 33237377495341))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 66999227038614, 33760811000923))) (((2, 1028196, 526139)))) (cond (Nat.ble r 134) (((1, 64896, 33715))) (((2, 4112784, 2168819))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((6, 33968608108577298, 18178250180877257))) (((5, 66999227038614, 36377962174027)))) (cond (Nat.ble r 142) (((5, 133998454077228, 73802799520651))) (((5, 66999227038614, 37424829185191)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((5, 66999227038614, 37948262690773))) (((3, 260647686, 149666653)))) (cond (Nat.ble r 150) (((5, 66999227038614, 38995125589153))) (((2, 1028196, 606467))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 66999227038614, 40041988535825))) (((4, 132148376802, 80010678169)))) (cond (Nat.ble r 158) (((4, 132148376802, 81043099507))) (((4, 528593507208, 328302018739))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 528593507208, 332431671643))) (((3, 260647686, 165957197)))) (cond (Nat.ble r 166) (((4, 132148376802, 85172736187))) (((3, 1042590744, 680119459))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((6, 33968608108577298, 22424326194449419))) (((3, 260647686, 174102469)))) (cond (Nat.ble r 174) (((4, 264296753604, 178604746115))) (((3, 260647686, 178175105)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 260647686, 180211423))) (((1, 1014, 709)))) (cond (Nat.ble r 182) (((3, 260647686, 184284043))) (((3, 260647686, 186320345))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 4170362976, 3013706611))) (((3, 260647686, 190392949)))) (cond (Nat.ble r 190) (((4, 264296753604, 195123293215))) (((4, 132148376802, 98594051785)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((4, 132148376802, 99626465011))) (((1, 8112, 6179)))) (cond (Nat.ble r 198) (((3, 260647686, 200574523))) (((3, 521295372, 405221651))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((6, 67937216217154596, 53340804416043163))) (((4, 132148376802, 104788498883)))) (cond (Nat.ble r 206) (((5, 66999227038614, 53651206519979))) (((4, 132148376802, 106853325335)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 132148376802, 107885738561))) (((2, 514098, 423725)))) (cond (Nat.ble r 214) (((4, 132148376802, 109950556901))) (((1, 32448, 27251))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((6, 33968608108577298, 28793440214807599))) (((2, 2056392, 1759163)))) (cond (Nat.ble r 222) (((2, 8225568, 7100915))) (((5, 133998454077228, 116724175269643))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 133998454077228, 117771042280807))) (((4, 132148376802, 117177393079)))) (cond (Nat.ble r 230) (((2, 2056392, 1839491))) (((5, 66999227038614, 60455813463649))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((4, 1057187014416, 962197191091))) (((4, 132148376802, 121307045983)))) (cond (Nat.ble r 238) (((3, 2085181488, 1930405795))) (((4, 132148376802, 123371872435)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 132148376802, 124404285661))) (((2, 514098, 487987)))) (cond (Nat.ble r 246) (((4, 132148376802, 126469104001))) (((4, 132148376802, 127501509115))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 66999227038614, 65166698675305))) (((2, 514098, 504053)))) (cond (Nat.ble r 254) (((3, 1042590744, 1030364819))) (((4, 264296753604, 263262291971)))))))))
private lemma check_mac_507m_k70 : checkMacTable 507 false mac_507m_k70 = true := by decide
private lemma hpow_507m_k70 : fastPowR 507 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_507m_k70 : List (ℕ × ℕ) := [(70, 23)]
private lemma ksB_507m_k70_sort : strictSorted (ksB_507m_k70.map Prod.fst) = true := by decide
private lemma ksB_507m_k70_ok : ksB_507m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 507 false kb.2 kb.1) = true := by decide
private def chk_507m_k70 (j : ℕ) : Bool := checkDRChunk 507 false mac_507m_k70 ksB_507m_k70 16 5 (j * 2 ^ 5)

private lemma dr_507m_k70_c_0 : allTree chk_507m_k70 0 0 = true := by decide
private lemma dr_507m_k70_chunks_ok : allTree chk_507m_k70 0 0 = true := dr_507m_k70_c_0
private lemma dr_507m_k70_empty : SyrOddCycleAny 507 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 507) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_507m_k70) (ksB := ksB_507m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_507m_k70 check_mac_507m_k70 ksB_507m_k70_sort ksB_507m_k70_ok dr_507m_k70_chunks_ok (List.mem_cons_self) c

private def mac_643m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((6, 282700013268631396, 1102574154713851))) (((4, 683760302404, 8008610331)))) (cond (Nat.ble r 6) (((4, 683760302404, 13350526535))) (((5, 219828937222886, 6009603699105))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 2126781656, 74756707))) (((2, 1653796, 71051)))) (cond (Nat.ble r 14) (((3, 1063390828, 53993835))) (((1, 41152, 2411)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((5, 439657874445772, 29193351452571))) (((4, 341880151202, 25371814535)))) (cond (Nat.ble r 22) (((4, 683760302404, 56085545435))) (((4, 1367520604808, 122854819755))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((6, 141350006634315698, 13802850199298101))) (((2, 3307592, 348827)))) (cond (Nat.ble r 30) (((2, 826898, 93667))) (((4, 683760302404, 82794919247))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 2735041209616, 352547238603))) (((2, 6615184, 904379)))) (cond (Nat.ble r 38) (((5, 219828937222886, 31770811433863))) (((3, 531695414, 80997223))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 1063390828, 170302207))) (((0, 256, 43)))) (cond (Nat.ble r 46) (((5, 219828937222886, 38640465696157))) (((4, 341880151202, 62764968993)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 683760302404, 130871828551))) (((3, 531695414, 105920425)))) (cond (Nat.ble r 54) (((2, 13230368, 2739019))) (((4, 341880151202, 73448723839))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((5, 219828937222886, 48944947167321))) (((2, 826898, 190569)))) (cond (Nat.ble r 62) (((3, 1063390828, 253379615))) (((2, 6615184, 1627915)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 879315748891544, 223258405822307))) (((3, 2126781656, 556605555)))) (cond (Nat.ble r 70) (((3, 4253563312, 1146442315))) (((4, 341880151202, 94816233289))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 219828937222886, 62684255743671))) (((1, 5144, 1507)))) (cond (Nat.ble r 78) (((3, 531695414, 159920771))) (((3, 531695414, 164074631)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((5, 219828937222886, 69553910032007))) (((2, 3307592, 1072363)))) (cond (Nat.ble r 86) (((3, 2126781656, 706145011))) (((5, 439657874445772, 149412293162675))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((4, 1367520604808, 475418751603))) (((3, 1063390828, 377995587)))) (cond (Nat.ble r 94) (((2, 1653796, 600783))) (((3, 2126781656, 789222379))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((5, 439657874445772, 166586437216875))) (((3, 1063390828, 411226631)))) (cond (Nat.ble r 102) (((6, 141350006634315698, 55766133410552833))) (((4, 341880151202, 137551252189))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((3, 531695414, 218074957))) (((1, 2572, 1075)))) (cond (Nat.ble r 110) (((4, 341880151202, 145564074653))) (((2, 3307592, 1434131)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 8507126624, 3755047019))) (((2, 826898, 371453)))) (cond (Nat.ble r 118) (((3, 1063390828, 485996359))) (((4, 683760302404, 317837523279))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 341880151202, 161589706801))) (((2, 1653796, 794587)))) (cond (Nat.ble r 126) (((3, 531695414, 259613661))) (((3, 1063390828, 527535043))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((7, 90888054265864993814, 45798504723673000003))) (((5, 219828937222886, 112489236832859)))) (cond (Nat.ble r 134) (((5, 219828937222886, 114206662892445))) (((4, 683760302404, 360572542179))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 341880151202, 182957216251))) (((3, 531695414, 288690603)))) (cond (Nat.ble r 142) (((4, 341880151202, 188299093553))) (((2, 826898, 461895)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((6, 141350006634315698, 80060665809159425))) (((3, 1063390828, 610612411)))) (cond (Nat.ble r 150) (((5, 219828937222886, 127945971468795))) (((5, 219828937222886, 129663380887059))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((5, 439657874445772, 262761597251807))) (((3, 531695414, 321921647)))) (cond (Nat.ble r 158) (((1, 82304, 50475))) (((5, 219828937222886, 136533035149353))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 219828937222886, 138250452914159))) (((3, 531695414, 338537169)))) (cond (Nat.ble r 166) (((4, 1367520604808, 881401431075))) (((2, 13230368, 8630667))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 341880151202, 225692235151))) (((1, 1286, 859)))) (cond (Nat.ble r 174) (((4, 683760302404, 462068224907))) (((3, 1063390828, 726920823)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((5, 219828937222886, 151989761490589))) (((2, 1653796, 1156355)))) (cond (Nat.ble r 182) (((3, 531695414, 375922033))) (((3, 4253563312, 3040607147))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 683760302404, 494119489203))) (((1, 10288, 7515)))) (cond (Nat.ble r 190) (((4, 341880151202, 252401621823))) (((3, 531695414, 396691375)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((6, 141350006634315698, 106563792053093699))) (((4, 341880151202, 260414418567)))) (cond (Nat.ble r 198) (((4, 341880151202, 263085376669))) (((3, 2126781656, 1653227427))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 683760302404, 536854508103))) (((2, 826898, 655699)))) (cond (Nat.ble r 206) (((2, 6615184, 5297275))) (((2, 1653796, 1337239)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 1367520604808, 1116444035107))) (((3, 531695414, 438230059)))) (cond (Nat.ble r 214) (((4, 341880151202, 284452886119))) (((6, 141350006634315698, 118711055568957861))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((5, 219828937222886, 186338032931625))) (((4, 341880151202, 292465656821)))) (cond (Nat.ble r 222) (((3, 531695414, 458999441))) (((4, 341880151202, 297807573025))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((6, 141350006634315698, 124232542882383161))) (((4, 341880151202, 303149437467)))) (cond (Nat.ble r 230) (((5, 439657874445772, 393285028702055))) (((3, 1063390828, 959537567))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 26460736, 24083243))) (((2, 826898, 759061)))) (cond (Nat.ble r 238) (((3, 2126781656, 1968921619))) (((3, 531695414, 496384265)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 341880151202, 321846027677))) (((1, 20576, 19531)))) (cond (Nat.ble r 246) (((4, 341880151202, 327187905019))) (((5, 219828937222886, 212099232345641))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((3, 4253563312, 4137229019))) (((3, 531695414, 521307427)))) (cond (Nat.ble r 254) (((2, 3307592, 3268811))) (((4, 341880151202, 340542591925)))))))))
private lemma check_mac_643m_k70 : checkMacTable 643 false mac_643m_k70 = true := by decide
private lemma hpow_643m_k70 : fastPowR 643 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_643m_k70 : List (ℕ × ℕ) := [(70, 22)]
private lemma ksB_643m_k70_sort : strictSorted (ksB_643m_k70.map Prod.fst) = true := by decide
private lemma ksB_643m_k70_ok : ksB_643m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 643 false kb.2 kb.1) = true := by decide
private def chk_643m_k70 (j : ℕ) : Bool := checkDRChunk 643 false mac_643m_k70 ksB_643m_k70 16 5 (j * 2 ^ 5)

private lemma dr_643m_k70_c_0 : allTree chk_643m_k70 0 0 = true := by decide
private lemma dr_643m_k70_chunks_ok : allTree chk_643m_k70 0 0 = true := dr_643m_k70_c_0
private lemma dr_643m_k70_empty : SyrOddCycleAny 643 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 643) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_643m_k70) (ksB := ksB_643m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_643m_k70 check_mac_643m_k70 ksB_643m_k70_sort ksB_643m_k70_ok dr_643m_k70_chunks_ok (List.mem_cons_self) c

private def mac_717m_k70 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((4, 2114299999368, 8247401125))) (((4, 4228599998736, 49530804181)))) (cond (Nat.ble r 6) (((0, 256, 5))) (((2, 8225424, 224869))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((2, 4112712, 144565))) (((5, 378988274886714, 16282581914797)))) (cond (Nat.ble r 14) (((2, 2056356, 104413))) (((5, 757976549773428, 44408547387853)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((4, 528574999842, 35097787771))) (((6, 271734593093773938, 20166317267186455)))) (cond (Nat.ble r 22) (((2, 1028178, 84337))) (((3, 1474407252, 132458221))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((5, 378988274886714, 37008497390065))) (((5, 757976549773428, 79938698190613)))) (cond (Nat.ble r 30) (((3, 737203626, 83507287))) (((2, 16450848, 1992005))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((5, 378988274886714, 48851881012495))) (((5, 1515953099546856, 207250930742245)))) (cond (Nat.ble r 38) (((1, 5736, 829))) (((3, 2948814504, 449217349))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 737203626, 118063729))) (((2, 32901696, 5526277)))) (cond (Nat.ble r 46) (((4, 528574999842, 92910662179))) (((3, 5897629008, 1082735605)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((5, 378988274886714, 72538648192825))) (((4, 528574999842, 105299162993)))) (cond (Nat.ble r 54) (((2, 4112712, 851437))) (((1, 91776, 19717))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 8225424, 1831397))) (((3, 5897629008, 1359186965)))) (cond (Nat.ble r 62) (((4, 528574999842, 125946599759))) (((3, 2948814504, 725668709)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((5, 757976549773428, 192450830746669))) (((5, 757976549773428, 198372534092801)))) (cond (Nat.ble r 70) (((1, 2868, 773))) (((3, 1474407252, 408909581))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 1474407252, 420428365))) (((3, 2948814504, 863894389)))) (cond (Nat.ble r 78) (((2, 1028178, 309251))) (((5, 378988274886714, 116951342415605)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((2, 16450848, 5205061))) (((4, 2114299999368, 685484151893)))) (cond (Nat.ble r 86) (((3, 737203626, 244770535))) (((3, 737203626, 250530017))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 2948814504, 1025157637))) (((5, 378988274886714, 134716417816985)))) (cond (Nat.ble r 94) (((4, 528574999842, 192018474739))) (((3, 1474407252, 547135261))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((3, 5897629008, 2234616181))) (((6, 543469186187547876, 210166755217981801)))) (cond (Nat.ble r 102) (((2, 2056356, 811285))) (((4, 1057149999684, 425331919537))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((1, 45888, 18821))) (((3, 1474407252, 616248101)))) (cond (Nat.ble r 110) (((2, 4112712, 1751093))) (((4, 1057149999684, 458367857117)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((3, 2948814504, 1301608997))) (((5, 378988274886714, 170246568587659)))) (cond (Nat.ble r 118) (((3, 1474407252, 673841977))) (((2, 2056356, 955873))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 1474407252, 696879725))) (((4, 1057149999684, 507921763397)))) (cond (Nat.ble r 126) (((5, 378988274886714, 185050780748881))) (((4, 1057149999684, 524439732097))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((5, 378988274886714, 190972484095013))) (((5, 378988274886714, 193933335768079)))) (cond (Nat.ble r 134) (((1, 1434, 745))) (((3, 737203626, 388755697))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((3, 737203626, 394515089))) (((4, 1057149999684, 573993638377)))) (cond (Nat.ble r 142) (((3, 737203626, 406033873))) (((6, 271734593093773938, 151787760785432269)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 1474407252, 835105405))) (((5, 757976549773428, 435240205896997)))) (cond (Nat.ble r 150) (((1, 11472, 6677))) (((4, 528574999842, 311773772149))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((4, 1057149999684, 631806512785))) (((6, 271734593093773938, 164525319848221729)))) (cond (Nat.ble r 158) (((2, 8225424, 5044453))) (((3, 737203626, 457868537))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((4, 1057149999684, 664842450365))) (((6, 271734593093773938, 173017025882434385)))) (cond (Nat.ble r 166) (((2, 1028178, 662687))) (((4, 528574999842, 344809709729))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((2, 2056356, 1357505))) (((3, 737203626, 492424957)))) (cond (Nat.ble r 174) (((3, 1474407252, 996368653))) (((4, 528574999842, 361327678519)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((4, 1057149999684, 730914325345))) (((3, 11795258016, 8247401125)))) (cond (Nat.ble r 182) (((3, 737203626, 521221895))) (((2, 1028178, 734981))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 737203626, 532740769))) (((4, 528574999842, 386104631659)))) (cond (Nat.ble r 190) (((3, 2948814504, 2177038213))) (((4, 528574999842, 394363616009)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((6, 271734593093773938, 204860919369567805))) (((6, 271734593093773938, 206983850019156127)))) (cond (Nat.ble r 198) (((2, 1028178, 791209))) (((4, 528574999842, 410881584709))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 528574999842, 415011068773))) (((4, 528574999842, 419140569149)))) (cond (Nat.ble r 206) (((1, 22944, 18373))) (((4, 2114299999368, 1709598213997)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 737203626, 601853609))) (((5, 378988274886714, 312367171670177)))) (cond (Nat.ble r 214) (((2, 2056356, 1710941))) (((2, 4112712, 3454013))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 528574999842, 448047006353))) (((4, 2114299999368, 1808706026557)))) (cond (Nat.ble r 222) (((3, 1474407252, 1272820013))) (((4, 528574999842, 460435490989))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((4, 528574999842, 464564975143))) (((7, 194833703248235913546, 172761633369764432431)))) (cond (Nat.ble r 230) (((3, 737203626, 659447485))) (((5, 378988274886714, 341975630597371))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((2, 1028178, 935797))) (((4, 528574999842, 485212444129)))) (cond (Nat.ble r 238) (((3, 737203626, 682485233))) (((5, 378988274886714, 353819014219801)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((4, 528574999842, 497600912633))) (((4, 1057149999684, 1003460825749)))) (cond (Nat.ble r 246) (((4, 528574999842, 505859848675))) (((3, 737203626, 711282283))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 528574999842, 514118881333))) (((5, 378988274886714, 371584089621181)))) (cond (Nat.ble r 254) (((4, 1057149999684, 1044755699281))) (((5, 378988274886714, 377505781400131)))))))))
private lemma check_mac_717m_k70 : checkMacTable 717 false mac_717m_k70 = true := by decide
private lemma hpow_717m_k70 : fastPowR 717 10 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_717m_k70 : List (ℕ × ℕ) := [(70, 18)]
private lemma ksB_717m_k70_sort : strictSorted (ksB_717m_k70.map Prod.fst) = true := by decide
private lemma ksB_717m_k70_ok : ksB_717m_k70.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 70 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin4096 717 false kb.2 kb.1) = true := by decide
private def chk_717m_k70 (j : ℕ) : Bool := checkDRChunk 717 false mac_717m_k70 ksB_717m_k70 16 5 (j * 2 ^ 5)

private lemma dr_717m_k70_c_0 : allTree chk_717m_k70 0 0 = true := by decide
private lemma dr_717m_k70_chunks_ok : allTree chk_717m_k70 0 0 = true := dr_717m_k70_c_0
private lemma dr_717m_k70_empty : SyrOddCycleAny 717 (-1) 70 → False := by
  intro c
  exact checkDRList4096_sound (a := 717) (k_hi := 70) (dOdd := 5) (dChunks := 0)
    (b := (-1)) (macT := mac_717m_k70) (ksB := ksB_717m_k70) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_717m_k70 check_mac_717m_k70 ksB_717m_k70_sort ksB_717m_k70_ok dr_717m_k70_chunks_ok (List.mem_cons_self) c

private lemma k70_161_1501_empty :
    ∀ a : ℕ, 161 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 70 → False := by
  have hpow : (1501 : ℕ) ^ 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 181 ∧ b = 1
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_181p_k70_empty c
  by_cases he1 : a = 473 ∧ b = 1
  · rcases he1 with ⟨rfl, rfl⟩
    exact dr_473p_k70_empty c
  by_cases he2 : a = 497 ∧ b = 1
  · rcases he2 with ⟨rfl, rfl⟩
    exact dr_497p_k70_empty c
  by_cases he3 : a = 251 ∧ b = (-1)
  · rcases he3 with ⟨rfl, rfl⟩
    exact dr_251m_k70_empty c
  by_cases he4 : a = 269 ∧ b = (-1)
  · rcases he4 with ⟨rfl, rfl⟩
    exact dr_269m_k70_empty c
  by_cases he5 : a = 297 ∧ b = (-1)
  · rcases he5 with ⟨rfl, rfl⟩
    exact dr_297m_k70_empty c
  by_cases he6 : a = 309 ∧ b = (-1)
  · rcases he6 with ⟨rfl, rfl⟩
    exact dr_309m_k70_empty c
  by_cases he7 : a = 355 ∧ b = (-1)
  · rcases he7 with ⟨rfl, rfl⟩
    exact dr_355m_k70_empty c
  by_cases he8 : a = 373 ∧ b = (-1)
  · rcases he8 with ⟨rfl, rfl⟩
    exact dr_373m_k70_empty c
  by_cases he9 : a = 437 ∧ b = (-1)
  · rcases he9 with ⟨rfl, rfl⟩
    exact dr_437m_k70_empty c
  by_cases he10 : a = 507 ∧ b = (-1)
  · rcases he10 with ⟨rfl, rfl⟩
    exact dr_507m_k70_empty c
  by_cases he11 : a = 643 ∧ b = (-1)
  · rcases he11 with ⟨rfl, rfl⟩
    exact dr_643m_k70_empty c
  by_cases he12 : a = 717 ∧ b = (-1)
  · rcases he12 with ⟨rfl, rfl⟩
    exact dr_717m_k70_empty c
  have hpa : a ^ 70 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 70) hpow
  let j := (a - 161) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 161 = a := by omega
  have hp := allTree_sound checkK70_161_1501 10 0 k70_161_1501_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK70_161_1501] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 70 = true := by
    rcases hb with rfl | rfl
    · have hp1 := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp1
      rcases hp1 with rfl | rfl | rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · exact False.elim (he1 ⟨rfl, rfl⟩)
      · exact False.elim (he2 ⟨rfl, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hok
      · exact False.elim (he3 ⟨rfl, rfl⟩)
      · exact False.elim (he4 ⟨rfl, rfl⟩)
      · exact False.elim (he5 ⟨rfl, rfl⟩)
      · exact False.elim (he6 ⟨rfl, rfl⟩)
      · exact False.elim (he7 ⟨rfl, rfl⟩)
      · exact False.elim (he8 ⟨rfl, rfl⟩)
      · exact False.elim (he9 ⟨rfl, rfl⟩)
      · exact False.elim (he10 ⟨rfl, rfl⟩)
      · exact False.elim (he11 ⟨rfl, rfl⟩)
      · exact False.elim (he12 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 70` empty across `[3..1,501]` (`1,500` sign-cases, `ZERO` PNT). -/
theorem unbounded_seventy_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 70 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha_cut : a ≤ 159
  · exact unbounded_seventy_odd_step_3_to_159_complete a ha3 ha_cut ha_odd b hb c
  · exact k70_161_1501_empty a (by omega) ha1501 ha_odd b hb c

/-- Complete `AxbMCycle a b m` (`C.K = 66`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_sixtySix_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 66 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 66 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_sixtySix_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 66 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 6 ∨ K_min = 11 ∨ K_min = 22 ∨ K_min = 33 ∨ K_min = 66 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a ha3 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, i₀, h5, h7⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h5 h7
      · right; left; refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 1 ∨ c.x ⟨0, c.hk⟩ = 3 := k2_pair_local c.hk i₀ h1 h3
        rcases hfin with h | h <;> (rw [← hc0, h]; simp)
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
        [exact k3_mem_local c.hk i₀ h1 h2 h3; exact k3_mem_local2 c.hk i₀ h1 h2 h3]
    · exact False.elim (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_six_odd_step_3_to_10001_complete
        a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_eleven_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT.unbounded_twentyTwo_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyThree_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_sixtySix_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 67`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_sixtySeven_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 67 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 67 → C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_sixtySeven_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 67 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 67 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · exact False.elim (unbounded_sixtySeven_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 68`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_sixtyEight_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 68 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 68 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_sixtyEight_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 68 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 ∨ K_min = 17 ∨ K_min = 34 ∨ K_min = 68 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact False.elim (unbounded_four_odd_step_3_to_2501_complete a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.unbounded_seventeen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyFour_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_sixtyEight_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 69`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_sixtyNine_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 69 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 69 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_sixtyNine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 69 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 23 ∨ K_min = 69 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_6 c.hk i₀ h1 h2 h3; exact k3_mem_6_2 c.hk i₀ h1 h2 h3]
    · exact False.elim (UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT.unbounded_twentyThree_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_sixtyNine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 70`) characterization across `[3..1,501]` (`1,500` Sign-Cases, Closing `105,000` Cases!). -/
theorem unbounded_seventy_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 70 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 70 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ C.t ⟨0, C.hm⟩ ∈ [5, 7, 17, 25, 37, 55, 41, 61, 91]) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_seventy_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 70 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 5 ∨ K_min = 7 ∨ K_min = 10 ∨ K_min = 14 ∨ K_min = 35 ∨ K_min = 70 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a ha3 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, i₀, h5, h7⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · left; refine ⟨rfl, rfl, ?_⟩
        have hfin := k2_pair_local c.hk i₀ h5 h7
        rcases hfin with h | h <;> (rw [← hc0, h]; simp)
      · right; left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h1 h3
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h27 h611 with h | h <;> rw [← hc0] <;>
          [exact Or.inl h; exact Or.inr (Or.inl h)]
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h35 h99 with h | h <;> rw [← hc0] <;>
          [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
    · exact False.elim (unbounded_five_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · right; left
      obtain ⟨rfl, rfl, i₀, hi0⟩ :=
        UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_seven_odd_step_3_to_5001_complete
          a ha3 (by omega) ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k7_mem_9 c.hk i₀ hi0
    · exact False.elim (unbounded_ten_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_fourteen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT.unbounded_thirtyFive_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventy_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

end MilestoneK66To70Censuses

/-!
## §3. Extended Unbounded `C.K = 81..85` Across `[5..31]` (`+140` Sign-Cases, Closing `1 ≤ K ≤ 85`, `ZERO` PNT)
-/

section UnboundedK81To85Closures

private def checkK81_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSignChunk a true 81 7 && ((a == 5) || checkFixedKSignChunk a false 81 7) else true

private lemma k81_5_31_s0 : allTree checkK81_5_31 2 0 = true := by decide
private lemma k81_5_31_s1 : allTree checkK81_5_31 2 4 = true := by decide
private lemma k81_5_31_s2 : allTree checkK81_5_31 2 8 = true := by decide
private lemma k81_5_31_s3 : allTree checkK81_5_31 2 12 = true := by decide
private lemma k81_5_31_all_ok : allTree checkK81_5_31 4 0 = true := by
  have q_2_0 := allTree_succ_intro k81_5_31_s0 k81_5_31_s1
  have q_2_2 := allTree_succ_intro k81_5_31_s2 k81_5_31_s3
  exact allTree_succ_intro q_2_0 q_2_2

private def mac_5m_k81 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 500, 1))) (((4, 1250, 13)))) (cond (Nat.ble r 6) (((4, 1250, 21))) (((3, 500, 13))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 12500, 417))) (((5, 12500, 521)))) (cond (Nat.ble r 14) (((1, 20, 1))) (((4, 1250, 71)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 200, 13))) (((4, 1250, 91)))) (cond (Nat.ble r 22) (((1, 160, 13))) (((4, 2500, 221))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((2, 800, 77))) (((5, 6250, 651)))) (cond (Nat.ble r 30) (((3, 250, 27))) (((1, 640, 77))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 2500, 317))) (((4, 5000, 677)))) (cond (Nat.ble r 38) (((4, 1250, 177))) (((4, 2500, 377))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 2000, 317))) (((6, 62500, 10417)))) (cond (Nat.ble r 46) (((2, 100, 17))) (((4, 1250, 227)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 250, 47))) (((4, 1250, 247)))) (cond (Nat.ble r 54) (((3, 250, 51))) (((6, 31250, 6667))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 1000, 221))) (((4, 2500, 573)))) (cond (Nat.ble r 62) (((3, 500, 117))) (((3, 250, 61)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 250, 63))) (((5, 6250, 1627)))) (cond (Nat.ble r 70) (((5, 6250, 1667))) (((3, 250, 69))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 6250, 1771))) (((5, 6250, 1823)))) (cond (Nat.ble r 78) (((1, 10, 3))) (((5, 6250, 1917)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 500, 157))) (((5, 6250, 2017)))) (cond (Nat.ble r 86) (((2, 100, 33))) (((4, 1250, 423))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 500, 173))) (((6, 31250, 11067)))) (cond (Nat.ble r 94) (((1, 80, 29))) (((2, 100, 37))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 1250, 471))) (((5, 12500, 4817)))) (cond (Nat.ble r 102) (((2, 400, 157))) (((4, 1250, 501))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 2500, 1021))) (((6, 31250, 13021)))) (cond (Nat.ble r 110) (((2, 50, 21))) (((2, 400, 173)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((1, 320, 141))) (((2, 1600, 717)))) (cond (Nat.ble r 118) (((4, 1250, 567))) (((4, 5000, 2317))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 2500, 1177))) (((4, 1250, 599)))) (cond (Nat.ble r 126) (((3, 250, 121))) (((4, 1250, 617))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 1250, 627))) (((3, 2000, 1021)))) (cond (Nat.ble r 134) (((3, 1000, 517))) (((4, 1250, 657))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((6, 31250, 16667))) (((6, 31250, 16927)))) (cond (Nat.ble r 142) (((2, 50, 27))) (((3, 1000, 557)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 250, 141))) (((3, 1000, 573)))) (cond (Nat.ble r 150) (((2, 50, 29))) (((5, 6250, 3677))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 250, 149))) (((4, 5000, 3021)))) (cond (Nat.ble r 158) (((2, 100, 61))) (((2, 50, 31))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 6250, 3917))) (((5, 6250, 3971)))) (cond (Nat.ble r 166) (((3, 500, 321))) (((5, 6250, 4067))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 1250, 823))) (((7, 156250, 104167)))) (cond (Nat.ble r 174) (((3, 250, 167))) (((3, 500, 341)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 100, 69))) (((3, 500, 349)))) (cond (Nat.ble r 182) (((2, 200, 141))) (((5, 12500, 8917))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 1250, 901))) (((5, 6250, 4557)))) (cond (Nat.ble r 190) (((4, 1250, 917))) (((2, 200, 149)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 400, 301))) (((4, 2500, 1901)))) (cond (Nat.ble r 198) (((4, 2500, 1917))) (((2, 800, 621))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 5000, 3917))) (((4, 10000, 7917)))) (cond (Nat.ble r 206) (((0, 256, 205))) (((4, 2500, 2017)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 1250, 1017))) (((4, 2500, 2057)))) (cond (Nat.ble r 214) (((3, 250, 207))) (((3, 2000, 1677))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 1250, 1057))) (((5, 12500, 10677)))) (cond (Nat.ble r 222) (((2, 50, 43))) (((3, 250, 217))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 1000, 877))) (((6, 31250, 27667)))) (cond (Nat.ble r 230) (((3, 250, 223))) (((3, 1000, 901))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 6250, 5677))) (((5, 25000, 22917)))) (cond (Nat.ble r 238) (((1, 40, 37))) (((3, 250, 233)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 50, 47))) (((3, 250, 237)))) (cond (Nat.ble r 246) (((3, 500, 477))) (((5, 6250, 6021))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 6250, 6067))) (((3, 4000, 3917)))) (cond (Nat.ble r 254) (((2, 200, 197))) (((3, 500, 497)))))))))
private lemma check_mac_5m_k81 : checkMacTable 5 false mac_5m_k81 = true := by decide
private lemma hpow_5m_k81 : fastPowR 5 10 81 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_5m_k81 : List (ℕ × ℕ) := [(81, 307)]
private lemma ksB_5m_k81_sort : strictSorted (ksB_5m_k81.map Prod.fst) = true := by decide
private lemma ksB_5m_k81_ok : ksB_5m_k81.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 81 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 5 false kb.2 kb.1) = true := by decide
private def chk_5m_k81 (j : ℕ) : Bool := checkDRChunk 5 false mac_5m_k81 ksB_5m_k81 16 5 (j * 2 ^ 5)

private lemma dr_5m_k81_b2_0 : allTree chk_5m_k81 2 0 = true := by decide
private lemma dr_5m_k81_c_4 : allTree chk_5m_k81 0 4 = true := by decide
private lemma dr_5m_k81_emp_d0_5 : allTree chk_5m_k81 0 5 = true := by decide
private lemma dr_5m_k81_emp_d1_6 : allTree chk_5m_k81 1 6 = true := by decide
private lemma dr_5m_k81_chunks_ok : allTree chk_5m_k81 3 0 = true := by
  have n_d1_4 : allTree chk_5m_k81 1 4 = true := allTree_succ_intro dr_5m_k81_c_4 dr_5m_k81_emp_d0_5
  have n_d2_4 : allTree chk_5m_k81 2 4 = true := allTree_succ_intro n_d1_4 dr_5m_k81_emp_d1_6
  have n_d3_0 : allTree chk_5m_k81 3 0 = true := allTree_succ_intro dr_5m_k81_b2_0 n_d2_4
  exact n_d3_0
private lemma dr_5m_k81_empty : SyrOddCycleAny 5 (-1) 81 → False := by
  intro c
  exact checkDRList_sound (a := 5) (k_hi := 81) (dOdd := 5) (dChunks := 3)
    (b := (-1)) (macT := mac_5m_k81) (ksB := ksB_5m_k81) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_5m_k81 check_mac_5m_k81 ksB_5m_k81_sort ksB_5m_k81_ok dr_5m_k81_chunks_ok (List.mem_cons_self) c

/-- Unbounded `C.K = 81` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyOne_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 81 → False := by
  have hpow : (31 : ℕ) ^ 81 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 81 < (2 ^ 5) ^ 81 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (2 ^ 5) ^ 51 * (2 ^ 5) ^ 30 := by rw [← pow_add]
      _ = 2 ^ 255 * 2 ^ 150 := by rw [← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
      _ = (2 ^ 256) ^ 2 := (sq (2 ^ 256)).symm
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 5 ∧ b = (-1)
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_5m_k81_empty c
  have hpa : a ^ 81 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 81) hpow
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK81_5_31 4 0 k81_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK81_5_31] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 81 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp2
      rcases hp2 with rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK82_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSignChunk a true 82 7 && checkFixedKSignChunk a false 82 7 else true

private lemma k82_5_31_s0 : allTree checkK82_5_31 2 0 = true := by decide
private lemma k82_5_31_s1 : allTree checkK82_5_31 2 4 = true := by decide
private lemma k82_5_31_s2 : allTree checkK82_5_31 2 8 = true := by decide
private lemma k82_5_31_s3 : allTree checkK82_5_31 2 12 = true := by decide
private lemma k82_5_31_all_ok : allTree checkK82_5_31 4 0 = true := by
  have q_2_0 := allTree_succ_intro k82_5_31_s0 k82_5_31_s1
  have q_2_2 := allTree_succ_intro k82_5_31_s2 k82_5_31_s3
  exact allTree_succ_intro q_2_0 q_2_2

/-- Unbounded `C.K = 82` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyTwo_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 82 → False := by
  have hpow : (31 : ℕ) ^ 82 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 82 < (2 ^ 5) ^ 82 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (2 ^ 5) ^ 51 * (2 ^ 5) ^ 31 := by rw [← pow_add]
      _ = 2 ^ 255 * 2 ^ 155 := by rw [← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
      _ = (2 ^ 256) ^ 2 := (sq (2 ^ 256)).symm
  intro a ha_lo ha_hi ha_odd b hb c
  have hpa : a ^ 82 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 82) hpow
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK82_5_31 4 0 k82_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK82_5_31] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 82 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK83_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSignChunk a true 83 7 && ((a == 7) || checkFixedKSignChunk a false 83 7) else true

private lemma k83_5_31_s0 : allTree checkK83_5_31 2 0 = true := by decide
private lemma k83_5_31_s1 : allTree checkK83_5_31 2 4 = true := by decide
private lemma k83_5_31_s2 : allTree checkK83_5_31 2 8 = true := by decide
private lemma k83_5_31_s3 : allTree checkK83_5_31 2 12 = true := by decide
private lemma k83_5_31_all_ok : allTree checkK83_5_31 4 0 = true := by
  have q_2_0 := allTree_succ_intro k83_5_31_s0 k83_5_31_s1
  have q_2_2 := allTree_succ_intro k83_5_31_s2 k83_5_31_s3
  exact allTree_succ_intro q_2_0 q_2_2

private def mac_7m_k83 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((5, 33614, 103))) (((4, 9604, 103)))) (cond (Nat.ble r 6) (((3, 5488, 103))) (((3, 686, 17))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((3, 1372, 47))) (((4, 4802, 201)))) (cond (Nat.ble r 14) (((6, 235298, 11765))) (((5, 33614, 1921)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((3, 686, 45))) (((4, 9604, 703)))) (cond (Nat.ble r 22) (((3, 2744, 223))) (((3, 686, 59))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((2, 196, 19))) (((3, 1372, 143)))) (cond (Nat.ble r 30) (((5, 67228, 7563))) (((2, 392, 47))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 4802, 615))) (((4, 19208, 2607)))) (cond (Nat.ble r 38) (((5, 67228, 9663))) (((3, 686, 103))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((5, 33614, 5351))) (((4, 4802, 801)))) (cond (Nat.ble r 46) (((6, 235298, 41177))) (((3, 686, 125)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((4, 4802, 915))) (((2, 1568, 311)))) (cond (Nat.ble r 54) (((3, 1372, 283))) (((1, 14, 3))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((2, 392, 87))) (((3, 686, 157)))) (cond (Nat.ble r 62) (((5, 33614, 7983))) (((1, 224, 55)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((6, 235298, 59545))) (((3, 5488, 1431)))) (cond (Nat.ble r 70) (((5, 33614, 9033))) (((2, 98, 27))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((3, 686, 195))) (((4, 9604, 2803)))) (cond (Nat.ble r 78) (((6, 470596, 141179))) (((4, 4802, 1475)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((4, 4802, 1515))) (((3, 2744, 887)))) (cond (Nat.ble r 86) (((5, 33614, 11133))) (((2, 98, 33))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((1, 896, 311))) (((3, 686, 243)))) (cond (Nat.ble r 94) (((5, 33614, 12185))) (((3, 1372, 507))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 9604, 3631))) (((5, 67228, 25931)))) (cond (Nat.ble r 102) (((5, 33614, 13235))) (((4, 4802, 1921))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 4802, 1965))) (((2, 784, 327)))) (cond (Nat.ble r 110) (((4, 38416, 16327))) (((4, 4802, 2075)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((4, 9604, 4231))) (((3, 1372, 615)))) (cond (Nat.ble r 118) (((3, 686, 313))) (((2, 98, 45))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((3, 1372, 647))) (((2, 98, 47)))) (cond (Nat.ble r 126) (((4, 4802, 2341))) (((3, 686, 339))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 19208, 9663))) (((5, 33614, 17167)))) (cond (Nat.ble r 134) (((4, 4802, 2491))) (((2, 196, 103))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((4, 4802, 2565))) (((3, 2744, 1487)))) (cond (Nat.ble r 142) (((5, 134456, 73951))) (((4, 9604, 5351)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((2, 1568, 887))) (((5, 33614, 19267)))) (cond (Nat.ble r 150) (((4, 4802, 2791))) (((2, 196, 115))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 686, 409))) (((4, 4802, 2901)))) (cond (Nat.ble r 158) (((6, 235298, 144119))) (((3, 686, 425))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((3, 5488, 3447))) (((5, 33614, 21369)))) (cond (Nat.ble r 166) (((6, 235298, 151469))) (((2, 392, 255))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 9604, 6331))) (((3, 1372, 915)))) (cond (Nat.ble r 174) (((5, 67228, 45379))) (((2, 784, 535)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((3, 2744, 1895))) (((3, 686, 479)))) (cond (Nat.ble r 182) (((4, 4802, 3391))) (((0, 256, 183))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((3, 686, 495))) (((2, 196, 143)))) (cond (Nat.ble r 190) (((4, 9604, 7083))) (((2, 98, 73)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((5, 67228, 50627))) (((4, 4802, 3653)))) (cond (Nat.ble r 198) (((4, 9604, 7383))) (((1, 112, 87))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((2, 784, 615))) (((5, 33614, 26617)))) (cond (Nat.ble r 206) (((7, 1647086, 1317669))) (((3, 2744, 2215)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((3, 1372, 1119))) (((4, 4802, 3953)))) (cond (Nat.ble r 214) (((4, 9604, 7983))) (((1, 56, 47))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((2, 98, 83))) (((2, 392, 335)))) (cond (Nat.ble r 222) (((4, 19208, 16567))) (((4, 4802, 4175))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((5, 33614, 29515))) (((6, 235298, 208407)))) (cond (Nat.ble r 230) (((4, 19208, 17167))) (((3, 1372, 1235))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((3, 2744, 2495))) (((3, 686, 629)))) (cond (Nat.ble r 238) (((5, 33614, 31093))) (((3, 1372, 1279)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((5, 33614, 31615))) (((4, 4802, 4553)))) (cond (Nat.ble r 246) (((2, 3136, 2999))) (((1, 28, 27))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((4, 4802, 4665))) (((1, 448, 439)))) (cond (Nat.ble r 254) (((3, 10976, 10839))) (((2, 196, 195)))))))))
private lemma check_mac_7m_k83 : checkMacTable 7 false mac_7m_k83 = true := by decide
private lemma hpow_7m_k83 : fastPowR 7 10 83 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_7m_k83 : List (ℕ × ℕ) := [(83, 1636)]
private lemma ksB_7m_k83_sort : strictSorted (ksB_7m_k83.map Prod.fst) = true := by decide
private lemma ksB_7m_k83_ok : ksB_7m_k83.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 83 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide
private def chk_7m_k83 (j : ℕ) : Bool := checkDRChunk 7 false mac_7m_k83 ksB_7m_k83 16 5 (j * 2 ^ 5)

private lemma dr_7m_k83_b2_0 : allTree chk_7m_k83 2 0 = true := by decide
private lemma dr_7m_k83_b2_4 : allTree chk_7m_k83 2 4 = true := by decide
private lemma dr_7m_k83_b2_8 : allTree chk_7m_k83 2 8 = true := by decide
private lemma dr_7m_k83_b2_12 : allTree chk_7m_k83 2 12 = true := by decide
private lemma dr_7m_k83_b2_16 : allTree chk_7m_k83 2 16 = true := by decide
private lemma dr_7m_k83_b2_20 : allTree chk_7m_k83 2 20 = true := by decide
private lemma dr_7m_k83_b1_24 : allTree chk_7m_k83 1 24 = true := by decide
private lemma dr_7m_k83_emp_d1_26 : allTree chk_7m_k83 1 26 = true := by decide
private lemma dr_7m_k83_emp_d2_28 : allTree chk_7m_k83 2 28 = true := by decide
private lemma dr_7m_k83_chunks_ok : allTree chk_7m_k83 5 0 = true := by
  have n_d3_0 : allTree chk_7m_k83 3 0 = true := allTree_succ_intro dr_7m_k83_b2_0 dr_7m_k83_b2_4
  have n_d3_8 : allTree chk_7m_k83 3 8 = true := allTree_succ_intro dr_7m_k83_b2_8 dr_7m_k83_b2_12
  have n_d4_0 : allTree chk_7m_k83 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d3_16 : allTree chk_7m_k83 3 16 = true := allTree_succ_intro dr_7m_k83_b2_16 dr_7m_k83_b2_20
  have n_d2_24 : allTree chk_7m_k83 2 24 = true := allTree_succ_intro dr_7m_k83_b1_24 dr_7m_k83_emp_d1_26
  have n_d3_24 : allTree chk_7m_k83 3 24 = true := allTree_succ_intro n_d2_24 dr_7m_k83_emp_d2_28
  have n_d4_16 : allTree chk_7m_k83 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_7m_k83 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0
private lemma dr_7m_k83_empty : SyrOddCycleAny 7 (-1) 83 → False := by
  intro c
  exact checkDRList_sound (a := 7) (k_hi := 83) (dOdd := 5) (dChunks := 5)
    (b := (-1)) (macT := mac_7m_k83) (ksB := ksB_7m_k83) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_7m_k83 check_mac_7m_k83 ksB_7m_k83_sort ksB_7m_k83_ok dr_7m_k83_chunks_ok (List.mem_cons_self) c

/-- Unbounded `C.K = 83` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyThree_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 83 → False := by
  have hpow : (31 : ℕ) ^ 83 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 83 < (2 ^ 5) ^ 83 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (2 ^ 5) ^ 51 * (2 ^ 5) ^ 32 := by rw [← pow_add]
      _ = 2 ^ 255 * 2 ^ 160 := by rw [← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
      _ = (2 ^ 256) ^ 2 := (sq (2 ^ 256)).symm
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 7 ∧ b = (-1)
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_7m_k83_empty c
  have hpa : a ^ 83 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 83) hpow
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK83_5_31 4 0 k83_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK83_5_31] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 83 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp2
      rcases hp2 with rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK84_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSignChunk a true 84 7 && ((a == 5) || checkFixedKSignChunk a false 84 7) else true

private lemma k84_5_31_s0 : allTree checkK84_5_31 2 0 = true := by decide
private lemma k84_5_31_s1 : allTree checkK84_5_31 2 4 = true := by decide
private lemma k84_5_31_s2 : allTree checkK84_5_31 2 8 = true := by decide
private lemma k84_5_31_s3 : allTree checkK84_5_31 2 12 = true := by decide
private lemma k84_5_31_all_ok : allTree checkK84_5_31 4 0 = true := by
  have q_2_0 := allTree_succ_intro k84_5_31_s0 k84_5_31_s1
  have q_2_2 := allTree_succ_intro k84_5_31_s2 k84_5_31_s3
  exact allTree_succ_intro q_2_0 q_2_2

private def mac_5m_k84 (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) (((3, 500, 1))) (((4, 1250, 13)))) (cond (Nat.ble r 6) (((4, 1250, 21))) (((3, 500, 13))))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) (((5, 12500, 417))) (((5, 12500, 521)))) (cond (Nat.ble r 14) (((1, 20, 1))) (((4, 1250, 71)))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) (((2, 200, 13))) (((4, 1250, 91)))) (cond (Nat.ble r 22) (((1, 160, 13))) (((4, 2500, 221))))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) (((2, 800, 77))) (((5, 6250, 651)))) (cond (Nat.ble r 30) (((3, 250, 27))) (((1, 640, 77))))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) (((4, 2500, 317))) (((4, 5000, 677)))) (cond (Nat.ble r 38) (((4, 1250, 177))) (((4, 2500, 377))))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) (((3, 2000, 317))) (((6, 62500, 10417)))) (cond (Nat.ble r 46) (((2, 100, 17))) (((4, 1250, 227)))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) (((3, 250, 47))) (((4, 1250, 247)))) (cond (Nat.ble r 54) (((3, 250, 51))) (((6, 31250, 6667))))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) (((3, 1000, 221))) (((4, 2500, 573)))) (cond (Nat.ble r 62) (((3, 500, 117))) (((3, 250, 61)))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) (((3, 250, 63))) (((5, 6250, 1627)))) (cond (Nat.ble r 70) (((5, 6250, 1667))) (((3, 250, 69))))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) (((5, 6250, 1771))) (((5, 6250, 1823)))) (cond (Nat.ble r 78) (((1, 10, 3))) (((5, 6250, 1917)))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) (((3, 500, 157))) (((5, 6250, 2017)))) (cond (Nat.ble r 86) (((2, 100, 33))) (((4, 1250, 423))))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) (((3, 500, 173))) (((6, 31250, 11067)))) (cond (Nat.ble r 94) (((1, 80, 29))) (((2, 100, 37))))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) (((4, 1250, 471))) (((5, 12500, 4817)))) (cond (Nat.ble r 102) (((2, 400, 157))) (((4, 1250, 501))))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) (((4, 2500, 1021))) (((6, 31250, 13021)))) (cond (Nat.ble r 110) (((2, 50, 21))) (((2, 400, 173)))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) (((1, 320, 141))) (((2, 1600, 717)))) (cond (Nat.ble r 118) (((4, 1250, 567))) (((4, 5000, 2317))))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) (((4, 2500, 1177))) (((4, 1250, 599)))) (cond (Nat.ble r 126) (((3, 250, 121))) (((4, 1250, 617))))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) (((4, 1250, 627))) (((3, 2000, 1021)))) (cond (Nat.ble r 134) (((3, 1000, 517))) (((4, 1250, 657))))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) (((6, 31250, 16667))) (((6, 31250, 16927)))) (cond (Nat.ble r 142) (((2, 50, 27))) (((3, 1000, 557)))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) (((3, 250, 141))) (((3, 1000, 573)))) (cond (Nat.ble r 150) (((2, 50, 29))) (((5, 6250, 3677))))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) (((3, 250, 149))) (((4, 5000, 3021)))) (cond (Nat.ble r 158) (((2, 100, 61))) (((2, 50, 31))))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) (((5, 6250, 3917))) (((5, 6250, 3971)))) (cond (Nat.ble r 166) (((3, 500, 321))) (((5, 6250, 4067))))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) (((4, 1250, 823))) (((7, 156250, 104167)))) (cond (Nat.ble r 174) (((3, 250, 167))) (((3, 500, 341)))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) (((2, 100, 69))) (((3, 500, 349)))) (cond (Nat.ble r 182) (((2, 200, 141))) (((5, 12500, 8917))))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) (((4, 1250, 901))) (((5, 6250, 4557)))) (cond (Nat.ble r 190) (((4, 1250, 917))) (((2, 200, 149)))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) (((2, 400, 301))) (((4, 2500, 1901)))) (cond (Nat.ble r 198) (((4, 2500, 1917))) (((2, 800, 621))))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) (((4, 5000, 3917))) (((4, 10000, 7917)))) (cond (Nat.ble r 206) (((0, 256, 205))) (((4, 2500, 2017)))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) (((4, 1250, 1017))) (((4, 2500, 2057)))) (cond (Nat.ble r 214) (((3, 250, 207))) (((3, 2000, 1677))))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) (((4, 1250, 1057))) (((5, 12500, 10677)))) (cond (Nat.ble r 222) (((2, 50, 43))) (((3, 250, 217))))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) (((3, 1000, 877))) (((6, 31250, 27667)))) (cond (Nat.ble r 230) (((3, 250, 223))) (((3, 1000, 901))))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) (((5, 6250, 5677))) (((5, 25000, 22917)))) (cond (Nat.ble r 238) (((1, 40, 37))) (((3, 250, 233)))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) (((2, 50, 47))) (((3, 250, 237)))) (cond (Nat.ble r 246) (((3, 500, 477))) (((5, 6250, 6021))))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) (((5, 6250, 6067))) (((3, 4000, 3917)))) (cond (Nat.ble r 254) (((2, 200, 197))) (((3, 500, 497)))))))))
private lemma check_mac_5m_k84 : checkMacTable 5 false mac_5m_k84 = true := by decide
private lemma hpow_5m_k84 : fastPowR 5 10 84 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide
private def ksB_5m_k84 : List (ℕ × ℕ) := [(84, 578)]
private lemma ksB_5m_k84_sort : strictSorted (ksB_5m_k84.map Prod.fst) = true := by decide
private lemma ksB_5m_k84_ok : ksB_5m_k84.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 84 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 5 false kb.2 kb.1) = true := by decide
private def chk_5m_k84 (j : ℕ) : Bool := checkDRChunk 5 false mac_5m_k84 ksB_5m_k84 16 5 (j * 2 ^ 5)

private lemma dr_5m_k84_b2_0 : allTree chk_5m_k84 2 0 = true := by decide
private lemma dr_5m_k84_b2_4 : allTree chk_5m_k84 2 4 = true := by decide
private lemma dr_5m_k84_b1_8 : allTree chk_5m_k84 1 8 = true := by decide
private lemma dr_5m_k84_emp_d1_10 : allTree chk_5m_k84 1 10 = true := by decide
private lemma dr_5m_k84_emp_d2_12 : allTree chk_5m_k84 2 12 = true := by decide
private lemma dr_5m_k84_chunks_ok : allTree chk_5m_k84 4 0 = true := by
  have n_d3_0 : allTree chk_5m_k84 3 0 = true := allTree_succ_intro dr_5m_k84_b2_0 dr_5m_k84_b2_4
  have n_d2_8 : allTree chk_5m_k84 2 8 = true := allTree_succ_intro dr_5m_k84_b1_8 dr_5m_k84_emp_d1_10
  have n_d3_8 : allTree chk_5m_k84 3 8 = true := allTree_succ_intro n_d2_8 dr_5m_k84_emp_d2_12
  have n_d4_0 : allTree chk_5m_k84 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0
private lemma dr_5m_k84_empty : SyrOddCycleAny 5 (-1) 84 → False := by
  intro c
  exact checkDRList_sound (a := 5) (k_hi := 84) (dOdd := 5) (dChunks := 4)
    (b := (-1)) (macT := mac_5m_k84) (ksB := ksB_5m_k84) (blocks := 16)
    (by decide) (by decide) (Or.inr rfl) (by decide)
    hpow_5m_k84 check_mac_5m_k84 ksB_5m_k84_sort ksB_5m_k84_ok dr_5m_k84_chunks_ok (List.mem_cons_self) c

/-- Unbounded `C.K = 84` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyFour_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 84 → False := by
  have hpow : (31 : ℕ) ^ 84 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 84 < (2 ^ 5) ^ 84 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (2 ^ 5) ^ 51 * (2 ^ 5) ^ 33 := by rw [← pow_add]
      _ = 2 ^ 255 * 2 ^ 165 := by rw [← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
      _ = (2 ^ 256) ^ 2 := (sq (2 ^ 256)).symm
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases he0 : a = 5 ∧ b = (-1)
  · rcases he0 with ⟨rfl, rfl⟩
    exact dr_5m_k84_empty c
  have hpa : a ^ 84 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 84) hpow
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK84_5_31 4 0 k84_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK84_5_31] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 84 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hp2 := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp2
      rcases hp2 with rfl | hok
      · exact False.elim (he0 ⟨rfl, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK85_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSignChunk a true 85 7 && checkFixedKSignChunk a false 85 7 else true

private lemma k85_5_31_s0 : allTree checkK85_5_31 2 0 = true := by decide
private lemma k85_5_31_s1 : allTree checkK85_5_31 2 4 = true := by decide
private lemma k85_5_31_s2 : allTree checkK85_5_31 2 8 = true := by decide
private lemma k85_5_31_s3 : allTree checkK85_5_31 2 12 = true := by decide
private lemma k85_5_31_all_ok : allTree checkK85_5_31 4 0 = true := by
  have q_2_0 := allTree_succ_intro k85_5_31_s0 k85_5_31_s1
  have q_2_2 := allTree_succ_intro k85_5_31_s2 k85_5_31_s3
  exact allTree_succ_intro q_2_0 q_2_2

/-- Unbounded `C.K = 85` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eightyFive_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 85 → False := by
  have hpow : (31 : ℕ) ^ 85 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 85 < (2 ^ 5) ^ 85 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (2 ^ 5) ^ 51 * (2 ^ 5) ^ 34 := by rw [← pow_add]
      _ = 2 ^ 255 * 2 ^ 170 := by rw [← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
      _ = (2 ^ 256) ^ 2 := (sq (2 ^ 256)).symm
  intro a ha_lo ha_hi ha_odd b hb c
  have hpa : a ^ 85 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 85) hpow
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK85_5_31 4 0 k85_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK85_5_31] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 85 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Complete `AxbMCycle a b m` (`C.K = 81`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_eightyOne_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 81 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 81 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eightyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 81 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 9 ∨ K_min = 27 ∨ K_min = 81 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_6 c.hk i₀ h1 h2 h3; exact k3_mem_6_2 c.hk i₀ h1 h2 h3]
    · exact False.elim (unbounded_nine_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_twentySeven_odd_step_3_to_1501_complete
        a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_eightyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 82`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_eightyTwo_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 82 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 82 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eightyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 82 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 41 ∨ K_min = 82 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a (by omega) (by omega) ha_odd b hb c with
        ⟨rfl, _⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · omega
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h1 h3
      · omega
    · exact False.elim (UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyOne_odd_step_5_to_31_complete
        a ha5 ha31 ha_odd b hb c)
    · exact False.elim (unbounded_eightyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 83`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_eightyThree_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 83 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 83 → C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eightyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 83 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 83 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · exact False.elim (unbounded_eightyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 84`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_eightyFour_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 84 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 84 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eightyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 84 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 4 ∨ K_min = 6 ∨ K_min = 7 ∨ K_min = 12 ∨ K_min = 14 ∨ K_min = 21 ∨ K_min = 28 ∨ K_min = 42 ∨ K_min = 84 := by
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
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a (by omega) (by omega) ha_odd b hb c with
        ⟨rfl, _⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · omega
      · refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 1 ∨ c.x ⟨0, c.hk⟩ = 3 := k2_pair_local c.hk i₀ h1 h3
        rcases hfin with h | h <;> (rw [← hc0, h]; simp)
      · omega
    · right
      obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_local c.hk i₀ h1 h2 h3; exact k3_mem_local2 c.hk i₀ h1 h2 h3]
    · exact False.elim (unbounded_four_odd_step_3_to_2501_complete a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_six_odd_step_3_to_10001_complete
        a (by omega) (by omega) ha_odd b hb c)
    · obtain ⟨rfl, _⟩ :=
        UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_seven_odd_step_3_to_5001_complete
          a (by omega) (by omega) ha_odd b hb c
      omega
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_twelve_odd_step_3_to_1501_complete
        a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_fourteen_odd_step_3_to_1501_complete
        a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT.unbounded_twentyOne_odd_step_3_to_1501_complete
        a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_twentyEight_odd_step_3_to_1501_complete
        a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_fortyTwo_odd_step_5_to_31_complete
        a ha5 ha31 ha_odd b hb c)
    · exact False.elim (unbounded_eightyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 85`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_eightyFive_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 85 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 85 → C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eightyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 85 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 5 ∨ K_min = 17 ∨ K_min = 85 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · exact False.elim (unbounded_five_odd_step_3_to_1501_complete a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.unbounded_seventeen_odd_step_3_to_1501_complete
        a (by omega) (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_eightyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

end UnboundedK81To85Closures

/-!
## §4. Master Capstone Theorem (`unbounded_sixty_six_to_seventy_and_parametric_families_master`)
-/

section UnboundedSixtySixToSeventyMaster

/-- **Master Capstone (`105,000` Cumulative Sign-Cases `1 ≤ m ≤ 70 [3..1,501]` + Infinite Parametric Families + `K = 81..85`, ZERO PNT)**:
Unifies:
1. Infinite Mersenne `(2^r - 1)x + 1` & Fermat-Type `(2^r + 1)x - 1` `AxbMCycle` characterizations (`∀ r ≥ 2, ∀ 1 ≤ C.K ≤ 2^(r-1) → ONLY {1}`);
2. Complete even/odd dyadic `m = 2` eliminations (`∀ r ≥ 2`) & universal valuation-straddling (`∀ m ≥ 2`);
3. Unbounded `C.K = 66, 67, 68, 69, 70` across `[3..1,501]` (`+7,500` sign-cases → crossing `100,000` to `105,000` cumulative sign-cases!);
4. Extended unbounded `C.K = 81, 82, 83, 84, 85` across `[5..31]` (`+140` sign-cases, closing `1 ≤ K ≤ 85` on `[5..31]`). -/
theorem unbounded_sixty_six_to_seventy_and_parametric_families_master :
    (∀ r : ℕ, 2 ≤ r → ∀ m : ℕ, ∀ C : AxbMCycle (2 ^ r - 1) 1 m, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ m : ℕ, ∀ C : AxbMCycle (2 ^ r + 1) (-1) m, 1 ≤ C.K → C.K ≤ 2 ^ (r - 1) → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a r : ℕ, 2 ≤ r → a % 2 = 1 → 2 ^ (2 * r - 1) < a ^ 2 → a ^ 2 < 2 ^ (2 * r) → SyrOddCycleAny a 1 2 → False) ∧
    (∀ a r : ℕ, 2 ≤ r → a % 2 = 1 → 2 ^ (2 * r) < a ^ 2 → a ^ 2 < 2 ^ (2 * r + 1) → SyrOddCycleAny a (-1) 2 → False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 66 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 67 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 68 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 69 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 70 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ C.t ⟨0, C.hm⟩ ∈ [5, 7, 17, 25, 37, 55, 41, 61, 91]) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 81 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 82 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 83 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 84 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 85 → C.t ⟨0, C.hm⟩ = 1) :=
  ⟨param_mersenne_plus_axbMCycle_eq_one,
   param_fermat_minus_axbMCycle_eq_one,
   fun _ _ hr ho hlo hhi => param_m2_plus_even_dyadic_empty hr ho hlo hhi,
   fun _ _ hr ho hlo hhi => param_m2_minus_odd_dyadic_empty hr ho hlo hhi,
   unbounded_sixtySix_odd_step_axbMCycle_3_to_1501.2,
   unbounded_sixtySeven_odd_step_axbMCycle_3_to_1501.2,
   unbounded_sixtyEight_odd_step_axbMCycle_3_to_1501.2,
   unbounded_sixtyNine_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventy_odd_step_axbMCycle_3_to_1501.2,
   unbounded_eightyOne_odd_step_axbMCycle_5_to_31.2,
   unbounded_eightyTwo_odd_step_axbMCycle_5_to_31.2,
   unbounded_eightyThree_odd_step_axbMCycle_5_to_31.2,
   unbounded_eightyFour_odd_step_axbMCycle_5_to_31.2,
   unbounded_eightyFive_odd_step_axbMCycle_5_to_31.2⟩

end UnboundedSixtySixToSeventyMaster

end UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

end
