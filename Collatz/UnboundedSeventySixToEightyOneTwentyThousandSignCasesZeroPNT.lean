module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT
public import Collatz.UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT
public import Collatz.UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT
public import Collatz.UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT
public import Collatz.UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT
public import Collatz.UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Crossing `120,000` Unbounded Sign-Cases (`C.K = 76..80` Across `[3..1,501]`, `ZERO` PNT)

Pure-`ℕ` formalization depending ONLY on committed `HEAD == 92723d5` with **ZERO** Baker/Rhin/PNT/analytic
hypotheses and **ZERO** option overrides:
1. Complete elimination of primitive `SyrOddCycleAny a b k` for **`k ∈ {76, 77, 78, 79, 80}`** across ALL
   `750` odd multipliers `a ∈ [3..1,501]` and BOTH signs `b ∈ {±1}` (`+7,500` sign-cases -> **`120,000`
   cumulative sign-cases** across `1 ≤ m ≤ 80`!).
2. Complete `AxbMCycle a b m` characterizations for `C.K = 76, 77, 78, 79, 80` across `[3..1,501]`
   (including prime `C.K = 79` -> `{1}` ONLY, and `C.K = 77 = 7 × 11` -> `{1}` or the famous `3x - 1` `7`-cycle
   `[17, 25, 37, 55, 41, 61, 91]`!).
3. Unified master capstone `unbounded_seventy_six_to_eighty_one_twenty_thousand_master`.
-/

@[expose] public section

namespace UnboundedSeventySixToEightyOneTwentyThousandSignCasesZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

/-! ## §1. Core `4096`-Bit `ceilLog2` & Chunked Exact-`K` Engine -/

section EngineK76To80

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
  have h := c.hstep idx
  have hx : 1 ≤ xSeqAny c r := c.hx_pos idx
  have hax : 1 ≤ a * xSeqAny c r := Nat.mul_pos ha hx
  have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
  dsimp [xSeqAny, vSeqAny] at *; rw [hnext] at h; exact_mod_cast hz.trans h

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
        = 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
          rw [hs, pow_add, pow_succ']; ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * ((a * B + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
      _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by ring
      _ ≤ (a * B + 1) * ((a * B + 1) ^ r * xSeqAny c 0) := Nat.mul_le_mul_left _ ih
      _ = (a * B + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper_local {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_minus_local ha c r
    have hxr_pos : 1 ≤ xSeqAny c r := c.hx_pos ⟨r % k, Nat.mod_lt _ c.hk⟩
    have hax : 1 ≤ a * xSeqAny c r := Nat.mul_pos ha hxr_pos
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep hax ⊢; omega
    · have ih' := ih hr1
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r - 1) := by rw [← hstep]
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower_B_local {a k B : ℕ} (ha : 1 ≤ a) (hB1 : 1 ≤ B)
    (c : SyrOddCycleAny a (-1) k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep := xSeqAny_step_minus_local ha c r
    have hBr : B ≤ xSeqAny c r := hB _
    have hlin : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      rw [← hstep]
      have h1 : 1 ≤ a * B := Nat.mul_pos ha hB1
      have h2 : 1 ≤ a * xSeqAny c r := Nat.mul_pos ha (le_trans hB1 hBr)
      zify [h1, h2]; nlinarith
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := Nat.mul_le_mul_left _ ih
      _ = (2 ^ sSumAny c r * B ^ r) * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ (2 ^ sSumAny c r * B ^ r) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) :=
          Nat.mul_le_mul_left _ hlin
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add, pow_succ']; ring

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

private lemma pow1501_lt_4096 (a k : ℕ) (ha : a ≤ 1501) (hk : k ≤ 80) :
    a ^ k < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
  have h1 : a ^ k ≤ 1501 ^ 80 := le_trans (Nat.pow_le_pow_left ha k) (Nat.pow_le_pow_right (by decide) hk)
  have h2 : (1501 : ℕ) ^ 80 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
    have h2_11 : (1501 : ℕ) < 2 ^ 11 := by decide
    have hstep1 : (2 ^ 11 : ℕ) ^ 16 ≤ 2 ^ 256 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
    have hstep2 : ((2 ^ 11 : ℕ) ^ 16) ^ 5 ≤ (2 ^ 256) ^ 5 := Nat.pow_le_pow_left hstep1 5
    have hstep3 : (2 ^ 256 : ℕ) ^ 5 ≤ (2 ^ 256) ^ 16 := Nat.pow_le_pow_right (by decide) (by decide)
    have h16 : (2 ^ 256 : ℕ) ^ 16 = ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := by
      rw [← pow_mul (2 ^ 256) 2 2, ← pow_mul (2 ^ 256) (2 * 2) 2, ← pow_mul (2 ^ 256) (2 * 2 * 2) 2]
    calc (1501 : ℕ) ^ 80 < (2 ^ 11) ^ 80 := Nat.pow_lt_pow_left h2_11 (by decide)
      _ = ((2 ^ 11) ^ 16) ^ 5 := pow_mul (2 ^ 11) 16 5
      _ ≤ (2 ^ 256) ^ 5 := hstep2
      _ ≤ (2 ^ 256) ^ 16 := hstep3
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


private lemma land_one_eq_mod2_loc (n : ℕ) : Nat.land n 1 = n % 2 :=
  Nat.and_two_pow_sub_one_eq_mod n 1

private def orbVal720 {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) : ℕ → ℕ
  | 0 => 0
  | t + 1 => orbVal720 c t + c.v ⟨t % k, Nat.mod_lt _ c.hk⟩

private lemma syrOddCycleAny_orbVal720_gt_9k {a k : ℕ} {b : ℤ}
    (ha : 514 ≤ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b k) :
    9 * k < orbVal720 c k := by
  have hstep_gt : ∀ i : Fin k, 2 ^ 9 * c.x i < 2 ^ c.v i * c.x (nextIdx c.hk i) := by
    intro i; have hx := c.hx_pos i; have hcyc := c.hstep i; have h29 : (2 : ℕ) ^ 9 = 512 := by decide
    rcases hb with rfl | rfl
    · have hnat : a * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast hcyc
      rw [← hnat, h29]; have h514 : 514 * c.x i ≤ a * c.x i := Nat.mul_le_mul_right _ ha; omega
    · have hge1 : 1 ≤ a * c.x i := by nlinarith
      have hnat : a * c.x i - 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
        have hz : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
        exact_mod_cast hz.trans hcyc
      rw [← hnat, h29]; have h514 : 514 * c.x i ≤ a * c.x i := Nat.mul_le_mul_right _ ha; omega
  have htele : ∀ t : ℕ, 1 ≤ t →
      2 ^ (9 * t) * c.x ⟨0, c.hk⟩ < 2 ^ (orbVal720 c t) * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ := by
    intro t ht; induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        simp only [mul_one, orbVal720, zero_add]
        have h0 := hstep_gt ⟨0, c.hk⟩
        have hnx : nextIdx c.hk ⟨0, c.hk⟩ = ⟨1 % k, Nat.mod_lt _ c.hk⟩ := by ext; rfl
        have h0m : (⟨0 % k, Nat.mod_lt _ c.hk⟩ : Fin k) = ⟨0, c.hk⟩ := by ext; simp
        rw [hnx] at h0; rw [h0m]; exact h0
      | succ t =>
        have hprev := ih (by omega)
        have hcur := hstep_gt ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩
        have hnx : nextIdx c.hk ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ =
            ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩ := by ext; exact Nat.mod_add_mod (t + 1) k 1
        rw [hnx] at hcur
        have h1 : 2 ^ 9 * (2 ^ (9 * (t + 1)) * c.x ⟨0, c.hk⟩) <
            2 ^ 9 * (2 ^ orbVal720 c (t + 1) * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) :=
          Nat.mul_lt_mul_of_pos_left hprev (by decide)
        have h2 : 2 ^ orbVal720 c (t + 1) * (2 ^ 9 * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) <
            2 ^ orbVal720 c (t + 1) * (2 ^ c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ *
              c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩) :=
          Nat.mul_lt_mul_of_pos_left hcur (pow_pos (by decide) _)
        have hL : 2 ^ (9 * (t + 2)) * c.x ⟨0, c.hk⟩ = 2 ^ 9 * (2 ^ (9 * (t + 1)) * c.x ⟨0, c.hk⟩) := by
          rw [show 9 * (t + 2) = 9 + 9 * (t + 1) by omega, pow_add, mul_assoc]
        have hM : 2 ^ 9 * (2 ^ orbVal720 c (t + 1) * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) =
            2 ^ orbVal720 c (t + 1) * (2 ^ 9 * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) := by ring
        have hR : 2 ^ orbVal720 c (t + 1) * (2 ^ c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ *
              c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩) =
            2 ^ orbVal720 c (t + 2) * c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩ := by
          change _ = 2 ^ (orbVal720 c (t + 1) + c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) * _
          rw [pow_add, mul_assoc]
        calc 2 ^ (9 * (t + 2)) * c.x ⟨0, c.hk⟩ = _ := hL
          _ < _ := h1
          _ = _ := hM
          _ < _ := h2
          _ = _ := hR
  have hk := htele k c.hk
  have hkm : (⟨k % k, Nat.mod_lt _ c.hk⟩ : Fin k) = ⟨0, c.hk⟩ := by ext; exact Nat.mod_self k
  rw [hkm] at hk
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hk)

private lemma shiftRight_mask_eq720 (M W : ℕ) (hW : W ≤ M) :
    Nat.shiftRight (2 ^ M - 1) (M - W) = 2 ^ W - 1 := by
  change (2 ^ M - 1) >>> (M - W) = 2 ^ W - 1; rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ M = 2 ^ (M - W) * 2 ^ W := by rw [← pow_add, Nat.sub_add_cancel hW]
  have hpos1 : 1 ≤ 2 ^ (M - W) := Nat.one_le_pow _ 2 (by decide)
  have hpos2 : 1 ≤ 2 ^ W := Nat.one_le_pow _ 2 (by decide)
  have hdecomp : 2 ^ M - 1 = (2 ^ (M - W) - 1) + 2 ^ (M - W) * (2 ^ W - 1) := by
    rw [hpow]; zify [hpos1, hpos2, show 1 ≤ 2 ^ (M - W) * 2 ^ W by nlinarith]; ring
  rw [hdecomp, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt (by omega), zero_add]

private lemma land_shiftRight_mask_eq_mod720 (x M W : ℕ) (hW : W ≤ M) :
    Nat.land x (Nat.shiftRight (2 ^ M - 1) (M - W)) = x % 2 ^ W := by
  rw [shiftRight_mask_eq720 M W hW]; exact Nat.and_two_pow_sub_one_eq_mod x W

private lemma mod_pow_two_of_le720 {x y W1 W2 : ℕ} (h : W1 ≤ W2) (hmod : x % 2 ^ W2 = y % 2 ^ W2) :
    x % 2 ^ W1 = y % 2 ^ W1 := by
  have hdvd : 2 ^ W1 ∣ 2 ^ W2 := Nat.pow_dvd_pow 2 h
  calc x % 2 ^ W1 = (x % 2 ^ W2) % 2 ^ W1 := (Nat.mod_mod_of_dvd x hdvd).symm
    _ = (y % 2 ^ W2) % 2 ^ W1 := by rw [hmod]
    _ = y % 2 ^ W1 := Nat.mod_mod_of_dvd y hdvd

private lemma div_pow_two_mod_eq720 {x y d W : ℕ} (hd : d ≤ W) (hmod : x % 2 ^ W = y % 2 ^ W) :
    (x / 2 ^ d) % 2 ^ (W - d) = (y / 2 ^ d) % 2 ^ (W - d) := by
  have hW : 2 ^ W = 2 ^ d * 2 ^ (W - d) := by rw [← pow_add, Nat.add_sub_cancel' hd]
  have hdiv : ∀ n : ℕ, (n / 2 ^ d) % 2 ^ (W - d) = (n % 2 ^ W) / 2 ^ d := by
    intro n; rw [hW, Nat.mod_mul_right_div_self]
  rw [hdiv x, hdiv y, hmod]

private lemma syrStep_mod_pow_two720 {a x y W : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hW1 : 1 ≤ W) (hx_odd : x % 2 = 1)
    (hmod : x % 2 ^ W = y % 2 ^ W) :
    (if decide (b = 1) then a * x + 1 else a * x - 1) % 2 ^ W =
    (if decide (b = 1) then a * y + 1 else a * y - 1) % 2 ^ W := by
  have hy_odd : y % 2 = 1 := by
    have := mod_pow_two_of_le720 (W1 := 1) hW1 hmod; simpa [pow_one, hx_odd] using this.symm
  have hmul : (a * x) % 2 ^ W = (a * y) % 2 ^ W := by rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte]; rw [Nat.add_mod, hmul, ← Nat.add_mod]
  · have hd : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hx1 : 1 ≤ a * x := Nat.mul_pos (by omega) (by omega)
    have hy1 : 1 ≤ a * y := Nat.mul_pos (by omega) (by omega)
    have hz_mod : ((a * x : ℕ) : ℤ) % ((2 ^ W : ℕ) : ℤ) = ((a * y : ℕ) : ℤ) % ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast hmul
    have hz_sub : (((a * x - 1 : ℕ) : ℤ)) % ((2 ^ W : ℕ) : ℤ) = (((a * y - 1 : ℕ) : ℤ)) % ((2 ^ W : ℕ) : ℤ) := by
      rw [Nat.cast_sub hx1, Nat.cast_sub hy1, Int.sub_emod, hz_mod, ← Int.sub_emod]
    exact_mod_cast hz_sub

private lemma eq_of_pow_two_mul_odd_mod720 {v1 v2 x1 x2 W : ℕ}
    (hx1 : x1 % 2 = 1) (hx2 : x2 % 2 = 1) (hv2 : v2 < W)
    (hmod : (2 ^ v1 * x1) % 2 ^ W = (2 ^ v2 * x2) % 2 ^ W) :
    v1 = v2 ∧ x1 % 2 ^ (W - v2) = x2 % 2 ^ (W - v2) := by
  have hv_eq : v1 = v2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := mod_pow_two_of_le720 (W1 := v1 + 1) (by omega) hmod
      have hd1 : (2 ^ v2 * x2) % 2 ^ (v1 + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) x2)
      have hd2 : (2 ^ v1 * x1) % 2 ^ (v1 + 1) = 2 ^ v1 := by rw [pow_succ, Nat.mul_mod_mul_left, hx1, mul_one]
      have hpos : 0 < 2 ^ v1 := pow_pos (by decide) v1; omega
    · have hm := mod_pow_two_of_le720 (W1 := v2 + 1) (by omega) hmod
      have hd1 : (2 ^ v1 * x1) % 2 ^ (v2 + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) x1)
      have hd2 : (2 ^ v2 * x2) % 2 ^ (v2 + 1) = 2 ^ v2 := by rw [pow_succ, Nat.mul_mod_mul_left, hx2, mul_one]
      have hpos : 0 < 2 ^ v2 := pow_pos (by decide) v2; omega
  subst hv_eq; refine ⟨rfl, ?_⟩
  have hdiv := div_pow_two_mod_eq720 (d := v1) (by omega) hmod
  have hp : 0 < 2 ^ v1 := pow_pos (by decide) v1
  rwa [Nat.mul_div_right _ hp, Nat.mul_div_right _ hp] at hdiv

private def strip2V720 : ℕ → ℕ → ℕ → ℕ × ℕ
  | n, v, 0 => (n, v)
  | n, v, f + 1 =>
    match Nat.beq (Nat.land n 1) 0 with
    | true => strip2V720 (Nat.shiftRight n 1) (v + 1) f
    | false => (n, v)

private lemma strip2V720_spec :
    ∀ f n v : ℕ, 2 ^ (strip2V720 n v f).2 * (strip2V720 n v f).1 = 2 ^ v * n := by
  intro f; induction f with
  | zero => intro n v; simp [strip2V720]
  | succ f ih =>
    intro n v; unfold strip2V720; rw [land_one_eq_mod2_loc]
    cases h : Nat.beq (n % 2) 0 with
    | false => simp
    | true =>
      have hev : n % 2 = 0 := Nat.eq_of_beq_eq_true h
      have hsh : Nat.shiftRight n 1 = n / 2 := by change n >>> 1 = n / 2; rw [Nat.shiftRight_eq_div_pow, pow_one]
      dsimp only; rw [hsh, ih (n / 2) (v + 1)]
      have h2 : 2 * (n / 2) = n := by omega
      calc 2 ^ (v + 1) * (n / 2) = 2 ^ v * (2 * (n / 2)) := by rw [pow_succ]; ring
        _ = 2 ^ v * n := by rw [h2]

private lemma syrOddCycleAny_step_nat720 {a k : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (t : ℕ) :
    (if decide (b = 1) then a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ + 1
     else a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ - 1) =
    2 ^ c.v ⟨t % k, Nat.mod_lt _ c.hk⟩ * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ := by
  have hcyc := c.hstep ⟨t % k, Nat.mod_lt _ c.hk⟩
  have hnx : nextIdx c.hk ⟨t % k, Nat.mod_lt _ c.hk⟩ = ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod t k 1
  rw [hnx] at hcyc; have hxpos : 1 ≤ c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ := c.hx_pos _
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte]; exact_mod_cast hcyc
  · have hd : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hge : 1 ≤ a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ := by nlinarith
    have hz : ((a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ - 1 : ℕ) : ℤ) =
        (a : ℤ) * (c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ : ℤ) + (-1 : ℤ) := by omega
    exact_mod_cast hz.trans hcyc

private def MASK720 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private lemma MASK720_eq : MASK720 = 2 ^ 720 - 1 := by
  have h1 : MASK720 = ((2 ^ 180 : ℕ) ^ 2) ^ 2 - 1 := by decide
  have h2 : ((2 ^ 180 : ℕ) ^ 2) ^ 2 = 2 ^ 720 := by rw [← pow_mul, ← pow_mul]
  rw [h1, h2]

private def runTrunc720Chunk (a : ℕ) (isPlus : Bool) (K : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, t, cur, W => some (t, cur, W)
  | rem + 1, t, cur, W =>
    match Nat.ble K t with
    | true => some (t, cur, W)
    | false =>
      let y := if isPlus then a * cur + 1 else a * cur - 1
      let sv := strip2V720 y 0 32
      match Nat.beq (Nat.land sv.1 1) 1 && Nat.ble (sv.2 + 1) W with
      | false => none
      | true =>
        let W2 := W - sv.2
        let t2 := t + 1
        match Nat.ble (720 - W2) (9 * t2) with
        | false => none
        | true =>
          let cur2 := match Nat.beq (Nat.land t2 3) 0 with
            | true => Nat.land sv.1 (Nat.shiftRight MASK720 (720 - W2))
            | false => sv.1
          runTrunc720Chunk a isPlus K rem t2 cur2 W2

private def runTrunc720Blocks (a : ℕ) (isPlus : Bool) (K : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, _ => Nat.ble K t
  | blks + 1, t, cur, W =>
    match runTrunc720Chunk a isPlus K 16 t cur W with
    | none => false
    | some (t2, cur2, W2) =>
      match Nat.ble K t2 with
      | true => true
      | false => runTrunc720Blocks a isPlus K blks t2 cur2 W2

private def checkTrunc720 (a : ℕ) (isPlus : Bool) (K x₀ : ℕ) : Bool :=
  if Nat.beq (Nat.gcd x₀ a) 1 then
    let y0 := if isPlus then a * x₀ + 1 else a * x₀ - 1
    let sv0 := strip2V720 y0 0 32
    match Nat.beq (Nat.land sv0.1 1) 1 with
    | false => false
    | true =>
      if Nat.ble (sv0.1 + 1) x₀ then true
      else if Nat.ble (sv0.2 + 1) 720 then
        let W1 := 720 - sv0.2
        let cur1 := Nat.land sv0.1 (Nat.shiftRight MASK720 (720 - W1))
        runTrunc720Blocks a isPlus K 6 1 cur1 W1
      else false
  else true

private lemma runTrunc720Chunk_sound {a K : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (cyc : SyrOddCycleAny a b K) :
    ∀ rem t cur W t' cur' W' : ℕ,
      runTrunc720Chunk a (decide (b = 1)) K rem t cur W = some (t', cur', W') →
      1 ≤ W → W ≤ 720 →
      cyc.x ⟨t % K, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W = cur % 2 ^ W →
      orbVal720 cyc t + W = 720 →
      t ≤ t' ∧ 1 ≤ W' ∧ W' ≤ 720 ∧
      cyc.x ⟨t' % K, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W' = cur' % 2 ^ W' ∧
      orbVal720 cyc t' + W' = 720 ∧
      ∀ m : ℕ, t < m → m ≤ t' → orbVal720 cyc m ≤ 9 * m := by
  intro rem; induction rem with
  | zero =>
    intro t cur W t' cur' W' h hW1 hW720 hmod hval
    simp only [runTrunc720Chunk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨le_refl _, hW1, hW720, hmod, hval, fun m hm1 hm2 => by omega⟩
  | succ rem ih =>
    intro t cur W t' cur' W' h hW1 hW720 hmod hval
    unfold runTrunc720Chunk at h
    cases hK : Nat.ble K t with
    | true =>
      rw [hK] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_refl _, hW1, hW720, hmod, hval, fun m hm1 hm2 => by omega⟩
    | false =>
      rw [hK] at h; dsimp only at h
      set y := if decide (b = 1) then a * cur + 1 else a * cur - 1
      set sv := strip2V720 y 0 32
      cases hok : (Nat.beq (Nat.land sv.1 1) 1 && Nat.ble (sv.2 + 1) W) with
      | false => rw [hok] at h; cases h
      | true =>
        rw [hok] at h; dsimp only at h; simp only [Bool.and_eq_true] at hok
        have hsv_odd : sv.1 % 2 = 1 := by have h1 := Nat.eq_of_beq_eq_true hok.1; rwa [land_one_eq_mod2_loc] at h1
        have hsv_ltW : sv.2 < W := by have := Nat.le_of_ble_eq_true hok.2; omega
        set W2 := W - sv.2; set t2 := t + 1
        cases hdrift : Nat.ble (720 - W2) (9 * t2) with
        | false => rw [hdrift] at h; cases h
        | true =>
          rw [hdrift] at h; dsimp only at h
          have hdrift_le : 720 - W2 ≤ 9 * t2 := Nat.le_of_ble_eq_true hdrift
          have hstep_c := syrOddCycleAny_step_nat720 ha hb cyc t
          have hymod := syrStep_mod_pow_two720 ha hb hW1 (cyc.hx_odd _) hmod
          have hsp := strip2V720_spec 32 y 0; rw [pow_zero, one_mul] at hsp
          have hpow_mod : (2 ^ cyc.v ⟨t % K, Nat.mod_lt _ cyc.hk⟩ *
              cyc.x ⟨(t + 1) % K, Nat.mod_lt _ cyc.hk⟩) % 2 ^ W = (2 ^ sv.2 * sv.1) % 2 ^ W := by
            rw [← hstep_c, hsp]; exact hymod
          have ⟨hv_eq, hx_mod⟩ := eq_of_pow_two_mul_odd_mod720 (cyc.hx_odd _) hsv_odd hsv_ltW hpow_mod
          have hval2 : orbVal720 cyc t2 + W2 = 720 := by
            change orbVal720 cyc t + cyc.v ⟨t % K, Nat.mod_lt _ cyc.hk⟩ + (W - sv.2) = 720; rw [hv_eq]; omega
          have hcur2_mod : cyc.x ⟨t2 % K, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W2 =
              (match Nat.beq (Nat.land t2 3) 0 with
               | true => Nat.land sv.1 (Nat.shiftRight MASK720 (720 - W2))
               | false => sv.1) % 2 ^ W2 := by
            cases Nat.beq (Nat.land t2 3) 0
            · exact hx_mod
            · rw [MASK720_eq, land_shiftRight_mask_eq_mod720 sv.1 720 W2 (by omega), Nat.mod_mod]; exact hx_mod
          obtain ⟨hle_end, hW1', hW720', hmod', hval', hall'⟩ :=
            ih t2 _ W2 t' cur' W' h (by omega) (by omega) hcur2_mod hval2
          refine ⟨by omega, hW1', hW720', hmod', hval', ?_⟩
          intro m hm1 hm2
          by_cases hmt : m = t2
          · subst hmt; omega
          · exact hall' m (by omega) hm2

private lemma runTrunc720Blocks_sound {a K : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (cyc : SyrOddCycleAny a b K) :
    ∀ blks t cur W : ℕ,
      runTrunc720Blocks a (decide (b = 1)) K blks t cur W = true →
      1 ≤ W → W ≤ 720 →
      cyc.x ⟨t % K, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W = cur % 2 ^ W →
      orbVal720 cyc t + W = 720 →
      ∀ m : ℕ, t < m → m ≤ K → orbVal720 cyc m ≤ 9 * m := by
  intro blks; induction blks with
  | zero => intro t cur W h _ _ _ _ m hm1 hm2; have := Nat.le_of_ble_eq_true h; omega
  | succ blks ih =>
    intro t cur W h hW1 hW720 hmod hval m hm1 hm2
    unfold runTrunc720Blocks at h
    cases hc : runTrunc720Chunk a (decide (b = 1)) K 16 t cur W with
    | none => rw [hc] at h; cases h
    | some st =>
      rcases st with ⟨t2, cur2, W2⟩; rw [hc] at h; dsimp only at h
      obtain ⟨hle2, hW1', hW720', hmod', hval', hall'⟩ :=
        runTrunc720Chunk_sound ha hb cyc 16 t cur W t2 cur2 W2 hc hW1 hW720 hmod hval
      cases hK : Nat.ble K t2 with
      | true => exact hall' m hm1 (le_trans hm2 (Nat.le_of_ble_eq_true hK))
      | false =>
        rw [hK] at h
        by_cases hmt : m ≤ t2
        · exact hall' m hm1 hmt
        · exact ih t2 cur2 W2 h hW1' hW720' hmod' hval' m (by omega) hm2

private lemma checkTrunc720_4096_B_empty {a K B dOdd : ℕ} {b : ℤ}
    (ha : 514 ≤ a) (hb : b = 1 ∨ b = -1) (hk2 : 2 ≤ K) (hk10 : K < 2 ^ 10)
    (hB1 : 1 ≤ B) (hBcov : B ≤ 2 * 2 ^ dOdd)
    (hpa : a ^ K < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2)
    (hBmin : checkBmin4096 a (decide (b = 1)) B K = true)
    (htree : allTree (fun i => let x₀ := 2 * i + 1; if x₀ < B then checkTrunc720 a (decide (b = 1)) K x₀ else true) dOdd 0 = true)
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
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_4096 (by omega) hb hB1 (by omega) hk10 hpa hBmin c
  have hx0_lt : c'.x ⟨0, c'.hk⟩ < B := by rw [hx0_eq]; exact lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c'.x ⟨0, c'.hk⟩ % 2 = 1 := c'.hx_odd ⟨0, c'.hk⟩
  let idx := (c'.x ⟨0, c'.hk⟩ - 1) / 2
  have hidx_lt : idx < 2 ^ dOdd := by omega
  have hleaf := allTree_sound _ dOdd 0 htree idx hidx_lt
  rw [zero_add] at hleaf; dsimp only at hleaf
  have hx0_build : 2 * idx + 1 = c'.x ⟨0, c'.hk⟩ := by omega
  rw [hx0_build] at hleaf; simp only [hx0_lt, ↓reduceIte] at hleaf
  unfold checkTrunc720 at hleaf
  have hcop : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one (by omega) hb c' ⟨0, c'.hk⟩
  have hgcd_t : Nat.beq (Nat.gcd (c'.x ⟨0, c'.hk⟩) a) 1 = true := by rw [hcop]; rfl
  rw [hgcd_t] at hleaf; simp only [↓reduceIte] at hleaf
  set y0 := if decide (b = 1) then a * c'.x ⟨0, c'.hk⟩ + 1 else a * c'.x ⟨0, c'.hk⟩ - 1
  set sv0 := strip2V720 y0 0 32
  cases hsv_odd_b : Nat.beq (Nat.land sv0.1 1) 1 with
  | false => rw [hsv_odd_b] at hleaf; cases hleaf
  | true =>
    rw [hsv_odd_b] at hleaf; dsimp only at hleaf
    have hsv_odd : sv0.1 % 2 = 1 := by have h1 := Nat.eq_of_beq_eq_true hsv_odd_b; rwa [land_one_eq_mod2_loc] at h1
    have hstep0 := syrOddCycleAny_step_nat720 (by omega) hb c' 0
    have h0m : (⟨0 % K, Nat.mod_lt _ c'.hk⟩ : Fin K) = ⟨0, c'.hk⟩ := by ext; simp
    rw [h0m] at hstep0
    have hsp0 := strip2V720_spec 32 y0 0; rw [pow_zero, one_mul] at hsp0
    have hpow_eq : 2 ^ c'.v ⟨0, c'.hk⟩ * c'.x ⟨1 % K, Nat.mod_lt _ c'.hk⟩ = 2 ^ sv0.2 * sv0.1 := by
      rw [← hstep0, hsp0]
    have hW_big : sv0.2 < sv0.2 + c'.v ⟨0, c'.hk⟩ + 1 := by omega
    have hmod_big : (2 ^ c'.v ⟨0, c'.hk⟩ * c'.x ⟨1 % K, Nat.mod_lt _ c'.hk⟩) %
        2 ^ (sv0.2 + c'.v ⟨0, c'.hk⟩ + 1) = (2 ^ sv0.2 * sv0.1) % 2 ^ (sv0.2 + c'.v ⟨0, c'.hk⟩ + 1) := by rw [hpow_eq]
    have hv0_eq : c'.v ⟨0, c'.hk⟩ = sv0.2 := (eq_of_pow_two_mul_odd_mod720 (c'.hx_odd _) hsv_odd hW_big hmod_big).1
    have hx1_eq : c'.x ⟨1 % K, Nat.mod_lt _ c'.hk⟩ = sv0.1 := by
      rw [hv0_eq] at hpow_eq; exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hpow_eq
    by_cases hdrop : Nat.ble (sv0.1 + 1) (c'.x ⟨0, c'.hk⟩) = true
    · have hlt := Nat.le_of_ble_eq_true hdrop
      have hmin1 : c'.x ⟨0, c'.hk⟩ ≤ c'.x ⟨1 % K, Nat.mod_lt _ c'.hk⟩ := by rw [hx0_eq]; exact hi0_all _
      rw [hx1_eq] at hmin1; omega
    · have hdrop_f : Nat.ble (sv0.1 + 1) (c'.x ⟨0, c'.hk⟩) = false := Bool.eq_false_iff.mpr hdrop
      simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte] at hleaf
      by_cases hlt720 : Nat.ble (sv0.2 + 1) 720 = true
      · simp only [hlt720, ↓reduceIte] at hleaf
        have hv0_lt720 : sv0.2 < 720 := by have := Nat.le_of_ble_eq_true hlt720; omega
        set W1 := 720 - sv0.2
        have hcur1_mod : c'.x ⟨1 % K, Nat.mod_lt _ c'.hk⟩ % 2 ^ W1 =
            Nat.land sv0.1 (Nat.shiftRight MASK720 (720 - W1)) % 2 ^ W1 := by
          rw [hx1_eq, MASK720_eq, land_shiftRight_mask_eq_mod720 sv0.1 720 W1 (by omega), Nat.mod_mod]
        have hval1 : orbVal720 c' 1 + W1 = 720 := by
          change 0 + c'.v ⟨0 % K, Nat.mod_lt _ c'.hk⟩ + (720 - sv0.2) = 720; rw [h0m, hv0_eq]; omega
        have hle9k := runTrunc720Blocks_sound (by omega) hb c' 6 1 _ W1 hleaf
          (by omega) (by omega) hcur1_mod hval1 K (by omega) (le_refl K)
        have hgt9k := syrOddCycleAny_orbVal720_gt_9k ha hb c'
        omega
      · have hlt720_f : Nat.ble (sv0.2 + 1) 720 = false := Bool.eq_false_iff.mpr hlt720
        simp only [hlt720_f, Bool.false_eq_true, ↓reduceIte] at hleaf

/-! ### Unbounded `C.K = 76` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK76_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 105 then checkFixedKSignChunk a true 76 7 && checkFixedKSignChunk a false 76 7 else true

private lemma k76_lo_s0 : allTree checkK76_lo 4 0 = true := by decide
private lemma k76_lo_s1 : allTree checkK76_lo 4 16 = true := by decide
private lemma k76_lo_s2 : allTree checkK76_lo 4 32 = true := by decide
private lemma k76_lo_s3 : allTree checkK76_lo 4 48 = true := by decide
private lemma k76_lo_all_ok : allTree checkK76_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k76_lo_s0 k76_lo_s1
  have q_4_2 := allTree_succ_intro k76_lo_s2 k76_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private lemma unbounded_seventySix_odd_step_3_to_105_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 105 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 76 → False := by
  have hpow : (105 : ℕ) ^ 76 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  have hpa : a ^ 76 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 76) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK76_lo 6 0 k76_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK76_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 76 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK76_hi (j : ℕ) : Bool :=
  let a := 2 * j + 107
  if a ≤ 1501 then ((a == 155 || a == 181 || a == 283 || a == 393 || a == 531 || a == 587 || a == 649 || a == 667 || a == 1371 || a == 1435) || checkFixedKSign4096Fast a true 76) && ((a == 119 || a == 139 || a == 173 || a == 193 || a == 655 || a == 661 || a == 711 || a == 751 || a == 869 || a == 885 || a == 1263) || checkFixedKSign4096Fast a false 76) else true

private lemma k76_hi_s0 : allTree checkK76_hi 5 0 = true := by decide
private lemma k76_hi_s1 : allTree checkK76_hi 5 32 = true := by decide
private lemma k76_hi_s2 : allTree checkK76_hi 5 64 = true := by decide
private lemma k76_hi_s3 : allTree checkK76_hi 5 96 = true := by decide
private lemma k76_hi_s4 : allTree checkK76_hi 5 128 = true := by decide
private lemma k76_hi_s5 : allTree checkK76_hi 5 160 = true := by decide
private lemma k76_hi_s6 : allTree checkK76_hi 5 192 = true := by decide
private lemma k76_hi_s7 : allTree checkK76_hi 5 224 = true := by decide
private lemma k76_hi_s8 : allTree checkK76_hi 5 256 = true := by decide
private lemma k76_hi_s9 : allTree checkK76_hi 5 288 = true := by decide
private lemma k76_hi_s10 : allTree checkK76_hi 5 320 = true := by decide
private lemma k76_hi_s11 : allTree checkK76_hi 5 352 = true := by decide
private lemma k76_hi_s12 : allTree checkK76_hi 5 384 = true := by decide
private lemma k76_hi_s13 : allTree checkK76_hi 5 416 = true := by decide
private lemma k76_hi_s14 : allTree checkK76_hi 5 448 = true := by decide
private lemma k76_hi_s15 : allTree checkK76_hi 5 480 = true := by decide
private lemma k76_hi_s16 : allTree checkK76_hi 5 512 = true := by decide
private lemma k76_hi_s17 : allTree checkK76_hi 5 544 = true := by decide
private lemma k76_hi_s18 : allTree checkK76_hi 5 576 = true := by decide
private lemma k76_hi_s19 : allTree checkK76_hi 5 608 = true := by decide
private lemma k76_hi_s20 : allTree checkK76_hi 5 640 = true := by decide
private lemma k76_hi_s21 : allTree checkK76_hi 5 672 = true := by decide
private lemma k76_hi_s22 : allTree checkK76_hi 5 704 = true := by decide
private lemma k76_hi_s23 : allTree checkK76_hi 5 736 = true := by decide
private lemma k76_hi_s24 : allTree checkK76_hi 5 768 = true := by decide
private lemma k76_hi_s25 : allTree checkK76_hi 5 800 = true := by decide
private lemma k76_hi_s26 : allTree checkK76_hi 5 832 = true := by decide
private lemma k76_hi_s27 : allTree checkK76_hi 5 864 = true := by decide
private lemma k76_hi_s28 : allTree checkK76_hi 5 896 = true := by decide
private lemma k76_hi_s29 : allTree checkK76_hi 5 928 = true := by decide
private lemma k76_hi_s30 : allTree checkK76_hi 5 960 = true := by decide
private lemma k76_hi_s31 : allTree checkK76_hi 5 992 = true := by decide
private lemma k76_hi_all_ok : allTree checkK76_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k76_hi_s0 k76_hi_s1
  have q_5_2 := allTree_succ_intro k76_hi_s2 k76_hi_s3
  have q_5_4 := allTree_succ_intro k76_hi_s4 k76_hi_s5
  have q_5_6 := allTree_succ_intro k76_hi_s6 k76_hi_s7
  have q_5_8 := allTree_succ_intro k76_hi_s8 k76_hi_s9
  have q_5_10 := allTree_succ_intro k76_hi_s10 k76_hi_s11
  have q_5_12 := allTree_succ_intro k76_hi_s12 k76_hi_s13
  have q_5_14 := allTree_succ_intro k76_hi_s14 k76_hi_s15
  have q_5_16 := allTree_succ_intro k76_hi_s16 k76_hi_s17
  have q_5_18 := allTree_succ_intro k76_hi_s18 k76_hi_s19
  have q_5_20 := allTree_succ_intro k76_hi_s20 k76_hi_s21
  have q_5_22 := allTree_succ_intro k76_hi_s22 k76_hi_s23
  have q_5_24 := allTree_succ_intro k76_hi_s24 k76_hi_s25
  have q_5_26 := allTree_succ_intro k76_hi_s26 k76_hi_s27
  have q_5_28 := allTree_succ_intro k76_hi_s28 k76_hi_s29
  have q_5_30 := allTree_succ_intro k76_hi_s30 k76_hi_s31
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

private def chk_k76_119m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 150 then (if Nat.gcd x₀ 119 != 1 then true else directExactKChunk 119 false x₀ 76) else true
private lemma chk_k76_119m_s0 : allTree chk_k76_119m 5 0 = true := by decide
private lemma chk_k76_119m_s1 : allTree chk_k76_119m 5 32 = true := by decide
private lemma chk_k76_119m_s2 : allTree chk_k76_119m 5 64 = true := by decide
private lemma chk_k76_119m_s3 : allTree chk_k76_119m 5 96 = true := by decide
private lemma chk_k76_119m_all_ok : allTree chk_k76_119m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_119m_s0 chk_k76_119m_s1
  have q_5_2 := allTree_succ_intro chk_k76_119m_s2 chk_k76_119m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k76_119m_empty : SyrOddCycleAny 119 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 119) (K := 76) (B := 150) (dOdd := 7) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 119 76 (by decide) (by decide)) (by decide) chk_k76_119m_all_ok c

private def chk_k76_139m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then (if Nat.gcd x₀ 139 != 1 then true else directExactKChunk 139 false x₀ 76) else true
private lemma chk_k76_139m_all_ok : allTree chk_k76_139m 4 0 = true := by decide
private lemma exc_k76_139m_empty : SyrOddCycleAny 139 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 139) (K := 76) (B := 20) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 139 76 (by decide) (by decide)) (by decide) chk_k76_139m_all_ok c

private def chk_k76_155p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 49 then (if Nat.gcd x₀ 155 != 1 then true else directExactKChunk 155 true x₀ 76) else true
private lemma chk_k76_155p_all_ok : allTree chk_k76_155p 5 0 = true := by decide
private lemma exc_k76_155p_empty : SyrOddCycleAny 155 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 155) (K := 76) (B := 49) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 155 76 (by decide) (by decide)) (by decide) chk_k76_155p_all_ok c

private def chk_k76_173m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then (if Nat.gcd x₀ 173 != 1 then true else directExactKChunk 173 false x₀ 76) else true
private lemma chk_k76_173m_all_ok : allTree chk_k76_173m 4 0 = true := by decide
private lemma exc_k76_173m_empty : SyrOddCycleAny 173 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 173) (K := 76) (B := 20) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 173 76 (by decide) (by decide)) (by decide) chk_k76_173m_all_ok c

private def chk_k76_181p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 181 != 1 then true else directExactKChunk 181 true x₀ 76) else true
private lemma chk_k76_181p_all_ok : allTree chk_k76_181p 5 0 = true := by decide
private lemma exc_k76_181p_empty : SyrOddCycleAny 181 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 181) (K := 76) (B := 52) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 181 76 (by decide) (by decide)) (by decide) chk_k76_181p_all_ok c

private def chk_k76_193m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 22 then (if Nat.gcd x₀ 193 != 1 then true else directExactKChunk 193 false x₀ 76) else true
private lemma chk_k76_193m_all_ok : allTree chk_k76_193m 4 0 = true := by decide
private lemma exc_k76_193m_empty : SyrOddCycleAny 193 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 193) (K := 76) (B := 22) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 193 76 (by decide) (by decide)) (by decide) chk_k76_193m_all_ok c

private def chk_k76_283p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 65 then (if Nat.gcd x₀ 283 != 1 then true else directExactKChunk 283 true x₀ 76) else true
private lemma chk_k76_283p_s0 : allTree chk_k76_283p 5 0 = true := by decide
private lemma chk_k76_283p_s1 : allTree chk_k76_283p 5 32 = true := by decide
private lemma chk_k76_283p_all_ok : allTree chk_k76_283p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_283p_s0 chk_k76_283p_s1
  exact q_5_0
private lemma exc_k76_283p_empty : SyrOddCycleAny 283 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 283) (K := 76) (B := 65) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 283 76 (by decide) (by decide)) (by decide) chk_k76_283p_all_ok c

private def chk_k76_393p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 104 then (if Nat.gcd x₀ 393 != 1 then true else directExactKChunk 393 true x₀ 76) else true
private lemma chk_k76_393p_s0 : allTree chk_k76_393p 5 0 = true := by decide
private lemma chk_k76_393p_s1 : allTree chk_k76_393p 5 32 = true := by decide
private lemma chk_k76_393p_all_ok : allTree chk_k76_393p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_393p_s0 chk_k76_393p_s1
  exact q_5_0
private lemma exc_k76_393p_empty : SyrOddCycleAny 393 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 393) (K := 76) (B := 104) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 393 76 (by decide) (by decide)) (by decide) chk_k76_393p_all_ok c

private def chk_k76_531p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 43 then (if Nat.gcd x₀ 531 != 1 then true else directExactKChunk 531 true x₀ 76) else true
private lemma chk_k76_531p_all_ok : allTree chk_k76_531p 5 0 = true := by decide
private lemma exc_k76_531p_empty : SyrOddCycleAny 531 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 531) (K := 76) (B := 43) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 531 76 (by decide) (by decide)) (by decide) chk_k76_531p_all_ok c

private def chk_k76_587p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 587 != 1 then true else directExactKChunk 587 true x₀ 76) else true
private lemma chk_k76_587p_all_ok : allTree chk_k76_587p 4 0 = true := by decide
private lemma exc_k76_587p_empty : SyrOddCycleAny 587 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 587) (K := 76) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 587 76 (by decide) (by decide)) (by decide) chk_k76_587p_all_ok c

private def chk_k76_649p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 73 then (if Nat.gcd x₀ 649 != 1 then true else directExactKChunk 649 true x₀ 76) else true
private lemma chk_k76_649p_s0 : allTree chk_k76_649p 5 0 = true := by decide
private lemma chk_k76_649p_s1 : allTree chk_k76_649p 5 32 = true := by decide
private lemma chk_k76_649p_all_ok : allTree chk_k76_649p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_649p_s0 chk_k76_649p_s1
  exact q_5_0
private lemma exc_k76_649p_empty : SyrOddCycleAny 649 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 649) (K := 76) (B := 73) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 649 76 (by decide) (by decide)) (by decide) chk_k76_649p_all_ok c

private def chk_k76_655m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 26 then (if Nat.gcd x₀ 655 != 1 then true else directExactKChunk 655 false x₀ 76) else true
private lemma chk_k76_655m_all_ok : allTree chk_k76_655m 4 0 = true := by decide
private lemma exc_k76_655m_empty : SyrOddCycleAny 655 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 655) (K := 76) (B := 26) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 655 76 (by decide) (by decide)) (by decide) chk_k76_655m_all_ok c

private def chk_k76_661m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 26 then (if Nat.gcd x₀ 661 != 1 then true else directExactKChunk 661 false x₀ 76) else true
private lemma chk_k76_661m_all_ok : allTree chk_k76_661m 4 0 = true := by decide
private lemma exc_k76_661m_empty : SyrOddCycleAny 661 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 661) (K := 76) (B := 26) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 661 76 (by decide) (by decide)) (by decide) chk_k76_661m_all_ok c

private def chk_k76_667p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 61 then (if Nat.gcd x₀ 667 != 1 then true else directExactKChunk 667 true x₀ 76) else true
private lemma chk_k76_667p_all_ok : allTree chk_k76_667p 5 0 = true := by decide
private lemma exc_k76_667p_empty : SyrOddCycleAny 667 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 667) (K := 76) (B := 61) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 667 76 (by decide) (by decide)) (by decide) chk_k76_667p_all_ok c

private def chk_k76_711m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 95 then (if Nat.gcd x₀ 711 != 1 then true else directExactKChunk 711 false x₀ 76) else true
private lemma chk_k76_711m_s0 : allTree chk_k76_711m 5 0 = true := by decide
private lemma chk_k76_711m_s1 : allTree chk_k76_711m 5 32 = true := by decide
private lemma chk_k76_711m_all_ok : allTree chk_k76_711m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_711m_s0 chk_k76_711m_s1
  exact q_5_0
private lemma exc_k76_711m_empty : SyrOddCycleAny 711 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 711) (K := 76) (B := 95) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 711 76 (by decide) (by decide)) (by decide) chk_k76_711m_all_ok c

private def chk_k76_751m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 751 != 1 then true else directExactKChunk 751 false x₀ 76) else true
private lemma chk_k76_751m_all_ok : allTree chk_k76_751m 5 0 = true := by decide
private lemma exc_k76_751m_empty : SyrOddCycleAny 751 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 751) (K := 76) (B := 52) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 751 76 (by decide) (by decide)) (by decide) chk_k76_751m_all_ok c

private def chk_k76_869m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 31 then (if Nat.gcd x₀ 869 != 1 then true else directExactKChunk 869 false x₀ 76) else true
private lemma chk_k76_869m_all_ok : allTree chk_k76_869m 4 0 = true := by decide
private lemma exc_k76_869m_empty : SyrOddCycleAny 869 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 869) (K := 76) (B := 31) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 869 76 (by decide) (by decide)) (by decide) chk_k76_869m_all_ok c

private def chk_k76_885m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 28 then (if Nat.gcd x₀ 885 != 1 then true else directExactKChunk 885 false x₀ 76) else true
private lemma chk_k76_885m_all_ok : allTree chk_k76_885m 4 0 = true := by decide
private lemma exc_k76_885m_empty : SyrOddCycleAny 885 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 885) (K := 76) (B := 28) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 885 76 (by decide) (by decide)) (by decide) chk_k76_885m_all_ok c

private def chk_k76_1263m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 156 then (if Nat.gcd x₀ 1263 != 1 then true else directExactKChunk 1263 false x₀ 76) else true
private lemma chk_k76_1263m_s0 : allTree chk_k76_1263m 5 0 = true := by decide
private lemma chk_k76_1263m_s1 : allTree chk_k76_1263m 5 32 = true := by decide
private lemma chk_k76_1263m_s2 : allTree chk_k76_1263m 5 64 = true := by decide
private lemma chk_k76_1263m_s3 : allTree chk_k76_1263m 5 96 = true := by decide
private lemma chk_k76_1263m_all_ok : allTree chk_k76_1263m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_1263m_s0 chk_k76_1263m_s1
  have q_5_2 := allTree_succ_intro chk_k76_1263m_s2 chk_k76_1263m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k76_1263m_empty : SyrOddCycleAny 1263 (-1) 76 → False := fun c =>
  checkExactK4096_B_empty (a := 1263) (K := 76) (B := 156) (dOdd := 7) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1263 76 (by decide) (by decide)) (by decide) chk_k76_1263m_all_ok c

private def chk_k76_1371p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 27 then (if Nat.gcd x₀ 1371 != 1 then true else directExactKChunk 1371 true x₀ 76) else true
private lemma chk_k76_1371p_all_ok : allTree chk_k76_1371p 4 0 = true := by decide
private lemma exc_k76_1371p_empty : SyrOddCycleAny 1371 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 1371) (K := 76) (B := 27) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1371 76 (by decide) (by decide)) (by decide) chk_k76_1371p_all_ok c

private def chk_k76_1435p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 142 then (if Nat.gcd x₀ 1435 != 1 then true else directExactKChunk 1435 true x₀ 76) else true
private lemma chk_k76_1435p_s0 : allTree chk_k76_1435p 5 0 = true := by decide
private lemma chk_k76_1435p_s1 : allTree chk_k76_1435p 5 32 = true := by decide
private lemma chk_k76_1435p_s2 : allTree chk_k76_1435p 5 64 = true := by decide
private lemma chk_k76_1435p_s3 : allTree chk_k76_1435p 5 96 = true := by decide
private lemma chk_k76_1435p_all_ok : allTree chk_k76_1435p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k76_1435p_s0 chk_k76_1435p_s1
  have q_5_2 := allTree_succ_intro chk_k76_1435p_s2 chk_k76_1435p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k76_1435p_empty : SyrOddCycleAny 1435 1 76 → False := fun c =>
  checkExactK4096_B_empty (a := 1435) (K := 76) (B := 142) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1435 76 (by decide) (by decide)) (by decide) chk_k76_1435p_all_ok c

private lemma unbounded_seventySix_odd_step_107_to_1501_complete :
    ∀ a : ℕ, 107 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 76 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 119 ∧ b = (-1)
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k76_119m_empty c
  by_cases hhi1 : a = 139 ∧ b = (-1)
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k76_139m_empty c
  by_cases hhi2 : a = 155 ∧ b = 1
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k76_155p_empty c
  by_cases hhi3 : a = 173 ∧ b = (-1)
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k76_173m_empty c
  by_cases hhi4 : a = 181 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k76_181p_empty c
  by_cases hhi5 : a = 193 ∧ b = (-1)
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k76_193m_empty c
  by_cases hhi6 : a = 283 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k76_283p_empty c
  by_cases hhi7 : a = 393 ∧ b = 1
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k76_393p_empty c
  by_cases hhi8 : a = 531 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k76_531p_empty c
  by_cases hhi9 : a = 587 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k76_587p_empty c
  by_cases hhi10 : a = 649 ∧ b = 1
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k76_649p_empty c
  by_cases hhi11 : a = 655 ∧ b = (-1)
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k76_655m_empty c
  by_cases hhi12 : a = 661 ∧ b = (-1)
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k76_661m_empty c
  by_cases hhi13 : a = 667 ∧ b = 1
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k76_667p_empty c
  by_cases hhi14 : a = 711 ∧ b = (-1)
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k76_711m_empty c
  by_cases hhi15 : a = 751 ∧ b = (-1)
  · rcases hhi15 with ⟨rfl, rfl⟩; exact exc_k76_751m_empty c
  by_cases hhi16 : a = 869 ∧ b = (-1)
  · rcases hhi16 with ⟨rfl, rfl⟩; exact exc_k76_869m_empty c
  by_cases hhi17 : a = 885 ∧ b = (-1)
  · rcases hhi17 with ⟨rfl, rfl⟩; exact exc_k76_885m_empty c
  by_cases hhi18 : a = 1263 ∧ b = (-1)
  · rcases hhi18 with ⟨rfl, rfl⟩; exact exc_k76_1263m_empty c
  by_cases hhi19 : a = 1371 ∧ b = 1
  · rcases hhi19 with ⟨rfl, rfl⟩; exact exc_k76_1371p_empty c
  by_cases hhi20 : a = 1435 ∧ b = 1
  · rcases hhi20 with ⟨rfl, rfl⟩; exact exc_k76_1435p_empty c
  have hpa : a ^ 76 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 76 ha_hi (by decide)
  let j := (a - 107) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 107 = a := by omega
  have hp := allTree_sound checkK76_hi 10 0 k76_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK76_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 76 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · exact False.elim (hhi19 ⟨h, rfl⟩)
      · exact False.elim (hhi20 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · exact False.elim (hhi15 ⟨h, rfl⟩)
      · exact False.elim (hhi16 ⟨h, rfl⟩)
      · exact False.elim (hhi17 ⟨h, rfl⟩)
      · exact False.elim (hhi18 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 76` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventySix_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 76 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 105
  · exact unbounded_seventySix_odd_step_3_to_105_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventySix_odd_step_107_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 77` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK77_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 99 then checkFixedKSignChunk a true 77 7 && ((a == 3) || checkFixedKSignChunk a false 77 7) else true

private lemma k77_lo_s0 : allTree checkK77_lo 4 0 = true := by decide
private lemma k77_lo_s1 : allTree checkK77_lo 4 16 = true := by decide
private lemma k77_lo_s2 : allTree checkK77_lo 4 32 = true := by decide
private lemma k77_lo_s3 : allTree checkK77_lo 4 48 = true := by decide
private lemma k77_lo_all_ok : allTree checkK77_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k77_lo_s0 k77_lo_s1
  have q_4_2 := allTree_succ_intro k77_lo_s2 k77_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private def chk_k77_3m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 880 then (if Nat.gcd x₀ 3 != 1 then true else directExactKChunk 3 false x₀ 77) else true
private lemma chk_k77_3m_s0 : allTree chk_k77_3m 5 0 = true := by decide
private lemma chk_k77_3m_s1 : allTree chk_k77_3m 5 32 = true := by decide
private lemma chk_k77_3m_s2 : allTree chk_k77_3m 5 64 = true := by decide
private lemma chk_k77_3m_s3 : allTree chk_k77_3m 5 96 = true := by decide
private lemma chk_k77_3m_s4 : allTree chk_k77_3m 5 128 = true := by decide
private lemma chk_k77_3m_s5 : allTree chk_k77_3m 5 160 = true := by decide
private lemma chk_k77_3m_s6 : allTree chk_k77_3m 5 192 = true := by decide
private lemma chk_k77_3m_s7 : allTree chk_k77_3m 5 224 = true := by decide
private lemma chk_k77_3m_s8 : allTree chk_k77_3m 5 256 = true := by decide
private lemma chk_k77_3m_s9 : allTree chk_k77_3m 5 288 = true := by decide
private lemma chk_k77_3m_s10 : allTree chk_k77_3m 5 320 = true := by decide
private lemma chk_k77_3m_s11 : allTree chk_k77_3m 5 352 = true := by decide
private lemma chk_k77_3m_s12 : allTree chk_k77_3m 5 384 = true := by decide
private lemma chk_k77_3m_s13 : allTree chk_k77_3m 5 416 = true := by decide
private lemma chk_k77_3m_s14 : allTree chk_k77_3m 5 448 = true := by decide
private lemma chk_k77_3m_s15 : allTree chk_k77_3m 5 480 = true := by decide
private lemma chk_k77_3m_all_ok : allTree chk_k77_3m 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k77_3m_s0 chk_k77_3m_s1
  have q_5_2 := allTree_succ_intro chk_k77_3m_s2 chk_k77_3m_s3
  have q_5_4 := allTree_succ_intro chk_k77_3m_s4 chk_k77_3m_s5
  have q_5_6 := allTree_succ_intro chk_k77_3m_s6 chk_k77_3m_s7
  have q_5_8 := allTree_succ_intro chk_k77_3m_s8 chk_k77_3m_s9
  have q_5_10 := allTree_succ_intro chk_k77_3m_s10 chk_k77_3m_s11
  have q_5_12 := allTree_succ_intro chk_k77_3m_s12 chk_k77_3m_s13
  have q_5_14 := allTree_succ_intro chk_k77_3m_s14 chk_k77_3m_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma exc_k77_3m_empty : SyrOddCycleAny 3 (-1) 77 → False := fun c =>
  checkExactK512_B_empty (a := 3) (K := 77) (B := 880) (dOdd := 9) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) chk_k77_3m_all_ok c

private lemma unbounded_seventySeven_odd_step_3_to_99_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 99 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 77 → False := by
  have hpow : (99 : ℕ) ^ 77 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 3 ∧ b = (-1)
  · rcases hlo0 with ⟨rfl, rfl⟩; exact exc_k77_3m_empty c
  have hpa : a ^ 77 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 77) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK77_lo 6 0 k77_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK77_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 77 7 = true := by
    rcases hb with rfl | rfl
    · simpa using hp.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hpf
      rcases hpf with h | hok
      · exact False.elim (hlo0 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK77_hi (j : ℕ) : Bool :=
  let a := 2 * j + 101
  if a ≤ 1501 then ((a == 105 || a == 263 || a == 293 || a == 301 || a == 377 || a == 647 || a == 803 || a == 825 || a == 863 || a == 1215) || checkFixedKSign4096Fast a true 77) && ((a == 117 || a == 177 || a == 199 || a == 247 || a == 367 || a == 613 || a == 1271) || checkFixedKSign4096Fast a false 77) else true

private lemma k77_hi_s0 : allTree checkK77_hi 5 0 = true := by decide
private lemma k77_hi_s1 : allTree checkK77_hi 5 32 = true := by decide
private lemma k77_hi_s2 : allTree checkK77_hi 5 64 = true := by decide
private lemma k77_hi_s3 : allTree checkK77_hi 5 96 = true := by decide
private lemma k77_hi_s4 : allTree checkK77_hi 5 128 = true := by decide
private lemma k77_hi_s5 : allTree checkK77_hi 5 160 = true := by decide
private lemma k77_hi_s6 : allTree checkK77_hi 5 192 = true := by decide
private lemma k77_hi_s7 : allTree checkK77_hi 5 224 = true := by decide
private lemma k77_hi_s8 : allTree checkK77_hi 5 256 = true := by decide
private lemma k77_hi_s9 : allTree checkK77_hi 5 288 = true := by decide
private lemma k77_hi_s10 : allTree checkK77_hi 5 320 = true := by decide
private lemma k77_hi_s11 : allTree checkK77_hi 5 352 = true := by decide
private lemma k77_hi_s12 : allTree checkK77_hi 5 384 = true := by decide
private lemma k77_hi_s13 : allTree checkK77_hi 5 416 = true := by decide
private lemma k77_hi_s14 : allTree checkK77_hi 5 448 = true := by decide
private lemma k77_hi_s15 : allTree checkK77_hi 5 480 = true := by decide
private lemma k77_hi_s16 : allTree checkK77_hi 5 512 = true := by decide
private lemma k77_hi_s17 : allTree checkK77_hi 5 544 = true := by decide
private lemma k77_hi_s18 : allTree checkK77_hi 5 576 = true := by decide
private lemma k77_hi_s19 : allTree checkK77_hi 5 608 = true := by decide
private lemma k77_hi_s20 : allTree checkK77_hi 5 640 = true := by decide
private lemma k77_hi_s21 : allTree checkK77_hi 5 672 = true := by decide
private lemma k77_hi_s22 : allTree checkK77_hi 5 704 = true := by decide
private lemma k77_hi_s23 : allTree checkK77_hi 5 736 = true := by decide
private lemma k77_hi_s24 : allTree checkK77_hi 5 768 = true := by decide
private lemma k77_hi_s25 : allTree checkK77_hi 5 800 = true := by decide
private lemma k77_hi_s26 : allTree checkK77_hi 5 832 = true := by decide
private lemma k77_hi_s27 : allTree checkK77_hi 5 864 = true := by decide
private lemma k77_hi_s28 : allTree checkK77_hi 5 896 = true := by decide
private lemma k77_hi_s29 : allTree checkK77_hi 5 928 = true := by decide
private lemma k77_hi_s30 : allTree checkK77_hi 5 960 = true := by decide
private lemma k77_hi_s31 : allTree checkK77_hi 5 992 = true := by decide
private lemma k77_hi_all_ok : allTree checkK77_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k77_hi_s0 k77_hi_s1
  have q_5_2 := allTree_succ_intro k77_hi_s2 k77_hi_s3
  have q_5_4 := allTree_succ_intro k77_hi_s4 k77_hi_s5
  have q_5_6 := allTree_succ_intro k77_hi_s6 k77_hi_s7
  have q_5_8 := allTree_succ_intro k77_hi_s8 k77_hi_s9
  have q_5_10 := allTree_succ_intro k77_hi_s10 k77_hi_s11
  have q_5_12 := allTree_succ_intro k77_hi_s12 k77_hi_s13
  have q_5_14 := allTree_succ_intro k77_hi_s14 k77_hi_s15
  have q_5_16 := allTree_succ_intro k77_hi_s16 k77_hi_s17
  have q_5_18 := allTree_succ_intro k77_hi_s18 k77_hi_s19
  have q_5_20 := allTree_succ_intro k77_hi_s20 k77_hi_s21
  have q_5_22 := allTree_succ_intro k77_hi_s22 k77_hi_s23
  have q_5_24 := allTree_succ_intro k77_hi_s24 k77_hi_s25
  have q_5_26 := allTree_succ_intro k77_hi_s26 k77_hi_s27
  have q_5_28 := allTree_succ_intro k77_hi_s28 k77_hi_s29
  have q_5_30 := allTree_succ_intro k77_hi_s30 k77_hi_s31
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

private def chk_k77_117m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 53 then (if Nat.gcd x₀ 117 != 1 then true else directExactKChunk 117 false x₀ 77) else true
private lemma chk_k77_117m_all_ok : allTree chk_k77_117m 5 0 = true := by decide
private lemma exc_k77_117m_empty : SyrOddCycleAny 117 (-1) 77 → False := fun c =>
  checkExactK4096_B_empty (a := 117) (K := 77) (B := 53) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 117 77 (by decide) (by decide)) (by decide) chk_k77_117m_all_ok c

private def chk_k77_177m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 112 then (if Nat.gcd x₀ 177 != 1 then true else directExactKChunk 177 false x₀ 77) else true
private lemma chk_k77_177m_s0 : allTree chk_k77_177m 5 0 = true := by decide
private lemma chk_k77_177m_s1 : allTree chk_k77_177m 5 32 = true := by decide
private lemma chk_k77_177m_all_ok : allTree chk_k77_177m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k77_177m_s0 chk_k77_177m_s1
  exact q_5_0
private lemma exc_k77_177m_empty : SyrOddCycleAny 177 (-1) 77 → False := fun c =>
  checkExactK4096_B_empty (a := 177) (K := 77) (B := 112) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 177 77 (by decide) (by decide)) (by decide) chk_k77_177m_all_ok c

private def chk_k77_199m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 28 then (if Nat.gcd x₀ 199 != 1 then true else directExactKChunk 199 false x₀ 77) else true
private lemma chk_k77_199m_all_ok : allTree chk_k77_199m 4 0 = true := by decide
private lemma exc_k77_199m_empty : SyrOddCycleAny 199 (-1) 77 → False := fun c =>
  checkExactK4096_B_empty (a := 199) (K := 77) (B := 28) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 199 77 (by decide) (by decide)) (by decide) chk_k77_199m_all_ok c

private def chk_k77_247m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 247 != 1 then true else directExactKChunk 247 false x₀ 77) else true
private lemma chk_k77_247m_all_ok : allTree chk_k77_247m 4 0 = true := by decide
private lemma exc_k77_247m_empty : SyrOddCycleAny 247 (-1) 77 → False := fun c =>
  checkExactK4096_B_empty (a := 247) (K := 77) (B := 19) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 247 77 (by decide) (by decide)) (by decide) chk_k77_247m_all_ok c

private def chk_k77_263p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 131 then (if Nat.gcd x₀ 263 != 1 then true else directExactKChunk 263 true x₀ 77) else true
private lemma chk_k77_263p_s0 : allTree chk_k77_263p 5 0 = true := by decide
private lemma chk_k77_263p_s1 : allTree chk_k77_263p 5 32 = true := by decide
private lemma chk_k77_263p_s2 : allTree chk_k77_263p 5 64 = true := by decide
private lemma chk_k77_263p_s3 : allTree chk_k77_263p 5 96 = true := by decide
private lemma chk_k77_263p_all_ok : allTree chk_k77_263p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k77_263p_s0 chk_k77_263p_s1
  have q_5_2 := allTree_succ_intro chk_k77_263p_s2 chk_k77_263p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k77_263p_empty : SyrOddCycleAny 263 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 263) (K := 77) (B := 131) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 263 77 (by decide) (by decide)) (by decide) chk_k77_263p_all_ok c

private def chk_k77_293p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 102 then (if Nat.gcd x₀ 293 != 1 then true else directExactKChunk 293 true x₀ 77) else true
private lemma chk_k77_293p_s0 : allTree chk_k77_293p 5 0 = true := by decide
private lemma chk_k77_293p_s1 : allTree chk_k77_293p 5 32 = true := by decide
private lemma chk_k77_293p_all_ok : allTree chk_k77_293p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k77_293p_s0 chk_k77_293p_s1
  exact q_5_0
private lemma exc_k77_293p_empty : SyrOddCycleAny 293 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 293) (K := 77) (B := 102) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 293 77 (by decide) (by decide)) (by decide) chk_k77_293p_all_ok c

private def chk_k77_301p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 33 then (if Nat.gcd x₀ 301 != 1 then true else directExactKChunk 301 true x₀ 77) else true
private lemma chk_k77_301p_all_ok : allTree chk_k77_301p 5 0 = true := by decide
private lemma exc_k77_301p_empty : SyrOddCycleAny 301 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 301) (K := 77) (B := 33) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 301 77 (by decide) (by decide)) (by decide) chk_k77_301p_all_ok c

private def chk_k77_367m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 26 then (if Nat.gcd x₀ 367 != 1 then true else directExactKChunk 367 false x₀ 77) else true
private lemma chk_k77_367m_all_ok : allTree chk_k77_367m 4 0 = true := by decide
private lemma exc_k77_367m_empty : SyrOddCycleAny 367 (-1) 77 → False := fun c =>
  checkExactK4096_B_empty (a := 367) (K := 77) (B := 26) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 367 77 (by decide) (by decide)) (by decide) chk_k77_367m_all_ok c

private def chk_k77_377p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 184 then (if Nat.gcd x₀ 377 != 1 then true else directExactKChunk 377 true x₀ 77) else true
private lemma chk_k77_377p_s0 : allTree chk_k77_377p 5 0 = true := by decide
private lemma chk_k77_377p_s1 : allTree chk_k77_377p 5 32 = true := by decide
private lemma chk_k77_377p_s2 : allTree chk_k77_377p 5 64 = true := by decide
private lemma chk_k77_377p_s3 : allTree chk_k77_377p 5 96 = true := by decide
private lemma chk_k77_377p_all_ok : allTree chk_k77_377p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k77_377p_s0 chk_k77_377p_s1
  have q_5_2 := allTree_succ_intro chk_k77_377p_s2 chk_k77_377p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k77_377p_empty : SyrOddCycleAny 377 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 377) (K := 77) (B := 184) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 377 77 (by decide) (by decide)) (by decide) chk_k77_377p_all_ok c

private def chk_k77_613m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 784 then checkTrunc720 613 false 77 x₀ else true
private lemma chk_k77_613m_s0 : allTree chk_k77_613m 6 0 = true := by decide
private lemma chk_k77_613m_s1 : allTree chk_k77_613m 6 64 = true := by decide
private lemma chk_k77_613m_s2 : allTree chk_k77_613m 6 128 = true := by decide
private lemma chk_k77_613m_s3 : allTree chk_k77_613m 6 192 = true := by decide
private lemma chk_k77_613m_s4 : allTree chk_k77_613m 6 256 = true := by decide
private lemma chk_k77_613m_s5 : allTree chk_k77_613m 6 320 = true := by decide
private lemma chk_k77_613m_s6 : allTree chk_k77_613m 6 384 = true := by decide
private lemma chk_k77_613m_s7 : allTree chk_k77_613m 6 448 = true := by decide
private lemma chk_k77_613m_all_ok : allTree chk_k77_613m 9 0 = true := by
  have q_6_0 := allTree_succ_intro chk_k77_613m_s0 chk_k77_613m_s1
  have q_6_2 := allTree_succ_intro chk_k77_613m_s2 chk_k77_613m_s3
  have q_6_4 := allTree_succ_intro chk_k77_613m_s4 chk_k77_613m_s5
  have q_6_6 := allTree_succ_intro chk_k77_613m_s6 chk_k77_613m_s7
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma exc_k77_613m_empty : SyrOddCycleAny 613 (-1) 77 → False := fun c =>
  checkTrunc720_4096_B_empty (a := 613) (K := 77) (B := 784) (dOdd := 9) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 613 77 (by decide) (by decide)) (by decide) chk_k77_613m_all_ok c

private def chk_k77_647p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 56 then (if Nat.gcd x₀ 647 != 1 then true else directExactKChunk 647 true x₀ 77) else true
private lemma chk_k77_647p_all_ok : allTree chk_k77_647p 5 0 = true := by decide
private lemma exc_k77_647p_empty : SyrOddCycleAny 647 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 647) (K := 77) (B := 56) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 647 77 (by decide) (by decide)) (by decide) chk_k77_647p_all_ok c

private def chk_k77_803p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then (if Nat.gcd x₀ 803 != 1 then true else directExactKChunk 803 true x₀ 77) else true
private lemma chk_k77_803p_all_ok : allTree chk_k77_803p 4 0 = true := by decide
private lemma exc_k77_803p_empty : SyrOddCycleAny 803 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 803) (K := 77) (B := 20) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 803 77 (by decide) (by decide)) (by decide) chk_k77_803p_all_ok c

private def chk_k77_825p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 29 then (if Nat.gcd x₀ 825 != 1 then true else directExactKChunk 825 true x₀ 77) else true
private lemma chk_k77_825p_all_ok : allTree chk_k77_825p 4 0 = true := by decide
private lemma exc_k77_825p_empty : SyrOddCycleAny 825 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 825) (K := 77) (B := 29) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 825 77 (by decide) (by decide)) (by decide) chk_k77_825p_all_ok c

private def chk_k77_863p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 56 then (if Nat.gcd x₀ 863 != 1 then true else directExactKChunk 863 true x₀ 77) else true
private lemma chk_k77_863p_all_ok : allTree chk_k77_863p 5 0 = true := by decide
private lemma exc_k77_863p_empty : SyrOddCycleAny 863 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 863) (K := 77) (B := 56) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 863 77 (by decide) (by decide)) (by decide) chk_k77_863p_all_ok c

private def chk_k77_1215p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 94 then (if Nat.gcd x₀ 1215 != 1 then true else directExactKChunk 1215 true x₀ 77) else true
private lemma chk_k77_1215p_s0 : allTree chk_k77_1215p 5 0 = true := by decide
private lemma chk_k77_1215p_s1 : allTree chk_k77_1215p 5 32 = true := by decide
private lemma chk_k77_1215p_all_ok : allTree chk_k77_1215p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k77_1215p_s0 chk_k77_1215p_s1
  exact q_5_0
private lemma exc_k77_1215p_empty : SyrOddCycleAny 1215 1 77 → False := fun c =>
  checkExactK4096_B_empty (a := 1215) (K := 77) (B := 94) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1215 77 (by decide) (by decide)) (by decide) chk_k77_1215p_all_ok c

private def chk_k77_1271m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 1271 != 1 then true else directExactKChunk 1271 false x₀ 77) else true
private lemma chk_k77_1271m_all_ok : allTree chk_k77_1271m 4 0 = true := by decide
private lemma exc_k77_1271m_empty : SyrOddCycleAny 1271 (-1) 77 → False := fun c =>
  checkExactK4096_B_empty (a := 1271) (K := 77) (B := 19) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1271 77 (by decide) (by decide)) (by decide) chk_k77_1271m_all_ok c

private lemma unbounded_seventySeven_odd_step_101_to_1501_complete :
    ∀ a : ℕ, 101 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 77 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 105 ∧ b = 1
  · rcases hhi0 with ⟨rfl, rfl⟩; exact UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.oneHundredFive_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 77 (by decide) (by decide) c
  by_cases hhi1 : a = 117 ∧ b = (-1)
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k77_117m_empty c
  by_cases hhi2 : a = 177 ∧ b = (-1)
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k77_177m_empty c
  by_cases hhi3 : a = 199 ∧ b = (-1)
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k77_199m_empty c
  by_cases hhi4 : a = 247 ∧ b = (-1)
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k77_247m_empty c
  by_cases hhi5 : a = 263 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k77_263p_empty c
  by_cases hhi6 : a = 293 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k77_293p_empty c
  by_cases hhi7 : a = 301 ∧ b = 1
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k77_301p_empty c
  by_cases hhi8 : a = 367 ∧ b = (-1)
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k77_367m_empty c
  by_cases hhi9 : a = 377 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k77_377p_empty c
  by_cases hhi10 : a = 613 ∧ b = (-1)
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k77_613m_empty c
  by_cases hhi11 : a = 647 ∧ b = 1
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k77_647p_empty c
  by_cases hhi12 : a = 803 ∧ b = 1
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k77_803p_empty c
  by_cases hhi13 : a = 825 ∧ b = 1
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k77_825p_empty c
  by_cases hhi14 : a = 863 ∧ b = 1
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k77_863p_empty c
  by_cases hhi15 : a = 1215 ∧ b = 1
  · rcases hhi15 with ⟨rfl, rfl⟩; exact exc_k77_1215p_empty c
  by_cases hhi16 : a = 1271 ∧ b = (-1)
  · rcases hhi16 with ⟨rfl, rfl⟩; exact exc_k77_1271m_empty c
  have hpa : a ^ 77 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 77 ha_hi (by decide)
  let j := (a - 101) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 101 = a := by omega
  have hp := allTree_sound checkK77_hi 10 0 k77_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK77_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 77 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · exact False.elim (hhi15 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | hok
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi16 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 77` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventySeven_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 77 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 99
  · exact unbounded_seventySeven_odd_step_3_to_99_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventySeven_odd_step_101_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 78` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK78_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 93 then ((a == 7) || checkFixedKSignChunk a true 78 7) && checkFixedKSignChunk a false 78 7 else true

private lemma k78_lo_s0 : allTree checkK78_lo 4 0 = true := by decide
private lemma k78_lo_s1 : allTree checkK78_lo 4 16 = true := by decide
private lemma k78_lo_s2 : allTree checkK78_lo 4 32 = true := by decide
private lemma k78_lo_s3 : allTree checkK78_lo 4 48 = true := by decide
private lemma k78_lo_all_ok : allTree checkK78_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k78_lo_s0 k78_lo_s1
  have q_4_2 := allTree_succ_intro k78_lo_s2 k78_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private lemma unbounded_seventyEight_odd_step_3_to_93_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 93 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 78 → False := by
  have hpow : (93 : ℕ) ^ 78 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 7 ∧ b = 1
  · rcases hlo0 with ⟨rfl, rfl⟩; exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_seventyEight_odd_step_5_to_31_complete 7 (by decide) (by decide) (by decide) 1 (Or.inl rfl) c
  have hpa : a ^ 78 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 78) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK78_lo 6 0 k78_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK78_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 78 7 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hpf
      rcases hpf with h | hok
      · exact False.elim (hlo0 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK78_hi (j : ℕ) : Bool :=
  let a := 2 * j + 95
  if a ≤ 1501 then ((a == 111 || a == 113 || a == 115 || a == 135 || a == 157 || a == 181 || a == 205 || a == 247 || a == 585 || a == 617 || a == 705 || a == 737 || a == 997 || a == 1061 || a == 1325) || checkFixedKSign4096Fast a true 78) && ((a == 145 || a == 503 || a == 757 || a == 1015 || a == 1191 || a == 1373) || checkFixedKSign4096Fast a false 78) else true

private lemma k78_hi_s0 : allTree checkK78_hi 5 0 = true := by decide
private lemma k78_hi_s1 : allTree checkK78_hi 5 32 = true := by decide
private lemma k78_hi_s2 : allTree checkK78_hi 5 64 = true := by decide
private lemma k78_hi_s3 : allTree checkK78_hi 5 96 = true := by decide
private lemma k78_hi_s4 : allTree checkK78_hi 5 128 = true := by decide
private lemma k78_hi_s5 : allTree checkK78_hi 5 160 = true := by decide
private lemma k78_hi_s6 : allTree checkK78_hi 5 192 = true := by decide
private lemma k78_hi_s7 : allTree checkK78_hi 5 224 = true := by decide
private lemma k78_hi_s8 : allTree checkK78_hi 5 256 = true := by decide
private lemma k78_hi_s9 : allTree checkK78_hi 5 288 = true := by decide
private lemma k78_hi_s10 : allTree checkK78_hi 5 320 = true := by decide
private lemma k78_hi_s11 : allTree checkK78_hi 5 352 = true := by decide
private lemma k78_hi_s12 : allTree checkK78_hi 5 384 = true := by decide
private lemma k78_hi_s13 : allTree checkK78_hi 5 416 = true := by decide
private lemma k78_hi_s14 : allTree checkK78_hi 5 448 = true := by decide
private lemma k78_hi_s15 : allTree checkK78_hi 5 480 = true := by decide
private lemma k78_hi_s16 : allTree checkK78_hi 5 512 = true := by decide
private lemma k78_hi_s17 : allTree checkK78_hi 5 544 = true := by decide
private lemma k78_hi_s18 : allTree checkK78_hi 5 576 = true := by decide
private lemma k78_hi_s19 : allTree checkK78_hi 5 608 = true := by decide
private lemma k78_hi_s20 : allTree checkK78_hi 5 640 = true := by decide
private lemma k78_hi_s21 : allTree checkK78_hi 5 672 = true := by decide
private lemma k78_hi_s22 : allTree checkK78_hi 5 704 = true := by decide
private lemma k78_hi_s23 : allTree checkK78_hi 5 736 = true := by decide
private lemma k78_hi_s24 : allTree checkK78_hi 5 768 = true := by decide
private lemma k78_hi_s25 : allTree checkK78_hi 5 800 = true := by decide
private lemma k78_hi_s26 : allTree checkK78_hi 5 832 = true := by decide
private lemma k78_hi_s27 : allTree checkK78_hi 5 864 = true := by decide
private lemma k78_hi_s28 : allTree checkK78_hi 5 896 = true := by decide
private lemma k78_hi_s29 : allTree checkK78_hi 5 928 = true := by decide
private lemma k78_hi_s30 : allTree checkK78_hi 5 960 = true := by decide
private lemma k78_hi_s31 : allTree checkK78_hi 5 992 = true := by decide
private lemma k78_hi_all_ok : allTree checkK78_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k78_hi_s0 k78_hi_s1
  have q_5_2 := allTree_succ_intro k78_hi_s2 k78_hi_s3
  have q_5_4 := allTree_succ_intro k78_hi_s4 k78_hi_s5
  have q_5_6 := allTree_succ_intro k78_hi_s6 k78_hi_s7
  have q_5_8 := allTree_succ_intro k78_hi_s8 k78_hi_s9
  have q_5_10 := allTree_succ_intro k78_hi_s10 k78_hi_s11
  have q_5_12 := allTree_succ_intro k78_hi_s12 k78_hi_s13
  have q_5_14 := allTree_succ_intro k78_hi_s14 k78_hi_s15
  have q_5_16 := allTree_succ_intro k78_hi_s16 k78_hi_s17
  have q_5_18 := allTree_succ_intro k78_hi_s18 k78_hi_s19
  have q_5_20 := allTree_succ_intro k78_hi_s20 k78_hi_s21
  have q_5_22 := allTree_succ_intro k78_hi_s22 k78_hi_s23
  have q_5_24 := allTree_succ_intro k78_hi_s24 k78_hi_s25
  have q_5_26 := allTree_succ_intro k78_hi_s26 k78_hi_s27
  have q_5_28 := allTree_succ_intro k78_hi_s28 k78_hi_s29
  have q_5_30 := allTree_succ_intro k78_hi_s30 k78_hi_s31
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

private def chk_k78_111p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 29 then (if Nat.gcd x₀ 111 != 1 then true else directExactKChunk 111 true x₀ 78) else true
private lemma chk_k78_111p_all_ok : allTree chk_k78_111p 4 0 = true := by decide
private lemma exc_k78_111p_empty : SyrOddCycleAny 111 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 111) (K := 78) (B := 29) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 111 78 (by decide) (by decide)) (by decide) chk_k78_111p_all_ok c

private def chk_k78_113p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 39 then (if Nat.gcd x₀ 113 != 1 then true else directExactKChunk 113 true x₀ 78) else true
private lemma chk_k78_113p_all_ok : allTree chk_k78_113p 5 0 = true := by decide
private lemma exc_k78_113p_empty : SyrOddCycleAny 113 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 113) (K := 78) (B := 39) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 113 78 (by decide) (by decide)) (by decide) chk_k78_113p_all_ok c

private def chk_k78_115p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 115 != 1 then true else directExactKChunk 115 true x₀ 78) else true
private lemma chk_k78_115p_all_ok : allTree chk_k78_115p 4 0 = true := by decide
private lemma exc_k78_115p_empty : SyrOddCycleAny 115 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 115) (K := 78) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 115 78 (by decide) (by decide)) (by decide) chk_k78_115p_all_ok c

private def chk_k78_135p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 100 then (if Nat.gcd x₀ 135 != 1 then true else directExactKChunk 135 true x₀ 78) else true
private lemma chk_k78_135p_s0 : allTree chk_k78_135p 5 0 = true := by decide
private lemma chk_k78_135p_s1 : allTree chk_k78_135p 5 32 = true := by decide
private lemma chk_k78_135p_all_ok : allTree chk_k78_135p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k78_135p_s0 chk_k78_135p_s1
  exact q_5_0
private lemma exc_k78_135p_empty : SyrOddCycleAny 135 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 135) (K := 78) (B := 100) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 135 78 (by decide) (by decide)) (by decide) chk_k78_135p_all_ok c

private def chk_k78_145m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 24 then (if Nat.gcd x₀ 145 != 1 then true else directExactKChunk 145 false x₀ 78) else true
private lemma chk_k78_145m_all_ok : allTree chk_k78_145m 4 0 = true := by decide
private lemma exc_k78_145m_empty : SyrOddCycleAny 145 (-1) 78 → False := fun c =>
  checkExactK4096_B_empty (a := 145) (K := 78) (B := 24) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 145 78 (by decide) (by decide)) (by decide) chk_k78_145m_all_ok c

private def chk_k78_157p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 37 then (if Nat.gcd x₀ 157 != 1 then true else directExactKChunk 157 true x₀ 78) else true
private lemma chk_k78_157p_all_ok : allTree chk_k78_157p 5 0 = true := by decide
private lemma exc_k78_157p_empty : SyrOddCycleAny 157 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 157) (K := 78) (B := 37) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 157 78 (by decide) (by decide)) (by decide) chk_k78_157p_all_ok c

private def chk_k78_181p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 181 != 1 then true else directExactKChunk 181 true x₀ 78) else true
private lemma chk_k78_181p_all_ok : allTree chk_k78_181p 5 0 = true := by decide
private lemma exc_k78_181p_empty : SyrOddCycleAny 181 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 181) (K := 78) (B := 52) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 181 78 (by decide) (by decide)) (by decide) chk_k78_181p_all_ok c

private def chk_k78_247p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 247 != 1 then true else directExactKChunk 247 true x₀ 78) else true
private lemma chk_k78_247p_all_ok : allTree chk_k78_247p 4 0 = true := by decide
private lemma exc_k78_247p_empty : SyrOddCycleAny 247 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 247) (K := 78) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 247 78 (by decide) (by decide)) (by decide) chk_k78_247p_all_ok c

private def chk_k78_503m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 503 != 1 then true else directExactKChunk 503 false x₀ 78) else true
private lemma chk_k78_503m_all_ok : allTree chk_k78_503m 5 0 = true := by decide
private lemma exc_k78_503m_empty : SyrOddCycleAny 503 (-1) 78 → False := fun c =>
  checkExactK4096_B_empty (a := 503) (K := 78) (B := 52) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 503 78 (by decide) (by decide)) (by decide) chk_k78_503m_all_ok c

private def chk_k78_585p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 166 then (if Nat.gcd x₀ 585 != 1 then true else directExactKChunk 585 true x₀ 78) else true
private lemma chk_k78_585p_s0 : allTree chk_k78_585p 5 0 = true := by decide
private lemma chk_k78_585p_s1 : allTree chk_k78_585p 5 32 = true := by decide
private lemma chk_k78_585p_s2 : allTree chk_k78_585p 5 64 = true := by decide
private lemma chk_k78_585p_s3 : allTree chk_k78_585p 5 96 = true := by decide
private lemma chk_k78_585p_all_ok : allTree chk_k78_585p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k78_585p_s0 chk_k78_585p_s1
  have q_5_2 := allTree_succ_intro chk_k78_585p_s2 chk_k78_585p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k78_585p_empty : SyrOddCycleAny 585 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 585) (K := 78) (B := 166) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 585 78 (by decide) (by decide)) (by decide) chk_k78_585p_all_ok c

private def chk_k78_617p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 23 then (if Nat.gcd x₀ 617 != 1 then true else directExactKChunk 617 true x₀ 78) else true
private lemma chk_k78_617p_all_ok : allTree chk_k78_617p 4 0 = true := by decide
private lemma exc_k78_617p_empty : SyrOddCycleAny 617 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 617) (K := 78) (B := 23) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 617 78 (by decide) (by decide)) (by decide) chk_k78_617p_all_ok c

private def chk_k78_705p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 35 then (if Nat.gcd x₀ 705 != 1 then true else directExactKChunk 705 true x₀ 78) else true
private lemma chk_k78_705p_all_ok : allTree chk_k78_705p 5 0 = true := by decide
private lemma exc_k78_705p_empty : SyrOddCycleAny 705 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 705) (K := 78) (B := 35) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 705 78 (by decide) (by decide)) (by decide) chk_k78_705p_all_ok c

private def chk_k78_737p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 737 != 1 then true else directExactKChunk 737 true x₀ 78) else true
private lemma chk_k78_737p_all_ok : allTree chk_k78_737p 4 0 = true := by decide
private lemma exc_k78_737p_empty : SyrOddCycleAny 737 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 737) (K := 78) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 737 78 (by decide) (by decide)) (by decide) chk_k78_737p_all_ok c

private def chk_k78_757m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 41 then (if Nat.gcd x₀ 757 != 1 then true else directExactKChunk 757 false x₀ 78) else true
private lemma chk_k78_757m_all_ok : allTree chk_k78_757m 5 0 = true := by decide
private lemma exc_k78_757m_empty : SyrOddCycleAny 757 (-1) 78 → False := fun c =>
  checkExactK4096_B_empty (a := 757) (K := 78) (B := 41) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 757 78 (by decide) (by decide)) (by decide) chk_k78_757m_all_ok c

private def chk_k78_997p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 997 != 1 then true else directExactKChunk 997 true x₀ 78) else true
private lemma chk_k78_997p_all_ok : allTree chk_k78_997p 4 0 = true := by decide
private lemma exc_k78_997p_empty : SyrOddCycleAny 997 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 997) (K := 78) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 997 78 (by decide) (by decide)) (by decide) chk_k78_997p_all_ok c

private def chk_k78_1015m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 1015 != 1 then true else directExactKChunk 1015 false x₀ 78) else true
private lemma chk_k78_1015m_all_ok : allTree chk_k78_1015m 4 0 = true := by decide
private lemma exc_k78_1015m_empty : SyrOddCycleAny 1015 (-1) 78 → False := fun c =>
  checkExactK4096_B_empty (a := 1015) (K := 78) (B := 17) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1015 78 (by decide) (by decide)) (by decide) chk_k78_1015m_all_ok c

private def chk_k78_1061p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 1061 != 1 then true else directExactKChunk 1061 true x₀ 78) else true
private lemma chk_k78_1061p_all_ok : allTree chk_k78_1061p 4 0 = true := by decide
private lemma exc_k78_1061p_empty : SyrOddCycleAny 1061 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 1061) (K := 78) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1061 78 (by decide) (by decide)) (by decide) chk_k78_1061p_all_ok c

private def chk_k78_1191m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 135 then (if Nat.gcd x₀ 1191 != 1 then true else directExactKChunk 1191 false x₀ 78) else true
private lemma chk_k78_1191m_s0 : allTree chk_k78_1191m 5 0 = true := by decide
private lemma chk_k78_1191m_s1 : allTree chk_k78_1191m 5 32 = true := by decide
private lemma chk_k78_1191m_s2 : allTree chk_k78_1191m 5 64 = true := by decide
private lemma chk_k78_1191m_s3 : allTree chk_k78_1191m 5 96 = true := by decide
private lemma chk_k78_1191m_all_ok : allTree chk_k78_1191m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k78_1191m_s0 chk_k78_1191m_s1
  have q_5_2 := allTree_succ_intro chk_k78_1191m_s2 chk_k78_1191m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k78_1191m_empty : SyrOddCycleAny 1191 (-1) 78 → False := fun c =>
  checkExactK4096_B_empty (a := 1191) (K := 78) (B := 135) (dOdd := 7) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1191 78 (by decide) (by decide)) (by decide) chk_k78_1191m_all_ok c

private def chk_k78_1325p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 60 then (if Nat.gcd x₀ 1325 != 1 then true else directExactKChunk 1325 true x₀ 78) else true
private lemma chk_k78_1325p_all_ok : allTree chk_k78_1325p 5 0 = true := by decide
private lemma exc_k78_1325p_empty : SyrOddCycleAny 1325 1 78 → False := fun c =>
  checkExactK4096_B_empty (a := 1325) (K := 78) (B := 60) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1325 78 (by decide) (by decide)) (by decide) chk_k78_1325p_all_ok c

private def chk_k78_1373m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 27 then (if Nat.gcd x₀ 1373 != 1 then true else directExactKChunk 1373 false x₀ 78) else true
private lemma chk_k78_1373m_all_ok : allTree chk_k78_1373m 4 0 = true := by decide
private lemma exc_k78_1373m_empty : SyrOddCycleAny 1373 (-1) 78 → False := fun c =>
  checkExactK4096_B_empty (a := 1373) (K := 78) (B := 27) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1373 78 (by decide) (by decide)) (by decide) chk_k78_1373m_all_ok c

private lemma unbounded_seventyEight_odd_step_95_to_1501_complete :
    ∀ a : ℕ, 95 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 78 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 111 ∧ b = 1
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k78_111p_empty c
  by_cases hhi1 : a = 113 ∧ b = 1
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k78_113p_empty c
  by_cases hhi2 : a = 115 ∧ b = 1
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k78_115p_empty c
  by_cases hhi3 : a = 135 ∧ b = 1
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k78_135p_empty c
  by_cases hhi4 : a = 145 ∧ b = (-1)
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k78_145m_empty c
  by_cases hhi5 : a = 157 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k78_157p_empty c
  by_cases hhi6 : a = 181 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k78_181p_empty c
  by_cases hhi7 : a = 205 ∧ b = 1
  · rcases hhi7 with ⟨rfl, rfl⟩; exact UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.twoHundredFive_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 78 (by decide) (by decide) c
  by_cases hhi8 : a = 247 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k78_247p_empty c
  by_cases hhi9 : a = 503 ∧ b = (-1)
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k78_503m_empty c
  by_cases hhi10 : a = 585 ∧ b = 1
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k78_585p_empty c
  by_cases hhi11 : a = 617 ∧ b = 1
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k78_617p_empty c
  by_cases hhi12 : a = 705 ∧ b = 1
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k78_705p_empty c
  by_cases hhi13 : a = 737 ∧ b = 1
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k78_737p_empty c
  by_cases hhi14 : a = 757 ∧ b = (-1)
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k78_757m_empty c
  by_cases hhi15 : a = 997 ∧ b = 1
  · rcases hhi15 with ⟨rfl, rfl⟩; exact exc_k78_997p_empty c
  by_cases hhi16 : a = 1015 ∧ b = (-1)
  · rcases hhi16 with ⟨rfl, rfl⟩; exact exc_k78_1015m_empty c
  by_cases hhi17 : a = 1061 ∧ b = 1
  · rcases hhi17 with ⟨rfl, rfl⟩; exact exc_k78_1061p_empty c
  by_cases hhi18 : a = 1191 ∧ b = (-1)
  · rcases hhi18 with ⟨rfl, rfl⟩; exact exc_k78_1191m_empty c
  by_cases hhi19 : a = 1325 ∧ b = 1
  · rcases hhi19 with ⟨rfl, rfl⟩; exact exc_k78_1325p_empty c
  by_cases hhi20 : a = 1373 ∧ b = (-1)
  · rcases hhi20 with ⟨rfl, rfl⟩; exact exc_k78_1373m_empty c
  have hpa : a ^ 78 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 78 ha_hi (by decide)
  let j := (a - 95) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 95 = a := by omega
  have hp := allTree_sound checkK78_hi 10 0 k78_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK78_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 78 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · exact False.elim (hhi15 ⟨h, rfl⟩)
      · exact False.elim (hhi17 ⟨h, rfl⟩)
      · exact False.elim (hhi19 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | hok
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · exact False.elim (hhi16 ⟨h, rfl⟩)
      · exact False.elim (hhi18 ⟨h, rfl⟩)
      · exact False.elim (hhi20 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 78` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyEight_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 78 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 93
  · exact unbounded_seventyEight_odd_step_3_to_93_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyEight_odd_step_95_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 79` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK79_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 89 then ((a == 21 || a == 73 || a == 79) || checkFixedKSignChunk a true 79 7) && checkFixedKSignChunk a false 79 7 else true

private lemma k79_lo_s0 : allTree checkK79_lo 4 0 = true := by decide
private lemma k79_lo_s1 : allTree checkK79_lo 4 16 = true := by decide
private lemma k79_lo_s2 : allTree checkK79_lo 4 32 = true := by decide
private lemma k79_lo_s3 : allTree checkK79_lo 4 48 = true := by decide
private lemma k79_lo_all_ok : allTree checkK79_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k79_lo_s0 k79_lo_s1
  have q_4_2 := allTree_succ_intro k79_lo_s2 k79_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private lemma unbounded_seventyNine_odd_step_3_to_89_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 89 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 79 → False := by
  have hpow : (89 : ℕ) ^ 79 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 21 ∧ b = 1
  · rcases hlo0 with ⟨rfl, rfl⟩; exact UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.high_bases_21_to_29_le_250_empty 21 (by decide) 1 (Or.inl rfl) |>.1 79 (by decide) (by decide) c
  by_cases hlo1 : a = 73 ∧ b = 1
  · rcases hlo1 with ⟨rfl, rfl⟩; exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.seventyThree_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 79 (by decide) (by decide) c
  by_cases hlo2 : a = 79 ∧ b = 1
  · rcases hlo2 with ⟨rfl, rfl⟩; exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.seventyNine_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 79 (by decide) (by decide) c
  have hpa : a ^ 79 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 79) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK79_lo 6 0 k79_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK79_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 79 7 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | hok
      · exact False.elim (hlo0 ⟨h, rfl⟩)
      · exact False.elim (hlo1 ⟨h, rfl⟩)
      · exact False.elim (hlo2 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd] using hp.2
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK79_hi (j : ℕ) : Bool :=
  let a := 2 * j + 91
  if a ≤ 1501 then ((a == 101 || a == 185 || a == 195 || a == 211 || a == 245 || a == 277 || a == 441 || a == 621 || a == 787 || a == 963 || a == 1015 || a == 1033) || checkFixedKSign4096Fast a true 79) && ((a == 95 || a == 141 || a == 171 || a == 339 || a == 345 || a == 397 || a == 445 || a == 469 || a == 535 || a == 559 || a == 801 || a == 1253) || checkFixedKSign4096Fast a false 79) else true

private lemma k79_hi_s0 : allTree checkK79_hi 5 0 = true := by decide
private lemma k79_hi_s1 : allTree checkK79_hi 5 32 = true := by decide
private lemma k79_hi_s2 : allTree checkK79_hi 5 64 = true := by decide
private lemma k79_hi_s3 : allTree checkK79_hi 5 96 = true := by decide
private lemma k79_hi_s4 : allTree checkK79_hi 5 128 = true := by decide
private lemma k79_hi_s5 : allTree checkK79_hi 5 160 = true := by decide
private lemma k79_hi_s6 : allTree checkK79_hi 5 192 = true := by decide
private lemma k79_hi_s7 : allTree checkK79_hi 5 224 = true := by decide
private lemma k79_hi_s8 : allTree checkK79_hi 5 256 = true := by decide
private lemma k79_hi_s9 : allTree checkK79_hi 5 288 = true := by decide
private lemma k79_hi_s10 : allTree checkK79_hi 5 320 = true := by decide
private lemma k79_hi_s11 : allTree checkK79_hi 5 352 = true := by decide
private lemma k79_hi_s12 : allTree checkK79_hi 5 384 = true := by decide
private lemma k79_hi_s13 : allTree checkK79_hi 5 416 = true := by decide
private lemma k79_hi_s14 : allTree checkK79_hi 5 448 = true := by decide
private lemma k79_hi_s15 : allTree checkK79_hi 5 480 = true := by decide
private lemma k79_hi_s16 : allTree checkK79_hi 5 512 = true := by decide
private lemma k79_hi_s17 : allTree checkK79_hi 5 544 = true := by decide
private lemma k79_hi_s18 : allTree checkK79_hi 5 576 = true := by decide
private lemma k79_hi_s19 : allTree checkK79_hi 5 608 = true := by decide
private lemma k79_hi_s20 : allTree checkK79_hi 5 640 = true := by decide
private lemma k79_hi_s21 : allTree checkK79_hi 5 672 = true := by decide
private lemma k79_hi_s22 : allTree checkK79_hi 5 704 = true := by decide
private lemma k79_hi_s23 : allTree checkK79_hi 5 736 = true := by decide
private lemma k79_hi_s24 : allTree checkK79_hi 5 768 = true := by decide
private lemma k79_hi_s25 : allTree checkK79_hi 5 800 = true := by decide
private lemma k79_hi_s26 : allTree checkK79_hi 5 832 = true := by decide
private lemma k79_hi_s27 : allTree checkK79_hi 5 864 = true := by decide
private lemma k79_hi_s28 : allTree checkK79_hi 5 896 = true := by decide
private lemma k79_hi_s29 : allTree checkK79_hi 5 928 = true := by decide
private lemma k79_hi_s30 : allTree checkK79_hi 5 960 = true := by decide
private lemma k79_hi_s31 : allTree checkK79_hi 5 992 = true := by decide
private lemma k79_hi_all_ok : allTree checkK79_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k79_hi_s0 k79_hi_s1
  have q_5_2 := allTree_succ_intro k79_hi_s2 k79_hi_s3
  have q_5_4 := allTree_succ_intro k79_hi_s4 k79_hi_s5
  have q_5_6 := allTree_succ_intro k79_hi_s6 k79_hi_s7
  have q_5_8 := allTree_succ_intro k79_hi_s8 k79_hi_s9
  have q_5_10 := allTree_succ_intro k79_hi_s10 k79_hi_s11
  have q_5_12 := allTree_succ_intro k79_hi_s12 k79_hi_s13
  have q_5_14 := allTree_succ_intro k79_hi_s14 k79_hi_s15
  have q_5_16 := allTree_succ_intro k79_hi_s16 k79_hi_s17
  have q_5_18 := allTree_succ_intro k79_hi_s18 k79_hi_s19
  have q_5_20 := allTree_succ_intro k79_hi_s20 k79_hi_s21
  have q_5_22 := allTree_succ_intro k79_hi_s22 k79_hi_s23
  have q_5_24 := allTree_succ_intro k79_hi_s24 k79_hi_s25
  have q_5_26 := allTree_succ_intro k79_hi_s26 k79_hi_s27
  have q_5_28 := allTree_succ_intro k79_hi_s28 k79_hi_s29
  have q_5_30 := allTree_succ_intro k79_hi_s30 k79_hi_s31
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

private def chk_k79_95m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 65 then (if Nat.gcd x₀ 95 != 1 then true else directExactKChunk 95 false x₀ 79) else true
private lemma chk_k79_95m_s0 : allTree chk_k79_95m 5 0 = true := by decide
private lemma chk_k79_95m_s1 : allTree chk_k79_95m 5 32 = true := by decide
private lemma chk_k79_95m_all_ok : allTree chk_k79_95m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k79_95m_s0 chk_k79_95m_s1
  exact q_5_0
private lemma exc_k79_95m_empty : SyrOddCycleAny 95 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 95) (K := 79) (B := 65) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 95 79 (by decide) (by decide)) (by decide) chk_k79_95m_all_ok c

private def chk_k79_141m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 33 then (if Nat.gcd x₀ 141 != 1 then true else directExactKChunk 141 false x₀ 79) else true
private lemma chk_k79_141m_all_ok : allTree chk_k79_141m 5 0 = true := by decide
private lemma exc_k79_141m_empty : SyrOddCycleAny 141 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 141) (K := 79) (B := 33) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 141 79 (by decide) (by decide)) (by decide) chk_k79_141m_all_ok c

private def chk_k79_171m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 65 then (if Nat.gcd x₀ 171 != 1 then true else directExactKChunk 171 false x₀ 79) else true
private lemma chk_k79_171m_s0 : allTree chk_k79_171m 5 0 = true := by decide
private lemma chk_k79_171m_s1 : allTree chk_k79_171m 5 32 = true := by decide
private lemma chk_k79_171m_all_ok : allTree chk_k79_171m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k79_171m_s0 chk_k79_171m_s1
  exact q_5_0
private lemma exc_k79_171m_empty : SyrOddCycleAny 171 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 171) (K := 79) (B := 65) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 171 79 (by decide) (by decide)) (by decide) chk_k79_171m_all_ok c

private def chk_k79_185p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 185 != 1 then true else directExactKChunk 185 true x₀ 79) else true
private lemma chk_k79_185p_all_ok : allTree chk_k79_185p 4 0 = true := by decide
private lemma exc_k79_185p_empty : SyrOddCycleAny 185 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 185) (K := 79) (B := 30) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 185 79 (by decide) (by decide)) (by decide) chk_k79_185p_all_ok c

private def chk_k79_195p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 28 then (if Nat.gcd x₀ 195 != 1 then true else directExactKChunk 195 true x₀ 79) else true
private lemma chk_k79_195p_all_ok : allTree chk_k79_195p 4 0 = true := by decide
private lemma exc_k79_195p_empty : SyrOddCycleAny 195 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 195) (K := 79) (B := 28) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 195 79 (by decide) (by decide)) (by decide) chk_k79_195p_all_ok c

private def chk_k79_211p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 211 != 1 then true else directExactKChunk 211 true x₀ 79) else true
private lemma chk_k79_211p_all_ok : allTree chk_k79_211p 4 0 = true := by decide
private lemma exc_k79_211p_empty : SyrOddCycleAny 211 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 211) (K := 79) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 211 79 (by decide) (by decide)) (by decide) chk_k79_211p_all_ok c

private def chk_k79_245p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 84 then (if Nat.gcd x₀ 245 != 1 then true else directExactKChunk 245 true x₀ 79) else true
private lemma chk_k79_245p_s0 : allTree chk_k79_245p 5 0 = true := by decide
private lemma chk_k79_245p_s1 : allTree chk_k79_245p 5 32 = true := by decide
private lemma chk_k79_245p_all_ok : allTree chk_k79_245p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k79_245p_s0 chk_k79_245p_s1
  exact q_5_0
private lemma exc_k79_245p_empty : SyrOddCycleAny 245 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 245) (K := 79) (B := 84) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 245 79 (by decide) (by decide)) (by decide) chk_k79_245p_all_ok c

private def chk_k79_277p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 29 then (if Nat.gcd x₀ 277 != 1 then true else directExactKChunk 277 true x₀ 79) else true
private lemma chk_k79_277p_all_ok : allTree chk_k79_277p 4 0 = true := by decide
private lemma exc_k79_277p_empty : SyrOddCycleAny 277 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 277) (K := 79) (B := 29) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 277 79 (by decide) (by decide)) (by decide) chk_k79_277p_all_ok c

private def chk_k79_339m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 55 then (if Nat.gcd x₀ 339 != 1 then true else directExactKChunk 339 false x₀ 79) else true
private lemma chk_k79_339m_all_ok : allTree chk_k79_339m 5 0 = true := by decide
private lemma exc_k79_339m_empty : SyrOddCycleAny 339 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 339) (K := 79) (B := 55) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 339 79 (by decide) (by decide)) (by decide) chk_k79_339m_all_ok c

private def chk_k79_345m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 58 then (if Nat.gcd x₀ 345 != 1 then true else directExactKChunk 345 false x₀ 79) else true
private lemma chk_k79_345m_all_ok : allTree chk_k79_345m 5 0 = true := by decide
private lemma exc_k79_345m_empty : SyrOddCycleAny 345 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 345) (K := 79) (B := 58) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 345 79 (by decide) (by decide)) (by decide) chk_k79_345m_all_ok c

private def chk_k79_397m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 44 then (if Nat.gcd x₀ 397 != 1 then true else directExactKChunk 397 false x₀ 79) else true
private lemma chk_k79_397m_all_ok : allTree chk_k79_397m 5 0 = true := by decide
private lemma exc_k79_397m_empty : SyrOddCycleAny 397 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 397) (K := 79) (B := 44) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 397 79 (by decide) (by decide)) (by decide) chk_k79_397m_all_ok c

private def chk_k79_441p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 441 != 1 then true else directExactKChunk 441 true x₀ 79) else true
private lemma chk_k79_441p_all_ok : allTree chk_k79_441p 4 0 = true := by decide
private lemma exc_k79_441p_empty : SyrOddCycleAny 441 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 441) (K := 79) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 441 79 (by decide) (by decide)) (by decide) chk_k79_441p_all_ok c

private def chk_k79_445m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 445 != 1 then true else directExactKChunk 445 false x₀ 79) else true
private lemma chk_k79_445m_all_ok : allTree chk_k79_445m 4 0 = true := by decide
private lemma exc_k79_445m_empty : SyrOddCycleAny 445 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 445) (K := 79) (B := 17) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 445 79 (by decide) (by decide)) (by decide) chk_k79_445m_all_ok c

private def chk_k79_469m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 117 then (if Nat.gcd x₀ 469 != 1 then true else directExactKChunk 469 false x₀ 79) else true
private lemma chk_k79_469m_s0 : allTree chk_k79_469m 5 0 = true := by decide
private lemma chk_k79_469m_s1 : allTree chk_k79_469m 5 32 = true := by decide
private lemma chk_k79_469m_all_ok : allTree chk_k79_469m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k79_469m_s0 chk_k79_469m_s1
  exact q_5_0
private lemma exc_k79_469m_empty : SyrOddCycleAny 469 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 469) (K := 79) (B := 117) (dOdd := 6) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 469 79 (by decide) (by decide)) (by decide) chk_k79_469m_all_ok c

private def chk_k79_535m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 26 then (if Nat.gcd x₀ 535 != 1 then true else directExactKChunk 535 false x₀ 79) else true
private lemma chk_k79_535m_all_ok : allTree chk_k79_535m 4 0 = true := by decide
private lemma exc_k79_535m_empty : SyrOddCycleAny 535 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 535) (K := 79) (B := 26) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 535 79 (by decide) (by decide)) (by decide) chk_k79_535m_all_ok c

private def chk_k79_559m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 22 then (if Nat.gcd x₀ 559 != 1 then true else directExactKChunk 559 false x₀ 79) else true
private lemma chk_k79_559m_all_ok : allTree chk_k79_559m 4 0 = true := by decide
private lemma exc_k79_559m_empty : SyrOddCycleAny 559 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 559) (K := 79) (B := 22) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 559 79 (by decide) (by decide)) (by decide) chk_k79_559m_all_ok c

private def chk_k79_621p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 74 then (if Nat.gcd x₀ 621 != 1 then true else directExactKChunk 621 true x₀ 79) else true
private lemma chk_k79_621p_s0 : allTree chk_k79_621p 5 0 = true := by decide
private lemma chk_k79_621p_s1 : allTree chk_k79_621p 5 32 = true := by decide
private lemma chk_k79_621p_all_ok : allTree chk_k79_621p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k79_621p_s0 chk_k79_621p_s1
  exact q_5_0
private lemma exc_k79_621p_empty : SyrOddCycleAny 621 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 621) (K := 79) (B := 74) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 621 79 (by decide) (by decide)) (by decide) chk_k79_621p_all_ok c

private def chk_k79_787p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 55 then (if Nat.gcd x₀ 787 != 1 then true else directExactKChunk 787 true x₀ 79) else true
private lemma chk_k79_787p_all_ok : allTree chk_k79_787p 5 0 = true := by decide
private lemma exc_k79_787p_empty : SyrOddCycleAny 787 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 787) (K := 79) (B := 55) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 787 79 (by decide) (by decide)) (by decide) chk_k79_787p_all_ok c

private def chk_k79_801m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 21 then (if Nat.gcd x₀ 801 != 1 then true else directExactKChunk 801 false x₀ 79) else true
private lemma chk_k79_801m_all_ok : allTree chk_k79_801m 4 0 = true := by decide
private lemma exc_k79_801m_empty : SyrOddCycleAny 801 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 801) (K := 79) (B := 21) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 801 79 (by decide) (by decide)) (by decide) chk_k79_801m_all_ok c

private def chk_k79_963p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 3591 then checkTrunc720 963 true 79 x₀ else true
private lemma chk_k79_963p_s0 : allTree chk_k79_963p 6 0 = true := by decide
private lemma chk_k79_963p_s1 : allTree chk_k79_963p 6 64 = true := by decide
private lemma chk_k79_963p_s2 : allTree chk_k79_963p 6 128 = true := by decide
private lemma chk_k79_963p_s3 : allTree chk_k79_963p 6 192 = true := by decide
private lemma chk_k79_963p_s4 : allTree chk_k79_963p 6 256 = true := by decide
private lemma chk_k79_963p_s5 : allTree chk_k79_963p 6 320 = true := by decide
private lemma chk_k79_963p_s6 : allTree chk_k79_963p 6 384 = true := by decide
private lemma chk_k79_963p_s7 : allTree chk_k79_963p 6 448 = true := by decide
private lemma chk_k79_963p_s8 : allTree chk_k79_963p 6 512 = true := by decide
private lemma chk_k79_963p_s9 : allTree chk_k79_963p 6 576 = true := by decide
private lemma chk_k79_963p_s10 : allTree chk_k79_963p 6 640 = true := by decide
private lemma chk_k79_963p_s11 : allTree chk_k79_963p 6 704 = true := by decide
private lemma chk_k79_963p_s12 : allTree chk_k79_963p 6 768 = true := by decide
private lemma chk_k79_963p_s13 : allTree chk_k79_963p 6 832 = true := by decide
private lemma chk_k79_963p_s14 : allTree chk_k79_963p 6 896 = true := by decide
private lemma chk_k79_963p_s15 : allTree chk_k79_963p 6 960 = true := by decide
private lemma chk_k79_963p_s16 : allTree chk_k79_963p 6 1024 = true := by decide
private lemma chk_k79_963p_s17 : allTree chk_k79_963p 6 1088 = true := by decide
private lemma chk_k79_963p_s18 : allTree chk_k79_963p 6 1152 = true := by decide
private lemma chk_k79_963p_s19 : allTree chk_k79_963p 6 1216 = true := by decide
private lemma chk_k79_963p_s20 : allTree chk_k79_963p 6 1280 = true := by decide
private lemma chk_k79_963p_s21 : allTree chk_k79_963p 6 1344 = true := by decide
private lemma chk_k79_963p_s22 : allTree chk_k79_963p 6 1408 = true := by decide
private lemma chk_k79_963p_s23 : allTree chk_k79_963p 6 1472 = true := by decide
private lemma chk_k79_963p_s24 : allTree chk_k79_963p 6 1536 = true := by decide
private lemma chk_k79_963p_s25 : allTree chk_k79_963p 6 1600 = true := by decide
private lemma chk_k79_963p_s26 : allTree chk_k79_963p 6 1664 = true := by decide
private lemma chk_k79_963p_s27 : allTree chk_k79_963p 6 1728 = true := by decide
private lemma chk_k79_963p_s28 : allTree chk_k79_963p 6 1792 = true := by decide
private lemma chk_k79_963p_s29 : allTree chk_k79_963p 6 1856 = true := by decide
private lemma chk_k79_963p_s30 : allTree chk_k79_963p 6 1920 = true := by decide
private lemma chk_k79_963p_s31 : allTree chk_k79_963p 6 1984 = true := by decide
private lemma chk_k79_963p_all_ok : allTree chk_k79_963p 11 0 = true := by
  have q_6_0 := allTree_succ_intro chk_k79_963p_s0 chk_k79_963p_s1
  have q_6_2 := allTree_succ_intro chk_k79_963p_s2 chk_k79_963p_s3
  have q_6_4 := allTree_succ_intro chk_k79_963p_s4 chk_k79_963p_s5
  have q_6_6 := allTree_succ_intro chk_k79_963p_s6 chk_k79_963p_s7
  have q_6_8 := allTree_succ_intro chk_k79_963p_s8 chk_k79_963p_s9
  have q_6_10 := allTree_succ_intro chk_k79_963p_s10 chk_k79_963p_s11
  have q_6_12 := allTree_succ_intro chk_k79_963p_s12 chk_k79_963p_s13
  have q_6_14 := allTree_succ_intro chk_k79_963p_s14 chk_k79_963p_s15
  have q_6_16 := allTree_succ_intro chk_k79_963p_s16 chk_k79_963p_s17
  have q_6_18 := allTree_succ_intro chk_k79_963p_s18 chk_k79_963p_s19
  have q_6_20 := allTree_succ_intro chk_k79_963p_s20 chk_k79_963p_s21
  have q_6_22 := allTree_succ_intro chk_k79_963p_s22 chk_k79_963p_s23
  have q_6_24 := allTree_succ_intro chk_k79_963p_s24 chk_k79_963p_s25
  have q_6_26 := allTree_succ_intro chk_k79_963p_s26 chk_k79_963p_s27
  have q_6_28 := allTree_succ_intro chk_k79_963p_s28 chk_k79_963p_s29
  have q_6_30 := allTree_succ_intro chk_k79_963p_s30 chk_k79_963p_s31
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_7_8 := allTree_succ_intro q_6_16 q_6_18
  have q_7_10 := allTree_succ_intro q_6_20 q_6_22
  have q_7_12 := allTree_succ_intro q_6_24 q_6_26
  have q_7_14 := allTree_succ_intro q_6_28 q_6_30
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_8_4 := allTree_succ_intro q_7_8 q_7_10
  have q_8_6 := allTree_succ_intro q_7_12 q_7_14
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  have q_9_2 := allTree_succ_intro q_8_4 q_8_6
  have q_10_0 := allTree_succ_intro q_9_0 q_9_2
  exact q_10_0
private lemma exc_k79_963p_empty : SyrOddCycleAny 963 1 79 → False := fun c =>
  checkTrunc720_4096_B_empty (a := 963) (K := 79) (B := 3591) (dOdd := 11) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 963 79 (by decide) (by decide)) (by decide) chk_k79_963p_all_ok c

private def chk_k79_1015p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 1015 != 1 then true else directExactKChunk 1015 true x₀ 79) else true
private lemma chk_k79_1015p_all_ok : allTree chk_k79_1015p 4 0 = true := by decide
private lemma exc_k79_1015p_empty : SyrOddCycleAny 1015 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 1015) (K := 79) (B := 19) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1015 79 (by decide) (by decide)) (by decide) chk_k79_1015p_all_ok c

private def chk_k79_1033p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 42 then (if Nat.gcd x₀ 1033 != 1 then true else directExactKChunk 1033 true x₀ 79) else true
private lemma chk_k79_1033p_all_ok : allTree chk_k79_1033p 5 0 = true := by decide
private lemma exc_k79_1033p_empty : SyrOddCycleAny 1033 1 79 → False := fun c =>
  checkExactK4096_B_empty (a := 1033) (K := 79) (B := 42) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1033 79 (by decide) (by decide)) (by decide) chk_k79_1033p_all_ok c

private def chk_k79_1253m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 37 then (if Nat.gcd x₀ 1253 != 1 then true else directExactKChunk 1253 false x₀ 79) else true
private lemma chk_k79_1253m_all_ok : allTree chk_k79_1253m 5 0 = true := by decide
private lemma exc_k79_1253m_empty : SyrOddCycleAny 1253 (-1) 79 → False := fun c =>
  checkExactK4096_B_empty (a := 1253) (K := 79) (B := 37) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1253 79 (by decide) (by decide)) (by decide) chk_k79_1253m_all_ok c

private lemma unbounded_seventyNine_odd_step_91_to_1501_complete :
    ∀ a : ℕ, 91 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 79 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 95 ∧ b = (-1)
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k79_95m_empty c
  by_cases hhi1 : a = 101 ∧ b = 1
  · rcases hhi1 with ⟨rfl, rfl⟩; exact UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.oneHundredOne_x_pm_one_le_250_empty 1 (Or.inl rfl) |>.1 79 (by decide) (by decide) c
  by_cases hhi2 : a = 141 ∧ b = (-1)
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k79_141m_empty c
  by_cases hhi3 : a = 171 ∧ b = (-1)
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k79_171m_empty c
  by_cases hhi4 : a = 185 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k79_185p_empty c
  by_cases hhi5 : a = 195 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k79_195p_empty c
  by_cases hhi6 : a = 211 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k79_211p_empty c
  by_cases hhi7 : a = 245 ∧ b = 1
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k79_245p_empty c
  by_cases hhi8 : a = 277 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k79_277p_empty c
  by_cases hhi9 : a = 339 ∧ b = (-1)
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k79_339m_empty c
  by_cases hhi10 : a = 345 ∧ b = (-1)
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k79_345m_empty c
  by_cases hhi11 : a = 397 ∧ b = (-1)
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k79_397m_empty c
  by_cases hhi12 : a = 441 ∧ b = 1
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k79_441p_empty c
  by_cases hhi13 : a = 445 ∧ b = (-1)
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k79_445m_empty c
  by_cases hhi14 : a = 469 ∧ b = (-1)
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k79_469m_empty c
  by_cases hhi15 : a = 535 ∧ b = (-1)
  · rcases hhi15 with ⟨rfl, rfl⟩; exact exc_k79_535m_empty c
  by_cases hhi16 : a = 559 ∧ b = (-1)
  · rcases hhi16 with ⟨rfl, rfl⟩; exact exc_k79_559m_empty c
  by_cases hhi17 : a = 621 ∧ b = 1
  · rcases hhi17 with ⟨rfl, rfl⟩; exact exc_k79_621p_empty c
  by_cases hhi18 : a = 787 ∧ b = 1
  · rcases hhi18 with ⟨rfl, rfl⟩; exact exc_k79_787p_empty c
  by_cases hhi19 : a = 801 ∧ b = (-1)
  · rcases hhi19 with ⟨rfl, rfl⟩; exact exc_k79_801m_empty c
  by_cases hhi20 : a = 963 ∧ b = 1
  · rcases hhi20 with ⟨rfl, rfl⟩; exact exc_k79_963p_empty c
  by_cases hhi21 : a = 1015 ∧ b = 1
  · rcases hhi21 with ⟨rfl, rfl⟩; exact exc_k79_1015p_empty c
  by_cases hhi22 : a = 1033 ∧ b = 1
  · rcases hhi22 with ⟨rfl, rfl⟩; exact exc_k79_1033p_empty c
  by_cases hhi23 : a = 1253 ∧ b = (-1)
  · rcases hhi23 with ⟨rfl, rfl⟩; exact exc_k79_1253m_empty c
  have hpa : a ^ 79 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 79 ha_hi (by decide)
  let j := (a - 91) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 91 = a := by omega
  have hp := allTree_sound checkK79_hi 10 0 k79_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK79_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 79 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi17 ⟨h, rfl⟩)
      · exact False.elim (hhi18 ⟨h, rfl⟩)
      · exact False.elim (hhi20 ⟨h, rfl⟩)
      · exact False.elim (hhi21 ⟨h, rfl⟩)
      · exact False.elim (hhi22 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · exact False.elim (hhi15 ⟨h, rfl⟩)
      · exact False.elim (hhi16 ⟨h, rfl⟩)
      · exact False.elim (hhi19 ⟨h, rfl⟩)
      · exact False.elim (hhi23 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 79` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_seventyNine_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 79 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 89
  · exact unbounded_seventyNine_odd_step_3_to_89_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_seventyNine_odd_step_91_to_1501_complete a (by omega) ha1501 ha_odd b hb c

/-! ### Unbounded `C.K = 80` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT) -/

private def checkK80_lo (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 83 then ((a == 17) || checkFixedKSignChunk a true 80 7) && ((a == 83) || checkFixedKSignChunk a false 80 7) else true

private lemma k80_lo_s0 : allTree checkK80_lo 4 0 = true := by decide
private lemma k80_lo_s1 : allTree checkK80_lo 4 16 = true := by decide
private lemma k80_lo_s2 : allTree checkK80_lo 4 32 = true := by decide
private lemma k80_lo_s3 : allTree checkK80_lo 4 48 = true := by decide
private lemma k80_lo_all_ok : allTree checkK80_lo 6 0 = true := by
  have q_4_0 := allTree_succ_intro k80_lo_s0 k80_lo_s1
  have q_4_2 := allTree_succ_intro k80_lo_s2 k80_lo_s3
  have q_5_0 := allTree_succ_intro q_4_0 q_4_2
  exact q_5_0

private lemma unbounded_eighty_odd_step_3_to_83_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 83 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 80 → False := by
  have hpow : (83 : ℕ) ^ 80 < (2 ^ 256) ^ 2 := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hlo0 : a = 17 ∧ b = 1
  · rcases hlo0 with ⟨rfl, rfl⟩; exact UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT.unbounded_eighty_odd_step_5_to_31_complete 17 (by decide) (by decide) (by decide) 1 (Or.inl rfl) c
  by_cases hlo1 : a = 83 ∧ b = (-1)
  · rcases hlo1 with ⟨rfl, rfl⟩; exact UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.eightyThree_x_pm_one_le_250_empty (-1) (Or.inr rfl) |>.1 80 (by decide) (by decide) c
  have hpa : a ^ 80 < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi 80) hpow
  let j := (a - 3) / 2
  have hj : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK80_lo 6 0 k80_lo_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK80_lo] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSignChunk a (decide (b = 1)) 80 7 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hpf
      rcases hpf with h | hok
      · exact False.elim (hlo0 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq] at hpf
      rcases hpf with h | hok
      · exact False.elim (hlo1 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSignChunk_sound (by omega) hb (by decide) (by decide) hpa hchk c

private def checkK80_hi (j : ℕ) : Bool :=
  let a := 2 * j + 85
  if a ≤ 1501 then ((a == 97 || a == 147 || a == 181 || a == 189 || a == 219 || a == 243 || a == 265 || a == 289 || a == 573 || a == 583 || a == 907 || a == 939 || a == 1107 || a == 1239) || checkFixedKSign4096Fast a true 80) && ((a == 89 || a == 159 || a == 221 || a == 521 || a == 647 || a == 839 || a == 1051 || a == 1411) || checkFixedKSign4096Fast a false 80) else true

private lemma k80_hi_s0 : allTree checkK80_hi 5 0 = true := by decide
private lemma k80_hi_s1 : allTree checkK80_hi 5 32 = true := by decide
private lemma k80_hi_s2 : allTree checkK80_hi 5 64 = true := by decide
private lemma k80_hi_s3 : allTree checkK80_hi 5 96 = true := by decide
private lemma k80_hi_s4 : allTree checkK80_hi 5 128 = true := by decide
private lemma k80_hi_s5 : allTree checkK80_hi 5 160 = true := by decide
private lemma k80_hi_s6 : allTree checkK80_hi 5 192 = true := by decide
private lemma k80_hi_s7 : allTree checkK80_hi 5 224 = true := by decide
private lemma k80_hi_s8 : allTree checkK80_hi 5 256 = true := by decide
private lemma k80_hi_s9 : allTree checkK80_hi 5 288 = true := by decide
private lemma k80_hi_s10 : allTree checkK80_hi 5 320 = true := by decide
private lemma k80_hi_s11 : allTree checkK80_hi 5 352 = true := by decide
private lemma k80_hi_s12 : allTree checkK80_hi 5 384 = true := by decide
private lemma k80_hi_s13 : allTree checkK80_hi 5 416 = true := by decide
private lemma k80_hi_s14 : allTree checkK80_hi 5 448 = true := by decide
private lemma k80_hi_s15 : allTree checkK80_hi 5 480 = true := by decide
private lemma k80_hi_s16 : allTree checkK80_hi 5 512 = true := by decide
private lemma k80_hi_s17 : allTree checkK80_hi 5 544 = true := by decide
private lemma k80_hi_s18 : allTree checkK80_hi 5 576 = true := by decide
private lemma k80_hi_s19 : allTree checkK80_hi 5 608 = true := by decide
private lemma k80_hi_s20 : allTree checkK80_hi 5 640 = true := by decide
private lemma k80_hi_s21 : allTree checkK80_hi 5 672 = true := by decide
private lemma k80_hi_s22 : allTree checkK80_hi 5 704 = true := by decide
private lemma k80_hi_s23 : allTree checkK80_hi 5 736 = true := by decide
private lemma k80_hi_s24 : allTree checkK80_hi 5 768 = true := by decide
private lemma k80_hi_s25 : allTree checkK80_hi 5 800 = true := by decide
private lemma k80_hi_s26 : allTree checkK80_hi 5 832 = true := by decide
private lemma k80_hi_s27 : allTree checkK80_hi 5 864 = true := by decide
private lemma k80_hi_s28 : allTree checkK80_hi 5 896 = true := by decide
private lemma k80_hi_s29 : allTree checkK80_hi 5 928 = true := by decide
private lemma k80_hi_s30 : allTree checkK80_hi 5 960 = true := by decide
private lemma k80_hi_s31 : allTree checkK80_hi 5 992 = true := by decide
private lemma k80_hi_all_ok : allTree checkK80_hi 10 0 = true := by
  have q_5_0 := allTree_succ_intro k80_hi_s0 k80_hi_s1
  have q_5_2 := allTree_succ_intro k80_hi_s2 k80_hi_s3
  have q_5_4 := allTree_succ_intro k80_hi_s4 k80_hi_s5
  have q_5_6 := allTree_succ_intro k80_hi_s6 k80_hi_s7
  have q_5_8 := allTree_succ_intro k80_hi_s8 k80_hi_s9
  have q_5_10 := allTree_succ_intro k80_hi_s10 k80_hi_s11
  have q_5_12 := allTree_succ_intro k80_hi_s12 k80_hi_s13
  have q_5_14 := allTree_succ_intro k80_hi_s14 k80_hi_s15
  have q_5_16 := allTree_succ_intro k80_hi_s16 k80_hi_s17
  have q_5_18 := allTree_succ_intro k80_hi_s18 k80_hi_s19
  have q_5_20 := allTree_succ_intro k80_hi_s20 k80_hi_s21
  have q_5_22 := allTree_succ_intro k80_hi_s22 k80_hi_s23
  have q_5_24 := allTree_succ_intro k80_hi_s24 k80_hi_s25
  have q_5_26 := allTree_succ_intro k80_hi_s26 k80_hi_s27
  have q_5_28 := allTree_succ_intro k80_hi_s28 k80_hi_s29
  have q_5_30 := allTree_succ_intro k80_hi_s30 k80_hi_s31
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

private def chk_k80_89m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 23 then (if Nat.gcd x₀ 89 != 1 then true else directExactKChunk 89 false x₀ 80) else true
private lemma chk_k80_89m_all_ok : allTree chk_k80_89m 4 0 = true := by decide
private lemma exc_k80_89m_empty : SyrOddCycleAny 89 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 89) (K := 80) (B := 23) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 89 80 (by decide) (by decide)) (by decide) chk_k80_89m_all_ok c

private def chk_k80_97p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 171 then (if Nat.gcd x₀ 97 != 1 then true else directExactKChunk 97 true x₀ 80) else true
private lemma chk_k80_97p_s0 : allTree chk_k80_97p 5 0 = true := by decide
private lemma chk_k80_97p_s1 : allTree chk_k80_97p 5 32 = true := by decide
private lemma chk_k80_97p_s2 : allTree chk_k80_97p 5 64 = true := by decide
private lemma chk_k80_97p_s3 : allTree chk_k80_97p 5 96 = true := by decide
private lemma chk_k80_97p_all_ok : allTree chk_k80_97p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k80_97p_s0 chk_k80_97p_s1
  have q_5_2 := allTree_succ_intro chk_k80_97p_s2 chk_k80_97p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma exc_k80_97p_empty : SyrOddCycleAny 97 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 97) (K := 80) (B := 171) (dOdd := 7) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 97 80 (by decide) (by decide)) (by decide) chk_k80_97p_all_ok c

private def chk_k80_147p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 147 != 1 then true else directExactKChunk 147 true x₀ 80) else true
private lemma chk_k80_147p_all_ok : allTree chk_k80_147p 4 0 = true := by decide
private lemma exc_k80_147p_empty : SyrOddCycleAny 147 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 147) (K := 80) (B := 30) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 147 80 (by decide) (by decide)) (by decide) chk_k80_147p_all_ok c

private def chk_k80_159m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 24 then (if Nat.gcd x₀ 159 != 1 then true else directExactKChunk 159 false x₀ 80) else true
private lemma chk_k80_159m_all_ok : allTree chk_k80_159m 4 0 = true := by decide
private lemma exc_k80_159m_empty : SyrOddCycleAny 159 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 159) (K := 80) (B := 24) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 159 80 (by decide) (by decide)) (by decide) chk_k80_159m_all_ok c

private def chk_k80_181p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then (if Nat.gcd x₀ 181 != 1 then true else directExactKChunk 181 true x₀ 80) else true
private lemma chk_k80_181p_all_ok : allTree chk_k80_181p 5 0 = true := by decide
private lemma exc_k80_181p_empty : SyrOddCycleAny 181 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 181) (K := 80) (B := 52) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 181 80 (by decide) (by decide)) (by decide) chk_k80_181p_all_ok c

private def chk_k80_189p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 189 != 1 then true else directExactKChunk 189 true x₀ 80) else true
private lemma chk_k80_189p_all_ok : allTree chk_k80_189p 4 0 = true := by decide
private lemma exc_k80_189p_empty : SyrOddCycleAny 189 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 189) (K := 80) (B := 30) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 189 80 (by decide) (by decide)) (by decide) chk_k80_189p_all_ok c

private def chk_k80_219p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 31 then (if Nat.gcd x₀ 219 != 1 then true else directExactKChunk 219 true x₀ 80) else true
private lemma chk_k80_219p_all_ok : allTree chk_k80_219p 4 0 = true := by decide
private lemma exc_k80_219p_empty : SyrOddCycleAny 219 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 219) (K := 80) (B := 31) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 219 80 (by decide) (by decide)) (by decide) chk_k80_219p_all_ok c

private def chk_k80_221m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 221 != 1 then true else directExactKChunk 221 false x₀ 80) else true
private lemma chk_k80_221m_all_ok : allTree chk_k80_221m 4 0 = true := by decide
private lemma exc_k80_221m_empty : SyrOddCycleAny 221 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 221) (K := 80) (B := 17) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 221 80 (by decide) (by decide)) (by decide) chk_k80_221m_all_ok c

private def chk_k80_243p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 32 then (if Nat.gcd x₀ 243 != 1 then true else directExactKChunk 243 true x₀ 80) else true
private lemma chk_k80_243p_all_ok : allTree chk_k80_243p 4 0 = true := by decide
private lemma exc_k80_243p_empty : SyrOddCycleAny 243 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 243) (K := 80) (B := 32) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 243 80 (by decide) (by decide)) (by decide) chk_k80_243p_all_ok c

private def chk_k80_265p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 36 then (if Nat.gcd x₀ 265 != 1 then true else directExactKChunk 265 true x₀ 80) else true
private lemma chk_k80_265p_all_ok : allTree chk_k80_265p 5 0 = true := by decide
private lemma exc_k80_265p_empty : SyrOddCycleAny 265 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 265) (K := 80) (B := 36) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 265 80 (by decide) (by decide)) (by decide) chk_k80_265p_all_ok c

private def chk_k80_289p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 68 then (if Nat.gcd x₀ 289 != 1 then true else directExactKChunk 289 true x₀ 80) else true
private lemma chk_k80_289p_s0 : allTree chk_k80_289p 5 0 = true := by decide
private lemma chk_k80_289p_s1 : allTree chk_k80_289p 5 32 = true := by decide
private lemma chk_k80_289p_all_ok : allTree chk_k80_289p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k80_289p_s0 chk_k80_289p_s1
  exact q_5_0
private lemma exc_k80_289p_empty : SyrOddCycleAny 289 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 289) (K := 80) (B := 68) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 289 80 (by decide) (by decide)) (by decide) chk_k80_289p_all_ok c

private def chk_k80_521m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then (if Nat.gcd x₀ 521 != 1 then true else directExactKChunk 521 false x₀ 80) else true
private lemma chk_k80_521m_all_ok : allTree chk_k80_521m 4 0 = true := by decide
private lemma exc_k80_521m_empty : SyrOddCycleAny 521 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 521) (K := 80) (B := 20) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 521 80 (by decide) (by decide)) (by decide) chk_k80_521m_all_ok c

private def chk_k80_573p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 24 then (if Nat.gcd x₀ 573 != 1 then true else directExactKChunk 573 true x₀ 80) else true
private lemma chk_k80_573p_all_ok : allTree chk_k80_573p 4 0 = true := by decide
private lemma exc_k80_573p_empty : SyrOddCycleAny 573 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 573) (K := 80) (B := 24) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 573 80 (by decide) (by decide)) (by decide) chk_k80_573p_all_ok c

private def chk_k80_583p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 17 then (if Nat.gcd x₀ 583 != 1 then true else directExactKChunk 583 true x₀ 80) else true
private lemma chk_k80_583p_all_ok : allTree chk_k80_583p 4 0 = true := by decide
private lemma exc_k80_583p_empty : SyrOddCycleAny 583 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 583) (K := 80) (B := 17) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 583 80 (by decide) (by decide)) (by decide) chk_k80_583p_all_ok c

private def chk_k80_647m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 19 then (if Nat.gcd x₀ 647 != 1 then true else directExactKChunk 647 false x₀ 80) else true
private lemma chk_k80_647m_all_ok : allTree chk_k80_647m 4 0 = true := by decide
private lemma exc_k80_647m_empty : SyrOddCycleAny 647 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 647) (K := 80) (B := 19) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 647 80 (by decide) (by decide)) (by decide) chk_k80_647m_all_ok c

private def chk_k80_839m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 64 then (if Nat.gcd x₀ 839 != 1 then true else directExactKChunk 839 false x₀ 80) else true
private lemma chk_k80_839m_all_ok : allTree chk_k80_839m 5 0 = true := by decide
private lemma exc_k80_839m_empty : SyrOddCycleAny 839 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 839) (K := 80) (B := 64) (dOdd := 5) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 839 80 (by decide) (by decide)) (by decide) chk_k80_839m_all_ok c

private def chk_k80_907p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 39 then (if Nat.gcd x₀ 907 != 1 then true else directExactKChunk 907 true x₀ 80) else true
private lemma chk_k80_907p_all_ok : allTree chk_k80_907p 5 0 = true := by decide
private lemma exc_k80_907p_empty : SyrOddCycleAny 907 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 907) (K := 80) (B := 39) (dOdd := 5) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 907 80 (by decide) (by decide)) (by decide) chk_k80_907p_all_ok c

private def chk_k80_939p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 83 then (if Nat.gcd x₀ 939 != 1 then true else directExactKChunk 939 true x₀ 80) else true
private lemma chk_k80_939p_s0 : allTree chk_k80_939p 5 0 = true := by decide
private lemma chk_k80_939p_s1 : allTree chk_k80_939p 5 32 = true := by decide
private lemma chk_k80_939p_all_ok : allTree chk_k80_939p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_k80_939p_s0 chk_k80_939p_s1
  exact q_5_0
private lemma exc_k80_939p_empty : SyrOddCycleAny 939 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 939) (K := 80) (B := 83) (dOdd := 6) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 939 80 (by decide) (by decide)) (by decide) chk_k80_939p_all_ok c

private def chk_k80_1051m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 1051 != 1 then true else directExactKChunk 1051 false x₀ 80) else true
private lemma chk_k80_1051m_all_ok : allTree chk_k80_1051m 4 0 = true := by decide
private lemma exc_k80_1051m_empty : SyrOddCycleAny 1051 (-1) 80 → False := fun c =>
  checkExactK4096_B_empty (a := 1051) (K := 80) (B := 30) (dOdd := 4) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1051 80 (by decide) (by decide)) (by decide) chk_k80_1051m_all_ok c

private def chk_k80_1107p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 22 then (if Nat.gcd x₀ 1107 != 1 then true else directExactKChunk 1107 true x₀ 80) else true
private lemma chk_k80_1107p_all_ok : allTree chk_k80_1107p 4 0 = true := by decide
private lemma exc_k80_1107p_empty : SyrOddCycleAny 1107 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 1107) (K := 80) (B := 22) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1107 80 (by decide) (by decide)) (by decide) chk_k80_1107p_all_ok c

private def chk_k80_1239p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 30 then (if Nat.gcd x₀ 1239 != 1 then true else directExactKChunk 1239 true x₀ 80) else true
private lemma chk_k80_1239p_all_ok : allTree chk_k80_1239p 4 0 = true := by decide
private lemma exc_k80_1239p_empty : SyrOddCycleAny 1239 1 80 → False := fun c =>
  checkExactK4096_B_empty (a := 1239) (K := 80) (B := 30) (dOdd := 4) (b := 1)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1239 80 (by decide) (by decide)) (by decide) chk_k80_1239p_all_ok c

private def chk_k80_1411m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 450 then checkTrunc720 1411 false 80 x₀ else true
private lemma chk_k80_1411m_s0 : allTree chk_k80_1411m 6 0 = true := by decide
private lemma chk_k80_1411m_s1 : allTree chk_k80_1411m 6 64 = true := by decide
private lemma chk_k80_1411m_s2 : allTree chk_k80_1411m 6 128 = true := by decide
private lemma chk_k80_1411m_s3 : allTree chk_k80_1411m 6 192 = true := by decide
private lemma chk_k80_1411m_all_ok : allTree chk_k80_1411m 8 0 = true := by
  have q_6_0 := allTree_succ_intro chk_k80_1411m_s0 chk_k80_1411m_s1
  have q_6_2 := allTree_succ_intro chk_k80_1411m_s2 chk_k80_1411m_s3
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma exc_k80_1411m_empty : SyrOddCycleAny 1411 (-1) 80 → False := fun c =>
  checkTrunc720_4096_B_empty (a := 1411) (K := 80) (B := 450) (dOdd := 8) (b := (-1))
    (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
    (pow1501_lt_4096 1411 80 (by decide) (by decide)) (by decide) chk_k80_1411m_all_ok c

private lemma unbounded_eighty_odd_step_85_to_1501_complete :
    ∀ a : ℕ, 85 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 80 → False := by
  intro a ha_lo ha_hi ha_odd b hb c
  by_cases hhi0 : a = 89 ∧ b = (-1)
  · rcases hhi0 with ⟨rfl, rfl⟩; exact exc_k80_89m_empty c
  by_cases hhi1 : a = 97 ∧ b = 1
  · rcases hhi1 with ⟨rfl, rfl⟩; exact exc_k80_97p_empty c
  by_cases hhi2 : a = 147 ∧ b = 1
  · rcases hhi2 with ⟨rfl, rfl⟩; exact exc_k80_147p_empty c
  by_cases hhi3 : a = 159 ∧ b = (-1)
  · rcases hhi3 with ⟨rfl, rfl⟩; exact exc_k80_159m_empty c
  by_cases hhi4 : a = 181 ∧ b = 1
  · rcases hhi4 with ⟨rfl, rfl⟩; exact exc_k80_181p_empty c
  by_cases hhi5 : a = 189 ∧ b = 1
  · rcases hhi5 with ⟨rfl, rfl⟩; exact exc_k80_189p_empty c
  by_cases hhi6 : a = 219 ∧ b = 1
  · rcases hhi6 with ⟨rfl, rfl⟩; exact exc_k80_219p_empty c
  by_cases hhi7 : a = 221 ∧ b = (-1)
  · rcases hhi7 with ⟨rfl, rfl⟩; exact exc_k80_221m_empty c
  by_cases hhi8 : a = 243 ∧ b = 1
  · rcases hhi8 with ⟨rfl, rfl⟩; exact exc_k80_243p_empty c
  by_cases hhi9 : a = 265 ∧ b = 1
  · rcases hhi9 with ⟨rfl, rfl⟩; exact exc_k80_265p_empty c
  by_cases hhi10 : a = 289 ∧ b = 1
  · rcases hhi10 with ⟨rfl, rfl⟩; exact exc_k80_289p_empty c
  by_cases hhi11 : a = 521 ∧ b = (-1)
  · rcases hhi11 with ⟨rfl, rfl⟩; exact exc_k80_521m_empty c
  by_cases hhi12 : a = 573 ∧ b = 1
  · rcases hhi12 with ⟨rfl, rfl⟩; exact exc_k80_573p_empty c
  by_cases hhi13 : a = 583 ∧ b = 1
  · rcases hhi13 with ⟨rfl, rfl⟩; exact exc_k80_583p_empty c
  by_cases hhi14 : a = 647 ∧ b = (-1)
  · rcases hhi14 with ⟨rfl, rfl⟩; exact exc_k80_647m_empty c
  by_cases hhi15 : a = 839 ∧ b = (-1)
  · rcases hhi15 with ⟨rfl, rfl⟩; exact exc_k80_839m_empty c
  by_cases hhi16 : a = 907 ∧ b = 1
  · rcases hhi16 with ⟨rfl, rfl⟩; exact exc_k80_907p_empty c
  by_cases hhi17 : a = 939 ∧ b = 1
  · rcases hhi17 with ⟨rfl, rfl⟩; exact exc_k80_939p_empty c
  by_cases hhi18 : a = 1051 ∧ b = (-1)
  · rcases hhi18 with ⟨rfl, rfl⟩; exact exc_k80_1051m_empty c
  by_cases hhi19 : a = 1107 ∧ b = 1
  · rcases hhi19 with ⟨rfl, rfl⟩; exact exc_k80_1107p_empty c
  by_cases hhi20 : a = 1239 ∧ b = 1
  · rcases hhi20 with ⟨rfl, rfl⟩; exact exc_k80_1239p_empty c
  by_cases hhi21 : a = 1411 ∧ b = (-1)
  · rcases hhi21 with ⟨rfl, rfl⟩; exact exc_k80_1411m_empty c
  have hpa : a ^ 80 < ((((2 ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 := pow1501_lt_4096 a 80 ha_hi (by decide)
  let j := (a - 85) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 85 = a := by omega
  have hp := allTree_sound checkK80_hi 10 0 k80_hi_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK80_hi] at hp; rw [ha_eq] at hp
  simp only [ha_hi, ↓reduceIte, Bool.and_eq_true] at hp
  have hchk : checkFixedKSign4096Fast a (decide (b = 1)) 80 = true := by
    rcases hb with rfl | rfl
    · have hpf := hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi1 ⟨h, rfl⟩)
      · exact False.elim (hhi2 ⟨h, rfl⟩)
      · exact False.elim (hhi4 ⟨h, rfl⟩)
      · exact False.elim (hhi5 ⟨h, rfl⟩)
      · exact False.elim (hhi6 ⟨h, rfl⟩)
      · exact False.elim (hhi8 ⟨h, rfl⟩)
      · exact False.elim (hhi9 ⟨h, rfl⟩)
      · exact False.elim (hhi10 ⟨h, rfl⟩)
      · exact False.elim (hhi12 ⟨h, rfl⟩)
      · exact False.elim (hhi13 ⟨h, rfl⟩)
      · exact False.elim (hhi16 ⟨h, rfl⟩)
      · exact False.elim (hhi17 ⟨h, rfl⟩)
      · exact False.elim (hhi19 ⟨h, rfl⟩)
      · exact False.elim (hhi20 ⟨h, rfl⟩)
      · simpa using hok
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      have hpf := hp.2
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hpf
      rcases hpf with h | h | h | h | h | h | h | h | hok
      · exact False.elim (hhi0 ⟨h, rfl⟩)
      · exact False.elim (hhi3 ⟨h, rfl⟩)
      · exact False.elim (hhi7 ⟨h, rfl⟩)
      · exact False.elim (hhi11 ⟨h, rfl⟩)
      · exact False.elim (hhi14 ⟨h, rfl⟩)
      · exact False.elim (hhi15 ⟨h, rfl⟩)
      · exact False.elim (hhi18 ⟨h, rfl⟩)
      · exact False.elim (hhi21 ⟨h, rfl⟩)
      · simpa [hd] using hok
  exact checkFixedKSign4096Fast_sound (by omega) hb (by decide) (by decide) hpa hchk c

/-- Unbounded `C.K = 80` empty across `[3..1,501]` (`1,500` sign-cases, ZERO PNT). -/
theorem unbounded_eighty_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 80 → False := by
  intro a ha3 ha1501 ha_odd b hb c
  by_cases hlo : a ≤ 83
  · exact unbounded_eighty_odd_step_3_to_83_complete a ha3 hlo ha_odd b hb c
  · exact unbounded_eighty_odd_step_85_to_1501_complete a (by omega) ha1501 ha_odd b hb c


private lemma k2_pair_local {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    {u v : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v := by
  fin_cases i₀
  · left; exact h0
  · right; have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; exact h1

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

private lemma k7_mem_7 {x : Fin 7 → ℕ} (hk : 1 ≤ 7) (i₀ : Fin 7)
    (h : ∀ j : Fin 7, x (shiftIdx hk i₀ j.1) = [17, 25, 37, 55, 41, 61, 91][j.1]) :
    x ⟨0, hk⟩ ∈ [17, 25, 37, 55, 41, 61, 91] := by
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

/-! ## §2. Complete `AxbMCycle a b m` Characterizations for `C.K = 76..80` Across `[3..1,501]` -/

/-- Complete `AxbMCycle a b m` (`C.K = 76`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventySix_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 76 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 76 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventySix_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 76 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 ∨ K_min = 19 ∨ K_min = 38 ∨ K_min = 76 := by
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
    · exact False.elim (UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.unbounded_nineteen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtyEight_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventySix_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 77`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventySeven_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 77 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 77 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ C.t ⟨0, C.hm⟩ ∈ [17, 25, 37, 55, 41, 61, 91])) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventySeven_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 77 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 7 ∨ K_min = 11 ∨ K_min = 77 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      obtain ⟨rfl, rfl, i₀, hi0⟩ :=
        UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_seven_odd_step_3_to_5001_complete
          a ha3 (by omega) ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k7_mem_7 c.hk i₀ hi0
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_eleven_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventySeven_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 78`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventyEight_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 78 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 78 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyEight_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 78 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 6 ∨
        K_min = 13 ∨ K_min = 26 ∨ K_min = 39 ∨ K_min = 78 := by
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
    · exact False.elim (UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT.unbounded_six_odd_step_3_to_10001_complete
        a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT.unbounded_thirteen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT.unbounded_twentySix_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_thirtyNine_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_seventyEight_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 79`, PRIME) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_seventyNine_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 79 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 79 → C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_seventyNine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 79 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 79 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · exact False.elim (unbounded_seventyNine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 80`) characterization across `[3..1,501]` (`1,500` Sign-Cases, Closing `120,000` Cases!). -/
theorem unbounded_eighty_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 80 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 80 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c; exact unbounded_eighty_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 80 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 ∨ K_min = 5 ∨ K_min = 8 ∨
        K_min = 10 ∨ K_min = 16 ∨ K_min = 20 ∨ K_min = 40 ∨ K_min = 80 := by
      interval_cases K_min <;> (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact False.elim (unbounded_five_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_eight_odd_step_3_to_2501_complete a ha3 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_ten_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.unbounded_sixteen_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT.unbounded_twenty_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT.unbounded_forty_odd_step_3_to_1501_complete
        a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_eighty_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

end EngineK76To80

/-! ## §3. Master Capstone (`unbounded_seventy_six_to_eighty_one_twenty_thousand_master`) -/

section MasterK76To80

/-- **Master Capstone (`120,000` Cumulative Sign-Cases `1 ≤ m ≤ 80` Across `[3..1,501]`, ZERO PNT)**:
Unifies complete primitive-cycle exclusion AND complete `AxbMCycle a b m` characterizations for ALL FIVE
odd-step counts `C.K ∈ {76, 77, 78, 79, 80}` across all `750` odd multipliers `a ∈ [3..1,501]` and both signs `b ∈ {±1}`! -/
theorem unbounded_seventy_six_to_eighty_one_twenty_thousand_master :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 76 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 77 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ C.t ⟨0, C.hm⟩ ∈ [17, 25, 37, 55, 41, 61, 91])) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 78 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 79 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 80 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨
        C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) :=
  ⟨unbounded_seventySix_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventySeven_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventyEight_odd_step_axbMCycle_3_to_1501.2,
   unbounded_seventyNine_odd_step_axbMCycle_3_to_1501.2,
   unbounded_eighty_odd_step_axbMCycle_3_to_1501.2⟩

end MasterK76To80

end UnboundedSeventySixToEightyOneTwentyThousandSignCasesZeroPNT

end
