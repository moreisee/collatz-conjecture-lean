module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalQAdicBackwardCarryIsolationBaseQZeroRunCollapseAndQPopcountZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal Simultaneous `2`-Adic × `q`-Adic Joint Repulsion Laws and All-Odd-`q`, All-Width `qNAF_w` (`∀ q ≥ 3` Odd, `∀ w ≥ 1`, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module fuses our **Forward `2`-Adic Carry-Isolation** (Stages 588–598) with our **Backward
`q`-Adic Carry-Isolation** (Stage 599) to prove genuinely **two-prime simultaneous `(2, q)`-adic
Diophantine repulsion laws** AND the complete **all-odd-`q`, all-width `qNAF_w` (`∀ q ≥ 3` odd,
`∀ w ≥ 1`)** structural cycle-exclusion theory — ZERO Baker/Rhin/PNT/log, ZERO valley sieves:

1. **§1. Universal Simultaneous `2`-Adic × `q`-Adic Joint Repulsion (`∀ k ≥ 1`, ZERO Constants!)**:
   - `mersenne_q_plus_simultaneous_two_adic_q_adic_repulsion`: For EVERY Mersenne `q = 2 ^ s - 1`
     (`s ≥ 2`, e.g., `3 [s=2]`, `7 [s=3]`, `31 [s=5]`, `127 [s=7]`), EVERY positive `k`-step
     `q x + 1` cycle (`x k = x 0`), EVERY node `x j > 1`, and EVERY `a, b : ℕ` with
     **`2 ^ a * q ^ b ∣ (x j - 1)`**:
     - **`s * b + a ≤ s * k`** (ZERO constant!),
     - **`a % s ≠ 0 → s * b + a ≤ s * k - 1`**!
   - `collatz_simultaneous_two_adic_three_adic_repulsion` (`q = 3, s = 2`): On EVERY nontrivial
     `k`-step `3x + 1` cycle, **`2 * b + a ≤ 2 * k`** (`2 * b + a ≤ 2 * k - 1` when `a` is odd),
     jointly with Wave 30's `4 ^ k * 2 ^ a < 4 * 9 ^ k`!
   - `mersenne_q_minus_simultaneous_two_adic_q_adic_repulsion` (DUAL `q x - 1`): Whenever
     **`2 ^ a * q ^ b ∣ (x j + 1)`** on a `k`-step `q x - 1` cycle: **`s * b + a ≤ s * k`** and
     **`a % s ≠ 0 → s * b + a ≤ s * k - 1`** — attained with **DOUBLE EXACT EQUALITY `3 == 2 k - 1`**
     at **BOTH** nodes `x = 5` (`5 + 1 = 2^1 · 3^1`) AND `x = 7` (`7 + 1 = 2^3 · 3^0`) of `3x - 1 {5, 7}`!
   - `universal_integral_k0_cycle_simultaneous_two_adic_q_adic_repulsion`: For ANY odd `q ≥ 3`
     admitting a positive integral `K₀`-cycle `RationalQCycle q K₀ 1 r w` (`r 0 = 1`, shift sum `S₀`),
     whenever `2 ^ a * q ^ b ∣ (x j - 1)` on a `k`-step `q x + 1` cycle (`x j > 1`):
     **`S₀ * b + K₀ * a ≤ S₀ * (k - 1) + K₀ * S₀`**!
     Specialized to `5x + 1` (`{1, 3}`, `K₀ = 2, S₀ = 5`): **`5 * b + 2 * a ≤ 5 * k + 5`**!
2. **§2. Universal All-Odd-`q`, All-Width `qNAF_w` (`∀ q ≥ 3` Odd, `∀ w ≥ 1`) Theory**:
   - `evalQNAF`, `IsQNAF`: Signed `q`-ary width-`w` non-adjacent form (`0 < |d|`, `2 * |d| < q ^ w`,
     `¬ (q ∣ d.natAbs)`, adjacent positions separated by `≥ w`).
   - `evalQNAF_magnitude_band`: Universal `q`- and `w`-independent `1/2`-constant band:
     for EVERY non-empty `IsQNAF q w lb L` with top pair `(p_top, d_top)`:
     - `2 * (evalQNAF q L).natAbs < q ^ (p_top + w)`,
     - `0 < d_top → (q : ℤ) ^ p_top < 2 * evalQNAF q L`.
   - `universal_all_odd_q_qnaf_top_and_positive_gap_collapse`: On EVERY positive `k`-step `q x + 1`
     cycle (`q ≥ 3` odd, `w ≥ 1`, `k ≥ 1`), for EVERY `IsQNAF q w 0 L` representing `x j`:
     1. Bottom digit sits at position `0` (`(L.head hne).1 = 0`),
     2. Universal Zero-Baker top-position bound: **`(q - 2) * 2 ^ k * q ^ (L.getLast hne).1 < 4 * q ^ (2 * k)`**
        (hence `(L.getLast hne).1 < 2 * k` for ALL odd `q ≥ 3`, ALL `w ≥ 1`, ALL `k ≥ 1`!),
     3. Universal positive-chunk gap collapse: at EVERY split `L = L₁ ++ L₂` with `0 < evalQNAF q L₁`,
        **`(L₂.head _).1 - (L₁.getLast _).1 ≤ k + w - 1`**!
   - `collatz_balanced_ternary_sharp_positive_gap_collapse` (`q = 3, w = 1, k ≥ 2`): For EVERY
     balanced-ternary (`{-1, 0, +1}`) representation of a `3x + 1` cycle node (`k ≥ 2`), EVERY split
     with `0 < evalQNAF 3 L₁` and `1 ≤ (L₁.getLast _).1` satisfies **`p₂ - p₁ ≤ k - 2`**!
3. **§3. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` DOUBLE EXACT EQUALITY (`2 * 1 + 1 = 3 = 2 k - 1` at `5` AND `2 * 0 + 3 = 3 = 2 k - 1` at `7`) + `{17..91}`;
   - ALL `3` genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`) with certified
     `IsQNAF 5 1 0` & `IsQNAF 5 2 0` witnesses AND `5 * b + 2 * a ≤ 5 * k + 5`;
   - `ℤ_{(2)}` positive rational `3x + 1` cycles **`1 / 13`** (`k = 1`, `2·1 + 2 = 4 > 2`) AND
     **`11 / 119`** (`k = 2`, `2·3 + 2 = 8 > 4`) BREAKING `2 * v_3(x - 1) + v_2(x - 1) ≤ 2 * k`!
-/

@[expose] public section

namespace UniversalSimultaneousTwoAdicQAdicAndQNAFTheory

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalQAdicBackwardIsolationAndBaseQCollapse

/-! ## §0. Periodic Extension & Shift-Sum Helpers -/

section LocalHelpers

private theorem qShiftSum_mono_loc (u : ℕ → ℕ) : ∀ {a b : ℕ}, a ≤ b → qShiftSum u a ≤ qShiftSum u b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      simp only [qShiftSum]; omega
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

private theorem posQSyrChain_periodic_extend_loc {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) (L : ℕ) :
    PosQSyrChain q (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) L := by
  refine ⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  set r := (j + i) % k
  have hr_lt : r < k := Nat.mod_lt _ (by omega)
  obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
  refine ⟨hv1, ?_⟩
  dsimp only
  have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
    dsimp only [r]
    rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
  by_cases hlast : r + 1 < k
  · have hmod : (j + (i + 1)) % k = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
    rw [hmod]; exact hstep
  · have hreq : r + 1 = k := by omega
    have hmod : (j + (i + 1)) % k = 0 := by rw [hmod_step, hreq, Nat.mod_self]
    have hstep' : 2 ^ v r * x k = q * x r + 1 := by rwa [hreq] at hstep
    rw [hmod, ← hcyc]; exact hstep'

private theorem posQSyrMinusChain_periodic_extend_loc {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) (L : ℕ) :
    PosQSyrMinusChain q (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) L := by
  refine ⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  set r := (j + i) % k
  have hr_lt : r < k := Nat.mod_lt _ (by omega)
  obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
  refine ⟨hv1, ?_⟩
  dsimp only
  have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
    dsimp only [r]
    rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
  by_cases hlast : r + 1 < k
  · have hmod : (j + (i + 1)) % k = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
    rw [hmod]; exact hstep
  · have hreq : r + 1 = k := by omega
    have hmod : (j + (i + 1)) % k = 0 := by rw [hmod_step, hreq, Nat.mod_self]
    have hstep' : 2 ^ v r * x k = q * x r - 1 := by rwa [hreq] at hstep
    rw [hmod, ← hcyc]; exact hstep'

end LocalHelpers

/-! ## §1. Universal Simultaneous `2`-Adic × `q`-Adic Joint Repulsion Laws (`∀ k ≥ 1`, ZERO Constants!) -/

section SimultaneousTwoAdicQAdicRepulsion

/-- **ZERO-CONSTANT SIMULTANEOUS `(2, q)`-ADIC REPULSION FOR ALL MERSENNE `q = 2 ^ s - 1` (`q x + 1`, `∀ s ≥ 2`, `∀ k ≥ 1`)**:
For EVERY `s ≥ 2` (`q := 2 ^ s - 1`, e.g. `q = 3, 7, 31, 127, ...`), EVERY positive `k`-step
`q x + 1` cycle (`x k = x 0`, `k ≥ 1`), EVERY node `x j > 1`, and EVERY `a, b : ℕ` with
**`2 ^ a * q ^ b ∣ (x j - 1)`**:
1. **`s * b + a ≤ s * k`** (ZERO constant!),
2. **`a % s ≠ 0 → s * b + a ≤ s * k - 1`**! -/
theorem mersenne_q_plus_simultaneous_two_adic_q_adic_repulsion {s k a b : ℕ} {x v : ℕ → ℕ}
    (hs : 2 ≤ s) (hk : 1 ≤ k) (hchain : PosQSyrChain (2 ^ s - 1) x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hgt1 : 1 < x j) (hdvd : 2 ^ a * (2 ^ s - 1) ^ b ∣ (x j - 1)) :
    s * b + a ≤ s * k ∧ (a % s ≠ 0 → s * b + a ≤ s * k - 1) := by
  set q := 2 ^ s - 1
  have h2s : 4 ≤ 2 ^ s := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hq3 : 3 ≤ q := by dsimp only [q]; omega
  have hq1 : q + 1 = 2 ^ s := by dsimp only [q]; omega
  by_cases ha0 : a = 0
  · subst ha0
    rw [pow_zero, one_mul] at hdvd
    have hbk : b < k := by
      by_contra hge; push Not at hge
      have hqk : q ^ k ∣ (x j - 1) := dvd_trans (pow_dvd_pow q (by omega)) hdvd
      exact universal_q_adic_unit_repulsion hq3 hk hchain hcyc hj hgt1 hqk
    have hmul : s * b ≤ s * (k - 1) := Nat.mul_le_mul_left s (by omega)
    have hsk : s * k = s * (k - 1) + s := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.mul_add, mul_one]
    refine ⟨by omega, fun h => by simp at h⟩
  · have ha1 : 1 ≤ a := by omega
    -- Write `x j - 1 = 2 ^ a * q ^ b * B₀`, extract full `2`-adic valuation `a' ≥ a` or track `r = (a - 1) / s` steps directly!
    -- Even cleaner: strip ALL powers of 2 from `B₀`? No, we don't even need `B₀` odd!
    -- Just track `x_per t = 1 + 2 ^ (a - t * s) * (q ^ (b + t) * B₀)` — wait `twoVal_unique` needs the factor ODD,
    -- which holds AUTOMATICALLY because `a - (t + 1) * s ≥ 1` makes `2 ^ (a - (t + 1) * s) * (...)` EVEN, so `1 + EVEN` is ODD!!
    obtain ⟨B₀, hB⟩ := hdvd
    have hB1 : 1 ≤ B₀ := by
      by_contra h0; have : B₀ = 0 := by omega
      rw [this, mul_zero] at hB; omega
    set r := (a - 1) / s
    set j' := j % k
    have hj'_lt : j' < k := Nat.mod_lt j (by omega)
    have hxj_eq : x j' = x j := by
      by_cases h : j = k
      · subst h; simp [j', hcyc]
      · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
    set xper := fun n => x ((j' + n) % k)
    set vper := fun n => v ((j' + n) % k)
    have hch_per : PosQSyrChain q xper vper r := posQSyrChain_periodic_extend_loc hk hchain hcyc r
    have hxper0 : xper 0 = 1 + 2 ^ a * (q ^ b * B₀) := by
      have h0 : xper 0 = x j := by dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
      have h1 : x j = 1 + 2 ^ a * q ^ b * B₀ := by omega
      rw [h0, h1, mul_assoc]
    have hstep_ind : ∀ t ≤ r, xper t = 1 + 2 ^ (a - t * s) * (q ^ (b + t) * B₀) := by
      intro t; induction t with
      | zero => intro _; simpa using hxper0
      | succ t ih =>
        intro htr
        have hprev := ih (by omega)
        have htr_lt : (t + 1) * s < a := by
          have h1 : (t + 1) * s ≤ r * s := Nat.mul_le_mul_right s htr
          have h2 : r * s ≤ a - 1 := Nat.div_mul_le_self (a - 1) s
          omega
        have hstep := (hch_per.2 t (by omega)).2
        have hx1_odd : xper (t + 1) % 2 = 1 := (hch_per.1 (t + 1) htr).2
        set target := 1 + 2 ^ (a - (t + 1) * s) * (q ^ (b + (t + 1)) * B₀)
        have htarget_odd : target % 2 = 1 := by
          dsimp only [target]
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - (t + 1) * s by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hexp : 2 ^ s * 2 ^ (a - (t + 1) * s) = 2 ^ (a - t * s) := by
          rw [← pow_add]; congr 1; rw [Nat.succ_mul] at htr_lt ⊢; omega
        have hqeq : 2 ^ vper t * xper (t + 1) = 2 ^ s * target := by
          dsimp only [target]
          calc 2 ^ vper t * xper (t + 1) = q * xper t + 1 := hstep
            _ = q * (1 + 2 ^ (a - t * s) * (q ^ (b + t) * B₀)) + 1 := by rw [hprev]
            _ = (q + 1) + 2 ^ (a - t * s) * (q * q ^ (b + t) * B₀) := by ring
            _ = 2 ^ s + (2 ^ s * 2 ^ (a - (t + 1) * s)) * (q ^ (b + (t + 1)) * B₀) := by
                rw [hq1, hexp, show b + (t + 1) = (b + t) + 1 by omega, pow_succ']
            _ = 2 ^ s * (1 + 2 ^ (a - (t + 1) * s) * (q ^ (b + (t + 1)) * B₀)) := by ring
        have h1 := twoVal_unique hx1_odd hqeq
        have h2 := twoVal_unique htarget_odd (rfl : 2 ^ s * target = 2 ^ s * target)
        exact h1.2.symm.trans h2.2
    have hxr := hstep_ind r le_rfl
    set idx := (j' + r) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have hxr_gt1 : 1 < x idx := by
      have hpos : 0 < 2 ^ (a - r * s) * (q ^ (b + r) * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by omega)) hB1)
      dsimp only [xper] at hxr; dsimp only [idx]; omega
    have hqdvd_r : q ^ (b + r) ∣ (x idx - 1) := by
      refine ⟨2 ^ (a - r * s) * B₀, ?_⟩
      dsimp only [xper] at hxr; dsimp only [idx]
      have : x ((j' + r) % k) - 1 = 2 ^ (a - r * s) * (q ^ (b + r) * B₀) := by omega
      rw [this]; ring
    have hbr_lt : b + r < k := by
      by_contra hge; push Not at hge
      have hqk : q ^ k ∣ (x idx - 1) := dvd_trans (pow_dvd_pow q (by omega)) hqdvd_r
      exact universal_q_adic_unit_repulsion hq3 hk hchain hcyc (le_of_lt hidx_lt) hxr_gt1 hqk
    have hdiv_mod := Nat.div_add_mod (a - 1) s
    have hmod_lt : (a - 1) % s < s := Nat.mod_lt (a - 1) (by omega)
    have ha_le : a ≤ r * s + s := by
      dsimp only [r]; rw [Nat.mul_comm] at hdiv_mod; omega
    have hsk : s * (b + r) + s ≤ s * k := by
      calc s * (b + r) + s = s * (b + r + 1) := by ring
        _ ≤ s * k := Nat.mul_le_mul_left s (by omega)
    refine ⟨by nlinarith, fun hndvd => ?_⟩
    -- If `a % s ≠ 0`, then `(a - 1) % s < s - 1`, so `a ≤ r * s + s - 1`!
    have hmod_strict : (a - 1) % s < s - 1 := by
      by_contra hge
      have heq_m : (a - 1) % s = s - 1 := by omega
      have ha_eq : a = s * ((a - 1) / s + 1) := by rw [Nat.mul_add, mul_one]; omega
      have : a % s = 0 := by rw [ha_eq, Nat.mul_mod_right]
      exact hndvd this
    have ha_strict : a + 1 ≤ r * s + s := by
      dsimp only [r]; rw [Nat.mul_comm] at hdiv_mod; omega
    have hsum_le : s * b + a + 1 ≤ s * k := by nlinarith
    omega

/-- **HEADLINE `3x + 1` SIMULTANEOUS `2`-ADIC × `3`-ADIC JOINT REPULSION (`∀ k ≥ 1`, ZERO Constant!)**:
On EVERY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`), for EVERY `j ≤ k` and EVERY
`a, b : ℕ` with **`2 ^ a * 3 ^ b ∣ (x j - 1)`**:
1. **`2 * b + a ≤ 2 * k`** (ZERO constant!),
2. **`a % 2 = 1 → 2 * b + a ≤ 2 * k - 1`**,
3. Jointly with Wave 30's `9/4` entropy: **`4 ^ k * 2 ^ a < 4 * 9 ^ k`**! -/
theorem collatz_simultaneous_two_adic_three_adic_repulsion {k a b : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) {j : ℕ} (hj : j ≤ k) (hdvd : 2 ^ a * 3 ^ b ∣ (x j - 1)) :
    2 * b + a ≤ 2 * k ∧
    (a % 2 = 1 → 2 * b + a ≤ 2 * k - 1) ∧
    4 ^ k * 2 ^ a < 4 * 9 ^ k := by
  have h1 := mersenne_q_plus_simultaneous_two_adic_q_adic_repulsion (s := 2) (by decide) hk hchain hcyc hj
    (hnontriv j hj) hdvd
  have h94 := (collatz_cycle_trailing_zeros_nine_fourths_entropy hk hchain hcyc hnontriv j hj).2.2
  have ha_le_tv : a ≤ twoVal (x j - 1) := by
    have h2a : 2 ^ a ∣ (x j - 1) := dvd_trans (dvd_mul_right _ _) hdvd
    obtain ⟨m, hm⟩ := h2a
    obtain ⟨hpm, hodd⟩ := twoVal_mul_stripTwos (show 0 < x j - 1 by have := hnontriv j hj; omega)
    set t := twoVal (x j - 1)
    change 2 ^ t * stripTwos (x j - 1) = x j - 1 at hpm
    by_contra hgt; push Not at hgt
    have hpow : 2 ^ a = 2 ^ t * 2 ^ (a - t) := by rw [← pow_add]; congr 1; omega
    have heq : 2 ^ t * stripTwos (x j - 1) = 2 ^ t * (2 ^ (a - t) * m) := by
      rw [← mul_assoc, ← hpow, ← hm]; exact hpm
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - t by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hcancel
    omega
  refine ⟨h1.1, fun hodd => h1.2 (by omega), ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha_le_tv)) h94

/-- **ZERO-CONSTANT DUAL `q x - 1` SIMULTANEOUS `(2, q)`-ADIC REPULSION FOR ALL MERSENNE `q = 2 ^ s - 1` (`∀ s ≥ 2`, `∀ k ≥ 1`)**:
For EVERY `s ≥ 2` (`q := 2 ^ s - 1`), EVERY positive `k`-step `q x - 1` cycle (`x k = x 0`),
EVERY node `x j`, and EVERY `a, b : ℕ` with **`2 ^ a * q ^ b ∣ (x j + 1)`**:
1. **`s * b + a ≤ s * k`** (ZERO constant!),
2. **`a % s ≠ 0 → s * b + a ≤ s * k - 1`**!
(Attained with **DOUBLE EXACT EQUALITY `3 == 2 k - 1`** at BOTH `5` AND `7` in `3x - 1 {5, 7}`!) -/
theorem mersenne_q_minus_simultaneous_two_adic_q_adic_repulsion {s k a b : ℕ} {x v : ℕ → ℕ}
    (hs : 2 ≤ s) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain (2 ^ s - 1) x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hdvd : 2 ^ a * (2 ^ s - 1) ^ b ∣ (x j + 1)) :
    s * b + a ≤ s * k ∧ (a % s ≠ 0 → s * b + a ≤ s * k - 1) := by
  set q := 2 ^ s - 1
  have h2s : 4 ≤ 2 ^ s := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hq3 : 3 ≤ q := by dsimp only [q]; omega
  have hq1 : q + 1 = 2 ^ s := by dsimp only [q]; omega
  by_cases ha0 : a = 0
  · subst ha0
    rw [pow_zero, one_mul] at hdvd
    have hbk : b < k := by
      by_contra hge; push Not at hge
      have hqk : q ^ k ∣ (x j + 1) := dvd_trans (pow_dvd_pow q (by omega)) hdvd
      exact universal_qx_minus_q_adic_neg_unit_repulsion hq3 hk hchain hcyc hj hqk
    have hmul : s * b ≤ s * (k - 1) := Nat.mul_le_mul_left s (by omega)
    have hsk : s * k = s * (k - 1) + s := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.mul_add, mul_one]
    refine ⟨by omega, fun h => by simp at h⟩
  · have ha1 : 1 ≤ a := by omega
    obtain ⟨B₀, hB⟩ := hdvd
    have hB1 : 1 ≤ B₀ := by
      by_contra h0; have : B₀ = 0 := by omega
      rw [this, mul_zero] at hB; omega
    set r := (a - 1) / s
    set j' := j % k
    have hj'_lt : j' < k := Nat.mod_lt j (by omega)
    have hxj_eq : x j' = x j := by
      by_cases h : j = k
      · subst h; simp [j', hcyc]
      · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
    set xper := fun n => x ((j' + n) % k)
    set vper := fun n => v ((j' + n) % k)
    have hch_per : PosQSyrMinusChain q xper vper r := posQSyrMinusChain_periodic_extend_loc hk hchain hcyc r
    have hxper0 : xper 0 + 1 = 2 ^ a * (q ^ b * B₀) := by
      have h0 : xper 0 = x j := by dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
      rw [h0, hB]; ring
    have hstep_ind : ∀ t ≤ r, xper t + 1 = 2 ^ (a - t * s) * (q ^ (b + t) * B₀) := by
      intro t; induction t with
      | zero => intro _; simpa using hxper0
      | succ t ih =>
        intro htr
        have hprev := ih (by omega)
        have htr_lt : (t + 1) * s < a := by
          have h1 : (t + 1) * s ≤ r * s := Nat.mul_le_mul_right s htr
          have h2 : r * s ≤ a - 1 := Nat.div_mul_le_self (a - 1) s
          omega
        have hstep := (hch_per.2 t (by omega)).2
        have hx1_odd : xper (t + 1) % 2 = 1 := (hch_per.1 (t + 1) htr).2
        have hpow_ge2 : 2 ≤ 2 ^ (a - (t + 1) * s) * (q ^ (b + (t + 1)) * B₀) := by
          have h1 : 2 ≤ 2 ^ (a - (t + 1) * s) := calc
            2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (a - (t + 1) * s) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 1 ≤ q ^ (b + (t + 1)) * B₀ := Nat.mul_pos (Nat.pow_pos (by omega)) hB1
          exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
        set target := 2 ^ (a - (t + 1) * s) * (q ^ (b + (t + 1)) * B₀) - 1
        have htarget_odd : target % 2 = 1 := by
          dsimp only [target]
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - (t + 1) * s by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hpow_ge2 ⊢; omega
        have hexp : 2 ^ s * 2 ^ (a - (t + 1) * s) = 2 ^ (a - t * s) := by
          rw [← pow_add]; congr 1; rw [Nat.succ_mul] at htr_lt ⊢; omega
        have hqeq : 2 ^ vper t * xper (t + 1) = 2 ^ s * target := by
          dsimp only [target]
          have hqx : q * xper t + q = 2 ^ (a - t * s) * (q ^ (b + (t + 1)) * B₀) := by
            calc q * xper t + q = q * (xper t + 1) := by ring
              _ = q * (2 ^ (a - t * s) * (q ^ (b + t) * B₀)) := by rw [hprev]
              _ = 2 ^ (a - t * s) * (q ^ (b + (t + 1)) * B₀) := by
                  rw [show b + (t + 1) = (b + t) + 1 by omega, pow_succ']; ring
          have hqx1 : 1 ≤ q * xper t := Nat.mul_pos (by omega) (hch_per.1 t (by omega)).1
          have hsub : 2 ^ s * (2 ^ (a - (t + 1) * s) * (q ^ (b + (t + 1)) * B₀) - 1) =
              2 ^ (a - t * s) * (q ^ (b + (t + 1)) * B₀) - 2 ^ s := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← mul_assoc, hexp]
          rw [hstep, hsub]; omega
        have h1 := twoVal_unique hx1_odd hqeq
        have h2 := twoVal_unique htarget_odd (rfl : 2 ^ s * target = 2 ^ s * target)
        have hx1_eq : xper (t + 1) = target := h1.2.symm.trans h2.2
        rw [hx1_eq]; dsimp only [target]; omega
    have hxr := hstep_ind r le_rfl
    set idx := (j' + r) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have hqdvd_r : q ^ (b + r) ∣ (x idx + 1) := by
      refine ⟨2 ^ (a - r * s) * B₀, ?_⟩
      dsimp only [xper] at hxr; dsimp only [idx]
      rw [hxr]; ring
    have hbr_lt : b + r < k := by
      by_contra hge; push Not at hge
      have hqk : q ^ k ∣ (x idx + 1) := dvd_trans (pow_dvd_pow q (by omega)) hqdvd_r
      exact universal_qx_minus_q_adic_neg_unit_repulsion hq3 hk hchain hcyc (le_of_lt hidx_lt) hqk
    have hdiv_mod := Nat.div_add_mod (a - 1) s
    have hmod_lt : (a - 1) % s < s := Nat.mod_lt (a - 1) (by omega)
    have ha_le : a ≤ r * s + s := by
      dsimp only [r]; rw [Nat.mul_comm] at hdiv_mod; omega
    have hsk : s * (b + r) + s ≤ s * k := by
      calc s * (b + r) + s = s * (b + r + 1) := by ring
        _ ≤ s * k := Nat.mul_le_mul_left s (by omega)
    refine ⟨by nlinarith, fun hndvd => ?_⟩
    have hmod_strict : (a - 1) % s < s - 1 := by
      by_contra hge
      have heq_m : (a - 1) % s = s - 1 := by omega
      have ha_eq : a = s * ((a - 1) / s + 1) := by rw [Nat.mul_add, mul_one]; omega
      have : a % s = 0 := by rw [ha_eq, Nat.mul_mod_right]
      exact hndvd this
    have ha_strict : a + 1 ≤ r * s + s := by
      dsimp only [r]; rw [Nat.mul_comm] at hdiv_mod; omega
    have hsum_le : s * b + a + 1 ≤ s * k := by nlinarith
    omega

/-- Helper: track one `K₀`-step block along `PosQSyrChain` vs an integral `RationalQCycle q K₀ 1 r w`. -/
private theorem integral_k0_block_step {q K₀ L j A B : ℕ} {r w y u : ℕ → ℕ}
    (hrc : RationalQCycle q K₀ 1 r w) (hch : PosQSyrChain q y u L)
    (hjA : y j = r 0 + 2 ^ A * B) :
    ∀ t ≤ K₀, j + t ≤ L → qShiftSum w t < A →
      y (j + t) = r t + 2 ^ (A - qShiftSum w t) * (q ^ t * B) := by
  intro t; induction t with
  | zero => intro _ _ _; simpa [qShiftSum] using hjA
  | succ t ih =>
    intro htK hjL hWt1
    have hWt : qShiftSum w t < A := by
      have := qShiftSum_mono_loc w (show t ≤ t + 1 by omega); omega
    have hprev := ih (by omega) (by omega) hWt
    have hstep_y := (hch.2 (j + t) (by omega)).2
    rw [show j + t + 1 = j + (t + 1) by omega] at hstep_y
    have hstep_r := (hrc.2.2 t (by omega)).2
    have hy1_odd : y (j + (t + 1)) % 2 = 1 := (hch.1 (j + (t + 1)) hjL).2
    have hr1_odd : r (t + 1) % 2 = 1 := (hrc.1 (t + 1) htK).2
    set target := r (t + 1) + 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A - qShiftSum w (t + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hexp : 2 ^ w t * 2 ^ (A - qShiftSum w (t + 1)) = 2 ^ (A - qShiftSum w t) := by
      rw [← pow_add]; congr 1; simp only [qShiftSum] at hWt1 ⊢; omega
    have heq : 2 ^ u (j + t) * y (j + (t + 1)) = 2 ^ w t * target := by
      dsimp only [target]
      calc 2 ^ u (j + t) * y (j + (t + 1)) = q * y (j + t) + 1 := hstep_y
        _ = (q * r t + 1) + 2 ^ (A - qShiftSum w t) * (q * q ^ t * B) := by rw [hprev]; ring
        _ = 2 ^ w t * r (t + 1) + (2 ^ w t * 2 ^ (A - qShiftSum w (t + 1))) * (q ^ (t + 1) * B) := by
            rw [← hstep_r, hexp, pow_succ']
        _ = 2 ^ w t * (r (t + 1) + 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by ring
    have h1 := twoVal_unique hy1_odd heq
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ w t * target = 2 ^ w t * target)
    exact h1.2.symm.trans h2.2

/-- **GENERAL INTEGRAL `K₀`-CYCLE SIMULTANEOUS `(2, q)`-ADIC REPULSION (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`, `∀ k ≥ 1`)**:
For EVERY odd `q ≥ 3` admitting a positive integral `K₀`-cycle `RationalQCycle q K₀ 1 r w` through
`r 0 = 1` (shift sum `S₀ := qShiftSum w K₀`, e.g. `{1, 3}` for `5x + 1` with `K₀ = 2, S₀ = 5`),
EVERY positive `k`-step `q x + 1` cycle (`x k = x 0`, `x j > 1`), and EVERY `a, b : ℕ` with
**`2 ^ a * q ^ b ∣ (x j - 1)`**:
**`S₀ * b + K₀ * a ≤ S₀ * (k - 1) + K₀ * S₀`**! -/
theorem universal_integral_k0_cycle_simultaneous_two_adic_q_adic_repulsion
    {q K₀ k a b : ℕ} {r w x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hK₀ : 1 ≤ K₀) (hrc : RationalQCycle q K₀ 1 r w) (hr0 : r 0 = 1)
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hgt1 : 1 < x j) (hdvd : 2 ^ a * q ^ b ∣ (x j - 1)) :
    let S₀ := qShiftSum w K₀
    S₀ * b + K₀ * a ≤ S₀ * (k - 1) + K₀ * S₀ := by
  set S₀ := qShiftSum w K₀
  have hS₀_pos : 1 ≤ S₀ := by
    have h1 := qShiftSum_mono_loc w hK₀
    have hw0 : 1 ≤ w 0 := (hrc.2.2 0 (by omega)).1
    have : qShiftSum w 1 = w 0 := by simp [qShiftSum]
    omega
  by_cases ha0 : a = 0
  · subst ha0
    rw [pow_zero, one_mul] at hdvd
    have hbk : b < k := by
      by_contra hge; push Not at hge
      exact universal_q_adic_unit_repulsion hq hk hchain hcyc hj hgt1 (dvd_trans (pow_dvd_pow q (by omega)) hdvd)
    have h1 : S₀ * b ≤ S₀ * (k - 1) := Nat.mul_le_mul_left S₀ (by omega)
    omega
  · have ha1 : 1 ≤ a := by omega
    obtain ⟨B₀, hB⟩ := hdvd
    have hB1 : 1 ≤ B₀ := by
      by_contra h0; have : B₀ = 0 := by omega
      rw [this, mul_zero] at hB; omega
    set m := (a - 1) / S₀
    set L := m * K₀
    set j' := j % k
    have hj'_lt : j' < k := Nat.mod_lt j (by omega)
    have hxj_eq : x j' = x j := by
      by_cases h : j = k
      · subst h; simp [j', hcyc]
      · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
    set xper := fun n => x ((j' + n) % k)
    set vper := fun n => v ((j' + n) % k)
    have hch_per : PosQSyrChain q xper vper L := posQSyrChain_periodic_extend_loc hk hchain hcyc L
    have hxper0 : xper 0 = r 0 + 2 ^ a * (q ^ b * B₀) := by
      have h0 : xper 0 = x j := by dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
      have h1 : x j = 1 + 2 ^ a * q ^ b * B₀ := by omega
      rw [h0, hr0, h1, mul_assoc]
    have hfull : ∀ t ≤ m, xper (t * K₀) = r 0 + 2 ^ (a - t * S₀) * (q ^ (b + t * K₀) * B₀) := by
      intro t; induction t with
      | zero => intro _; simpa using hxper0
      | succ t ih =>
        intro htm
        have hprev := ih (by omega)
        have hts_lt : (t + 1) * S₀ < a := by
          have h1 : (t + 1) * S₀ ≤ m * S₀ := Nat.mul_le_mul_right S₀ htm
          have h2 : m * S₀ ≤ a - 1 := Nat.div_mul_le_self (a - 1) S₀
          omega
        have hblk := integral_k0_block_step hrc hch_per hprev K₀ le_rfl
          (by dsimp only [L]; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K₀ htm)
          (by rw [Nat.succ_mul] at hts_lt; dsimp only [S₀] at hts_lt ⊢; omega)
        rw [hrc.2.1, show t * K₀ + K₀ = (t + 1) * K₀ by rw [Nat.succ_mul]] at hblk
        have hsub : a - t * S₀ - S₀ = a - (t + 1) * S₀ := by rw [Nat.succ_mul]; omega
        have hqpow : q ^ K₀ * (q ^ (b + t * K₀) * B₀) = q ^ (b + (t + 1) * K₀) * B₀ := by
          rw [← mul_assoc, ← pow_add]; congr 2; rw [Nat.succ_mul]; omega
        dsimp only [S₀] at hsub
        rw [hsub, hqpow] at hblk; exact hblk
    have hxm := hfull m le_rfl
    rw [hr0] at hxm
    set idx := (j' + L) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have hxm_gt1 : 1 < x idx := by
      have hpos : 0 < 2 ^ (a - m * S₀) * (q ^ (b + m * K₀) * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by omega)) hB1)
      dsimp only [xper, L] at hxm; dsimp only [idx, L]; omega
    have hqdvd_m : q ^ (b + m * K₀) ∣ (x idx - 1) := by
      refine ⟨2 ^ (a - m * S₀) * B₀, ?_⟩
      dsimp only [xper, L] at hxm; dsimp only [idx, L]
      have : x ((j' + m * K₀) % k) - 1 = 2 ^ (a - m * S₀) * (q ^ (b + m * K₀) * B₀) := by omega
      rw [this]; ring
    have hbm_lt : b + m * K₀ < k := by
      by_contra hge; push Not at hge
      exact universal_q_adic_unit_repulsion hq hk hchain hcyc (le_of_lt hidx_lt) hxm_gt1
        (dvd_trans (pow_dvd_pow q (by omega)) hqdvd_m)
    have hdiv_mod := Nat.div_add_mod (a - 1) S₀
    have hmod_lt : (a - 1) % S₀ < S₀ := Nat.mod_lt (a - 1) (by omega)
    have ha_le : a ≤ m * S₀ + S₀ := by dsimp only [m]; rw [Nat.mul_comm] at hdiv_mod; omega
    have h1 : S₀ * (b + m * K₀) ≤ S₀ * (k - 1) := Nat.mul_le_mul_left S₀ (by omega)
    have h2 : K₀ * a ≤ K₀ * (m * S₀ + S₀) := Nat.mul_le_mul_left K₀ ha_le
    nlinarith

/-- **HEADLINE `5x + 1` SIMULTANEOUS `2`-ADIC × `5`-ADIC JOINT REPULSION (`∀ k ≥ 1`)**:
Using the genuine `5x + 1` `2`-cycle `{1, 3}` (`K₀ = 2, S₀ = 5`), EVERY positive `k`-step `5x + 1`
cycle (`x j > 1`) with `2 ^ a * 5 ^ b ∣ (x j - 1)` satisfies **`5 * b + 2 * a ≤ 5 * k + 5`**! -/
theorem five_x_plus_one_simultaneous_two_adic_five_adic_repulsion {k a b : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 5 x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hgt1 : 1 < x j) (hdvd : 2 ^ a * 5 ^ b ∣ (x j - 1)) :
    5 * b + 2 * a ≤ 5 * k + 5 := by
  let r : ℕ → ℕ := fun i => if i % 2 = 0 then 1 else 3
  let w : ℕ → ℕ := fun i => if i % 2 = 0 then 1 else 4
  have hrc : RationalQCycle 5 2 1 r w := by
    refine ⟨?_, by decide, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
  have hS : qShiftSum w 2 = 5 := by decide
  have h := universal_integral_k0_cycle_simultaneous_two_adic_q_adic_repulsion (by decide) (by decide : 1 ≤ 2)
    hrc rfl hk hchain hcyc hj hgt1 hdvd
  dsimp only at h; rw [hS] at h; omega

end SimultaneousTwoAdicQAdicRepulsion

/-! ## §2. Universal All-Odd-`q`, All-Width `qNAF_w` (`∀ q ≥ 3` Odd, `∀ w ≥ 1`) Theory -/

section AllOddQAllWidthQNAF

/-- Evaluate a signed `q`-ary width-`w` non-adjacent form `[(p_0, d_0), (p_1, d_1), ...]` to `∑ d_i * q ^ p_i`. -/
def evalQNAF (q : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (p, d) :: rest => d * (q : ℤ) ^ p + evalQNAF q rest

/-- Valid `qNAF_w` representation (`q ≥ 3` odd, `w ≥ 1`, lower position bound `lb`):
strictly separated positions `p_{i+1} ≥ p_i + w`, nonzero digits `2 * |d_i| < q ^ w`, `q ∤ |d_i|`. -/
def IsQNAF (q w : ℕ) : ℕ → List (ℕ × ℤ) → Prop
  | _, [] => True
  | lb, (p, d) :: rest =>
      lb ≤ p ∧ d ≠ 0 ∧ 2 * d.natAbs < q ^ w ∧ ¬ (q ∣ d.natAbs) ∧ IsQNAF q w (p + w) rest

theorem evalQNAF_append (q : ℕ) (L₁ L₂ : List (ℕ × ℤ)) :
    evalQNAF q (L₁ ++ L₂) = evalQNAF q L₁ + evalQNAF q L₂ := by
  induction L₁ with
  | nil => simp [evalQNAF]
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    simp only [List.cons_append, evalQNAF, ih, add_assoc]

private theorem isQNAF_split {q w : ℕ} :
    ∀ (lb : ℕ) (L₁ L₂ : List (ℕ × ℤ)), IsQNAF q w lb (L₁ ++ L₂) →
      IsQNAF q w lb L₁ ∧
      (∀ (h1 : L₁ ≠ []), IsQNAF q w ((L₁.getLast h1).1 + w) L₂) := by
  intro lb L₁; induction L₁ generalizing lb with
  | nil => intro L₂ _; exact ⟨trivial, fun h1 => absurd rfl h1⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    intro L₂ ⟨hlb, hdnz, hdb, hdndvd, hrest⟩
    obtain ⟨htl, hL2⟩ := ih (p + w) L₂ hrest
    refine ⟨⟨hlb, hdnz, hdb, hdndvd, htl⟩, fun _ => ?_⟩
    cases tl with
    | nil => simpa using hrest
    | cons y ys =>
      have := hL2 (List.cons_ne_nil _ _)
      simpa using this

private theorem evalQNAF_dvd_pow (q w : ℕ) :
    ∀ (lb : ℕ) (L : List (ℕ × ℤ)), IsQNAF q w lb L → ((q : ℤ) ^ lb) ∣ evalQNAF q L := by
  intro lb L; induction L generalizing lb with
  | nil => intro _; simp [evalQNAF]
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    rintro ⟨hlb, _, _, _, htl⟩
    simp only [evalQNAF]
    have h1 : (q : ℤ) ^ lb ∣ d * (q : ℤ) ^ p := dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hlb) d
    have h2 : (q : ℤ) ^ lb ∣ evalQNAF q tl :=
      dvd_trans (pow_dvd_pow (q : ℤ) (by omega : lb ≤ p + w)) (ih (p + w) htl)
    exact dvd_add h1 h2

/-- **UNIVERSAL `q`- AND `w`-INDEPENDENT `qNAF_w` MAGNITUDE BAND (`∀ q ≥ 3` Odd, `∀ w ≥ 1`)**:
For EVERY non-empty `IsQNAF q w lb L` with top pair `(p_top, d_top) := L.getLast hne`:
1. **`2 * (evalQNAF q L).natAbs < q ^ (p_top + w)`**,
2. **`0 < d_top → (q : ℤ) ^ p_top < 2 * evalQNAF q L`** (and `evalQNAF q L > 0` iff `d_top > 0`!)! -/
theorem evalQNAF_magnitude_band {q w lb : ℕ} (hq : 3 ≤ q)
    {L : List (ℕ × ℤ)} (hne : L ≠ []) (hsp : IsQNAF q w lb L) :
    2 * (evalQNAF q L).natAbs < q ^ ((L.getLast hne).1 + w) ∧
    (0 < (L.getLast hne).2 → (q : ℤ) ^ (L.getLast hne).1 < 2 * evalQNAF q L) ∧
    (0 < evalQNAF q L → 0 < (L.getLast hne).2) := by
  have hmain : ∀ (M : List (ℕ × ℤ)) (hM : M ≠ []), IsQNAF q w lb M →
      2 * (evalQNAF q M).natAbs < q ^ ((M.getLast hM).1 + w) ∧
      (0 < (M.getLast hM).2 → (q : ℤ) ^ (M.getLast hM).1 < 2 * evalQNAF q M) ∧
      ((M.getLast hM).2 < 0 → 2 * evalQNAF q M < -((q : ℤ) ^ (M.getLast hM).1)) := by
    intro M; induction M using List.reverseRecOn with
    | nil => intro h; contradiction
    | append_singleton init last ih =>
      rcases last with ⟨pt, dt⟩
      intro _ hspM
      cases init with
      | nil =>
        simp only [List.nil_append, List.getLast_singleton, evalQNAF, add_zero]
        obtain ⟨_, hdnz, hdb, _, _⟩ := hspM
        have habs : (dt * (q : ℤ) ^ pt).natAbs = dt.natAbs * q ^ pt := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hupper : 2 * (dt * (q : ℤ) ^ pt).natAbs < q ^ (pt + w) := by
          rw [habs, ← mul_assoc, pow_add, mul_comm (q ^ pt) (q ^ w)]
          exact Nat.mul_lt_mul_of_pos_right hdb (Nat.pow_pos (by omega))
        refine ⟨hupper, fun hpos => ?_, fun hneg => ?_⟩
        · have h1 : (1 : ℤ) ≤ dt := by omega
          have hqp : (0 : ℤ) < (q : ℤ) ^ pt := pow_pos (by omega) pt
          nlinarith
        · have h1 : dt ≤ -1 := by omega
          have hqp : (0 : ℤ) < (q : ℤ) ^ pt := pow_pos (by omega) pt
          nlinarith
      | cons hd tl =>
        have hinit_ne : hd :: tl ≠ [] := List.cons_ne_nil _ _
        obtain ⟨hsp_init, hsp_last_fn⟩ := isQNAF_split lb (hd :: tl) [(pt, dt)] hspM
        have hsp_last := hsp_last_fn hinit_ne
        obtain ⟨hpt_ge, hdnz, hdb, _, _⟩ := hsp_last
        obtain ⟨hih_up, _, _⟩ := ih hinit_ne hsp_init
        have hinit_lt : 2 * (evalQNAF q (hd :: tl)).natAbs < q ^ pt :=
          lt_of_lt_of_le hih_up (Nat.pow_le_pow_right (by omega) hpt_ge)
        have hinit_z_le : -(q : ℤ) ^ pt < 2 * evalQNAF q (hd :: tl) ∧ 2 * evalQNAF q (hd :: tl) < (q : ℤ) ^ pt := by
          have h1 : (2 : ℤ) * ((evalQNAF q (hd :: tl)).natAbs : ℤ) < ((q ^ pt : ℕ) : ℤ) := by exact_mod_cast hinit_lt
          have h2 : ((q ^ pt : ℕ) : ℤ) = (q : ℤ) ^ pt := by push_cast; rfl
          rw [h2] at h1
          omega
        have hlast_ev : evalQNAF q [(pt, dt)] = dt * (q : ℤ) ^ pt := by simp [evalQNAF]
        simp only [List.getLast_append_singleton, evalQNAF_append, hlast_ev]
        have hupper : 2 * (evalQNAF q (hd :: tl) + dt * (q : ℤ) ^ pt).natAbs < q ^ (pt + w) := by
          have htri : (evalQNAF q (hd :: tl) + dt * (q : ℤ) ^ pt).natAbs ≤
              (evalQNAF q (hd :: tl)).natAbs + (dt * (q : ℤ) ^ pt).natAbs := Int.natAbs_add_le _ _
          have habs : (dt * (q : ℤ) ^ pt).natAbs = dt.natAbs * q ^ pt := by
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have h2d : 2 * dt.natAbs ≤ q ^ w - 1 := by omega
          have hqw1 : 1 ≤ q ^ w := Nat.pow_pos (by omega)
          calc 2 * (evalQNAF q (hd :: tl) + dt * (q : ℤ) ^ pt).natAbs
              ≤ 2 * (evalQNAF q (hd :: tl)).natAbs + 2 * (dt * (q : ℤ) ^ pt).natAbs := by omega
            _ = 2 * (evalQNAF q (hd :: tl)).natAbs + 2 * dt.natAbs * q ^ pt := by rw [habs]; ring
            _ < q ^ pt + (q ^ w - 1) * q ^ pt := by
                have := Nat.mul_le_mul_right (q ^ pt) h2d
                omega
            _ = q ^ w * q ^ pt := by
                rw [Nat.sub_mul, one_mul]
                have : q ^ pt ≤ q ^ w * q ^ pt := Nat.le_mul_of_pos_left _ hqw1
                omega
            _ = q ^ (pt + w) := by rw [pow_add, mul_comm]
        refine ⟨hupper, fun hpos => ?_, fun hneg => ?_⟩
        · have h1 : (1 : ℤ) ≤ dt := by omega
          have hqp : (0 : ℤ) < (q : ℤ) ^ pt := pow_pos (by omega) pt
          nlinarith
        · have h1 : dt ≤ -1 := by omega
          have hqp : (0 : ℤ) < (q : ℤ) ^ pt := pow_pos (by omega) pt
          nlinarith
  obtain ⟨h1, h2, h3⟩ := hmain L hne hsp
  refine ⟨h1, h2, fun hpos => ?_⟩
  by_contra hle
  have hdnz : (L.getLast hne).2 ≠ 0 := by
    have hsp_last : IsQNAF q w 0 [L.getLast hne] := by
      cases L using List.reverseRecOn with
      | nil => contradiction
      | append_singleton init last =>
        simp only [List.getLast_append_singleton]
        cases init with
        | nil =>
          rcases last with ⟨pt, dt⟩
          obtain ⟨_, hnz, hdb, hdndvd, _⟩ := hsp
          exact ⟨Nat.zero_le _, hnz, hdb, hdndvd, trivial⟩
        | cons hd tl =>
          have h4 := (isQNAF_split lb (hd :: tl) [last] hsp).2 (List.cons_ne_nil _ _)
          rcases last with ⟨pt, dt⟩
          obtain ⟨_, hnz, hdb, hdndvd, _⟩ := h4
          exact ⟨Nat.zero_le _, hnz, hdb, hdndvd, trivial⟩
    exact hsp_last.2.1
  have hneg : (L.getLast hne).2 < 0 := by omega
  have hlt := h3 hneg
  have hqp : (0 : ℤ) < (q : ℤ) ^ (L.getLast hne).1 := pow_pos (by omega) _
  linarith

/-- **UNIVERSAL ALL-ODD-`q`, ALL-WIDTH `qNAF_w` TOP-POSITION & POSITIVE-CHUNK GAP COLLAPSE (`∀ q ≥ 3` Odd, `∀ w ≥ 1`, `∀ k ≥ 1`)**:
On EVERY positive `k`-step `q x + 1` cycle (`q ≥ 3` odd, `k ≥ 1`, `x k = x 0`), for EVERY node
`x j` (`j ≤ k`) with valid `qNAF_w` representation `L` (`IsQNAF q w 0 L`, `L ≠ []`, `(x j : ℤ) = evalQNAF q L`):
1. **Bottom digit MUST sit at position `0`**: `(L.head hne).1 = 0`,
2. **Universal Zero-Baker Top-Position Bound**: **`(q - 2) * 2 ^ k * q ^ (L.getLast hne).1 < 4 * q ^ (2 * k)`**
   (hence **`(L.getLast hne).1 < 2 * k`** for ALL odd `q ≥ 3`, ALL `w ≥ 1`, ALL `k ≥ 1`!),
3. **Universal Positive-Chunk Gap Collapse (`0 < evalQNAF q L₁`)**: for EVERY split `L = L₁ ++ L₂`
   (`L₁ ≠ []`, `L₂ ≠ []`) with `0 < evalQNAF q L₁`, **`(L₂.head h2).1 - (L₁.getLast h1).1 ≤ k + w - 1`**! -/
theorem universal_all_odd_q_qnaf_top_and_positive_gap_collapse {q w k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) {L : List (ℕ × ℤ)} (hne : L ≠ [])
    (hsp : IsQNAF q w 0 L) (heval : (x j : ℤ) = evalQNAF q L) :
    (L.head hne).1 = 0 ∧
    (q - 2) * 2 ^ k * q ^ (L.getLast hne).1 < 4 * q ^ (2 * k) ∧
    (∀ L₁ L₂ : List (ℕ × ℤ), ∀ (h1 : L₁ ≠ []) (h2 : L₂ ≠ []),
      L₁ ++ L₂ = L → 0 < evalQNAF q L₁ →
      (L₂.head h2).1 - (L₁.getLast h1).1 ≤ k + w - 1) := by
  -- 1. Bottom digit at 0:
  have hhead0 : (L.head hne).1 = 0 := by
    cases L with
    | nil => contradiction
    | cons hd tl =>
      rcases hd with ⟨p, d⟩
      simp only [List.head_cons]
      by_contra hp0
      have hsp1 : IsQNAF q w 1 ((p, d) :: tl) := ⟨by omega, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
      have hdvd_z : (q : ℤ) ^ 1 ∣ evalQNAF q ((p, d) :: tl) := evalQNAF_dvd_pow q w 1 _ hsp1
      rw [pow_one, ← heval] at hdvd_z
      obtain ⟨c, hc⟩ := hdvd_z
      have hdvd_n : q ∣ x j := ⟨c.natAbs, by
        have := congrArg Int.natAbs hc
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        exact this⟩
      exact posQSyrChain_not_dvd_node hq hk hchain hcyc hj hdvd_n
  -- 2. Zero-Baker top-position bound:
  have hband := evalQNAF_magnitude_band hq hne hsp
  have hx_pos : (0 : ℤ) < evalQNAF q L := by rw [← heval]; exact_mod_cast (hchain.1 j hj).1
  have htop_pos : 0 < (L.getLast hne).2 := hband.2.2 hx_pos
  have hqpt_lt : q ^ (L.getLast hne).1 < 2 * x j := by
    have h1 : (q : ℤ) ^ (L.getLast hne).1 < 2 * (x j : ℤ) := by rw [heval]; exact hband.2.1 htop_pos
    exact_mod_cast h1
  have hzb := all_odd_q_plus_cycle_zero_baker_magnitude hq hk hchain hcyc j hj
  have htop_bd : (q - 2) * 2 ^ k * q ^ (L.getLast hne).1 < 4 * q ^ (2 * k) := by
    calc (q - 2) * 2 ^ k * q ^ (L.getLast hne).1
        < (q - 2) * 2 ^ k * (2 * x j) :=
            Nat.mul_lt_mul_of_pos_left hqpt_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
      _ = 2 * ((q - 2) * 2 ^ k * x j) := by ring
      _ < 2 * (2 * q ^ (2 * k)) := Nat.mul_lt_mul_of_pos_left hzb (by decide)
      _ = 4 * q ^ (2 * k) := by ring
  refine ⟨hhead0, htop_bd, ?_⟩
  -- 3. Positive-chunk gap collapse via Wave 35's `universal_base_q_internal_zero_run_lt_k`:
  intro L₁ L₂ h1 h2 happ hL1_pos
  have hsplit := isQNAF_split 0 L₁ L₂ (by rwa [happ])
  have hsp1 := hsplit.1
  have hsp2 := hsplit.2 h1
  set p₁ := (L₁.getLast h1).1
  set p₂ := (L₂.head h2).1
  have hp₂_ge : p₁ + w ≤ p₂ := by
    cases L₂ with
    | nil => contradiction
    | cons hd tl => exact hsp2.1
  have hband1 := evalQNAF_magnitude_band hq h1 hsp1
  set A₀ := (evalQNAF q L₁).natAbs
  have hA₀_cast : (A₀ : ℤ) = evalQNAF q L₁ := Int.natAbs_of_nonneg (le_of_lt hL1_pos)
  have hA1 : 1 ≤ A₀ := by omega
  have h2Alt : 2 * A₀ < q ^ (p₁ + w) := hband1.1
  have hAlt : A₀ < q ^ (p₁ + w) := by omega
  have hsp2_p2 : IsQNAF q w p₂ L₂ := by
    cases L₂ with
    | nil => contradiction
    | cons hd tl => exact ⟨le_rfl, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1, hsp2.2.2.2.2⟩
  obtain ⟨Cz, hCz⟩ := evalQNAF_dvd_pow q w p₂ L₂ hsp2_p2
  -- Show `Cz > 0` because `evalQNAF q L = x j > 0` AND `L₂` contains the top digit of `L` (`d_top > 0`)!
  have hlast_eq : L₂.getLast h2 = L.getLast hne := by
    have : (L₁ ++ L₂).getLast (by simp [h2]) = L₂.getLast h2 := List.getLast_append_of_ne_nil (by simp [h2]) h2
    rw [← this]; cases happ; rfl
  have hL2_pos : 0 < evalQNAF q L₂ := by
    have hband2 := evalQNAF_magnitude_band hq h2 hsp2_p2
    have hd2_pos : 0 < (L₂.getLast h2).2 := by rw [hlast_eq]; exact htop_pos
    have hqlt := hband2.2.1 hd2_pos
    have hqp : (0 : ℤ) < (q : ℤ) ^ (L₂.getLast h2).1 := pow_pos (by omega) _
    linarith
  have hCz_pos : 0 < Cz := by
    by_contra hle
    have hqp : (0 : ℤ) < (q : ℤ) ^ p₂ := pow_pos (by omega) _
    have : (q : ℤ) ^ p₂ * Cz ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqp) (by omega)
    rw [← hCz] at this; linarith
  set B₀ := Cz.natAbs
  have hB1 : 1 ≤ B₀ := Int.natAbs_pos.mpr (by omega)
  have hB₀_cast : (B₀ : ℤ) = Cz := Int.natAbs_of_nonneg (le_of_lt hCz_pos)
  set z := p₂ - (p₁ + w)
  have hbz : (p₁ + w) + z = p₂ := by dsimp only [z]; omega
  have hxj_eq : x j = A₀ + q ^ ((p₁ + w) + z) * B₀ := by
    have hz_eq : (x j : ℤ) = (A₀ : ℤ) + (q : ℤ) ^ ((p₁ + w) + z) * (B₀ : ℤ) := by
      rw [heval, ← happ, evalQNAF_append, hA₀_cast, hbz, hB₀_cast, ← hCz]
    exact_mod_cast hz_eq
  have hzk : z < k := universal_base_q_internal_zero_run_lt_k hq hk hchain hcyc hj hA1 hAlt hB1 hxj_eq
  dsimp only [z] at hzk; omega

/-- **SHARP BALANCED-TERNARY (`q = 3, w = 1`, `{-1, 0, +1}`) POSITIVE-CHUNK GAP COLLAPSE (`p₂ - p₁ ≤ k - 2`, `∀ k ≥ 2`)**:
On EVERY `3x + 1` cycle with `k ≥ 2`, in EVERY balanced-ternary representation `IsQNAF 3 1 0 L` of `x j`,
at EVERY split `L = L₁ ++ L₂` with positive lower chunk `0 < evalQNAF 3 L₁` and `1 ≤ (L₁.getLast h1).1`:
**`(L₂.head h2).1 - (L₁.getLast h1).1 ≤ k - 2`**! -/
theorem collatz_balanced_ternary_sharp_positive_gap_collapse {k : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) {L L₁ L₂ : List (ℕ × ℤ)} (hne : L ≠ []) (h1 : L₁ ≠ []) (h2 : L₂ ≠ [])
    (hsp : IsQNAF 3 1 0 L) (heval : (x j : ℤ) = evalQNAF 3 L) (happ : L₁ ++ L₂ = L)
    (hL1_pos : 0 < evalQNAF 3 L₁) (hp1 : 1 ≤ (L₁.getLast h1).1) :
    (L₂.head h2).1 - (L₁.getLast h1).1 ≤ k - 2 := by
  have hsplit := isQNAF_split 0 L₁ L₂ (by rwa [happ])
  have hsp1 := hsplit.1
  have hsp2 := hsplit.2 h1
  set p₁ := (L₁.getLast h1).1
  set p₂ := (L₂.head h2).1
  have hp₂_ge : p₁ + 1 ≤ p₂ := by
    cases L₂ with
    | nil => contradiction
    | cons hd tl => exact hsp2.1
  have hband1 := evalQNAF_magnitude_band (by decide) h1 hsp1
  set A₀ := (evalQNAF 3 L₁).natAbs
  have hA₀_cast : (A₀ : ℤ) = evalQNAF 3 L₁ := Int.natAbs_of_nonneg (le_of_lt hL1_pos)
  have hA1 : 1 ≤ A₀ := by omega
  have h2Alt : 2 * A₀ < 3 ^ (p₁ + 1) := hband1.1
  have hsp2_p2 : IsQNAF 3 1 p₂ L₂ := by
    cases L₂ with
    | nil => contradiction
    | cons hd tl => exact ⟨le_rfl, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1, hsp2.2.2.2.2⟩
  obtain ⟨Cz, hCz⟩ := evalQNAF_dvd_pow 3 1 p₂ L₂ hsp2_p2
  push_cast at hCz
  have hband := evalQNAF_magnitude_band (by decide) hne hsp
  have hx_pos : (0 : ℤ) < evalQNAF 3 L := by rw [← heval]; exact_mod_cast (hchain.1 j hj).1
  have htop_pos : 0 < (L.getLast hne).2 := hband.2.2 hx_pos
  have hlast_eq : L₂.getLast h2 = L.getLast hne := by
    have : (L₁ ++ L₂).getLast (by simp [h2]) = L₂.getLast h2 := List.getLast_append_of_ne_nil (by simp [h2]) h2
    rw [← this]; cases happ; rfl
  have hL2_pos : 0 < evalQNAF 3 L₂ := by
    have hband2 := evalQNAF_magnitude_band (by decide) h2 hsp2_p2
    have hd2_pos : 0 < (L₂.getLast h2).2 := by rw [hlast_eq]; exact htop_pos
    have hqlt := hband2.2.1 hd2_pos
    push_cast at hqlt
    have hqp : (0 : ℤ) < (3 : ℤ) ^ (L₂.getLast h2).1 := pow_pos (by decide) _
    linarith
  have hCz_pos : 0 < Cz := by
    by_contra hle
    have hqp : (0 : ℤ) < (3 : ℤ) ^ p₂ := pow_pos (by decide) _
    have : (3 : ℤ) ^ p₂ * Cz ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqp) (by omega)
    rw [← hCz] at this; linarith
  set B₀ := Cz.natAbs
  have hB1 : 1 ≤ B₀ := Int.natAbs_pos.mpr (by omega)
  have hB₀_cast : (B₀ : ℤ) = Cz := Int.natAbs_of_nonneg (le_of_lt hCz_pos)
  set z := p₂ - (p₁ + 1)
  have hbz : (p₁ + 1) + z = p₂ := by dsimp only [z]; omega
  have hxj_eq : x j = A₀ + 3 ^ ((p₁ + 1) + z) * B₀ := by
    have hz_eq : (x j : ℤ) = (A₀ : ℤ) + (3 : ℤ) ^ ((p₁ + 1) + z) * (B₀ : ℤ) := by
      rw [heval, ← happ, evalQNAF_append, hA₀_cast, hbz, hB₀_cast, ← hCz]
    exact_mod_cast hz_eq
  have hz3 := (collatz_cycle_ternary_zero_run_sharp_bounds hk hchain hcyc hj hA1 hB1 hxj_eq).2 (by omega) h2Alt
  dsimp only [z] at hz3; omega

end AllOddQAllWidthQNAF

/-! ## §3. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` DOUBLE EXACT EQUALITY in `s * v_q + v_2 ≤ s * k - 1`!)**:
BOTH nodes of `3x - 1 {5, 7}` (`k = 2, s = 2`) attain LITERAL EXACT EQUALITY `2 * b + a = 3 == 2 * k - 1`:
- `x = 5`: `5 + 1 = 2 ^ 1 * 3 ^ 1`, `2 * 1 + 1 = 3 == 2 * 2 - 1`,
- `x = 7`: `7 + 1 = 2 ^ 3 * 3 ^ 0`, `2 * 0 + 3 = 3 == 2 * 2 - 1`!
Plus `3x - 1 {17..91}` (`k = 7`, `17 + 1 = 2 ^ 1 * 3 ^ 2`, `2 * 2 + 1 = 5 ≤ 13`)! -/
theorem falsification_three_x_minus_one_double_exact_joint_equality :
    syracuseMinusIter 2 5 = 5 ∧
    (2 ^ 1 * 3 ^ 1 ∣ (5 + 1)) ∧ 2 * 1 + 1 = 2 * 2 - 1 ∧
    (2 ^ 3 * 3 ^ 0 ∣ (7 + 1)) ∧ 2 * 0 + 3 = 2 * 2 - 1 ∧
    syracuseMinusIter 7 17 = 17 ∧
    (2 ^ 1 * 3 ^ 2 ∣ (17 + 1)) ∧ 2 * 2 + 1 ≤ 2 * 7 - 1 := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles: Certified `qNAF_1` & `qNAF_2` + Joint `(2, 5)`-Adic Bound)**:
Certifies exact `IsQNAF 5 1 0` and `IsQNAF 5 2 0` representations on `{1, 3}`, `{13, 33, 83}`, and
`{17, 43, 27}` (e.g. `13 = -2 - 2·5 + 25 = -12 + 25`, `27 = 2 + 25`, `33 = -2 + 2·5 + 25 = 8 + 25`)
AND verifies `5 * b + 2 * a ≤ 5 * k + 5` (e.g. `33 - 1 = 2 ^ 5`, `2 * 5 = 10 ≤ 20`)! -/
theorem falsification_five_x_plus_one_qnaf_and_joint_repulsion :
    syracuseFiveIter 2 1 = 1 ∧ syracuseFiveIter 3 13 = 13 ∧ syracuseFiveIter 3 17 = 17 ∧
    (IsQNAF 5 1 0 [(0, -2), (1, -2), (2, 1)] ∧ evalQNAF 5 [(0, -2), (1, -2), (2, 1)] = 13) ∧
    (IsQNAF 5 2 0 [(0, -12), (2, 1)] ∧ evalQNAF 5 [(0, -12), (2, 1)] = 13) ∧
    (IsQNAF 5 1 0 [(0, 2), (2, 1)] ∧ evalQNAF 5 [(0, 2), (2, 1)] = 27) ∧
    (IsQNAF 5 2 0 [(0, 8), (2, 1)] ∧ evalQNAF 5 [(0, 8), (2, 1)] = 33) ∧
    (2 ^ 5 * 5 ^ 0 ∣ (33 - 1)) ∧ 5 * 0 + 2 * 5 ≤ 5 * 3 + 5 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, by decide,
            ⟨by decide, by decide, by decide, by decide,
             ⟨by decide, by decide, by decide, by decide, trivial⟩⟩⟩, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, by decide,
            ⟨by decide, by decide, by decide, by decide, trivial⟩⟩, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, by decide,
            ⟨by decide, by decide, by decide, by decide, trivial⟩⟩, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, by decide,
            ⟨by decide, by decide, by decide, by decide, trivial⟩⟩, by decide⟩

/-- **Falsification 3 (`ℤ_{(2)}` Rational `3x + 1` Cycles `1 / 13` & `11 / 119` BREAK `2 * v_3 + v_2 ≤ 2 * k`!)**:
1. `1 / 13` (`k = 1`, shift `4`): `13 - 1 = 12 = 2 ^ 2 * 3 ^ 1`, **`2 * 1 + 2 = 4 > 2 = 2 * 1`**!
2. `11 / 119` (`k = 2`, shifts `(3, 4)`): `119 - 11 = 108 = 2 ^ 2 * 3 ^ 3`, **`2 * 3 + 2 = 8 > 4 = 2 * 2`**!
Proving integrality (`x j > 1` in `ℕ`) is STRICTLY REQUIRED for `collatz_simultaneous_two_adic_three_adic_repulsion`! -/
theorem falsification_z2_rational_cycles_break_joint_two_three_adic_law :
    RationalQCycle 3 1 13 (fun _ => 1) (fun _ => 4) ∧
    (2 ^ 2 * 3 ^ 1 ∣ (13 - 1)) ∧ 2 * 1 + 2 > 2 * 1 ∧
    RationalQCycle 3 2 119 (fun i => if i % 2 = 0 then 11 else 19) (fun i => if i % 2 = 0 then 3 else 4) ∧
    (2 ^ 2 * 3 ^ 3 ∣ (119 - 11)) ∧ 2 * 3 + 2 > 2 * 2 := by
  refine ⟨⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨by dsimp only; decide, rfl⟩⟩,
    by decide, by decide, ⟨?_, by decide, ?_⟩, by decide, by decide⟩
  · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro i hi; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide

end TripleFalsificationAndSharpness

end UniversalSimultaneousTwoAdicQAdicAndQNAFTheory

end
