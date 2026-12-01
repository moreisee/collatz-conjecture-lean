module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.RhinLog23
public import Collatz.Log23CF
public import Collatz.MCycles
public import Collatz.NegativeCollatzMCycles
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# ZERO-PNT Complete `4`- & `5`-Cycle Classification of `5x ± 1`, `4`-Cycle Classification of `7x ± 1`,
# and Standalone ZERO-`N_0`-Sieve `m = 2, 3, 4` Classification of `3x ± 1`

This standalone module extends `Collatz/FiveAndSevenXOneTwoAndThreeCycles.lean` completely
unconditionally — with **ZERO Prime Number Theorem**, **ZERO Baker's theorem**, and **ZERO `N_0`
bounded `ReachesOne` / `2^{20}` sieve** — using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`):

1. **§0. Shared Chunked Pure-`ℕ` `T_max` Engine & `m`-Drop Early-Exit Syracuse Verifier**:
   - Depth-safe chunked pure-`ℕ` `T_max` checkers (`checkTMaxPlusChunks`, `checkTMaxMinusChunks`)
     running in recursion depth `≤ 110` for all `K_small ≤ 643`.
   - Exact **`m`-drop early-exit Syracuse checker** (`syrCheckDrop`, `checkOddRangeDrop`): since
     every `AxbMCycle a b m` has **exactly `m`** steps with `4 ∣ (a * x + b)` (`v_2 ≥ 2`) across
     one full period starting from its minimum valley, any odd start `x₀` that either drops `< x₀`
     or uses all `m` drops without returning to `x₀` is unconditionally excluded for **ALL** `K`
     (terminating in `≤ 26` steps across all 12 cases, including `5x + 1, m = 5` up to `T_max = 10,232`).
   - Exact rational geometric-sum bounds `geom_sum_bounds_ext` and 15-digit `log3_bounds_15`.

2. **§1. ZERO-PNT `5x ± 1` `m = 4` Complete Classification (`K_max = 12,410`, `K_small = 217`)**:
   - `five_x_four_cycle_K_le_12410` (from `effective_linear_form_log2_log5_ge10`) and
     `five_x_four_cycle_K_le_217` (2 unimodular side-split Farey brackets `[218..350]`, `[333..12,654]`).
   - Pure-`ℕ` `T_max = 405` (`5x + 1`) and `T_max = 1,280` (`5x - 1`) + `m`-drop Syracuse certs.
   - `five_x_plus_one_four_cycles_complete` (`4×{1}`, `4×{13}`, or `2×{17, 27}`),
     `five_x_plus_one_no_primitive_four_cycle`, `five_x_minus_one_four_cycles_complete` (`4×{1}`),
     `five_x_minus_one_no_primitive_four_cycle`.

3. **§2. ZERO-PNT `5x ± 1` `m = 5` Complete Classification (`K_max = 30,872`, `K_small = 643`) & Full `1 ≤ m ≤ 5`**:
   - `five_x_five_cycle_K_le_30872` and `five_x_five_cycle_K_le_643` (2 side-split Farey brackets
     `[644..1,431]`, `[868..33,960]`).
   - Pure-`ℕ` `T_max = 10,232` (`5x + 1`) and `T_max = 1,601` (`5x - 1`) + chunked `m`-drop Syracuse certs.
   - `five_x_plus_one_five_cycles_complete` (`5×{1}` or `5×{13}`),
     `five_x_plus_one_no_primitive_five_cycle`, `five_x_minus_one_five_cycles_complete` (`5×{1}`),
     `five_x_minus_one_no_primitive_five_cycle`, and `five_x_complete_classification_le_5`
     completing ALL `1 ≤ m ≤ 5` in `ℕ⁺` for `5x + 1` (`{1}, {13}, {17, 43, 27}` ONLY) and `5x - 1` (`{1}` ONLY).

4. **§3. ZERO-PNT `7x ± 1` `m = 4` Complete Classification (`K_max = 2,203,399`, `K_small = 371`) & Full `1 ≤ m ≤ 4`**:
   - `seven_x_four_cycle_K_le_2203399` (from `log2357_effective_linear_form_log2_log7`) and
     `seven_x_four_cycle_K_le_371` (3 side-split Farey brackets `[372..461]`, `[406..1,250]`, `[792..2,359,317]`).
   - Pure-`ℕ` `T_max = 310` (`7x + 1`) and `T_max = 684` (`7x - 1`) + `m`-drop Syracuse certs.
   - `seven_x_plus_one_four_cycles_complete` (`4×{1}`), `seven_x_plus_one_no_primitive_four_cycle`,
     `seven_x_minus_one_no_four_cycle` (`False` — zero positive `4`-cycles at all!), and
     `seven_x_complete_classification_le_4` completing ALL `1 ≤ m ≤ 4` for `7x + 1` (`{1}` ONLY) and
     `7x - 1` (`∅` — ZERO).

5. **§4. Standalone ZERO-`N_0`-Sieve `3x ± 1` Complete Classification for `m = 2, 3, 4`**:
   - Uses ONLY `u_i = t_i ± 1 ≥ 2^{k_i}` + `rhin_linear_form_log2_log3` (`Collatz.RhinLog23`) +
     2–3 side-split Farey brackets + `m`-drop Syracuse certs (ZERO `ReachesOne` / `2^{20}` sieve!):
     * `m = 2`: `K_max = 433`, `K_small = 13`, `T_max = 37 / 148`,
     * `m = 3`: `K_max = 937`, `K_small = 53`, `T_max = 261 / 1,437`,
     * `m = 4`: `K_max = 1,793`, `K_small = 75`, `T_max = 348 / 1,916`.
   - Proves for `3x + 1`: **ZERO** primitive `2`-, `3`-, `4`-cycles in `ℕ⁺`; for `3x - 1`:
     **`{17, …, 91}` (`K = 7, S = 11`, valleys `{17, 41}`) UNIQUE primitive `2`-cycle** and
     **ZERO** primitive `3`-, `4`-cycles in `ℕ⁺`, plus direct bridges to `MCycle m` and `NegMCycle m`.

6. **§5. Master Capstone (`five_and_seven_x_one_four_and_five_cycles_master`)**.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles

namespace FiveAndSevenXOneFourAndFiveCycles

/-!
## §0. Shared Bounds, Chunked Pure-`ℕ` `T_max` Engine, & `m`-Drop Syracuse Verifier
-/

section SharedEngines

/-- 15-digit `log 3` bounds directly from 50-digit `Log23CF.log3_gt_lo` / `log3_lt_hi`. -/
theorem log3_bounds_15 :
    ((1098612288668109 : ℚ) / 10 ^ 15 : ℝ) < Real.log 3 ∧
      Real.log 3 < ((1098612288668110 : ℚ) / 10 ^ 15 : ℝ) := by
  constructor
  · refine lt_trans ?_ log3_gt_lo
    unfold log3NumLo; push_cast; norm_num
  · refine lt_trans log3_lt_hi ?_
    unfold log3NumHi; push_cast; norm_num

/-- Certified rational upper bounds on the geometric valley-exponent sums
`D(a, m) = ∑_{j=0}^{m-1} (log a / log 2)^j` for all six target `(a, m)` pairs:
`(3, 2), (3, 3), (3, 4), (5, 4), (5, 5), (7, 4)`. -/
theorem geom_sum_bounds_ext :
    (∑ j ∈ Finset.range 2, (Real.log 3 / Real.log 2) ^ j) < (258497 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 3, (Real.log 3 / Real.log 2) ^ j) < (509707 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 4, (Real.log 3 / Real.log 2) ^ j) < (907867 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 4, (Real.log 5 / Real.log 2) ^ j) < (2123161 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 5, (Real.log 5 / Real.log 2) ^ j) < (5029827 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 4, (Real.log 7 / Real.log 2) ^ j) < (3381404 : ℝ) / 100000 := by
  obtain ⟨h2lo, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h3hi h5hi h7hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth3_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth5_pos : 0 < Real.log 5 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth7_pos : 0 < Real.log 7 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth3 : Real.log 3 / Real.log 2 < (158496251 : ℝ) / 10 ^ 8 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hth5 : Real.log 5 / Real.log 2 < (23219281 : ℝ) / 10 ^ 7 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hth7 : Real.log 7 / Real.log 2 < (280735493 : ℝ) / 10 ^ 8 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hpow_lt : ∀ {x y : ℝ} (n : ℕ), 0 < x → x < y → 1 ≤ n → x ^ n < y ^ n :=
    fun n hx hxy hn => pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp only [pow_one]; linarith
  · have h3_2 := hpow_lt 2 hth3_pos hth3 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h3_2 ⊢; linarith
  · have h3_2 := hpow_lt 2 hth3_pos hth3 (by omega)
    have h3_3 := hpow_lt 3 hth3_pos hth3 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h3_2 h3_3 ⊢; linarith
  · have h5_2 := hpow_lt 2 hth5_pos hth5 (by omega)
    have h5_3 := hpow_lt 3 hth5_pos hth5 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h5_2 h5_3 ⊢; linarith
  · have h5_2 := hpow_lt 2 hth5_pos hth5 (by omega)
    have h5_3 := hpow_lt 3 hth5_pos hth5 (by omega)
    have h5_4 := hpow_lt 4 hth5_pos hth5 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h5_2 h5_3 h5_4 ⊢; linarith
  · have h7_2 := hpow_lt 2 hth7_pos hth7 (by omega)
    have h7_3 := hpow_lt 3 hth7_pos hth7 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h7_2 h7_3 ⊢; linarith

/-! ### Chunked Depth-Safe Pure-`ℕ` `T_max` Verifiers (`b = +1` and `b = -1`) -/

/-- One block of `steps` iterations of the `b = +1` pure-`ℕ` `T_max` check, returning `some (aK', p2')`
on success so consecutive blocks of size `≤ 100` chain with total recursion depth `≤ 110`. -/
def checkTMaxPlusBlock (a d m Tcert : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, aK, p2 => some (aK, p2)
  | steps + 1, k, aK, p2 =>
    let p2' :=
      if aK < p2 then p2
      else if aK < 2 * p2 then 2 * p2
      else if aK < 4 * p2 then 4 * p2
      else 8 * p2
    let ok :=
      decide (aK < p2') && decide (p2' ≤ 2 * aK) &&
      (if k < m then true else decide (aK * (d * Tcert + 1) ^ m ≤ p2' * (d * Tcert) ^ m))
    if ok then checkTMaxPlusBlock a d m Tcert steps (k + 1) (a * aK) p2'
    else none

/-- Chain `nChunks` blocks of size `chunkSize` for `b = +1`. -/
def checkTMaxPlusChunks (a d m Tcert chunkSize : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | nChunks + 1, k, aK, p2 =>
    match checkTMaxPlusBlock a d m Tcert chunkSize k aK p2 with
    | some (aK', p2') => checkTMaxPlusChunks a d m Tcert chunkSize nChunks (k + chunkSize) aK' p2'
    | none => false

/-- One block of `steps` iterations of the `b = -1` pure-`ℕ` `T_max` check. -/
def checkTMaxMinusBlock (a d m Tcert : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, aK, p2 => some (aK, p2)
  | steps + 1, k, aK, p2 =>
    let p2' :=
      if aK ≤ 2 * p2 then p2
      else if aK ≤ 4 * p2 then 2 * p2
      else if aK ≤ 8 * p2 then 4 * p2
      else 8 * p2
    let ok :=
      decide (p2' < aK) && decide (aK ≤ 2 * p2') &&
      (if k < m then true else decide (p2' * (d * Tcert) ^ m ≤ aK * (d * Tcert - 1) ^ m))
    if ok then checkTMaxMinusBlock a d m Tcert steps (k + 1) (a * aK) p2'
    else none

/-- Chain `nChunks` blocks of size `chunkSize` for `b = -1`. -/
def checkTMaxMinusChunks (a d m Tcert chunkSize : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | nChunks + 1, k, aK, p2 =>
    match checkTMaxMinusBlock a d m Tcert chunkSize k aK p2 with
    | some (aK', p2') => checkTMaxMinusChunks a d m Tcert chunkSize nChunks (k + chunkSize) aK' p2'
    | none => false

theorem checkTMaxPlusBlock_sound (a d m Tcert : ℕ) :
    ∀ steps k s aK' p2',
      checkTMaxPlusBlock a d m Tcert steps k (a ^ k) (2 ^ s) = some (aK', p2') →
      (∃ s', aK' = a ^ (k + steps) ∧ p2' = 2 ^ s') ∧
      (∀ K, k ≤ K → K < k + steps → m ≤ K →
        ∃ s', a ^ K < 2 ^ s' ∧ 2 ^ s' ≤ 2 * a ^ K ∧
          a ^ K * (d * Tcert + 1) ^ m ≤ 2 ^ s' * (d * Tcert) ^ m) := by
  intro steps
  induction steps with
  | zero =>
    intro k s aK' p2' h
    simp only [checkTMaxPlusBlock, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨⟨s, by simpa using h.1.symm, h.2.symm⟩, fun _ h1 h2 _ => by omega⟩
  | succ steps ih =>
    intro k s aK' p2' h
    unfold checkTMaxPlusBlock at h
    dsimp only at h
    set q2 :=
      if a ^ k < 2 ^ s then 2 ^ s
      else if a ^ k < 2 * 2 ^ s then 2 * 2 ^ s
      else if a ^ k < 4 * 2 ^ s then 4 * 2 ^ s
      else 8 * 2 ^ s
    have hq2_pow : ∃ s₁, q2 = 2 ^ s₁ := by
      dsimp only [q2]; split_ifs
      · exact ⟨s, rfl⟩
      · exact ⟨s + 1, by ring⟩
      · exact ⟨s + 2, by ring⟩
      · exact ⟨s + 3, by ring⟩
    obtain ⟨s₁, hs₁⟩ := hq2_pow
    rw [hs₁] at h
    have hsplit : (decide (a ^ k < 2 ^ s₁) && decide (2 ^ s₁ ≤ 2 * a ^ k) &&
        (if k < m then true else decide (a ^ k * (d * Tcert + 1) ^ m ≤ 2 ^ s₁ * (d * Tcert) ^ m))) = true ∧
        checkTMaxPlusBlock a d m Tcert steps (k + 1) (a * a ^ k) (2 ^ s₁) = some (aK', p2') := by
      revert h
      cases (decide (a ^ k < 2 ^ s₁) && decide (2 ^ s₁ ≤ 2 * a ^ k) &&
        (if k < m then true else decide (a ^ k * (d * Tcert + 1) ^ m ≤ 2 ^ s₁ * (d * Tcert) ^ m)))
      · intro h; simp at h
      · intro h; simp only [↓reduceIte] at h; exact ⟨rfl, h⟩
    have hok := hsplit.1
    have hrec := hsplit.2
    rw [show a * a ^ k = a ^ (k + 1) by rw [pow_succ']] at hrec
    obtain ⟨⟨s₂, haK', hp2'⟩, hrest⟩ := ih (k + 1) s₁ aK' p2' hrec
    refine ⟨⟨s₂, by rw [haK']; congr 1; omega, hp2'⟩, ?_⟩
    intro K hKlo hKhi hKm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases eq_or_lt_of_le hKlo with hEq | hlt
    · subst hEq
      have hnot : ¬(k < m) := by omega
      have hle3 : a ^ k * (d * Tcert + 1) ^ m ≤ 2 ^ s₁ * (d * Tcert) ^ m := by
        have := hok.2; simp only [hnot, ↓reduceIte, decide_eq_true_eq] at this; exact this
      exact ⟨s₁, hok.1.1, hok.1.2, hle3⟩
    · exact hrest K (by omega) (by omega) hKm

theorem checkTMaxPlusChunks_sound (a d m Tcert chunkSize : ℕ) :
    ∀ nChunks k s,
      checkTMaxPlusChunks a d m Tcert chunkSize nChunks k (a ^ k) (2 ^ s) = true →
      ∀ K, k ≤ K → K < k + nChunks * chunkSize → m ≤ K →
        ∃ s', a ^ K < 2 ^ s' ∧ 2 ^ s' ≤ 2 * a ^ K ∧
          a ^ K * (d * Tcert + 1) ^ m ≤ 2 ^ s' * (d * Tcert) ^ m := by
  intro nChunks
  induction nChunks with
  | zero => intro _ _ _ _ h1 h2 _; omega
  | succ nChunks ih =>
    intro k s h K hKlo hKhi hKm
    unfold checkTMaxPlusChunks at h
    cases hblk : checkTMaxPlusBlock a d m Tcert chunkSize k (a ^ k) (2 ^ s) with
    | none => rw [hblk] at h; simp at h
    | some pair =>
      rcases pair with ⟨aK', p2'⟩
      rw [hblk] at h
      obtain ⟨⟨s₁, haK', hp2'⟩, hcur⟩ := checkTMaxPlusBlock_sound a d m Tcert chunkSize k s aK' p2' hblk
      by_cases hlt : K < k + chunkSize
      · exact hcur K hKlo hlt hKm
      · rw [haK', hp2'] at h
        exact ih (k + chunkSize) s₁ h K (by omega) (by nlinarith) hKm

theorem checkTMaxMinusBlock_sound (a d m Tcert : ℕ) :
    ∀ steps k s aK' p2',
      checkTMaxMinusBlock a d m Tcert steps k (a ^ k) (2 ^ s) = some (aK', p2') →
      (∃ s', aK' = a ^ (k + steps) ∧ p2' = 2 ^ s') ∧
      (∀ K, k ≤ K → K < k + steps → m ≤ K →
        ∃ s', 2 ^ s' < a ^ K ∧ a ^ K ≤ 2 * 2 ^ s' ∧
          2 ^ s' * (d * Tcert) ^ m ≤ a ^ K * (d * Tcert - 1) ^ m) := by
  intro steps
  induction steps with
  | zero =>
    intro k s aK' p2' h
    simp only [checkTMaxMinusBlock, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨⟨s, by simpa using h.1.symm, h.2.symm⟩, fun _ h1 h2 _ => by omega⟩
  | succ steps ih =>
    intro k s aK' p2' h
    unfold checkTMaxMinusBlock at h
    dsimp only at h
    set q2 :=
      if a ^ k ≤ 2 * 2 ^ s then 2 ^ s
      else if a ^ k ≤ 4 * 2 ^ s then 2 * 2 ^ s
      else if a ^ k ≤ 8 * 2 ^ s then 4 * 2 ^ s
      else 8 * 2 ^ s
    have hq2_pow : ∃ s₁, q2 = 2 ^ s₁ := by
      dsimp only [q2]; split_ifs
      · exact ⟨s, rfl⟩
      · exact ⟨s + 1, by ring⟩
      · exact ⟨s + 2, by ring⟩
      · exact ⟨s + 3, by ring⟩
    obtain ⟨s₁, hs₁⟩ := hq2_pow
    rw [hs₁] at h
    have hsplit : (decide (2 ^ s₁ < a ^ k) && decide (a ^ k ≤ 2 * 2 ^ s₁) &&
        (if k < m then true else decide (2 ^ s₁ * (d * Tcert) ^ m ≤ a ^ k * (d * Tcert - 1) ^ m))) = true ∧
        checkTMaxMinusBlock a d m Tcert steps (k + 1) (a * a ^ k) (2 ^ s₁) = some (aK', p2') := by
      revert h
      cases (decide (2 ^ s₁ < a ^ k) && decide (a ^ k ≤ 2 * 2 ^ s₁) &&
        (if k < m then true else decide (2 ^ s₁ * (d * Tcert) ^ m ≤ a ^ k * (d * Tcert - 1) ^ m)))
      · intro h; simp at h
      · intro h; simp only [↓reduceIte] at h; exact ⟨rfl, h⟩
    have hok := hsplit.1
    have hrec := hsplit.2
    rw [show a * a ^ k = a ^ (k + 1) by rw [pow_succ']] at hrec
    obtain ⟨⟨s₂, haK', hp2'⟩, hrest⟩ := ih (k + 1) s₁ aK' p2' hrec
    refine ⟨⟨s₂, by rw [haK']; congr 1; omega, hp2'⟩, ?_⟩
    intro K hKlo hKhi hKm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases eq_or_lt_of_le hKlo with hEq | hlt
    · subst hEq
      have hnot : ¬(k < m) := by omega
      have hle3 : 2 ^ s₁ * (d * Tcert) ^ m ≤ a ^ k * (d * Tcert - 1) ^ m := by
        have := hok.2; simp only [hnot, ↓reduceIte, decide_eq_true_eq] at this; exact this
      exact ⟨s₁, hok.1.1, hok.1.2, hle3⟩
    · exact hrest K (by omega) (by omega) hKm

theorem checkTMaxMinusChunks_sound (a d m Tcert chunkSize : ℕ) :
    ∀ nChunks k s,
      checkTMaxMinusChunks a d m Tcert chunkSize nChunks k (a ^ k) (2 ^ s) = true →
      ∀ K, k ≤ K → K < k + nChunks * chunkSize → m ≤ K →
        ∃ s', 2 ^ s' < a ^ K ∧ a ^ K ≤ 2 * 2 ^ s' ∧
          2 ^ s' * (d * Tcert) ^ m ≤ a ^ K * (d * Tcert - 1) ^ m := by
  intro nChunks
  induction nChunks with
  | zero => intro _ _ _ _ h1 h2 _; omega
  | succ nChunks ih =>
    intro k s h K hKlo hKhi hKm
    unfold checkTMaxMinusChunks at h
    cases hblk : checkTMaxMinusBlock a d m Tcert chunkSize k (a ^ k) (2 ^ s) with
    | none => rw [hblk] at h; simp at h
    | some pair =>
      rcases pair with ⟨aK', p2'⟩
      rw [hblk] at h
      obtain ⟨⟨s₁, haK', hp2'⟩, hcur⟩ := checkTMaxMinusBlock_sound a d m Tcert chunkSize k s aK' p2' hblk
      by_cases hlt : K < k + chunkSize
      · exact hcur K hKlo hlt hKm
      · rw [haK', hp2'] at h
        exact ih (k + chunkSize) s₁ h K (by omega) (by nlinarith) hKm

/-- Generic monotone `t_min < Tcert` bound for `b = +1` from `checkTMaxPlusChunks`
(works for ALL `a ∈ {3, 5, 7}` given the product inequality `2^S * (d * t₀)^m < a^K * (d * t₀ + 1)^m`). -/
theorem t_min_lt_of_checkTMaxPlusChunks_raw {a d m K S t₀ Tcert chunkSize nChunks : ℕ}
    (hd : 1 ≤ d) (hTcert : 1 ≤ Tcert) (hKm : m ≤ K) (hKlt : K < nChunks * chunkSize)
    (haK_lt_2S : a ^ K < 2 ^ S)
    (hprod_C : 2 ^ S * (d * t₀) ^ m < a ^ K * (d * t₀ + 1) ^ m)
    (hcert : checkTMaxPlusChunks a d m Tcert chunkSize nChunks 0 1 1 = true) :
    t₀ < Tcert := by
  have hcert' : checkTMaxPlusChunks a d m Tcert chunkSize nChunks 0 (a ^ 0) (2 ^ 0) = true := hcert
  obtain ⟨s', _, hs_le, hprod_cert⟩ :=
    checkTMaxPlusChunks_sound a d m Tcert chunkSize nChunks 0 0 hcert' K (Nat.zero_le _) (by omega) hKm
  have hs'_le_S : s' ≤ S := by
    by_contra hlt
    have h1 : S + 1 ≤ s' := by omega
    have h2 : 2 ^ (S + 1) ≤ 2 ^ s' := Nat.pow_le_pow_right (by decide) h1
    rw [pow_succ'] at h2
    omega
  have h2_le : 2 ^ s' ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hs'_le_S
  by_contra hge
  have ht_ge : Tcert ≤ t₀ := by omega
  have hratio : (d * Tcert) * (d * t₀ + 1) ≤ (d * t₀) * (d * Tcert + 1) := by nlinarith
  have hratio_pow : (d * Tcert) ^ m * (d * t₀ + 1) ^ m ≤ (d * t₀) ^ m * (d * Tcert + 1) ^ m := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hratio m
  have hchain : (a ^ K * (d * t₀ + 1) ^ m) * (d * Tcert) ^ m ≤
      (2 ^ S * (d * t₀) ^ m) * (d * Tcert) ^ m := by
    calc (a ^ K * (d * t₀ + 1) ^ m) * (d * Tcert) ^ m
        = a ^ K * ((d * Tcert) ^ m * (d * t₀ + 1) ^ m) := by ring
      _ ≤ a ^ K * ((d * t₀) ^ m * (d * Tcert + 1) ^ m) := Nat.mul_le_mul_left _ hratio_pow
      _ = (a ^ K * (d * Tcert + 1) ^ m) * (d * t₀) ^ m := by ring
      _ ≤ (2 ^ s' * (d * Tcert) ^ m) * (d * t₀) ^ m := Nat.mul_le_mul_right _ hprod_cert
      _ ≤ (2 ^ S * (d * Tcert) ^ m) * (d * t₀) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_le)
      _ = (2 ^ S * (d * t₀) ^ m) * (d * Tcert) ^ m := by ring
  have hdT_pos : 0 < (d * Tcert) ^ m := by positivity
  have hle := Nat.le_of_mul_le_mul_right hchain hdT_pos
  omega

/-- Generic monotone `t_min < Tcert` bound for `b = -1` from `checkTMaxMinusChunks`
(works for ALL `a ∈ {3, 5, 7}` given `2^S < a^K` and `a^K * (d * t₀ - 1)^m < 2^S * (d * t₀)^m`). -/
theorem t_min_lt_of_checkTMaxMinusChunks_raw {a d m K S t₀ Tcert chunkSize nChunks : ℕ}
    (hd : 1 ≤ d) (hTcert : 1 ≤ Tcert) (hK1 : 1 ≤ K) (hKm : m ≤ K)
    (hKlt : K < 1 + nChunks * chunkSize)
    (h2S_lt_aK : 2 ^ S < a ^ K)
    (hprod_C : a ^ K * (d * t₀ - 1) ^ m < 2 ^ S * (d * t₀) ^ m)
    (hcert : checkTMaxMinusChunks a d m Tcert chunkSize nChunks 1 a 1 = true) :
    t₀ < Tcert := by
  have hcert' : checkTMaxMinusChunks a d m Tcert chunkSize nChunks 1 (a ^ 1) (2 ^ 0) = true := by
    simpa [pow_one, pow_zero] using hcert
  obtain ⟨s', _, hs_ge, hprod_cert⟩ :=
    checkTMaxMinusChunks_sound a d m Tcert chunkSize nChunks 1 0 hcert' K hK1 hKlt hKm
  have hS_le_s' : S ≤ s' := by
    by_contra hgt
    have h1 : s' + 1 ≤ S := by omega
    have h2 : 2 ^ (s' + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) h1
    rw [pow_succ'] at h2
    omega
  have h2_le : 2 ^ S ≤ 2 ^ s' := Nat.pow_le_pow_right (by decide) hS_le_s'
  by_contra hge
  have ht_ge : Tcert ≤ t₀ := by omega
  have hdT1 : 1 ≤ d * Tcert := by nlinarith
  have hdt1 : 1 ≤ d * t₀ := by nlinarith
  have hratio : (d * t₀) * (d * Tcert - 1) ≤ (d * Tcert) * (d * t₀ - 1) := by
    zify [hdT1, hdt1]; nlinarith
  have hratio_pow : (d * t₀) ^ m * (d * Tcert - 1) ^ m ≤ (d * Tcert) ^ m * (d * t₀ - 1) ^ m := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hratio m
  have hchain : (2 ^ S * (d * t₀) ^ m) * (d * Tcert) ^ m ≤
      (a ^ K * (d * t₀ - 1) ^ m) * (d * Tcert) ^ m := by
    calc (2 ^ S * (d * t₀) ^ m) * (d * Tcert) ^ m
        ≤ (2 ^ s' * (d * t₀) ^ m) * (d * Tcert) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_le)
      _ = (2 ^ s' * (d * Tcert) ^ m) * (d * t₀) ^ m := by ring
      _ ≤ (a ^ K * (d * Tcert - 1) ^ m) * (d * t₀) ^ m := Nat.mul_le_mul_right _ hprod_cert
      _ = a ^ K * ((d * t₀) ^ m * (d * Tcert - 1) ^ m) := by ring
      _ ≤ a ^ K * ((d * Tcert) ^ m * (d * t₀ - 1) ^ m) := Nat.mul_le_mul_left _ hratio_pow
      _ = (a ^ K * (d * t₀ - 1) ^ m) * (d * Tcert) ^ m := by ring
  have hdT_pos : 0 < (d * Tcert) ^ m := by positivity
  have hle := Nat.le_of_mul_le_mul_right hchain hdT_pos
  omega

/-! ### `m`-Drop Early-Exit Syracuse Orbit Verifier (`syrCheckDrop`, `checkOddRangeDrop`) -/

/-- **`m`-Drop Early-Exit Syracuse Checker**:
starting from `(cur, dropsLeft) = (x0, m)`, returns `true` only if within `fuel` odd Syracuse steps
the orbit either drops strictly below `x0` OR consumes all `m` peak drops (`4 ∣ (a * cur ± 1)`)
without returning to `x0`. Since every `AxbMCycle a b m` consumes exactly `m` peak drops and hits
`x0` on the `m`-th peak drop, returning `true` unconditionally rules out `x0` as minimum valley of
**ANY** `AxbMCycle a b m` of **ANY** period `K`! -/
def syrCheckDrop (a : ℕ) (isPlus : Bool) (x0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, cur, dropsLeft =>
    let y := if isPlus then a * cur + 1 else a * cur - 1
    let nxt := strip2Fast 5 y
    if nxt % 2 = 0 then false
    else if nxt < x0 then true
    else if nxt == x0 then false
    else if y % 4 = 0 then
      if dropsLeft ≤ 1 then true
      else syrCheckDrop a isPlus x0 fuel nxt (dropsLeft - 1)
    else syrCheckDrop a isPlus x0 fuel nxt dropsLeft

/-- Balanced binary checker over odd integers `2 * j + 1` (`j ∈ [lo, hi]`) using `syrCheckDrop`. -/
def checkOddRangeDrop (a : ℕ) (isPlus : Bool) (fuel m : ℕ) (isExcl : ℕ → Bool)
    (lo hi : ℕ) : ℕ → Bool
  | 0 =>
    if lo > hi then true
    else if lo == hi then
      let x := 2 * lo + 1
      if isExcl x then true else syrCheckDrop a isPlus x fuel x m
    else false
  | f + 1 =>
    if lo > hi then true
    else if lo == hi then
      let x := 2 * lo + 1
      if isExcl x then true else syrCheckDrop a isPlus x fuel x m
    else
      let mid := (lo + hi) / 2
      checkOddRangeDrop a isPlus fuel m isExcl lo mid f &&
      checkOddRangeDrop a isPlus fuel m isExcl (mid + 1) hi f

theorem checkOddRangeDrop_sound (a : ℕ) (isPlus : Bool) (fuel m : ℕ) (isExcl : ℕ → Bool) :
    ∀ depth lo hi,
      checkOddRangeDrop a isPlus fuel m isExcl lo hi depth = true →
      ∀ j, lo ≤ j → j ≤ hi → isExcl (2 * j + 1) = false →
        syrCheckDrop a isPlus (2 * j + 1) fuel (2 * j + 1) m = true := by
  intro depth
  induction depth with
  | zero =>
    intro lo hi htrue j hlo hhi hexcl
    unfold checkOddRangeDrop at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hj : j = lo := by omega
      subst hj
      simp only [beq_self_eq_true, ↓reduceIte, hexcl, Bool.false_eq_true] at htrue
      exact htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq
      simp [hb] at htrue
  | succ f ih =>
    intro lo hi htrue j hlo hhi hexcl
    unfold checkOddRangeDrop at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hj : j = lo := by omega
      subst hj
      simp only [beq_self_eq_true, ↓reduceIte, hexcl, Bool.false_eq_true] at htrue
      exact htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htrue
      set mid := (lo + hi) / 2
      by_cases hjm : j ≤ mid
      · exact ih lo mid htrue.1 j hlo hjm hexcl
      · exact ih (mid + 1) hi htrue.2 j (by omega) hhi hexcl

/-- Exact drop-indicator transition of `cycleOddState` / `cycleOddSeq`:
within a rising block (`j + 1 < k blk`), `4 ∤ y` and the block index is unchanged;
at the end of a rising block (`j + 1 = k blk`), `4 ∣ y` and the block index advances by `1`. -/
private theorem cycleOddSeq_drop_step {a m : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (r : ℕ) :
    let st := cycleOddState C i₀ r
    let y := if b == 1 then a * cycleOddSeq C i₀ r + 1 else a * cycleOddSeq C i₀ r - 1
    let nxt := cycleOddSeq C i₀ (r + 1)
    nxt % 2 = 1 ∧
    ((st.2 + 1 < C.k st.1 ∧ y = 2 * nxt ∧ y % 4 ≠ 0 ∧
        cycleOddState C i₀ (r + 1) = (st.1, st.2 + 1)) ∨
     (st.2 + 1 = C.k st.1 ∧ y = 2 ^ (C.l st.1 + 1) * nxt ∧ y % 4 = 0 ∧
        cycleOddState C i₀ (r + 1) = (nextIdx C.hm st.1, 0))) := by
  intro st y nxt
  have hr_lt := cycleOddState_lt C i₀ r
  have hodd_r : compIterPM a b st.2 (C.t st.1) % 2 = 1 := C.hodd st.1 st.2 hr_lt
  have hstep_int := compStepPM_odd_int ha_odd hodd_r hb
  have hx_pos : 1 ≤ compIterPM a b st.2 (C.t st.1) := by omega
  have hax_eq : y = 2 * compStepPM a b (compIterPM a b st.2 (C.t st.1)) := by
    have hy_def : y = if b == 1 then a * compIterPM a b st.2 (C.t st.1) + 1
        else a * compIterPM a b st.2 (C.t st.1) - 1 := rfl
    rw [hy_def]
    have ha1 : 1 ≤ a := by omega
    have hax1 : 1 ≤ a * compIterPM a b st.2 (C.t st.1) := Nat.mul_pos ha1 hx_pos
    rcases hb with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      zify; linarith [hstep_int]
    · simp only [show ((-1 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      zify [hax1]; linarith [hstep_int]
  have hst_succ : cycleOddState C i₀ (r + 1) = cycleOddStep C st := by
    change (cycleOddStep C)^[r + 1] (i₀, 0) = cycleOddStep C (cycleOddState C i₀ r)
    rw [Function.iterate_succ_apply']; rfl
  by_cases hinc : st.2 + 1 < C.k st.1
  · have hst' : cycleOddState C i₀ (r + 1) = (st.1, st.2 + 1) := by
      rw [hst_succ]; unfold cycleOddStep; simp only [hinc, ↓reduceIte]
    have hnxt_eq : nxt = compStepPM a b (compIterPM a b st.2 (C.t st.1)) := by
      dsimp only [nxt]; unfold cycleOddSeq; rw [hst', compIterPM_succ]
    have hnxt_odd : nxt % 2 = 1 := by
      dsimp only [nxt]; unfold cycleOddSeq; rw [hst']; exact C.hodd st.1 (st.2 + 1) hinc
    have hy2 : y = 2 * nxt := by rw [hax_eq, hnxt_eq]
    have hy4 : y % 4 ≠ 0 := by
      rw [hy2]; revert hnxt_odd; generalize nxt = z; intro hz; omega
    exact ⟨hnxt_odd, Or.inl ⟨hinc, hy2, hy4, hst'⟩⟩
  · have hr_lt' : st.2 < C.k st.1 := hr_lt
    have hjk : st.2 + 1 = C.k st.1 := by omega
    have hst' : cycleOddState C i₀ (r + 1) = (nextIdx C.hm st.1, 0) := by
      rw [hst_succ]; unfold cycleOddStep; simp only [hinc, ↓reduceIte]
    have hnxt_eq : nxt = C.t (nextIdx C.hm st.1) := by
      dsimp only [nxt]; unfold cycleOddSeq; rw [hst', compIterPM_zero]
    have hnxt_odd : nxt % 2 = 1 := by rw [hnxt_eq]; exact C.ht_odd _
    have hpeak : compStepPM a b (compIterPM a b st.2 (C.t st.1)) =
        2 ^ C.l st.1 * C.t (nextIdx C.hm st.1) := by
      rw [← compIterPM_succ, hjk]; exact C.peak_eq_pow_mul_next st.1
    have hy_pow : y = 2 ^ (C.l st.1 + 1) * nxt := by
      rw [hax_eq, hpeak, ← hnxt_eq, pow_succ', mul_assoc]
    have h4dvd : 4 ∣ y := by
      have hl1 : 1 ≤ C.l st.1 := C.hl_pos st.1
      have h22 : 2 ^ 2 ∣ 2 ^ (C.l st.1 + 1) := Nat.pow_dvd_pow 2 (by omega)
      rw [hy_pow]
      exact dvd_mul_of_dvd_left (by simpa using h22) nxt
    refine ⟨hnxt_odd, Or.inr ⟨hjk, hy_pow, Nat.mod_eq_zero_of_dvd h4dvd, hst'⟩⟩

/-- **Soundness of `syrCheckDrop`**: if `C : AxbMCycle a b m` has `cycleOddSeq C i₀ r ≥ C.t i₀`
for all `r`, then `syrCheckDrop a (b == 1) (C.t i₀) fuel (C.t i₀) m = false` for ALL `fuel`! -/
theorem syrCheckDrop_false_of_cycle {a m : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) (fuel : ℕ) :
    syrCheckDrop a (b == 1) (C.t i₀) fuel (C.t i₀) m = false := by
  have hinv : ∀ f r used, used < m →
      (cycleOddState C i₀ r).1 = shiftIdx C.hm i₀ used →
      syrCheckDrop a (b == 1) (C.t i₀) f (cycleOddSeq C i₀ r) (m - used) = false := by
    intro f
    induction f with
    | zero => intro _ _ _ _; rfl
    | succ f ih =>
      intro r used hused hblk
      unfold syrCheckDrop
      dsimp only
      set y := if b == 1 then a * cycleOddSeq C i₀ r + 1 else a * cycleOddSeq C i₀ r - 1
      set nxt := strip2Fast 5 y
      by_cases hev : nxt % 2 = 0
      · simp only [hev, ↓reduceIte]
      · have hnxt_odd : nxt % 2 = 1 := by omega
        obtain ⟨hseq_odd, hcases⟩ := cycleOddSeq_drop_step ha_odd hb C i₀ r
        have hv_eq : ∃ v, y = 2 ^ v * cycleOddSeq C i₀ (r + 1) := by
          rcases hcases with ⟨_, hy, _, _⟩ | ⟨_, hy, _, _⟩
          · exact ⟨1, by rw [pow_one]; exact hy⟩
          · exact ⟨C.l (cycleOddState C i₀ r).1 + 1, hy⟩
        obtain ⟨v, hv⟩ := hv_eq
        have hnxt_eq : nxt = cycleOddSeq C i₀ (r + 1) :=
          strip2Fast_eq_of_odd hv hseq_odd hnxt_odd
        have hnot_lt : ¬(nxt < C.t i₀) := by rw [hnxt_eq]; have := hge (r + 1); omega
        simp only [hev, hnot_lt, ↓reduceIte]
        by_cases hhit : nxt = C.t i₀
        · simp only [hhit, beq_self_eq_true, ↓reduceIte]
        · have hbeq : (nxt == C.t i₀) = false := beq_false_of_ne hhit
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rcases hcases with ⟨_, _, hy4, hst'⟩ | ⟨_, _, hy4, hst'⟩
          · change y % 4 ≠ 0 at hy4
            simp only [hy4, ↓reduceIte]
            rw [hnxt_eq]
            exact ih (r + 1) used hused (by rw [hst', hblk])
          · change y % 4 = 0 at hy4
            simp only [hy4, ↓reduceIte]
            have hnot_last : ¬(m - used ≤ 1) := by
              intro hle1
              have hum : used + 1 = m := by omega
              have hst1 : cycleOddState C i₀ (r + 1) = (i₀, 0) := by
                rw [hst', hblk, ← shiftIdx_succ, hum, shiftIdx_m]
              have hval : cycleOddSeq C i₀ (r + 1) = C.t i₀ := by
                unfold cycleOddSeq; rw [hst1, compIterPM_zero]
              exact hhit (hnxt_eq.trans hval)
            simp only [hnot_last, ↓reduceIte]
            rw [hnxt_eq, show m - used - 1 = m - (used + 1) by omega]
            exact ih (r + 1) (used + 1) (by omega) (by rw [hst', hblk, ← shiftIdx_succ])
  have h0 := hinv fuel 0 0 (by have := C.hm; omega) (by rw [shiftIdx_zero]; rfl)
  simpa [cycleOddSeq, cycleOddState, compIterPM_zero] using h0

/-- Master bridge from `checkOddRangeDrop` to the minimum valley `C.t i₀` of ANY `AxbMCycle a b m`
(requires ZERO `K ≤ 2^depth` bound!). -/
theorem min_valley_excluded_of_checkOddRangeDrop {a m fuel Tmax treeDepth : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (isExcl : ℕ → Bool)
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r)
    (hTmax : C.t i₀ ≤ 2 * Tmax + 1)
    (hcert : checkOddRangeDrop a (b == 1) fuel m isExcl 0 Tmax treeDepth = true) :
    isExcl (C.t i₀) = true := by
  by_contra hfalse
  have hexcl : isExcl (C.t i₀) = false := by cases h : isExcl (C.t i₀) <;> simp_all
  have hodd := C.ht_odd i₀
  set j := C.t i₀ / 2
  have hj_eq : 2 * j + 1 = C.t i₀ := by omega
  have hj_le : j ≤ Tmax := by omega
  rw [← hj_eq] at hexcl
  have htrue := checkOddRangeDrop_sound a (b == 1) fuel m isExcl treeDepth 0 Tmax hcert j
    (Nat.zero_le _) hj_le hexcl
  rw [hj_eq] at htrue
  have hfalse' := syrCheckDrop_false_of_cycle ha_odd hb C i₀ hge fuel
  rw [htrue] at hfalse'
  exact Bool.noConfusion hfalse'

private theorem syrCheckDrop_false_of_cycle_plus {a m : ℕ}
    (ha_odd : a % 2 = 1) (C : AxbMCycle a 1 m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) (fuel : ℕ) :
    syrCheckDrop a true (C.t i₀) fuel (C.t i₀) m = false := by
  simpa [show ((1 : ℤ) == 1) = true by decide] using
    syrCheckDrop_false_of_cycle ha_odd (Or.inl rfl) C i₀ hge fuel

private theorem syrCheckDrop_false_of_cycle_minus {a m : ℕ}
    (ha_odd : a % 2 = 1) (C : AxbMCycle a (-1) m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) (fuel : ℕ) :
    syrCheckDrop a false (C.t i₀) fuel (C.t i₀) m = false := by
  simpa [show ((-1 : ℤ) == 1) = false by decide] using
    syrCheckDrop_false_of_cycle ha_odd (Or.inr rfl) C i₀ hge fuel

private theorem farey_non_cert_of_log2 {m qL qR pNon qNon : ℕ} {M : ℝ}
    (h2lo : (693147180559945 : ℝ) / 10 ^ 15 < Real.log 2)
    (hM : (max qL qR : ℝ) ≤ M)
    (hpow : (1 + (m : ℝ) * M / ((693147180559945 : ℝ) / 10 ^ 15)) ^ qNon ≤ (2 : ℝ) ^ pNon) :
    (1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2) ^ qNon ≤ (2 : ℝ) ^ pNon := by
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM
  have h1 : (m : ℝ) * (max qL qR : ℝ) ≤ (m : ℝ) * M :=
    mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
  have h2 : (m : ℝ) * (max qL qR : ℝ) / Real.log 2 ≤
      (m : ℝ) * M / ((693147180559945 : ℝ) / 10 ^ 15) :=
    le_trans (div_le_div_of_nonneg_right h1 (by linarith))
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hM_nn) (by norm_num) (le_of_lt h2lo))
  have hnn : 0 ≤ 1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2 := by
    have : 0 ≤ (m : ℝ) * (max qL qR : ℝ) / Real.log 2 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by linarith)
    linarith
  exact le_trans (pow_le_pow_left₀ hnn (by linarith) qNon) hpow

private theorem farey_L_cert_of_gap {m tL pLe qLe : ℕ} {gap gLo : ℝ}
    (hgap : gLo < gap) (hgLo_pos : 0 < gLo)
    (htL_pos : 1 ≤ tL)
    (hpow : ((m : ℝ) / ((tL : ℝ) * gLo)) ^ qLe ≤ (2 : ℝ) ^ pLe) :
    ((m : ℝ) / ((tL : ℝ) * gap)) ^ qLe ≤ (2 : ℝ) ^ pLe := by
  have htR : (0 : ℝ) < (tL : ℝ) := by exact_mod_cast htL_pos
  have hbase : (m : ℝ) / ((tL : ℝ) * gap) ≤ (m : ℝ) / ((tL : ℝ) * gLo) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos htR hgLo_pos)
      (mul_le_mul_of_nonneg_left (le_of_lt hgap) (le_of_lt htR))
  have hnn : 0 ≤ (m : ℝ) / ((tL : ℝ) * gap) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos htR (lt_trans hgLo_pos hgap)))
  exact le_trans (pow_le_pow_left₀ hnn hbase qLe) hpow

private theorem farey_R_cert_of_gap {m tR pRe qRe : ℕ} {gap gLo : ℝ}
    (hgap : gLo < gap) (hgLo_pos : 0 < gLo)
    (htR_pos : 1 ≤ tR)
    (hpow : (1 + (m : ℝ) / ((tR : ℝ) * gLo)) ^ qRe ≤ (2 : ℝ) ^ pRe) :
    (1 + (m : ℝ) / ((tR : ℝ) * gap)) ^ qRe ≤ (2 : ℝ) ^ pRe := by
  have htR : (0 : ℝ) < (tR : ℝ) := by exact_mod_cast htR_pos
  have hdiv : (m : ℝ) / ((tR : ℝ) * gap) ≤ (m : ℝ) / ((tR : ℝ) * gLo) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos htR hgLo_pos)
      (mul_le_mul_of_nonneg_left (le_of_lt hgap) (le_of_lt htR))
  have hnn : 0 ≤ 1 + (m : ℝ) / ((tR : ℝ) * gap) := by
    have : 0 ≤ (m : ℝ) / ((tR : ℝ) * gap) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos htR (lt_trans hgLo_pos hgap)))
    linarith
  exact le_trans (pow_le_pow_left₀ hnn (by linarith) qRe) hpow

end SharedEngines

/-!
## §1. ZERO-PNT `5x ± 1` `m = 4` Complete Classification (`K_max = 12,410`, `K_small = 217`)
-/

section FiveXFourCycles

/-- **ZERO-PNT Unconditional `K ≤ 12,410` Cutoff for `5x ± 1` `4`-Cycles**
(using `effective_linear_form_log2_log5_ge10`). -/
theorem five_x_four_cycle_K_le_12410 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 4) : C.K ≤ 12410 := by
  by_contra hgt
  have hK : 12411 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_ext).2.2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((2123161 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (12411 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := effective_linear_form_log2_log5_ge10 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-85 : ℤ) = Real.exp (-(85 * Real.log 10)) := by
    rw [zpow_neg, show (85 : ℤ) = ((85 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (85 : ℝ) * Real.log 10 = ((85 : ℕ) : ℝ) * Real.log 10 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hbound : Real.exp (-(85 * Real.log 10)) / (C.K : ℝ) ^ (22 : ℝ) ≤
      (4 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [← h10_exp, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, _, h5hi, h7lo, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5hi h7lo
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(12411) via R = 2^(-4) * 5^10 * 7^(-2) = 9765625 / 784
  have hlog12411 : Real.log 12411 ≤
      -4 * Real.log 2 + 10 * Real.log 5 - 2 * Real.log 7 + ((12411 : ℝ) * 784 / 9765625 - 1) := by
    have harg : (12411 : ℝ) = ((5 : ℝ) ^ 10 / ((2 : ℝ) ^ 4 * (7 : ℝ) ^ 2)) *
        ((12411 : ℝ) * 784 / 9765625) := by norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (12411 : ℝ) * 784 / 9765625)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (4 : ℝ)) ≤ Real.log 5 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 4) (u := C.u i₀)
    (A := 85 * Real.log 10) (B := 22) (D := (2123161 : ℝ) / 100000)
    (K₀ := 12411) (logCm := Real.log 5)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (12411 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Side-Split Farey Reduction for `5x ± 1` `4`-Cycles (`K ≤ 217`)**:
2 unimodular brackets `[218..350]` (`339/146 < log_2 5 < 476/205`) and `[333..12,654]`
(`9297/4004 < log_2 5 < 20087/8651`) eliminate every `218 ≤ K ≤ 12,410`. -/
theorem five_x_four_cycle_K_le_217 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 4) : C.K ≤ 217 := by
  have hKmax := five_x_four_cycle_K_le_12410 hb C
  have hD := (geom_sum_bounds_ext).2.2.2.1
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hgt
  by_cases h1 : C.K ≤ 350
  · -- Bracket 1: [218..350], 339/146 < log_2 5 < 476/205
    have hgapL : (1041005 : ℝ) / 10 ^ 9 < (146 : ℝ) * Real.log 5 - (339 : ℝ) * Real.log 2 := by linarith
    have hgapR : (3285897 : ℝ) / 10 ^ 9 < (476 : ℝ) * Real.log 2 - (205 : ℝ) * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 218) (pL := 339) (qL := 146) (pR := 476) (qR := 205) (tL := 2) (tR := 2)
      (pNon := 41) (qNon := 4) (pLe := 11) (qLe := 1) (pRe := 10) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 205) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
  · -- Bracket 2: [333..12654], 9297/4004 < log_2 5 < 20087/8651
    have hgapL : (63720 : ℝ) / 10 ^ 9 < (4004 : ℝ) * Real.log 5 - (9297 : ℝ) * Real.log 2 := by linarith
    have hgapR : (35440 : ℝ) / 10 ^ 9 < (20087 : ℝ) * Real.log 2 - (8651 : ℝ) * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 333) (pL := 9297) (qL := 4004) (pR := 20087) (qR := 8651) (tL := 1) (tR := 1)
      (pNon := 47) (qNon := 3) (pLe := 16) (qLe := 1) (pRe := 17) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 8651) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))

private theorem cert_Tmax_5p1_m4 : checkTMaxPlusChunks 5 3 4 406 80 3 0 1 1 = true := rfl
private theorem cert_Tmax_5m1_m4 : checkTMaxMinusChunks 5 3 4 1281 80 3 1 5 1 = true := rfl
private theorem cert_syr_5p1_m4 : checkOddRangeDrop 5 true 26 4 isExcl5p1 0 202 8 = true := rfl
private theorem cert_syr_5m1_m4_0 : checkOddRangeDrop 5 false 26 4 isExcl1 0 255 8 = true := rfl
private theorem cert_syr_5m1_m4_1 : checkOddRangeDrop 5 false 26 4 isExcl1 256 511 8 = true := rfl
private theorem cert_syr_5m1_m4_2 : checkOddRangeDrop 5 false 26 4 isExcl1 512 640 8 = true := rfl

private theorem cert_syr_5m1_m4_full :
    ∀ j ≤ 640, isExcl1 (2 * j + 1) = false →
      syrCheckDrop 5 false (2 * j + 1) 26 (2 * j + 1) 4 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 5 false 26 4 isExcl1 8 0 255 cert_syr_5m1_m4_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 5 false 26 4 isExcl1 8 256 511 cert_syr_5m1_m4_1 j (by omega) h2 hexcl
    · exact checkOddRangeDrop_sound 5 false 26 4 isExcl1 8 512 640 cert_syr_5m1_m4_2 j (by omega) hj hexcl

/-- **Theorem 1.1 (`five_x_plus_one_four_cycles_complete`)**:
Complete ZERO-PNT unconditional classification of EVERY `AxbMCycle 5 1 4` in `ℕ⁺`:
either `4×{1}`, or `4×{13}`, or the `2`-fold winding of the unique primitive `2`-cycle
`{17, 43, 27}` (`(17, 27, 17, 27)` or `(27, 17, 27, 17)`, `K = 6, S = 14`). -/
theorem five_x_plus_one_four_cycles_complete (C : AxbMCycle 5 1 4) :
    (∀ i, C.t i = 1) ∨
    (∀ i, C.t i = 13) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27) ∨
      (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17)) ∧ C.K = 6 ∧ C.S = 14) := by
  have hK217 := five_x_four_cycle_K_le_217 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨haK_lt, hprod, _, _⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht406 : C.t i₀ < 406 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 5) (d := 3) (m := 4) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 406)
    (chunkSize := 80) (nChunks := 3)
    (by omega) (by omega) C.m_le_K (by omega) haK_lt hprod cert_Tmax_5p1_m4
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRangeDrop (by decide) (Or.inl rfl)
    isExcl5p1 C i₀ (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin)
    (by omega : C.t i₀ ≤ 2 * 202 + 1) cert_syr_5p1_m4
  have hcases : C.t i₀ = 1 ∨ C.t i₀ = 13 ∨ C.t i₀ = 17 := by
    unfold isExcl5p1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h13) | h17
    · exact Or.inl h1
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr h17)
  rcases hcases with h1 | h13 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5p1_1 C i hi).2.2))
  · exact Or.inr (Or.inl (all_valleys_eq_of_fixed C i₀ h13 (fun i hi => (step_5p1_13 C i hi).2.2)))
  · right; right
    have h0123 : (C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27) ∨
        (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17) := by
      have hn0 : nextIdx C.hm (0 : Fin 4) = 1 := by ext; rfl
      have hn1 : nextIdx C.hm (1 : Fin 4) = 2 := by ext; rfl
      have hn2 : nextIdx C.hm (2 : Fin 4) = 3 := by ext; rfl
      have hn3 : nextIdx C.hm (3 : Fin 4) = 0 := by ext; rfl
      fin_cases i₀
      · have h1 := (step_5p1_17 C 0 h17).2.2; rw [hn0] at h1
        have h2 := (step_5p1_27 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_5p1_17 C 2 h2).2.2; rw [hn2] at h3
        exact Or.inl ⟨h17, h1, h2, h3⟩
      · have h2 := (step_5p1_17 C 1 h17).2.2; rw [hn1] at h2
        have h3 := (step_5p1_27 C 2 h2).2.2; rw [hn2] at h3
        have h0 := (step_5p1_17 C 3 h3).2.2; rw [hn3] at h0
        exact Or.inr ⟨h0, h17, h2, h3⟩
      · have h3 := (step_5p1_17 C 2 h17).2.2; rw [hn2] at h3
        have h0 := (step_5p1_27 C 3 h3).2.2; rw [hn3] at h0
        have h1 := (step_5p1_17 C 0 h0).2.2; rw [hn0] at h1
        exact Or.inl ⟨h0, h1, h17, h3⟩
      · have h0 := (step_5p1_17 C 3 h17).2.2; rw [hn3] at h0
        have h1 := (step_5p1_27 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_5p1_17 C 1 h1).2.2; rw [hn1] at h2
        exact Or.inr ⟨h0, h1, h2, h17⟩
    refine ⟨h0123, ?_, ?_⟩
    · rcases h0123 with ⟨t0, t1, t2, t3⟩ | ⟨t0, t1, t2, t3⟩
      · have s0 := step_5p1_17 C 0 t0; have s1 := step_5p1_27 C 1 t1
        have s2 := step_5p1_17 C 2 t2; have s3 := step_5p1_27 C 3 t3
        unfold AxbMCycle.K; simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1]
      · have s0 := step_5p1_27 C 0 t0; have s1 := step_5p1_17 C 1 t1
        have s2 := step_5p1_27 C 2 t2; have s3 := step_5p1_17 C 3 t3
        unfold AxbMCycle.K; simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1]
    · rcases h0123 with ⟨t0, t1, t2, t3⟩ | ⟨t0, t1, t2, t3⟩
      · have s0 := step_5p1_17 C 0 t0; have s1 := step_5p1_27 C 1 t1
        have s2 := step_5p1_17 C 2 t2; have s3 := step_5p1_27 C 3 t3
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1, s0.2.1, s1.2.1, s2.2.1, s3.2.1]
      · have s0 := step_5p1_27 C 0 t0; have s1 := step_5p1_17 C 1 t1
        have s2 := step_5p1_27 C 2 t2; have s3 := step_5p1_17 C 3 t3
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1, s0.2.1, s1.2.1, s2.2.1, s3.2.1]

/-- **Theorem 1.2 (`five_x_plus_one_no_primitive_four_cycle`)**:
There are **ZERO (`∅`)** primitive positive `4`-cycles of `5x + 1` in all of `ℕ⁺`! -/
theorem five_x_plus_one_no_primitive_four_cycle (C : AxbMCycle 5 1 4) :
    ¬ C.IsPrimitive := by
  rcases five_x_plus_one_four_cycles_complete C with h1 | h13 | ⟨h17, _, _⟩
  · exact not_primitive_of_all_eq (by omega) C h1
  · exact not_primitive_of_all_eq (by omega) C h13
  · intro hinj
    have h02 : C.t (0 : Fin 4) = C.t (2 : Fin 4) := by
      rcases h17 with ⟨t0, _, t2, _⟩ | ⟨t0, _, t2, _⟩ <;> omega
    have heq := hinj h02
    have hval : (0 : ℕ) = 2 := congrArg Fin.val heq
    omega

/-- **Theorem 1.3 (`five_x_minus_one_four_cycles_complete`)**:
Every `AxbMCycle 5 (-1) 4` in `ℕ⁺` is the `4`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem five_x_minus_one_four_cycles_complete (C : AxbMCycle 5 (-1) 4) :
    ∀ i, C.t i = 1 := by
  have hK217 := five_x_four_cycle_K_le_217 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2S_lt, hprod, _, _⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht1281 : C.t i₀ < 1281 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 5) (d := 3) (m := 4) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 1281)
    (chunkSize := 80) (nChunks := 3)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2S_lt hprod cert_Tmax_5m1_m4
  have hodd0 := C.ht_odd i₀
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hexcl : isExcl1 (C.t i₀) = false := by unfold isExcl1; exact beq_false_of_ne hne1
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hexcl
    have htrue := cert_syr_5m1_m4_full j (by omega) hexcl
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 26
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5m1_1 C i hi).2.2)

/-- **Theorem 1.4 (`five_x_minus_one_no_primitive_four_cycle`)**:
There are **ZERO (`∅`)** primitive positive `4`-cycles of `5x - 1` in all of `ℕ⁺`! -/
theorem five_x_minus_one_no_primitive_four_cycle (C : AxbMCycle 5 (-1) 4) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (five_x_minus_one_four_cycles_complete C)

end FiveXFourCycles

/-!
## §2. ZERO-PNT `5x ± 1` `m = 5` Complete Classification (`K_max = 30,872`, `K_small = 643`) & Full `1 ≤ m ≤ 5`
-/

section FiveXFiveCycles

/-- **ZERO-PNT Unconditional `K ≤ 30,872` Cutoff for `5x ± 1` `5`-Cycles**
(using `effective_linear_form_log2_log5_ge10`). -/
theorem five_x_five_cycle_K_le_30872 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 5) : C.K ≤ 30872 := by
  by_contra hgt
  have hK : 30873 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_ext).2.2.2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((5029827 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (30873 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := effective_linear_form_log2_log5_ge10 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-85 : ℤ) = Real.exp (-(85 * Real.log 10)) := by
    rw [zpow_neg, show (85 : ℤ) = ((85 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (85 : ℝ) * Real.log 10 = ((85 : ℕ) : ℝ) * Real.log 10 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hbound : Real.exp (-(85 * Real.log 10)) / (C.K : ℝ) ^ (22 : ℝ) ≤
      (5 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [← h10_exp, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(30873) via R = 2^12 * 7^6 / 5^6 = 481890304 / 15625
  have hlog30873 : Real.log 30873 ≤
      12 * Real.log 2 - 6 * Real.log 5 + 6 * Real.log 7 + ((30873 : ℝ) * 15625 / 481890304 - 1) := by
    have harg : (30873 : ℝ) = ((2 : ℝ) ^ 12 * (7 : ℝ) ^ 6 / (5 : ℝ) ^ 6) *
        ((30873 : ℝ) * 15625 / 481890304) := by norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (30873 : ℝ) * 15625 / 481890304)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (5 : ℝ)) ≤ Real.log 7 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 5) (u := C.u i₀)
    (A := 85 * Real.log 10) (B := 22) (D := (5029827 : ℝ) / 100000)
    (K₀ := 30873) (logCm := Real.log 7)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (30873 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Side-Split Farey Reduction for `5x ± 1` `5`-Cycles (`K ≤ 643`)**:
2 unimodular brackets `[644..1,431]` (`1832/789 < log_2 5 < 1493/643`) and `[868..33,960]`
(`29384/12655 < log_2 5 < 49471/21306`) eliminate every `644 ≤ K ≤ 30,872`. -/
theorem five_x_five_cycle_K_le_643 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 5) : C.K ≤ 643 := by
  have hKmax := five_x_five_cycle_K_le_30872 hb C
  have hD := (geom_sum_bounds_ext).2.2.2.2.1
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hgt
  by_cases h1 : C.K ≤ 1431
  · -- Bracket 1: [644..1431], 1832/789 < log_2 5 < 1493/643
    have hgapL : (878124 : ℝ) / 10 ^ 9 < (789 : ℝ) * Real.log 5 - (1832 : ℝ) * Real.log 2 := by linarith
    have hgapR : (162880 : ℝ) / 10 ^ 9 < (1493 : ℝ) * Real.log 2 - (643 : ℝ) * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 644) (pL := 1832) (qL := 789) (pR := 1493) (qR := 643) (tL := 1) (tR := 2)
      (pNon := 25) (qNon := 2) (pLe := 13) (qLe := 1) (pRe := 14) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 789) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
  · -- Bracket 2: [868..33960], 29384/12655 < log_2 5 < 49471/21306
    have hgapL : (28280 : ℝ) / 10 ^ 9 < (12655 : ℝ) * Real.log 5 - (29384 : ℝ) * Real.log 2 := by linarith
    have hgapR : (7160 : ℝ) / 10 ^ 9 < (49471 : ℝ) * Real.log 2 - (21306 : ℝ) * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 868) (pL := 29384) (qL := 12655) (pR := 49471) (qR := 21306) (tL := 1) (tR := 1)
      (pNon := 69) (qNon := 4) (pLe := 18) (qLe := 1) (pRe := 20) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 21306) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))

private theorem cert_Tmax_5p1_m5 : checkTMaxPlusChunks 5 3 5 10233 85 8 0 1 1 = true := rfl
private theorem cert_Tmax_5m1_m5 : checkTMaxMinusChunks 5 3 5 1602 85 8 1 5 1 = true := rfl

-- Chunked 5-drop Syracuse certificates for `5x + 1, m = 5` across `j ∈ [0..5116]` (20 blocks of 256)
private theorem cert_syr_5p1_m5_00 : checkOddRangeDrop 5 true 28 5 isExcl5p1 0 255 8 = true := rfl
private theorem cert_syr_5p1_m5_01 : checkOddRangeDrop 5 true 28 5 isExcl5p1 256 511 8 = true := rfl
private theorem cert_syr_5p1_m5_02 : checkOddRangeDrop 5 true 28 5 isExcl5p1 512 767 8 = true := rfl
private theorem cert_syr_5p1_m5_03 : checkOddRangeDrop 5 true 28 5 isExcl5p1 768 1023 8 = true := rfl
private theorem cert_syr_5p1_m5_04 : checkOddRangeDrop 5 true 28 5 isExcl5p1 1024 1279 8 = true := rfl
private theorem cert_syr_5p1_m5_05 : checkOddRangeDrop 5 true 28 5 isExcl5p1 1280 1535 8 = true := rfl
private theorem cert_syr_5p1_m5_06 : checkOddRangeDrop 5 true 28 5 isExcl5p1 1536 1791 8 = true := rfl
private theorem cert_syr_5p1_m5_07 : checkOddRangeDrop 5 true 28 5 isExcl5p1 1792 2047 8 = true := rfl
private theorem cert_syr_5p1_m5_08 : checkOddRangeDrop 5 true 28 5 isExcl5p1 2048 2303 8 = true := rfl
private theorem cert_syr_5p1_m5_09 : checkOddRangeDrop 5 true 28 5 isExcl5p1 2304 2559 8 = true := rfl
private theorem cert_syr_5p1_m5_10 : checkOddRangeDrop 5 true 28 5 isExcl5p1 2560 2815 8 = true := rfl
private theorem cert_syr_5p1_m5_11 : checkOddRangeDrop 5 true 28 5 isExcl5p1 2816 3071 8 = true := rfl
private theorem cert_syr_5p1_m5_12 : checkOddRangeDrop 5 true 28 5 isExcl5p1 3072 3327 8 = true := rfl
private theorem cert_syr_5p1_m5_13 : checkOddRangeDrop 5 true 28 5 isExcl5p1 3328 3583 8 = true := rfl
private theorem cert_syr_5p1_m5_14 : checkOddRangeDrop 5 true 28 5 isExcl5p1 3584 3839 8 = true := rfl
private theorem cert_syr_5p1_m5_15 : checkOddRangeDrop 5 true 28 5 isExcl5p1 3840 4095 8 = true := rfl
private theorem cert_syr_5p1_m5_16 : checkOddRangeDrop 5 true 28 5 isExcl5p1 4096 4351 8 = true := rfl
private theorem cert_syr_5p1_m5_17 : checkOddRangeDrop 5 true 28 5 isExcl5p1 4352 4607 8 = true := rfl
private theorem cert_syr_5p1_m5_18 : checkOddRangeDrop 5 true 28 5 isExcl5p1 4608 4863 8 = true := rfl
private theorem cert_syr_5p1_m5_19 : checkOddRangeDrop 5 true 28 5 isExcl5p1 4864 5116 8 = true := rfl

private theorem cert_syr_5p1_m5_slabA :
    ∀ j ≤ 2559, isExcl5p1 (2 * j + 1) = false →
      syrCheckDrop 5 true (2 * j + 1) 28 (2 * j + 1) 5 = true := by
  intro j hj hexcl
  by_cases h0 : j ≤ 255
  · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 0 255 cert_syr_5p1_m5_00 j (by omega) h0 hexcl
  · by_cases h1 : j ≤ 511
    · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 256 511 cert_syr_5p1_m5_01 j (by omega) h1 hexcl
    · by_cases h2 : j ≤ 767
      · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 512 767 cert_syr_5p1_m5_02 j (by omega) h2 hexcl
      · by_cases h3 : j ≤ 1023
        · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 768 1023 cert_syr_5p1_m5_03 j (by omega) h3 hexcl
        · by_cases h4 : j ≤ 1279
          · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 1024 1279 cert_syr_5p1_m5_04 j (by omega) h4 hexcl
          · by_cases h5 : j ≤ 1535
            · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 1280 1535 cert_syr_5p1_m5_05 j (by omega) h5 hexcl
            · by_cases h6 : j ≤ 1791
              · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 1536 1791 cert_syr_5p1_m5_06 j (by omega) h6 hexcl
              · by_cases h7 : j ≤ 2047
                · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 1792 2047 cert_syr_5p1_m5_07 j (by omega) h7 hexcl
                · by_cases h8 : j ≤ 2303
                  · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 2048 2303 cert_syr_5p1_m5_08 j (by omega) h8 hexcl
                  · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 2304 2559 cert_syr_5p1_m5_09 j (by omega) hj hexcl

private theorem cert_syr_5p1_m5_slabB :
    ∀ j, 2560 ≤ j → j ≤ 5116 → isExcl5p1 (2 * j + 1) = false →
      syrCheckDrop 5 true (2 * j + 1) 28 (2 * j + 1) 5 = true := by
  intro j hlo hj hexcl
  by_cases h0 : j ≤ 2815
  · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 2560 2815 cert_syr_5p1_m5_10 j hlo h0 hexcl
  · by_cases h1 : j ≤ 3071
    · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 2816 3071 cert_syr_5p1_m5_11 j (by omega) h1 hexcl
    · by_cases h2 : j ≤ 3327
      · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 3072 3327 cert_syr_5p1_m5_12 j (by omega) h2 hexcl
      · by_cases h3 : j ≤ 3583
        · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 3328 3583 cert_syr_5p1_m5_13 j (by omega) h3 hexcl
        · by_cases h4 : j ≤ 3839
          · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 3584 3839 cert_syr_5p1_m5_14 j (by omega) h4 hexcl
          · by_cases h5 : j ≤ 4095
            · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 3840 4095 cert_syr_5p1_m5_15 j (by omega) h5 hexcl
            · by_cases h6 : j ≤ 4351
              · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 4096 4351 cert_syr_5p1_m5_16 j (by omega) h6 hexcl
              · by_cases h7 : j ≤ 4607
                · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 4352 4607 cert_syr_5p1_m5_17 j (by omega) h7 hexcl
                · by_cases h8 : j ≤ 4863
                  · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 4608 4863 cert_syr_5p1_m5_18 j (by omega) h8 hexcl
                  · exact checkOddRangeDrop_sound 5 true 28 5 isExcl5p1 8 4864 5116 cert_syr_5p1_m5_19 j (by omega) hj hexcl

private theorem cert_syr_5m1_m5_0 : checkOddRangeDrop 5 false 28 5 isExcl1 0 255 8 = true := rfl
private theorem cert_syr_5m1_m5_1 : checkOddRangeDrop 5 false 28 5 isExcl1 256 511 8 = true := rfl
private theorem cert_syr_5m1_m5_2 : checkOddRangeDrop 5 false 28 5 isExcl1 512 800 9 = true := rfl

private theorem cert_syr_5m1_m5_full :
    ∀ j ≤ 800, isExcl1 (2 * j + 1) = false →
      syrCheckDrop 5 false (2 * j + 1) 28 (2 * j + 1) 5 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 5 false 28 5 isExcl1 8 0 255 cert_syr_5m1_m5_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 5 false 28 5 isExcl1 8 256 511 cert_syr_5m1_m5_1 j (by omega) h2 hexcl
    · exact checkOddRangeDrop_sound 5 false 28 5 isExcl1 9 512 800 cert_syr_5m1_m5_2 j (by omega) hj hexcl

/-- **Theorem 2.1 (`five_x_plus_one_five_cycles_complete`)**:
Complete ZERO-PNT unconditional classification of EVERY `AxbMCycle 5 1 5` in `ℕ⁺`:
either `∀ i, C.t i = 1` (`5×{1}`) or `∀ i, C.t i = 13` (`5×{13}`)! -/
theorem five_x_plus_one_five_cycles_complete (C : AxbMCycle 5 1 5) :
    (∀ i, C.t i = 1) ∨ (∀ i, C.t i = 13) := by
  have hK643 := five_x_five_cycle_K_le_643 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨haK_lt, hprod, _, _⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht10233 : C.t i₀ < 10233 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 5) (d := 3) (m := 5) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 10233)
    (chunkSize := 85) (nChunks := 8)
    (by omega) (by omega) C.m_le_K (by omega) haK_lt hprod cert_Tmax_5p1_m5
  have hodd0 := C.ht_odd i₀
  have hexcl : isExcl5p1 (C.t i₀) = true := by
    by_contra hfalse
    have hf : isExcl5p1 (C.t i₀) = false := by cases h : isExcl5p1 (C.t i₀) <;> simp_all
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hf
    have htrue : syrCheckDrop 5 true (2 * j + 1) 28 (2 * j + 1) 5 = true := by
      by_cases hle : j ≤ 2559
      · exact cert_syr_5p1_m5_slabA j hle hf
      · exact cert_syr_5p1_m5_slabB j (by omega) (by omega) hf
    rw [hj_eq] at htrue
    have hfl := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 28
    rw [htrue] at hfl; exact Bool.noConfusion hfl
  have hcases : C.t i₀ = 1 ∨ C.t i₀ = 13 ∨ C.t i₀ = 17 := by
    unfold isExcl5p1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h13) | h17
    · exact Or.inl h1
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr h17)
  rcases hcases with h1 | h13 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5p1_1 C i hi).2.2))
  · exact Or.inr (all_valleys_eq_of_fixed C i₀ h13 (fun i hi => (step_5p1_13 C i hi).2.2))
  · -- Impossible: 17 → 27 → 17 → 27 → 17 → 27 contradicts shiftIdx i₀ 5 = i₀!
    exfalso
    have ht1 : C.t (shiftIdx C.hm i₀ 1) = 27 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
      exact (step_5p1_17 C i₀ h17).2.2
    have ht2 : C.t (shiftIdx C.hm i₀ 2) = 17 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, shiftIdx_succ]
      exact (step_5p1_27 C (shiftIdx C.hm i₀ 1) ht1).2.2
    have ht3 : C.t (shiftIdx C.hm i₀ 3) = 27 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, shiftIdx_succ]
      exact (step_5p1_17 C (shiftIdx C.hm i₀ 2) ht2).2.2
    have ht4 : C.t (shiftIdx C.hm i₀ 4) = 17 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, shiftIdx_succ]
      exact (step_5p1_27 C (shiftIdx C.hm i₀ 3) ht3).2.2
    have ht5 : C.t (shiftIdx C.hm i₀ 5) = 27 := by
      have h5 : shiftIdx C.hm i₀ 5 = nextIdx C.hm (shiftIdx C.hm i₀ 4) := shiftIdx_succ C.hm i₀ 4
      rw [h5]
      exact (step_5p1_17 C (shiftIdx C.hm i₀ 4) ht4).2.2
    have hm5 : shiftIdx C.hm i₀ 5 = i₀ := shiftIdx_m C.hm i₀
    rw [hm5] at ht5
    omega

/-- **Theorem 2.2 (`five_x_plus_one_no_primitive_five_cycle`)**:
There are **ZERO (`∅`)** primitive positive `5`-cycles of `5x + 1` in all of `ℕ⁺`! -/
theorem five_x_plus_one_no_primitive_five_cycle (C : AxbMCycle 5 1 5) :
    ¬ C.IsPrimitive := by
  rcases five_x_plus_one_five_cycles_complete C with h1 | h13
  · exact not_primitive_of_all_eq (by omega) C h1
  · exact not_primitive_of_all_eq (by omega) C h13

/-- **Theorem 2.3 (`five_x_minus_one_five_cycles_complete`)**:
Every `AxbMCycle 5 (-1) 5` in `ℕ⁺` is the `5`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem five_x_minus_one_five_cycles_complete (C : AxbMCycle 5 (-1) 5) :
    ∀ i, C.t i = 1 := by
  have hK643 := five_x_five_cycle_K_le_643 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2S_lt, hprod, _, _⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht1602 : C.t i₀ < 1602 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 5) (d := 3) (m := 5) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 1602)
    (chunkSize := 85) (nChunks := 8)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2S_lt hprod cert_Tmax_5m1_m5
  have hodd0 := C.ht_odd i₀
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hexcl : isExcl1 (C.t i₀) = false := by unfold isExcl1; exact beq_false_of_ne hne1
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hexcl
    have htrue := cert_syr_5m1_m5_full j (by omega) hexcl
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 28
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5m1_1 C i hi).2.2)

/-- **Theorem 2.4 (`five_x_minus_one_no_primitive_five_cycle`)**:
There are **ZERO (`∅`)** primitive positive `5`-cycles of `5x - 1` in all of `ℕ⁺`! -/
theorem five_x_minus_one_no_primitive_five_cycle (C : AxbMCycle 5 (-1) 5) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (five_x_minus_one_five_cycles_complete C)

/-- **Complete ZERO-PNT Classification of ALL `1 ≤ m ≤ 5` Positive Cycles of `5x + 1` and `5x - 1`**:
- `5x + 1`: ONLY `{1}`, `{13}` (`1`-cycles) and `{17, 43, 27}` (unique primitive `2`-cycle); ZERO primitive `3, 4, 5`-cycles.
- `5x - 1`: ONLY `{1}` (`1`-cycle); ZERO primitive `2, 3, 4, 5`-cycles. -/
theorem five_x_complete_classification_le_5 :
    (∀ k S x₀, IsPrimitiveOneCyclePM 5 1 k S x₀ ↔
      (k = 2 ∧ S = 5 ∧ x₀ = 1) ∨ (k = 3 ∧ S = 7 ∧ x₀ = 13)) ∧
    (∀ C : AxbMCycle 5 1 2, C.IsPrimitive →
      ((C.t 0 = 17 ∧ C.t 1 = 27) ∨ (C.t 0 = 27 ∧ C.t 1 = 17)) ∧ C.K = 3 ∧ C.S = 7) ∧
    (∀ C : AxbMCycle 5 1 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 1 4, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 1 5, ¬ C.IsPrimitive) ∧
    (∀ k S x₀, IsPrimitiveOneCyclePM 5 (-1) k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1) ∧
    (∀ C : AxbMCycle 5 (-1) 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 (-1) 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 (-1) 4, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 (-1) 5, ¬ C.IsPrimitive) :=
  ⟨five_x_plus_one_primitive_one_cycles,
   five_x_plus_one_primitive_two_cycles,
   five_x_plus_one_no_primitive_three_cycle,
   five_x_plus_one_no_primitive_four_cycle,
   five_x_plus_one_no_primitive_five_cycle,
   five_x_minus_one_primitive_one_cycles,
   five_x_minus_one_no_primitive_two_cycle,
   five_x_minus_one_no_primitive_three_cycle,
   five_x_minus_one_no_primitive_four_cycle,
   five_x_minus_one_no_primitive_five_cycle⟩

end FiveXFiveCycles

/-!
## §3. ZERO-PNT `7x ± 1` `m = 4` Complete Classification (`K_max = 2,203,399`, `K_small = 371`) & Full `1 ≤ m ≤ 4`
-/

section SevenXFourCycles

/-- **ZERO-PNT Unconditional `K ≤ 2,203,399` Cutoff for `7x ± 1` `4`-Cycles**
(using `log2357_effective_linear_form_log2_log7`). -/
theorem seven_x_four_cycle_K_le_2203399 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 4) : C.K ≤ 2203399 := by
  by_contra hgt
  have hK : 2203400 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_ext).2.2.2.2.2
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((3381404 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (2203400 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := log2357_effective_linear_form_log2_log7 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hbound : Real.exp (-(16100 : ℝ)) / (C.K : ℝ) ^ (1990 : ℝ) ≤
      (4 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
    rw [div_eq_mul_inv, ← Real.rpow_neg hK_nn]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi h7hi
  -- Upper bound on log(2203400) via R = 2^14 * 7^5 / 5^3 = 275365888 / 125
  have hlog2203400 : Real.log 2203400 ≤
      14 * Real.log 2 - 3 * Real.log 5 + 5 * Real.log 7 +
        ((2203400 : ℝ) * 125 / 275365888 - 1) := by
    have harg : (2203400 : ℝ) = ((2 : ℝ) ^ 14 * (7 : ℝ) ^ 5 / (5 : ℝ) ^ 3) *
        ((2203400 : ℝ) * 125 / 275365888) := by norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2203400 : ℝ) * 125 / 275365888)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (4 : ℝ)) ≤ Real.log 5 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 4) (u := C.u i₀)
    (A := 16100) (B := 1990) (D := (3381404 : ℝ) / 100000)
    (K₀ := 2203400) (logCm := Real.log 5)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by linarith)
  have hKR : (2203400 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Side-Split Farey Reduction for `7x ± 1` `4`-Cycles (`K ≤ 371`)**:
3 unimodular brackets `[372..461]` (`306/109 < log_2 7 < 991/353`), `[406..1,250]`
(`1909/680 < log_2 7 < 1603/571`), and `[792..2,359,317]` (`1273419/453601 < log_2 7 < 5350024/1905717`)
eliminate every `372 ≤ K ≤ 2,203,399`. -/
theorem seven_x_four_cycle_K_le_371 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 4) : C.K ≤ 371 := by
  have hKmax := seven_x_four_cycle_K_le_2203399 hb C
  have hD := (geom_sum_bounds_ext).2.2.2.2.2
  obtain ⟨h2lo, h2hi, _, _, h7lo, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h7lo h7hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hgt
  by_cases h1 : C.K ≤ 461
  · -- Bracket 1: [372..461], 306/109 < log_2 7 < 991/353
    have hgapL : (1168995 : ℝ) / 10 ^ 9 < (109 : ℝ) * Real.log 7 - (306 : ℝ) * Real.log 2 := by linarith
    have hgapR : (2573318 : ℝ) / 10 ^ 9 < (991 : ℝ) * Real.log 2 - (353 : ℝ) * Real.log 7 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 372) (pL := 306) (qL := 109) (pR := 991) (qR := 353) (tL := 4) (tR := 2)
      (pNon := 11) (qNon := 1) (pLe := 10) (qLe := 1) (pRe := 10) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 353) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
  · by_cases h2 : C.K ≤ 1250
    · -- Bracket 2: [406..1250], 1909/680 < log_2 7 < 1603/571
      have hgapL : (933668 : ℝ) / 10 ^ 9 < (680 : ℝ) * Real.log 7 - (1909 : ℝ) * Real.log 2 := by linarith
      have hgapR : (235327 : ℝ) / 10 ^ 9 < (1603 : ℝ) * Real.log 2 - (571 : ℝ) * Real.log 7 := by linarith
      exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
        (lo := 406) (pL := 1909) (qL := 680) (pR := 1603) (qR := 571) (tL := 1) (tR := 1)
        (pNon := 12) (qNon := 1) (pLe := 13) (qLe := 1) (pRe := 15) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (farey_non_cert_of_log2 h2lo (M := 680) (by norm_num) (by norm_num))
        (by omega) (by norm_num)
        (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
        (by omega) (by norm_num)
        (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
    · -- Bracket 3: [792..2359317], 1273419/453601 < log_2 7 < 5350024/1905717
      have hgapL : (172 : ℝ) / 10 ^ 9 <
          (453601 : ℝ) * Real.log 7 - (1273419 : ℝ) * Real.log 2 := by linarith
      have hgapR : (789 : ℝ) / 10 ^ 9 <
          (5350024 : ℝ) * Real.log 2 - (1905717 : ℝ) * Real.log 7 := by linarith
      exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
        (lo := 792) (pL := 1273419) (qL := 453601) (pR := 5350024) (qR := 1905717) (tL := 1) (tR := 1)
        (pNon := 117) (qNon := 5) (pLe := 25) (qLe := 1) (pRe := 23) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (farey_non_cert_of_log2 h2lo (M := 1905717) (by norm_num) (by norm_num))
        (by omega) (by norm_num)
        (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
        (by omega) (by norm_num)
        (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))

private theorem cert_Tmax_7p1_m4 : checkTMaxPlusChunks 7 5 4 311 80 5 0 1 1 = true := rfl
private theorem cert_Tmax_7m1_m4 : checkTMaxMinusChunks 7 5 4 685 80 5 1 7 1 = true := rfl
private theorem cert_syr_7p1_m4 : checkOddRangeDrop 7 true 22 4 isExcl1 0 155 8 = true := rfl
private theorem cert_syr_7m1_m4_0 : checkOddRangeDrop 7 false 22 4 isExclNone 0 191 8 = true := rfl
private theorem cert_syr_7m1_m4_1 : checkOddRangeDrop 7 false 22 4 isExclNone 192 342 8 = true := rfl

private theorem cert_syr_7m1_m4_full :
    ∀ j ≤ 342, syrCheckDrop 7 false (2 * j + 1) 22 (2 * j + 1) 4 = true := by
  intro j hj
  by_cases h1 : j ≤ 191
  · exact checkOddRangeDrop_sound 7 false 22 4 isExclNone 8 0 191 cert_syr_7m1_m4_0 j (by omega) h1 rfl
  · exact checkOddRangeDrop_sound 7 false 22 4 isExclNone 8 192 342 cert_syr_7m1_m4_1 j (by omega) hj rfl

/-- **Theorem 3.1 (`seven_x_plus_one_four_cycles_complete`)**:
Every `AxbMCycle 7 1 4` in `ℕ⁺` is the `4`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem seven_x_plus_one_four_cycles_complete (C : AxbMCycle 7 1 4) :
    ∀ i, C.t i = 1 := by
  have hK371 := seven_x_four_cycle_K_le_371 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨haK_lt, hprod, _, _⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht311 : C.t i₀ < 311 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 7) (d := 5) (m := 4) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 311)
    (chunkSize := 80) (nChunks := 5)
    (by omega) (by omega) C.m_le_K (by omega) haK_lt hprod cert_Tmax_7p1_m4
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRangeDrop (by decide) (Or.inl rfl)
    isExcl1 C i₀ (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin)
    (by omega : C.t i₀ ≤ 2 * 155 + 1) cert_syr_7p1_m4
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_7p1_1 C i hi).2.2)

/-- **Theorem 3.2 (`seven_x_plus_one_no_primitive_four_cycle`)**:
There are **ZERO (`∅`)** primitive positive `4`-cycles of `7x + 1` in all of `ℕ⁺`! -/
theorem seven_x_plus_one_no_primitive_four_cycle (C : AxbMCycle 7 1 4) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (seven_x_plus_one_four_cycles_complete C)

/-- **Theorem 3.3 (`seven_x_minus_one_no_four_cycle`)**:
There are **ZERO (`∅`)** positive `4`-cycles of `7x - 1` in all of `ℕ⁺`
(not even non-primitive windings exist!). -/
theorem seven_x_minus_one_no_four_cycle (C : AxbMCycle 7 (-1) 4) : False := by
  have hK371 := seven_x_four_cycle_K_le_371 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2S_lt, hprod, _, _⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht685 : C.t i₀ < 685 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 7) (d := 5) (m := 4) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 685)
    (chunkSize := 80) (nChunks := 5)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2S_lt hprod cert_Tmax_7m1_m4
  have hodd0 := C.ht_odd i₀
  set j := C.t i₀ / 2
  have hj_eq : 2 * j + 1 = C.t i₀ := by omega
  have htrue := cert_syr_7m1_m4_full j (by omega)
  rw [hj_eq] at htrue
  have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
    (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 22
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- **Complete ZERO-PNT Classification of ALL `1 ≤ m ≤ 4` Positive Cycles of `7x + 1` and `7x - 1`**:
- `7x + 1`: ONLY `{1}` (`1`-cycle); ZERO primitive `2, 3, 4`-cycles.
- `7x - 1`: ZERO positive `1, 2, 3, 4`-cycles at all (`∅`). -/
theorem seven_x_complete_classification_le_4 :
    (∀ k S x₀, IsSevenOneCycle 1 k S x₀ ↔ k = 1 ∧ S = 3 ∧ x₀ = 1) ∧
    (∀ C : AxbMCycle 7 1 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 7 1 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 7 1 4, ¬ C.IsPrimitive) ∧
    (∀ k S x₀, ¬ IsSevenOneCycle (-1) k S x₀) ∧
    (AxbMCycle 7 (-1) 2 → False) ∧
    (AxbMCycle 7 (-1) 3 → False) ∧
    (AxbMCycle 7 (-1) 4 → False) :=
  ⟨sevenPlusOne_complete_one_cycle_classification,
   seven_x_plus_one_no_primitive_two_cycle,
   seven_x_plus_one_no_primitive_three_cycle,
   seven_x_plus_one_no_primitive_four_cycle,
   sevenMinusOne_no_positive_one_cycle,
   seven_x_minus_one_no_two_cycle,
   seven_x_minus_one_no_three_cycle,
   seven_x_minus_one_no_four_cycle⟩

end SevenXFourCycles

/-!
## §4. Standalone ZERO-`N_0`-Sieve `3x ± 1` Complete Classification for `m = 2, 3, 4`
-/

section ThreeXStandaloneZeroSieve

/-- In `3x - 1`, `compIterPM 3 (-1) j 1 = 1` for all `j` (pure all-odd fixed point). -/
private theorem compIterPM_three_minus_one_fixed : ∀ j : ℕ, compIterPM 3 (-1) j 1 = 1
  | 0 => rfl
  | j + 1 => by
      rw [compIterPM_succ, compIterPM_three_minus_one_fixed j]
      decide

/-- Every valley `C.t i` of an `AxbMCycle 3 (-1) m` automatically satisfies `3 ≤ C.t i`
(since `t i = 1` never reaches an even iterate, contradicting `C.heven`). -/
theorem three_minus_t_ge_three {m : ℕ} (C : AxbMCycle 3 (-1) m) (i : Fin m) :
    3 ≤ C.t i := by
  have hpos := C.ht_pos i
  have hodd := C.ht_odd i
  have hne1 : C.t i ≠ 1 := by
    intro h1
    have hev := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
    rw [h1, compIterPM_three_minus_one_fixed] at hev
    omega
  omega

theorem three_u_cast {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 3 b m) (i : Fin m) :
    (C.u i : ℤ) = (C.t i : ℤ) + b := by
  unfold AxbMCycle.u
  have ht1 : (1 : ℤ) ≤ (C.t i : ℤ) := by exact_mod_cast C.ht_pos i
  rcases hb with rfl | rfl
  · have hnn : 0 ≤ (((3 - 2 : ℕ) : ℤ) * (C.t i : ℤ) + 1) := by omega
    rw [Int.toNat_of_nonneg hnn]; omega
  · have ht3 := three_minus_t_ge_three C i
    have hnn : 0 ≤ (((3 - 2 : ℕ) : ℤ) * (C.t i : ℤ) + -1) := by omega
    rw [Int.toNat_of_nonneg hnn]; omega

theorem three_u_ge_two {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 3 b m) (i : Fin m) :
    2 ≤ C.u i := by
  have hcast := three_u_cast hb C i
  rcases hb with rfl | rfl
  · have := C.ht_pos i; omega
  · have := three_minus_t_ge_three C i; omega

theorem three_ascending_invariant {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i : Fin m) :
    ∀ j ≤ C.k i,
      (2 : ℤ) ^ j * ((compIterPM 3 b j (C.t i) : ℤ) + b) = (3 : ℤ) ^ j * (C.u i : ℤ) := by
  intro j hj
  induction j with
  | zero => simp [compIterPM_zero, three_u_cast hb C i]
  | succ j ih =>
    have hj_lt : j < C.k i := by omega
    have hodd_j : compIterPM 3 b j (C.t i) % 2 = 1 := C.hodd i j hj_lt
    have hstep := compStepPM_odd_int (q := 3) (by decide) hodd_j hb
    have hih := ih (by omega)
    rw [compIterPM_succ]
    calc (2 : ℤ) ^ (j + 1) * ((compStepPM 3 b (compIterPM 3 b j (C.t i)) : ℤ) + b)
        = (2 : ℤ) ^ j * (2 * (compStepPM 3 b (compIterPM 3 b j (C.t i)) : ℤ) + 2 * b) := by ring
      _ = (2 : ℤ) ^ j * ((3 * (compIterPM 3 b j (C.t i) : ℤ) + b) + 2 * b) := by
          rw [hstep]; push_cast; ring
      _ = 3 * ((2 : ℤ) ^ j * ((compIterPM 3 b j (C.t i) : ℤ) + b)) := by ring
      _ = 3 * ((3 : ℤ) ^ j * (C.u i : ℤ)) := by rw [hih]
      _ = (3 : ℤ) ^ (j + 1) * (C.u i : ℤ) := by ring

theorem three_block_equation {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i : Fin m) :
    (2 : ℤ) ^ C.k i * ((2 : ℤ) ^ C.l i * (C.t (nextIdx C.hm i) : ℤ) + b) =
      (3 : ℤ) ^ C.k i * (C.u i : ℤ) := by
  have hasc := three_ascending_invariant hb C i (C.k i) (le_refl _)
  rw [C.peak_eq_pow_mul_next i] at hasc
  push_cast at hasc
  linarith [hasc]

theorem three_pow_two_le_u {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i : Fin m) :
    2 ^ C.k i ≤ C.u i := by
  have heq := three_block_equation hb C i
  have hdvdZ : ((2 ^ C.k i : ℕ) : ℤ) ∣ ((3 ^ C.k i * C.u i : ℕ) : ℤ) := by
    refine ⟨(2 : ℤ) ^ C.l i * (C.t (nextIdx C.hm i) : ℤ) + b, ?_⟩
    push_cast; exact heq.symm
  have hdvdN : 2 ^ C.k i ∣ 3 ^ C.k i * C.u i := Int.ofNat_dvd.mp hdvdZ
  have hcop : Nat.Coprime (2 ^ C.k i) (3 ^ C.k i) :=
    ((by decide : Nat.Coprime 2 3).pow_left (C.k i)).pow_right (C.k i)
  have hu2 := three_u_ge_two hb C i
  exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvdN)

theorem three_inter_valley_step {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i : Fin m) :
    2 ^ C.k i * C.u (nextIdx C.hm i) < 3 ^ C.k i * C.u i := by
  have heq := three_block_equation hb C i
  have huc := three_u_cast hb C (nextIdx C.hm i)
  have h2l : (2 : ℤ) ≤ (2 : ℤ) ^ C.l i := by
    have : 2 ^ 1 ≤ 2 ^ C.l i := Nat.pow_le_pow_right (by decide) (C.hl_pos i)
    exact_mod_cast this
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ C.k i := by positivity
  have ht_pos : (1 : ℤ) ≤ (C.t (nextIdx C.hm i) : ℤ) := by exact_mod_cast C.ht_pos _
  have hZ : (2 : ℤ) ^ C.k i * (C.u (nextIdx C.hm i) : ℤ) < (3 : ℤ) ^ C.k i * (C.u i : ℤ) := by
    rw [← heq, huc]
    apply mul_lt_mul_of_pos_left _ h2k_pos
    nlinarith
  exact_mod_cast hZ

theorem three_log_u_next_lt {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i : Fin m) :
    Real.log (C.u (nextIdx C.hm i) : ℝ) <
      (Real.log 3 / Real.log 2) * Real.log (C.u i : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_i_pos : (0 : ℝ) < (C.u i : ℝ) := by have := three_u_ge_two hb C i; positivity
  have hu_nxt_pos : (0 : ℝ) < (C.u (nextIdx C.hm i) : ℝ) := by
    have := three_u_ge_two hb C (nextIdx C.hm i); positivity
  have h2_le : ((2 ^ C.k i : ℕ) : ℝ) ≤ (C.u i : ℝ) := by exact_mod_cast three_pow_two_le_u hb C i
  have hk_log : (C.k i : ℝ) * Real.log 2 ≤ Real.log (C.u i : ℝ) := by
    have := Real.log_le_log (by positivity) h2_le
    simpa [Real.log_pow] using this
  have hstepR : ((2 ^ C.k i * C.u (nextIdx C.hm i) : ℕ) : ℝ) <
      ((3 ^ C.k i * C.u i : ℕ) : ℝ) := by exact_mod_cast three_inter_valley_step hb C i
  have hlog_step : (C.k i : ℝ) * Real.log 2 + Real.log (C.u (nextIdx C.hm i) : ℝ) <
      (C.k i : ℝ) * Real.log 3 + Real.log (C.u i : ℝ) := by
    have h1 := Real.log_lt_log (by push_cast; positivity) hstepR
    push_cast at h1
    rw [Real.log_mul (by positivity) (ne_of_gt hu_nxt_pos),
        Real.log_mul (by positivity) (ne_of_gt hu_i_pos),
        Real.log_pow, Real.log_pow] at h1
    exact h1
  have hdiff_pos : 0 < Real.log 3 / Real.log 2 - 1 := by
    rw [sub_pos, one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmul : (C.k i : ℝ) * (Real.log 3 - Real.log 2) ≤
      (Real.log 3 / Real.log 2 - 1) * Real.log (C.u i : ℝ) := by
    have hfact : (C.k i : ℝ) * (Real.log 3 - Real.log 2) =
        (Real.log 3 / Real.log 2 - 1) * ((C.k i : ℝ) * Real.log 2) := by
      field_simp [ne_of_gt hlog2_pos]
    rw [hfact]
    exact mul_le_mul_of_nonneg_left hk_log (le_of_lt hdiff_pos)
  linarith

theorem three_K_mul_log2_lt_sum_geom_mul_log_u {m : ℕ} {b : ℤ}
    (hb : b = 1 ∨ b = -1) (hm2 : 2 ≤ m) (C : AxbMCycle 3 b m) (i₀ : Fin m) :
    (C.K : ℝ) * Real.log 2 <
      (∑ j ∈ Finset.range m, (Real.log 3 / Real.log 2) ^ j) * Real.log (C.u i₀ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hshift_le : ∀ j : ℕ, Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) ≤
      (Real.log 3 / Real.log 2) ^ j * Real.log (C.u i₀ : ℝ) := by
    intro j
    induction j with
    | zero => rw [shiftIdx_zero, pow_zero, one_mul]
    | succ j ih =>
      rw [shiftIdx_succ]
      have hstep := three_log_u_next_lt hb C (shiftIdx C.hm i₀ j)
      calc Real.log (C.u (nextIdx C.hm (shiftIdx C.hm i₀ j)) : ℝ)
          ≤ (Real.log 3 / Real.log 2) * Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) := le_of_lt hstep
        _ ≤ (Real.log 3 / Real.log 2) *
              ((Real.log 3 / Real.log 2) ^ j * Real.log (C.u i₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hth_pos)
        _ = (Real.log 3 / Real.log 2) ^ (j + 1) * Real.log (C.u i₀ : ℝ) := by ring
  have hK_eq : (C.K : ℝ) = ∑ j ∈ Finset.range m, (C.k (shiftIdx C.hm i₀ j) : ℝ) := by
    unfold AxbMCycle.K
    rw [Nat.cast_sum]
    have hbij := shiftIdx_bijective C.hm i₀
    have h1 : ∑ i : Fin m, (C.k i : ℝ) = ∑ r : Fin m, (C.k (shiftIdx C.hm i₀ r.1) : ℝ) :=
      (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => (C.k (shiftIdx C.hm i₀ j) : ℝ))]
  rw [hK_eq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    have h2le : ((2 ^ C.k (shiftIdx C.hm i₀ j) : ℕ) : ℝ) ≤ (C.u (shiftIdx C.hm i₀ j) : ℝ) := by
      exact_mod_cast three_pow_two_le_u hb C (shiftIdx C.hm i₀ j)
    have hkl : (C.k (shiftIdx C.hm i₀ j) : ℝ) * Real.log 2 ≤
        Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) := by
      have := Real.log_le_log (by positivity) h2le
      simpa [Real.log_pow] using this
    exact le_trans hkl (hshift_le j)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have h2le : ((2 ^ C.k (shiftIdx C.hm i₀ 1) : ℕ) : ℝ) ≤ (C.u (shiftIdx C.hm i₀ 1) : ℝ) := by
      exact_mod_cast three_pow_two_le_u hb C (shiftIdx C.hm i₀ 1)
    have hkl : (C.k (shiftIdx C.hm i₀ 1) : ℝ) * Real.log 2 ≤
        Real.log (C.u (shiftIdx C.hm i₀ 1) : ℝ) := by
      have := Real.log_le_log (by positivity) h2le
      simpa [Real.log_pow] using this
    have hshift1 : shiftIdx C.hm i₀ 1 = nextIdx C.hm i₀ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
    have hlt := three_log_u_next_lt hb C i₀
    rw [← hshift1] at hlt
    simpa [pow_one] using lt_of_le_of_lt hkl hlt

/-- Strict product monotonicity on `ℕ` for nonempty `Finset`. -/
private theorem finset_prod_lt_prod_nat_local {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℕ} (hne : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hs_lt := ih hs (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := le_of_lt hs_lt
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (f a) hprod_le)
        (Nat.mul_lt_mul_of_pos_right ha_lt (lt_of_le_of_lt (Nat.zero_le _) hs_lt))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using ha_lt

/-- Exact product inequality and one-sided linear-form bound for `3x + 1` (`b = +1`):
`3^K < 2^S`, `2^S * (t i₀)^m < 3^K * (t i₀ + 1)^m`, and
`0 < S * log 2 - K * log 3 < m / (u i₀ - 1)`. -/
theorem three_plus_product_and_linear_form {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    3 ^ C.K < 2 ^ C.S ∧
    2 ^ C.S * (C.t i₀) ^ m < 3 ^ C.K * (C.t i₀ + 1) ^ m ∧
    0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ∧
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  have hu_eq : ∀ i, C.u i = C.t i + 1 := fun i => by have := three_u_cast (Or.inl rfl) C i; omega
  have hblkN : ∀ i, 2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) + 1) = 3 ^ C.k i * (C.t i + 1) := by
    intro i
    have h := three_block_equation (Or.inl rfl) C i
    rw [hu_eq i] at h; exact_mod_cast h
  have hprod_eq : ∏ i : Fin m, (2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) + 1)) =
      ∏ i : Fin m, (3 ^ C.k i * (C.t i + 1)) :=
    Finset.prod_congr rfl (fun i _ => hblkN i)
  have hprod_t_eq : ∏ i : Fin m, C.t (nextIdx C.hm i) = ∏ i : Fin m, C.t i :=
    Fintype.prod_bijective _ (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  have hprod_u_eq : ∏ i : Fin m, (C.t (nextIdx C.hm i) + 1) = ∏ i : Fin m, (C.t i + 1) :=
    Fintype.prod_bijective _ (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  have hpow2S : ∏ i : Fin m, 2 ^ (C.k i + C.l i) = 2 ^ C.S := by
    rw [Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
  have hpow3K : ∏ i : Fin m, 3 ^ C.k i = 3 ^ C.K := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  -- 1. 3^K < 2^S
  have h3lt2 : 3 ^ C.K < 2 ^ C.S := by
    have hlt_prod : ∏ i : Fin m, (2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) + 1)) <
        ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (C.t (nextIdx C.hm i) + 1)) := by
      refine finset_prod_lt_prod_nat_local hne (fun i _ => ?_)
      have h2l : 2 ≤ 2 ^ C.l i := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ C.l i := Nat.pow_le_pow_right (by decide) (C.hl_pos i)
      rw [pow_add, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (Nat.two_pow_pos _)
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow3K, hpow2S, hprod_u_eq] at hlt_prod
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  -- 2. 2^S * (t i₀)^m < 3^K * (t i₀ + 1)^m
  have hprod_ineq : 2 ^ C.S * (C.t i₀) ^ m < 3 ^ C.K * (C.t i₀ + 1) ^ m := by
    have hlt_prod : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * C.t (nextIdx C.hm i)) <
        ∏ i : Fin m, (2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) + 1)) := by
      refine finset_prod_lt_prod_nat_local hne (fun i _ => ?_)
      rw [pow_add, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow2S, hpow3K, hprod_t_eq] at hlt_prod
    have hmono : (∏ i : Fin m, (C.t i + 1)) * (C.t i₀) ^ m ≤
        (∏ i : Fin m, C.t i) * (C.t i₀ + 1) ^ m := by
      have h1 : (C.t i₀) ^ m = ∏ _i : Fin m, C.t i₀ := by simp
      have h2 : (C.t i₀ + 1) ^ m = ∏ _i : Fin m, (C.t i₀ + 1) := by simp
      rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => ?_)
      have := hmin i; nlinarith
    have hpos_t0 : 0 < (C.t i₀) ^ m := Nat.pow_pos (C.ht_pos i₀)
    have hchain : (2 ^ C.S * (C.t i₀) ^ m) * (∏ i : Fin m, C.t i) <
        (3 ^ C.K * (C.t i₀ + 1) ^ m) * (∏ i : Fin m, C.t i) := by
      calc (2 ^ C.S * (C.t i₀) ^ m) * (∏ i : Fin m, C.t i)
          = (2 ^ C.S * (∏ i : Fin m, C.t i)) * (C.t i₀) ^ m := by ring
        _ < (3 ^ C.K * (∏ i : Fin m, (C.t i + 1))) * (C.t i₀) ^ m :=
            Nat.mul_lt_mul_of_pos_right hlt_prod hpos_t0
        _ = 3 ^ C.K * ((∏ i : Fin m, (C.t i + 1)) * (C.t i₀) ^ m) := by ring
        _ ≤ 3 ^ C.K * ((∏ i : Fin m, C.t i) * (C.t i₀ + 1) ^ m) := Nat.mul_le_mul_left _ hmono
        _ = (3 ^ C.K * (C.t i₀ + 1) ^ m) * (∏ i : Fin m, C.t i) := by ring
    exact Nat.lt_of_mul_lt_mul_right hchain
  -- 3 & 4. Linear form bounds
  have hlog_pos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2
    have hl := Real.log_lt_log (by positivity) hR
    push_cast at hl
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  have hlog_ub : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have ht0_pos : (0 : ℝ) < (C.t i₀ : ℝ) := Nat.cast_pos.mpr (C.ht_pos i₀)
    have hR : ((2 ^ C.S * (C.t i₀) ^ m : ℕ) : ℝ) < ((3 ^ C.K * (C.t i₀ + 1) ^ m : ℕ) : ℝ) := by
      exact_mod_cast hprod_ineq
    have hl := Real.log_lt_log (by push_cast; positivity) hR
    push_cast at hl
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
    have hdiv_log : Real.log ((C.t i₀ : ℝ) + 1) - Real.log (C.t i₀ : ℝ) ≤ 1 / (C.t i₀ : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt ht0_pos)]
      have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (C.t i₀ : ℝ) + 1) ht0_pos)
      have heq : ((C.t i₀ : ℝ) + 1) / (C.t i₀ : ℝ) - 1 = 1 / (C.t i₀ : ℝ) := by
        field_simp [ne_of_gt ht0_pos]; ring
      linarith
    have hu_sub : (C.u i₀ : ℝ) - 1 = (C.t i₀ : ℝ) := by
      have : (C.u i₀ : ℝ) = (C.t i₀ : ℝ) + 1 := by exact_mod_cast hu_eq i₀
      linarith
    rw [hu_sub]
    have hmul : (m : ℝ) * (Real.log ((C.t i₀ : ℝ) + 1) - Real.log (C.t i₀ : ℝ)) ≤
        (m : ℝ) / (C.t i₀ : ℝ) := by
      calc (m : ℝ) * (Real.log ((C.t i₀ : ℝ) + 1) - Real.log (C.t i₀ : ℝ))
          ≤ (m : ℝ) * (1 / (C.t i₀ : ℝ)) := mul_le_mul_of_nonneg_left hdiv_log (Nat.cast_nonneg _)
        _ = (m : ℝ) / (C.t i₀ : ℝ) := by ring
    linarith
  exact ⟨h3lt2, hprod_ineq, hlog_pos, hlog_ub⟩

/-- Exact product inequality and one-sided linear-form bound for `3x - 1` (`b = -1`):
`2^S < 3^K`, `3^K * (t i₀ - 1)^m < 2^S * (t i₀)^m`, and
`0 < K * log 3 - S * log 2 < m / u i₀`. -/
theorem three_minus_product_and_linear_form {m : ℕ} (C : AxbMCycle 3 (-1) m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    2 ^ C.S < 3 ^ C.K ∧
    3 ^ C.K * (C.t i₀ - 1) ^ m < 2 ^ C.S * (C.t i₀) ^ m ∧
    0 < (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 ∧
    (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ) := by
  have ht3 : ∀ i, 3 ≤ C.t i := three_minus_t_ge_three C
  have hu_eq : ∀ i, C.u i = C.t i - 1 := fun i => by
    have h := three_u_cast (Or.inr rfl) C i; have := ht3 i; omega
  have hblkN : ∀ i, 2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) - 1) = 3 ^ C.k i * (C.t i - 1) := by
    intro i
    have h := three_block_equation (Or.inr rfl) C i
    have h1 : 1 ≤ 2 ^ C.l i * C.t (nextIdx C.hm i) := by
      have := Nat.two_pow_pos (C.l i); have := C.ht_pos (nextIdx C.hm i); nlinarith
    have h2 : 1 ≤ C.t i := C.ht_pos i
    rw [hu_eq i] at h
    zify [h1, h2] at h ⊢
    linarith [h]
  have hprod_eq : ∏ i : Fin m, (2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) - 1)) =
      ∏ i : Fin m, (3 ^ C.k i * (C.t i - 1)) :=
    Finset.prod_congr rfl (fun i _ => hblkN i)
  have hprod_t_eq : ∏ i : Fin m, C.t (nextIdx C.hm i) = ∏ i : Fin m, C.t i :=
    Fintype.prod_bijective _ (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  have hprod_u_eq : ∏ i : Fin m, (C.t (nextIdx C.hm i) - 1) = ∏ i : Fin m, (C.t i - 1) :=
    Fintype.prod_bijective _ (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  have hpow2S : ∏ i : Fin m, 2 ^ (C.k i + C.l i) = 2 ^ C.S := by
    rw [Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
  have hpow3K : ∏ i : Fin m, 3 ^ C.k i = 3 ^ C.K := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  -- 1. 2^S < 3^K
  have h2lt3 : 2 ^ C.S < 3 ^ C.K := by
    have hlt_prod : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (C.t (nextIdx C.hm i) - 1)) <
        ∏ i : Fin m, (2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) - 1)) := by
      refine finset_prod_lt_prod_nat_local hne (fun i _ => ?_)
      have h2l : 2 ≤ 2 ^ C.l i := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ C.l i := Nat.pow_le_pow_right (by decide) (C.hl_pos i)
      have ht' := ht3 (nextIdx C.hm i)
      rw [pow_add, mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hle1 : 2 ^ C.l i ≤ 2 ^ C.l i * C.t (nextIdx C.hm i) := by nlinarith
      have hle2 : 1 ≤ 2 ^ C.l i * C.t (nextIdx C.hm i) := by nlinarith
      zify [hle1, hle2]
      linarith
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow2S, hpow3K, hprod_u_eq] at hlt_prod
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  -- 2. 3^K * (t i₀ - 1)^m < 2^S * (t i₀)^m
  have hprod_ineq : 3 ^ C.K * (C.t i₀ - 1) ^ m < 2 ^ C.S * (C.t i₀) ^ m := by
    have hlt_prod : ∏ i : Fin m, (2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) - 1)) <
        ∏ i : Fin m, (2 ^ (C.k i + C.l i) * C.t (nextIdx C.hm i)) := by
      refine finset_prod_lt_prod_nat_local hne (fun i _ => ?_)
      have h1 : 1 ≤ 2 ^ C.l i * C.t (nextIdx C.hm i) := by
        have := Nat.two_pow_pos (C.l i); have := C.ht_pos (nextIdx C.hm i); nlinarith
      rw [pow_add, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow3K, hpow2S, hprod_t_eq] at hlt_prod
    have hmono : (∏ i : Fin m, C.t i) * (C.t i₀ - 1) ^ m ≤
        (∏ i : Fin m, (C.t i - 1)) * (C.t i₀) ^ m := by
      have h1 : (C.t i₀ - 1) ^ m = ∏ _i : Fin m, (C.t i₀ - 1) := by simp
      have h2 : (C.t i₀) ^ m = ∏ _i : Fin m, C.t i₀ := by simp
      rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => ?_)
      have hle := hmin i; have h3i := ht3 i; have h30 := ht3 i₀
      zify [show 1 ≤ C.t i₀ by omega, show 1 ≤ C.t i by omega]
      nlinarith
    have hpos_t0m : 0 < (C.t i₀ - 1) ^ m := Nat.pow_pos (by have := ht3 i₀; omega)
    have hchain : (3 ^ C.K * (C.t i₀ - 1) ^ m) * (∏ i : Fin m, (C.t i - 1)) <
        (2 ^ C.S * (C.t i₀) ^ m) * (∏ i : Fin m, (C.t i - 1)) := by
      calc (3 ^ C.K * (C.t i₀ - 1) ^ m) * (∏ i : Fin m, (C.t i - 1))
          = (3 ^ C.K * (∏ i : Fin m, (C.t i - 1))) * (C.t i₀ - 1) ^ m := by ring
        _ < (2 ^ C.S * (∏ i : Fin m, C.t i)) * (C.t i₀ - 1) ^ m :=
            Nat.mul_lt_mul_of_pos_right hlt_prod hpos_t0m
        _ = 2 ^ C.S * ((∏ i : Fin m, C.t i) * (C.t i₀ - 1) ^ m) := by ring
        _ ≤ 2 ^ C.S * ((∏ i : Fin m, (C.t i - 1)) * (C.t i₀) ^ m) := Nat.mul_le_mul_left _ hmono
        _ = (2 ^ C.S * (C.t i₀) ^ m) * (∏ i : Fin m, (C.t i - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hchain
  -- 3 & 4. Linear form bounds
  have hlog_pos : 0 < (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 := by
    have hR : ((2 ^ C.S : ℕ) : ℝ) < ((3 ^ C.K : ℕ) : ℝ) := by exact_mod_cast h2lt3
    have hl := Real.log_lt_log (by positivity) hR
    push_cast at hl
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  have hlog_ub : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ) := by
    have ht03 := ht3 i₀
    have hu0_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by rw [hu_eq i₀]; exact Nat.cast_pos.mpr (by omega)
    have ht0_eq : (C.t i₀ : ℝ) = (C.u i₀ : ℝ) + 1 := by
      have : C.t i₀ = C.u i₀ + 1 := by rw [hu_eq i₀]; omega
      exact_mod_cast this
    have hR : ((3 ^ C.K * (C.u i₀) ^ m : ℕ) : ℝ) < ((2 ^ C.S * (C.t i₀) ^ m : ℕ) : ℝ) := by
      rw [hu_eq i₀]; exact_mod_cast hprod_ineq
    have hl := Real.log_lt_log (by push_cast; positivity) hR
    push_cast at hl
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
    have hdiv_log : Real.log (C.t i₀ : ℝ) - Real.log (C.u i₀ : ℝ) ≤ 1 / (C.u i₀ : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hu0_pos), ht0_eq]
      have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (C.u i₀ : ℝ) + 1) hu0_pos)
      have heq : ((C.u i₀ : ℝ) + 1) / (C.u i₀ : ℝ) - 1 = 1 / (C.u i₀ : ℝ) := by
        field_simp [ne_of_gt hu0_pos]; ring
      linarith
    have hmul : (m : ℝ) * (Real.log (C.t i₀ : ℝ) - Real.log (C.u i₀ : ℝ)) ≤
        (m : ℝ) / (C.u i₀ : ℝ) := by
      calc (m : ℝ) * (Real.log (C.t i₀ : ℝ) - Real.log (C.u i₀ : ℝ))
          ≤ (m : ℝ) * (1 / (C.u i₀ : ℝ)) := mul_le_mul_of_nonneg_left hdiv_log (Nat.cast_nonneg _)
        _ = (m : ℝ) / (C.u i₀ : ℝ) := by ring
    linarith
  exact ⟨h2lt3, hprod_ineq, hlog_pos, hlog_ub⟩

theorem three_abs_linear_form_lt {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3| < (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  rcases hb with rfl | rfl
  · obtain ⟨_, _, hpos, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
    rw [abs_of_pos hpos]; exact hub
  · obtain ⟨_, _, hpos, hub⟩ := three_minus_product_and_linear_form C i₀ hmin
    rw [abs_sub_comm, abs_of_pos hpos]
    have hu2 : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast three_u_ge_two (Or.inr rfl) C i₀
    have hlt : (m : ℝ) / (C.u i₀ : ℝ) ≤ (m : ℝ) / ((C.u i₀ : ℝ) - 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
    linarith

/-- Monotonicity along odd iterates for `3x ± 1`: `C.t i₀ ≤ cycleOddSeq C i₀ r` for all `r`. -/
theorem three_cycleOddSeq_ge_min {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r := by
  intro r
  unfold cycleOddSeq
  set i := (cycleOddState C i₀ r).1
  set j := (cycleOddState C i₀ r).2
  have hj : j < C.k i := cycleOddState_lt C i₀ r
  have hmono : ∀ d ≤ C.k i, C.t i ≤ compIterPM 3 b d (C.t i) := by
    intro d hd
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      have hodd := C.hodd i d (by omega)
      have hstep := compStepPM_odd_int (q := 3) (by decide) hodd hb
      have hge1 : 1 ≤ compIterPM 3 b d (C.t i) := le_trans (C.ht_pos i) (ih (by omega))
      rw [compIterPM_succ]
      have hx1 : (1 : ℤ) ≤ (compIterPM 3 b d (C.t i) : ℤ) := by exact_mod_cast hge1
      have hincZ : (compIterPM 3 b d (C.t i) : ℤ) ≤
          (compStepPM 3 b (compIterPM 3 b d (C.t i)) : ℤ) := by
        rcases hb with rfl | rfl <;> omega
      have hinc : compIterPM 3 b d (C.t i) ≤ compStepPM 3 b (compIterPM 3 b d (C.t i)) := by
        exact_mod_cast hincZ
      exact le_trans (ih (by omega)) hinc
  exact le_trans (hmin i) (hmono j (le_of_lt hj))

/-- **Side-Split Unimodular Farey Elimination for `3x ± 1`** (exact companion to `side_split_farey_elim`). -/
theorem three_side_split_farey_elim {m : ℕ} {b : ℤ}
    (hb : b = 1 ∨ b = -1) (hm2 : 2 ≤ m)
    (C : AxbMCycle 3 b m) {D : ℝ} (hD_pos : 0 < D)
    (hD_ub : (∑ j ∈ Finset.range m, (Real.log 3 / Real.log 2) ^ j) < D)
    {lo pL qL pR qR tL tR pNon qNon pLe qLe pRe qRe : ℕ}
    (hqL_pos : 1 ≤ qL) (hqR_pos : 1 ≤ qR)
    (hunimod : pR * qL = pL * qR + 1)
    (hK_lo : lo ≤ C.K) (hK_hi : C.K ≤ qL + qR - 1)
    (hgapL_pos : 0 < (qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2)
    (hgapR_pos : 0 < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3)
    (htL : 1 ≤ tL) (htL_lo : (tL - 1) * qL < lo)
    (htR : 1 ≤ tR) (htR_lo : (tR - 1) * qR < lo)
    (hqNon : 1 ≤ qNon)
    (hpNon_exp : (pNon : ℝ) * D ≤ (qNon : ℝ) * (lo : ℝ))
    (hnon_cert : (1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2) ^ qNon ≤ (2 : ℝ) ^ pNon)
    (hqLe : 1 ≤ qLe)
    (hpLe_exp : (pLe : ℝ) * D ≤ (qLe : ℝ) * ((tL * qL : ℕ) : ℝ))
    (hL_cert : ((m : ℝ) / ((tL : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2))) ^ qLe ≤
      (2 : ℝ) ^ pLe)
    (hqRe : 1 ≤ qRe)
    (hpRe_exp : (pRe : ℝ) * D ≤ (qRe : ℝ) * ((tR * qR : ℕ) : ℝ))
    (hR_cert : (1 + (m : ℝ) / ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3))) ^ qRe ≤
      (2 : ℝ) ^ pRe) :
    False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 : 2 ≤ C.u i₀ := three_u_ge_two hb C i₀
  have hu_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by positivity
  have hu_log_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog : (C.K : ℝ) * Real.log 2 < D * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb hm2 C i₀)
      (mul_lt_mul_of_pos_right hD_ub hu_log_pos)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_abs := three_abs_linear_form_lt hb C i₀ hmin
  have pow_cancel : ∀ (M : ℝ) (p q : ℕ), 0 ≤ M → 1 ≤ q → M ^ q ≤ (2 : ℝ) ^ p →
      (2 : ℝ) ^ p < (C.u i₀ : ℝ) ^ q → M < (C.u i₀ : ℝ) := by
    intro M p q hM hq h1 h2
    have hlt : M ^ q < (C.u i₀ : ℝ) ^ q := lt_of_le_of_lt h1 h2
    by_contra hge
    have hle : (C.u i₀ : ℝ) ≤ M := not_lt.mp hge
    have : (C.u i₀ : ℝ) ^ q ≤ M ^ q := pow_le_pow_left₀ (le_of_lt hu_pos) hle q
    linarith
  by_cases hltL : C.S * qL < C.K * pL
  · have hdiff1 : (1 : ℝ) ≤ (C.K : ℝ) * (pL : ℝ) - (C.S : ℝ) * (qL : ℝ) := by
      have : C.S * qL + 1 ≤ C.K * pL := by omega
      have hR : ((C.S * qL + 1 : ℕ) : ℝ) ≤ ((C.K * pL : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    have hqL_R : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL_pos
    have hqL_lf : Real.log 2 < (qL : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) := by
      have hid : (qL : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) =
          ((C.K : ℝ) * (pL : ℝ) - (C.S : ℝ) * (qL : ℝ)) * Real.log 2 +
          (C.K : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) := by ring
      rw [hid]
      have h1 : Real.log 2 ≤ ((C.K : ℝ) * (pL : ℝ) - (C.S : ℝ) * (qL : ℝ)) * Real.log 2 := by nlinarith
      have h2 : 0 < (C.K : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) :=
        mul_pos (by exact_mod_cast C.K_pos) hgapL_pos
      linarith
    have hlf_gt : Real.log 2 / (max qL qR : ℝ) < |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3| := by
      have hmax_ge : (qL : ℝ) ≤ (max qL qR : ℝ) := by exact_mod_cast le_max_left qL qR
      have h1 := div_le_div_of_nonneg_left (le_of_lt hlog2_pos) hqL_R hmax_ge
      have h2 : Real.log 2 / (qL : ℝ) < (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hqL_R).mpr (by linarith)
      have h3 : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 ≤
          |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hu_gt : 1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) :=
      pow_cancel _ pNon qNon (by positivity) hqNon hnon_cert
        (pow_two_lt_u_pow_of_K_log hD_pos hu2 hqNon hKlog
          (le_trans hpNon_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_lo) (Nat.cast_nonneg _))))
    have hmax_pos : (0 : ℝ) < (max qL qR : ℝ) := by
      have : 1 ≤ max qL qR := le_trans hqL_pos (le_max_left _ _)
      exact_mod_cast this
    have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
      linarith
    have hcontr : (m : ℝ) / ((C.u i₀ : ℝ) - 1) < Real.log 2 / (max qL qR : ℝ) := by
      rw [div_lt_div_iff₀ hu1_pos hmax_pos]
      have h1 : (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) - 1 := by linarith
      exact (div_lt_iff₀ hlog2_pos).mp h1 |>.trans_eq (by ring)
    linarith
  · by_cases hgtR : C.K * pR < C.S * qR
    · have hdiff1 : (1 : ℝ) ≤ (C.S : ℝ) * (qR : ℝ) - (C.K : ℝ) * (pR : ℝ) := by
        have : C.K * pR + 1 ≤ C.S * qR := by omega
        have hR : ((C.K * pR + 1 : ℕ) : ℝ) ≤ ((C.S * qR : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have hqR_R : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR_pos
      have hqR_lf : Real.log 2 < (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by
        have hid : (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) =
            ((C.S : ℝ) * (qR : ℝ) - (C.K : ℝ) * (pR : ℝ)) * Real.log 2 +
            (C.K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) := by ring
        rw [hid]
        have h1 : Real.log 2 ≤ ((C.S : ℝ) * (qR : ℝ) - (C.K : ℝ) * (pR : ℝ)) * Real.log 2 := by nlinarith
        have h2 : 0 < (C.K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) :=
          mul_pos (by exact_mod_cast C.K_pos) hgapR_pos
        linarith
      have hlf_gt : Real.log 2 / (max qL qR : ℝ) < |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3| := by
        have hmax_ge : (qR : ℝ) ≤ (max qL qR : ℝ) := by exact_mod_cast le_max_right qL qR
        have h1 := div_le_div_of_nonneg_left (le_of_lt hlog2_pos) hqR_R hmax_ge
        have h2 : Real.log 2 / (qR : ℝ) < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
          (div_lt_iff₀ hqR_R).mpr (by linarith)
        have h3 : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
            |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3| := le_abs_self _
        linarith
      have hu_gt : 1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) :=
        pow_cancel _ pNon qNon (by positivity) hqNon hnon_cert
          (pow_two_lt_u_pow_of_K_log hD_pos hu2 hqNon hKlog
            (le_trans hpNon_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_lo) (Nat.cast_nonneg _))))
      have hmax_pos : (0 : ℝ) < (max qL qR : ℝ) := by
        have : 1 ≤ max qL qR := le_trans hqL_pos (le_max_left _ _)
        exact_mod_cast this
      have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
        linarith
      have hcontr : (m : ℝ) / ((C.u i₀ : ℝ) - 1) < Real.log 2 / (max qL qR : ℝ) := by
        rw [div_lt_div_iff₀ hu1_pos hmax_pos]
        have h1 : (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) - 1 := by linarith
        exact (div_lt_iff₀ hlog2_pos).mp h1 |>.trans_eq (by ring)
      linarith
    · -- Inside [pL/qL, pR/qR]: unimodularity forces endpoint S*qL = K*pL OR S*qR = K*pR!
      have hgeL : C.K * pL ≤ C.S * qL := by omega
      have hleR : C.S * qR ≤ C.K * pR := by omega
      have hsum_id : (C.S * qL - C.K * pL) * qR + (C.K * pR - C.S * qR) * qL = C.K := by
        zify [hgeL, hleR]
        have hunimZ : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast hunimod
        calc ((C.S : ℤ) * qL - C.K * pL) * qR + (C.K * pR - C.S * qR) * qL
            = (C.K : ℤ) * ((pR : ℤ) * qL - pL * qR) := by ring
          _ = (C.K : ℤ) * 1 := by rw [hunimZ]; ring
          _ = (C.K : ℤ) := by ring
      have hend : C.S * qL = C.K * pL ∨ C.S * qR = C.K * pR := by
        by_contra hboth
        have h1 : 1 ≤ C.S * qL - C.K * pL := by omega
        have h2 : 1 ≤ C.K * pR - C.S * qR := by omega
        have h1' : qR ≤ (C.S * qL - C.K * pL) * qR := Nat.le_mul_of_pos_left qR h1
        have h2' : qL ≤ (C.K * pR - C.S * qR) * qL := Nat.le_mul_of_pos_left qL h2
        omega
      rcases hend with heqL | heqR
      · -- Left endpoint S/K = pL/qL < log_2 3 ⇒ b = -1!
        have hK_pos : 0 < C.K := C.K_pos
        have hSlog_lt : (C.S : ℝ) * Real.log 2 < (C.K : ℝ) * Real.log 3 := by
          have hmul : (qL : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) =
              (C.K : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) := by
            have hR : (C.S : ℝ) * (qL : ℝ) = (C.K : ℝ) * (pL : ℝ) := by exact_mod_cast heqL
            calc (qL : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2)
                = (C.K : ℝ) * (qL : ℝ) * Real.log 3 - ((C.S : ℝ) * (qL : ℝ)) * Real.log 2 := by ring
              _ = (C.K : ℝ) * (qL : ℝ) * Real.log 3 - ((C.K : ℝ) * (pL : ℝ)) * Real.log 2 := by rw [hR]
              _ = (C.K : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) := by ring
          have hpos : 0 < (qL : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) := by
            rw [hmul]; exact mul_pos (by exact_mod_cast hK_pos) hgapL_pos
          have hqL_posR : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL_pos
          exact sub_pos.mp (pos_of_mul_pos_right hpos (le_of_lt hqL_posR))
        rcases hb with rfl | rfl
        · obtain ⟨_, _, hpos, _⟩ := three_plus_product_and_linear_form C i₀ hmin
          exact lt_asymm hSlog_lt (sub_pos.mp hpos)
        · obtain ⟨_, _, _, hub⟩ := three_minus_product_and_linear_form C i₀ hmin
          have hcopL : Nat.Coprime pL qL := by
            refine Nat.coprime_of_dvd (fun p hp hp1 hp2 => ?_)
            have h1 : p ∣ pR * qL := dvd_mul_of_dvd_right hp2 pR
            have h2 : p ∣ pL * qR := dvd_mul_of_dvd_left hp1 qR
            have h3 : p ∣ 1 := by
              have hsub : pR * qL - pL * qR = 1 := by omega
              rw [← hsub]; exact Nat.dvd_sub h1 h2
            exact hp.not_dvd_one h3
          have hqL_dvd : qL ∣ C.K := hcopL.symm.dvd_of_dvd_mul_right ⟨C.S, by rw [← heqL, mul_comm]⟩
          rcases hqL_dvd with ⟨t, ht_eq⟩
          have ht_ge : tL ≤ t := by
            by_contra hlt
            have htle : t ≤ tL - 1 := by omega
            have hmul : t * qL ≤ (tL - 1) * qL := Nat.mul_le_mul_right qL htle
            have hKeq : C.K = t * qL := by rw [ht_eq, mul_comm]
            omega
          have hK_ge_tq : tL * qL ≤ C.K := by
            rw [ht_eq, mul_comm qL t]; exact Nat.mul_le_mul_right qL ht_ge
          have hlf_ge : (tL : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) ≤
              (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 := by
            have hS_eq : C.S = t * pL := by
              have : C.S * qL = (t * pL) * qL := by rw [heqL, ht_eq]; ring
              exact Nat.eq_of_mul_eq_mul_right hqL_pos this
            have heq : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 =
                (t : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) := by
              rw [ht_eq, hS_eq]; push_cast; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht_ge) (le_of_lt hgapL_pos)
          have hu_gt : (m : ℝ) / ((tL : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2)) <
              (C.u i₀ : ℝ) :=
            pow_cancel _ pLe qLe (by positivity) hqLe hL_cert
              (pow_two_lt_u_pow_of_K_log hD_pos hu2 hqLe hKlog
                (le_trans hpLe_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_ge_tq) (Nat.cast_nonneg _))))
          have hden_pos : 0 < (tL : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) :=
            mul_pos (by exact_mod_cast htL) hgapL_pos
          have hcontr : (m : ℝ) / (C.u i₀ : ℝ) <
              (tL : ℝ) * ((qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) := by
            rw [div_lt_iff₀ hu_pos]
            exact (div_lt_iff₀ hden_pos).mp hu_gt |>.trans_eq (by ring)
          exact lt_asymm (lt_of_lt_of_le hcontr hlf_ge) hub
      · -- Right endpoint S/K = pR/qR > log_2 3 ⇒ b = +1!
        have hK_pos : 0 < C.K := C.K_pos
        have hSlog_gt : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
          have hmul : (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) =
              (C.K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) := by
            have hR : (C.S : ℝ) * (qR : ℝ) = (C.K : ℝ) * (pR : ℝ) := by exact_mod_cast heqR
            calc (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3)
                = ((C.S : ℝ) * (qR : ℝ)) * Real.log 2 - (C.K : ℝ) * (qR : ℝ) * Real.log 3 := by ring
              _ = ((C.K : ℝ) * (pR : ℝ)) * Real.log 2 - (C.K : ℝ) * (qR : ℝ) * Real.log 3 := by rw [hR]
              _ = (C.K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) := by ring
          have hpos : 0 < (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by
            rw [hmul]; exact mul_pos (by exact_mod_cast hK_pos) hgapR_pos
          have hqR_posR : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR_pos
          exact sub_pos.mp (pos_of_mul_pos_right hpos (le_of_lt hqR_posR))
        rcases hb with rfl | rfl
        · obtain ⟨_, _, _, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
          have hcopR : Nat.Coprime pR qR := by
            refine Nat.coprime_of_dvd (fun p hp hp1 hp2 => ?_)
            have h1 : p ∣ pR * qL := dvd_mul_of_dvd_left hp1 qL
            have h2 : p ∣ pL * qR := dvd_mul_of_dvd_right hp2 pL
            have h3 : p ∣ 1 := by
              have hsub : pR * qL - pL * qR = 1 := by omega
              rw [← hsub]; exact Nat.dvd_sub h1 h2
            exact hp.not_dvd_one h3
          have hqR_dvd : qR ∣ C.K := hcopR.symm.dvd_of_dvd_mul_right ⟨C.S, by rw [← heqR, mul_comm]⟩
          rcases hqR_dvd with ⟨t, ht_eq⟩
          have ht_ge : tR ≤ t := by
            by_contra hlt
            have htle : t ≤ tR - 1 := by omega
            have hmul : t * qR ≤ (tR - 1) * qR := Nat.mul_le_mul_right qR htle
            have hKeq : C.K = t * qR := by rw [ht_eq, mul_comm]
            omega
          have hK_ge_tq : tR * qR ≤ C.K := by
            rw [ht_eq, mul_comm qR t]; exact Nat.mul_le_mul_right qR ht_ge
          have hlf_ge : (tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) ≤
              (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 := by
            have hS_eq : C.S = t * pR := by
              have : C.S * qR = (t * pR) * qR := by rw [heqR, ht_eq]; ring
              exact Nat.eq_of_mul_eq_mul_right hqR_pos this
            have heq : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 =
                (t : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) := by
              rw [ht_eq, hS_eq]; push_cast; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht_ge) (le_of_lt hgapR_pos)
          have hu_gt : 1 + (m : ℝ) / ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3)) <
              (C.u i₀ : ℝ) :=
            pow_cancel _ pRe qRe (by positivity) hqRe hR_cert
              (pow_two_lt_u_pow_of_K_log hD_pos hu2 hqRe hKlog
                (le_trans hpRe_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_ge_tq) (Nat.cast_nonneg _))))
          have hden_pos : 0 < (tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) :=
            mul_pos (by exact_mod_cast htR) hgapR_pos
          have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
            have h2R : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
            exact sub_pos.mpr (lt_of_lt_of_le one_lt_two h2R)
          have hcontr : (m : ℝ) / ((C.u i₀ : ℝ) - 1) <
              (tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) := by
            rw [div_lt_iff₀ hu1_pos]
            have h1 : (m : ℝ) / ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3)) <
                (C.u i₀ : ℝ) - 1 := lt_sub_iff_add_lt'.mpr hu_gt
            exact (div_lt_iff₀ hden_pos).mp h1 |>.trans_eq (by ring)
          exact lt_asymm (lt_of_lt_of_le hcontr hlf_ge) hub
        · obtain ⟨_, _, hpos, _⟩ := three_minus_product_and_linear_form C i₀ hmin
          exact lt_asymm hSlog_gt (sub_pos.mp hpos)

/-! ### `K_max` Cutoffs via Committed `RhinLog23` (`m = 2, 3, 4`) -/

private theorem rhin_exp_bound {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    Real.exp (-(13 * Real.log 10)) / (C.K : ℝ) ^ (133 / 10 : ℝ) ≤
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  have hS_pos : 1 ≤ C.S := by unfold AxbMCycle.S; have := C.K_pos; omega
  have hlf := rhin_linear_form_log2_log3 C.K C.S C.K_pos hS_pos
  have hgap := three_abs_linear_form_lt hb C i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-13 : ℤ) = Real.exp (-(13 * Real.log 10)) := by
    rw [zpow_neg, show (13 : ℤ) = ((13 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (13 : ℝ) * Real.log 10 = ((13 : ℕ) : ℝ) * Real.log 10 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
  rw [div_eq_mul_inv, ← Real.rpow_neg hK_nn, ← h10_exp]
  exact le_trans hlf (le_of_lt hgap)

/-- Standalone ZERO-`N_0` `K ≤ 433` cutoff for `3x ± 1` `2`-cycles via `RhinLog23`. -/
theorem three_x_two_cycle_K_le_433 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 2) : C.K ≤ 433 := by
  by_contra hgt
  have hK : 434 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_ext).1
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := three_u_ge_two hb C i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((258497 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb (by omega) C i₀)
      (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (434 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (three_u_ge_two hb C i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := rhin_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, _, h5hi, h7lo, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5hi h7lo
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(434) via R = 2^14 * 5^5 / 7^6 = 51200000 / 117649
  have hlog434 : Real.log 434 ≤
      14 * Real.log 2 + 5 * Real.log 5 - 6 * Real.log 7 + ((434 : ℝ) * 117649 / 51200000 - 1) := by
    have harg : (434 : ℝ) = ((2 : ℝ) ^ 14 * (5 : ℝ) ^ 5 / (7 : ℝ) ^ 6) *
        ((434 : ℝ) * 117649 / 51200000) := by norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (434 : ℝ) * 117649 / 51200000)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (2 : ℝ)) ≤ Real.log 5 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 2) (u := C.u i₀)
    (A := 13 * Real.log 10) (B := 133 / 10) (D := (258497 : ℝ) / 100000)
    (K₀ := 434) (logCm := Real.log 5 - Real.log 2)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (434 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- Standalone ZERO-`N_0` `K ≤ 937` cutoff for `3x ± 1` `3`-cycles via `RhinLog23`. -/
theorem three_x_three_cycle_K_le_937 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 3) : C.K ≤ 937 := by
  by_contra hgt
  have hK : 938 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_ext).2.1
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := three_u_ge_two hb C i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((509707 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb (by omega) C i₀)
      (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (938 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (three_u_ge_two hb C i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := rhin_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(938) via R = 5^2 * 7^4 / 2^6 = 60025 / 64
  have hlog938 : Real.log 938 ≤
      -6 * Real.log 2 + 2 * Real.log 5 + 4 * Real.log 7 + ((938 : ℝ) * 64 / 60025 - 1) := by
    have harg : (938 : ℝ) = ((5 : ℝ) ^ 2 * (7 : ℝ) ^ 4 / (2 : ℝ) ^ 6) *
        ((938 : ℝ) * 64 / 60025) := by norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (938 : ℝ) * 64 / 60025)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (3 : ℝ)) ≤ Real.log 7 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 3) (u := C.u i₀)
    (A := 13 * Real.log 10) (B := 133 / 10) (D := (509707 : ℝ) / 100000)
    (K₀ := 938) (logCm := Real.log 7 - Real.log 2)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (938 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- Standalone ZERO-`N_0` `K ≤ 1,793` cutoff for `3x ± 1` `4`-cycles via `RhinLog23`. -/
theorem three_x_four_cycle_K_le_1793 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 4) : C.K ≤ 1793 := by
  by_contra hgt
  have hK : 1794 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_ext).2.2.1
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := three_u_ge_two hb C i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((907867 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb (by omega) C i₀)
      (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (1794 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (three_u_ge_two hb C i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := rhin_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(1794) via R = 2^8 * 7 = 1792
  have hlog1794 : Real.log 1794 ≤
      8 * Real.log 2 + Real.log 7 + ((1794 : ℝ) / 1792 - 1) := by
    have harg : (1794 : ℝ) = ((2 : ℝ) ^ 8 * 7) * ((1794 : ℝ) / 1792) := by norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1794 : ℝ) / 1792)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (4 : ℝ)) ≤ Real.log 5 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 4) (u := C.u i₀)
    (A := 13 * Real.log 10) (B := 133 / 10) (D := (907867 : ℝ) / 100000)
    (K₀ := 1794) (logCm := Real.log 5)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (1794 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-! ### Side-Split Farey Reductions for `3x ± 1` (`m = 2, 3, 4`) -/

/-- Side-split Farey reduction for `3x ± 1` `2`-cycles: `K ≤ 13` (3 brackets `[14..664]`). -/
theorem three_x_two_cycle_K_le_13 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 2) : C.K ≤ 13 := by
  have hKmax := three_x_two_cycle_K_le_433 hb C
  have hD := (geom_sum_bounds_ext).1
  obtain ⟨h2lo, h2hi, _, _, _, _⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hgt
  by_cases h1 : C.K ≤ 16
  · have hgapL : (13551033 : ℝ) / 10 ^ 9 < (12 : ℝ) * Real.log 3 - (19 : ℝ) * Real.log 2 := by linarith
    have hgapR : (52116001 : ℝ) / 10 ^ 9 < (8 : ℝ) * Real.log 2 - (5 : ℝ) * Real.log 3 := by linarith
    exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
      (lo := 14) (pL := 19) (qL := 12) (pR := 8) (qR := 5) (tL := 2) (tR := 3)
      (pNon := 16) (qNon := 3) (pLe := 7) (qLe := 1) (pRe := 4) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 12) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
  · by_cases h2 : C.K ≤ 28
    · have hgapL : (13551033 : ℝ) / 10 ^ 9 < (12 : ℝ) * Real.log 3 - (19 : ℝ) * Real.log 2 := by linarith
      have hgapR : (38564967 : ℝ) / 10 ^ 9 < (27 : ℝ) * Real.log 2 - (17 : ℝ) * Real.log 3 := by linarith
      exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
        (lo := 15) (pL := 19) (qL := 12) (pR := 27) (qR := 17) (tL := 2) (tR := 1)
        (pNon := 17) (qNon := 3) (pLe := 7) (qLe := 1) (pRe := 6) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (farey_non_cert_of_log2 h2lo (M := 17) (by norm_num) (by norm_num))
        (by omega) (by norm_num)
        (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
        (by omega) (by norm_num)
        (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
    · have hgapL : (1065893 : ℝ) / 10 ^ 9 < (359 : ℝ) * Real.log 3 - (569 : ℝ) * Real.log 2 := by linarith
      have hgapR : (1022239 : ℝ) / 10 ^ 9 < (485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3 := by linarith
      exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
        (lo := 27) (pL := 569) (qL := 359) (pR := 485) (qR := 306) (tL := 1) (tR := 1)
        (pNon := 31) (qNon := 3) (pLe := 11) (qLe := 1) (pRe := 11) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (farey_non_cert_of_log2 h2lo (M := 359) (by norm_num) (by norm_num))
        (by omega) (by norm_num)
        (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
        (by omega) (by norm_num)
        (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))

/-- Side-split Farey reduction for `3x ± 1` `3`-cycles: `K ≤ 53` (2 brackets `[54..970]`). -/
theorem three_x_three_cycle_K_le_53 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 3) : C.K ≤ 53 := by
  have hKmax := three_x_three_cycle_K_le_937 hb C
  have hD := (geom_sum_bounds_ext).2.1
  obtain ⟨h2lo, h2hi, _, _, _, _⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hgt
  by_cases h1 : C.K ≤ 93
  · have hgapL : (2088132 : ℝ) / 10 ^ 9 < (53 : ℝ) * Real.log 3 - (84 : ℝ) * Real.log 2 := by linarith
    have hgapR : (11462901 : ℝ) / 10 ^ 9 < (65 : ℝ) * Real.log 2 - (41 : ℝ) * Real.log 3 := by linarith
    exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
      (lo := 54) (pL := 84) (qL := 53) (pR := 65) (qR := 41) (tL := 2) (tR := 2)
      (pNon := 8) (qNon := 1) (pLe := 10) (qLe := 1) (pRe := 8) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 53) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
  · have hgapL : (43654 : ℝ) / 10 ^ 9 < (665 : ℝ) * Real.log 3 - (1054 : ℝ) * Real.log 2 := by linarith
    have hgapR : (1022239 : ℝ) / 10 ^ 9 < (485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3 := by linarith
    exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
      (lo := 59) (pL := 1054) (qL := 665) (pR := 485) (qR := 306) (tL := 1) (tR := 1)
      (pNon := 23) (qNon := 2) (pLe := 17) (qLe := 1) (pRe := 12) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 665) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))

/-- Side-split Farey reduction for `3x ± 1` `4`-cycles: `K ≤ 75` (3 brackets `[76..2,300]`). -/
theorem three_x_four_cycle_K_le_75 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 4) : C.K ≤ 75 := by
  have hKmax := three_x_four_cycle_K_le_1793 hb C
  have hD := (geom_sum_bounds_ext).2.2.1
  obtain ⟨h2lo, h2hi, _, _, _, _⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hgt
  by_cases h1 : C.K ≤ 93
  · have hgapL : (2088132 : ℝ) / 10 ^ 9 < (53 : ℝ) * Real.log 3 - (84 : ℝ) * Real.log 2 := by linarith
    have hgapR : (11462901 : ℝ) / 10 ^ 9 < (65 : ℝ) * Real.log 2 - (41 : ℝ) * Real.log 3 := by linarith
    exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
      (lo := 76) (pL := 84) (qL := 53) (pR := 65) (qR := 41) (tL := 2) (tR := 2)
      (pNon := 25) (qNon := 3) (pLe := 10) (qLe := 1) (pRe := 8) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (farey_non_cert_of_log2 h2lo (M := 53) (by norm_num) (by norm_num))
      (by omega) (by norm_num)
      (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
      (by omega) (by norm_num)
      (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
  · by_cases h2 : C.K ≤ 146
    · have hgapL : (2088132 : ℝ) / 10 ^ 9 < (53 : ℝ) * Real.log 3 - (84 : ℝ) * Real.log 2 := by linarith
      have hgapR : (9374768 : ℝ) / 10 ^ 9 < (149 : ℝ) * Real.log 2 - (94 : ℝ) * Real.log 3 := by linarith
      exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
        (lo := 83) (pL := 84) (qL := 53) (pR := 149) (qR := 94) (tL := 2) (tR := 1)
        (pNon := 73) (qNon := 8) (pLe := 10) (qLe := 1) (pRe := 9) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (farey_non_cert_of_log2 h2lo (M := 94) (by norm_num) (by norm_num))
        (by omega) (by norm_num)
        (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
        (by omega) (by norm_num)
        (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))
    · have hgapL : (43654 : ℝ) / 10 ^ 9 < (665 : ℝ) * Real.log 3 - (1054 : ℝ) * Real.log 2 := by linarith
      have hgapR : (934930 : ℝ) / 10 ^ 9 < (2593 : ℝ) * Real.log 2 - (1636 : ℝ) * Real.log 3 := by linarith
      exact three_side_split_farey_elim hb (by omega) C (by norm_num) hD
        (lo := 121) (pL := 1054) (qL := 665) (pR := 2593) (qR := 1636) (tL := 1) (tR := 1)
        (pNon := 53) (qNon := 4) (pLe := 17) (qLe := 1) (pRe := 13) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (farey_non_cert_of_log2 h2lo (M := 1636) (by norm_num) (by norm_num))
        (by omega) (by norm_num)
        (farey_L_cert_of_gap (by push_cast; exact hgapL) (by norm_num) (by omega) (by norm_num))
        (by omega) (by norm_num)
        (farey_R_cert_of_gap (by push_cast; exact hgapR) (by norm_num) (by omega) (by norm_num))

/-! ### Pure-`ℕ` `T_max` & `m`-Drop Syracuse Certificates for `3x ± 1` (`m = 2, 3, 4`) -/

/-- Exclusion predicate for `3x - 1`: `{1, 5, 17}`. -/
def isExcl3m1 (x : ℕ) : Bool := (x == 1) || (x == 5) || (x == 17)

private theorem cert_Tmax_3p1_m2 : checkTMaxPlusChunks 3 1 2 38 15 1 0 1 1 = true := rfl
private theorem cert_Tmax_3m1_m2 : checkTMaxMinusChunks 3 1 2 149 15 1 1 3 1 = true := rfl
private theorem cert_Tmax_3p1_m3 : checkTMaxPlusChunks 3 1 3 262 60 1 0 1 1 = true := rfl
private theorem cert_Tmax_3m1_m3 : checkTMaxMinusChunks 3 1 3 1438 60 1 1 3 1 = true := rfl
private theorem cert_Tmax_3p1_m4 : checkTMaxPlusChunks 3 1 4 349 80 1 0 1 1 = true := rfl
private theorem cert_Tmax_3m1_m4 : checkTMaxMinusChunks 3 1 4 1917 80 1 1 3 1 = true := rfl

private theorem cert_syr_3p1_m2 : checkOddRangeDrop 3 true 12 2 isExcl1 0 18 5 = true := rfl
private theorem cert_syr_3p1_m3 : checkOddRangeDrop 3 true 16 3 isExcl1 0 130 8 = true := rfl
private theorem cert_syr_3p1_m4 : checkOddRangeDrop 3 true 20 4 isExcl1 0 174 8 = true := rfl

private theorem cert_syr_3m1_m2 : checkOddRangeDrop 3 false 12 2 isExcl3m1 0 74 7 = true := rfl
private theorem cert_syr_3m1_m3_0 : checkOddRangeDrop 3 false 22 3 isExcl3m1 0 255 8 = true := rfl
private theorem cert_syr_3m1_m3_1 : checkOddRangeDrop 3 false 22 3 isExcl3m1 256 511 8 = true := rfl
private theorem cert_syr_3m1_m3_2 : checkOddRangeDrop 3 false 22 3 isExcl3m1 512 718 8 = true := rfl
private theorem cert_syr_3m1_m4_0 : checkOddRangeDrop 3 false 24 4 isExcl3m1 0 255 8 = true := rfl
private theorem cert_syr_3m1_m4_1 : checkOddRangeDrop 3 false 24 4 isExcl3m1 256 511 8 = true := rfl
private theorem cert_syr_3m1_m4_2 : checkOddRangeDrop 3 false 24 4 isExcl3m1 512 767 8 = true := rfl
private theorem cert_syr_3m1_m4_3 : checkOddRangeDrop 3 false 24 4 isExcl3m1 768 958 8 = true := rfl

private theorem cert_syr_3m1_m3_full :
    ∀ j ≤ 718, isExcl3m1 (2 * j + 1) = false →
      syrCheckDrop 3 false (2 * j + 1) 22 (2 * j + 1) 3 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 3 false 22 3 isExcl3m1 8 0 255 cert_syr_3m1_m3_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 3 false 22 3 isExcl3m1 8 256 511 cert_syr_3m1_m3_1 j (by omega) h2 hexcl
    · exact checkOddRangeDrop_sound 3 false 22 3 isExcl3m1 8 512 718 cert_syr_3m1_m3_2 j (by omega) hj hexcl

private theorem cert_syr_3m1_m4_full :
    ∀ j ≤ 958, isExcl3m1 (2 * j + 1) = false →
      syrCheckDrop 3 false (2 * j + 1) 24 (2 * j + 1) 4 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 3 false 24 4 isExcl3m1 8 0 255 cert_syr_3m1_m4_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 3 false 24 4 isExcl3m1 8 256 511 cert_syr_3m1_m4_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 3 false 24 4 isExcl3m1 8 512 767 cert_syr_3m1_m4_2 j (by omega) h3 hexcl
      · exact checkOddRangeDrop_sound 3 false 24 4 isExcl3m1 8 768 958 cert_syr_3m1_m4_3 j (by omega) hj hexcl

-- Deterministic valley transitions for `3x + 1` (`1`) and `3x - 1` (`5`, `17 ↔ 41`)
theorem step_3p1_1 {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) (hx : C.t i = 1) :
    C.k i = 1 ∧ C.l i = 1 ∧ C.t (nextIdx C.hm i) = 1 := by
  have h := axbMCycle_step_det C i hx (k₀ := 1) (l₀ := 1) (by omega)
    (by intro j hj; interval_cases j; decide)
    (by intro j h1 h2; interval_cases j; decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_3m1_5 {m : ℕ} (C : AxbMCycle 3 (-1) m) (i : Fin m) (hx : C.t i = 5) :
    C.k i = 2 ∧ C.l i = 1 ∧ C.t (nextIdx C.hm i) = 5 := by
  have h := axbMCycle_step_det C i hx (k₀ := 2) (l₀ := 1) (by omega)
    (by intro j hj; interval_cases j <;> decide)
    (by intro j h1 h2; interval_cases j; decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_3m1_17 {m : ℕ} (C : AxbMCycle 3 (-1) m) (i : Fin m) (hx : C.t i = 17) :
    C.k i = 4 ∧ C.l i = 1 ∧ C.t (nextIdx C.hm i) = 41 := by
  have h := axbMCycle_step_det C i hx (k₀ := 4) (l₀ := 1) (by omega)
    (by intro j hj; interval_cases j <;> decide)
    (by intro j h1 h2; interval_cases j; decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_3m1_41 {m : ℕ} (C : AxbMCycle 3 (-1) m) (i : Fin m) (hx : C.t i = 41) :
    C.k i = 3 ∧ C.l i = 3 ∧ C.t (nextIdx C.hm i) = 17 := by
  have h := axbMCycle_step_det C i hx (k₀ := 3) (l₀ := 3) (by omega)
    (by intro j hj; interval_cases j <;> decide)
    (by intro j h1 h2; interval_cases j <;> decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Explicit witness of the unique primitive `2`-cycle `{17, 25, 37, 55, 41, 61, 91}` of `3x - 1`
as an `AxbMCycle 3 (-1) 2` (`K = 7, S = 11`). -/
def threeXMinusOneTwoCycle17 : AxbMCycle 3 (-1) 2 where
  hm := by decide
  t := ![17, 41]
  k := ![4, 3]
  l := ![1, 3]
  ht_pos := fun i => by fin_cases i <;> decide
  ht_odd := fun i => by fin_cases i <;> decide
  hk_pos := fun i => by fin_cases i <;> decide
  hl_pos := fun i => by fin_cases i <;> decide
  hodd := fun i j hj => by fin_cases i <;> (dsimp at hj; interval_cases j <;> decide)
  heven := fun i j h1 h2 => by fin_cases i <;> (dsimp at h1 h2; interval_cases j <;> decide)
  hclose := fun i => by fin_cases i <;> decide

theorem threeXMinusOneTwoCycle17_props :
    threeXMinusOneTwoCycle17.K = 7 ∧
    threeXMinusOneTwoCycle17.S = 11 ∧
    threeXMinusOneTwoCycle17.IsPrimitive := by
  refine ⟨by decide, by decide, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [threeXMinusOneTwoCycle17] at hij)

/-! ### Complete Standalone ZERO-`N_0` Theorems for `3x + 1` (`m = 2, 3, 4`) -/

/-- **Theorem 4A.1 (`three_x_plus_one_two_cycles_complete_zero_sieve`)**:
Standalone ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 1 2` in `ℕ⁺` is `2×{1}` (`∀ i, C.t i = 1`). -/
theorem three_x_plus_one_two_cycles_complete_zero_sieve (C : AxbMCycle 3 1 2) :
    ∀ i, C.t i = 1 := by
  have hK13 := three_x_two_cycle_K_le_13 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h3lt, hprod, _, _⟩ := three_plus_product_and_linear_form C i₀ hmin
  have ht38 : C.t i₀ < 38 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 3) (d := 1) (m := 2) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 38)
    (chunkSize := 15) (nChunks := 1)
    (by omega) (by omega) C.m_le_K (by omega) h3lt (by simpa using hprod) cert_Tmax_3p1_m2
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRangeDrop (by decide) (Or.inl rfl)
    isExcl1 C i₀ (three_cycleOddSeq_ge_min (Or.inl rfl) C i₀ hmin)
    (by omega : C.t i₀ ≤ 2 * 18 + 1) cert_syr_3p1_m2
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Theorem 4A.2 (`three_x_plus_one_three_cycles_complete_zero_sieve`)**:
Standalone ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 1 3` in `ℕ⁺` is `3×{1}` (`∀ i, C.t i = 1`). -/
theorem three_x_plus_one_three_cycles_complete_zero_sieve (C : AxbMCycle 3 1 3) :
    ∀ i, C.t i = 1 := by
  have hK53 := three_x_three_cycle_K_le_53 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h3lt, hprod, _, _⟩ := three_plus_product_and_linear_form C i₀ hmin
  have ht262 : C.t i₀ < 262 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 3) (d := 1) (m := 3) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 262)
    (chunkSize := 60) (nChunks := 1)
    (by omega) (by omega) C.m_le_K (by omega) h3lt (by simpa using hprod) cert_Tmax_3p1_m3
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRangeDrop (by decide) (Or.inl rfl)
    isExcl1 C i₀ (three_cycleOddSeq_ge_min (Or.inl rfl) C i₀ hmin)
    (by omega : C.t i₀ ≤ 2 * 130 + 1) cert_syr_3p1_m3
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Theorem 4A.3 (`three_x_plus_one_four_cycles_complete_zero_sieve`)**:
Standalone ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 1 4` in `ℕ⁺` is `4×{1}` (`∀ i, C.t i = 1`). -/
theorem three_x_plus_one_four_cycles_complete_zero_sieve (C : AxbMCycle 3 1 4) :
    ∀ i, C.t i = 1 := by
  have hK75 := three_x_four_cycle_K_le_75 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h3lt, hprod, _, _⟩ := three_plus_product_and_linear_form C i₀ hmin
  have ht349 : C.t i₀ < 349 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 3) (d := 1) (m := 4) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 349)
    (chunkSize := 80) (nChunks := 1)
    (by omega) (by omega) C.m_le_K (by omega) h3lt (by simpa using hprod) cert_Tmax_3p1_m4
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRangeDrop (by decide) (Or.inl rfl)
    isExcl1 C i₀ (three_cycleOddSeq_ge_min (Or.inl rfl) C i₀ hmin)
    (by omega : C.t i₀ ≤ 2 * 174 + 1) cert_syr_3p1_m4
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

theorem three_x_plus_one_no_primitive_two_three_four_zero_sieve :
    (∀ C : AxbMCycle 3 1 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 3 1 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 3 1 4, ¬ C.IsPrimitive) :=
  ⟨fun C => not_primitive_of_all_eq (by omega) C (three_x_plus_one_two_cycles_complete_zero_sieve C),
   fun C => not_primitive_of_all_eq (by omega) C (three_x_plus_one_three_cycles_complete_zero_sieve C),
   fun C => not_primitive_of_all_eq (by omega) C (three_x_plus_one_four_cycles_complete_zero_sieve C)⟩

/-! ### Complete Standalone ZERO-`N_0` Theorems for `3x - 1` (`m = 2, 3, 4`) -/

/-- **Theorem 4B.1 (`three_x_minus_one_two_cycles_complete_zero_sieve`)**:
Standalone ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 (-1) 2` in `ℕ⁺` is either `2×{5}` or
the **UNIQUE** primitive `2`-cycle `{17, …, 91}` (`valleys {17, 41}`, `K = 7, S = 11`). -/
theorem three_x_minus_one_two_cycles_complete_zero_sieve (C : AxbMCycle 3 (-1) 2) :
    (∀ i, C.t i = 5) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 41) ∨ (C.t 0 = 41 ∧ C.t 1 = 17)) ∧ C.K = 7 ∧ C.S = 11) := by
  have hK13 := three_x_two_cycle_K_le_13 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2lt, hprod, _, _⟩ := three_minus_product_and_linear_form C i₀ hmin
  have ht149 : C.t i₀ < 149 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 3) (d := 1) (m := 2) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 149)
    (chunkSize := 15) (nChunks := 1)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2lt (by simpa using hprod) cert_Tmax_3m1_m2
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRangeDrop (by decide) (Or.inr rfl)
    isExcl3m1 C i₀ (three_cycleOddSeq_ge_min (Or.inr rfl) C i₀ hmin)
    (by omega : C.t i₀ ≤ 2 * 74 + 1) cert_syr_3m1_m2
  have ht3 := three_minus_t_ge_three C i₀
  have hcases : C.t i₀ = 5 ∨ C.t i₀ = 17 := by
    unfold isExcl3m1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h5) | h17
    · omega
    · exact Or.inl h5
    · exact Or.inr h17
  rcases hcases with h5 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h5 (fun i hi => (step_3m1_5 C i hi).2.2))
  · right
    fin_cases i₀
    · obtain ⟨hk0, hl0, ht1⟩ := step_3m1_17 C 0 h17
      have hnxt0 : nextIdx C.hm 0 = (1 : Fin 2) := by ext; rfl
      rw [hnxt0] at ht1
      obtain ⟨hk1, hl1, _⟩ := step_3m1_41 C 1 ht1
      refine ⟨Or.inl ⟨h17, ht1⟩, ?_, ?_⟩
      · unfold AxbMCycle.K; simp [Fin.sum_univ_two, hk0, hk1]
      · unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L; simp [Fin.sum_univ_two, hk0, hk1, hl0, hl1]
    · obtain ⟨hk1, hl1, ht0⟩ := step_3m1_17 C 1 h17
      have hnxt1 : nextIdx C.hm 1 = (0 : Fin 2) := by ext; rfl
      rw [hnxt1] at ht0
      obtain ⟨hk0, hl0, _⟩ := step_3m1_41 C 0 ht0
      refine ⟨Or.inr ⟨ht0, h17⟩, ?_, ?_⟩
      · unfold AxbMCycle.K; simp [Fin.sum_univ_two, hk0, hk1]
      · unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L; simp [Fin.sum_univ_two, hk0, hk1, hl0, hl1]

/-- **Theorem 4B.2 (`three_x_minus_one_primitive_two_cycles_zero_sieve`)**:
`{17, …, 91}` (`K = 7, S = 11`, valleys `{17, 41}`) is the **UNIQUE** primitive positive `2`-cycle
of `3x - 1`, proved with ZERO `N_0` sieve! -/
theorem three_x_minus_one_primitive_two_cycles_zero_sieve (C : AxbMCycle 3 (-1) 2)
    (hprim : C.IsPrimitive) :
    ((C.t 0 = 17 ∧ C.t 1 = 41) ∨ (C.t 0 = 41 ∧ C.t 1 = 17)) ∧ C.K = 7 ∧ C.S = 11 := by
  rcases three_x_minus_one_two_cycles_complete_zero_sieve C with h5 | h17
  · exact absurd hprim (not_primitive_of_all_eq (by omega) C h5)
  · exact h17

/-- **Theorem 4B.3 (`three_x_minus_one_three_cycles_complete_zero_sieve`)**:
Standalone ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 (-1) 3` in `ℕ⁺` is `3×{5}` (`∀ i, C.t i = 5`). -/
theorem three_x_minus_one_three_cycles_complete_zero_sieve (C : AxbMCycle 3 (-1) 3) :
    ∀ i, C.t i = 5 := by
  have hK53 := three_x_three_cycle_K_le_53 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2lt, hprod, _, _⟩ := three_minus_product_and_linear_form C i₀ hmin
  have ht1438 : C.t i₀ < 1438 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 3) (d := 1) (m := 3) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 1438)
    (chunkSize := 60) (nChunks := 1)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2lt (by simpa using hprod) cert_Tmax_3m1_m3
  have hodd0 := C.ht_odd i₀
  have hexcl : isExcl3m1 (C.t i₀) = true := by
    by_contra hfalse
    have hf : isExcl3m1 (C.t i₀) = false := by cases h : isExcl3m1 (C.t i₀) <;> simp_all
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hf
    have htrue := cert_syr_3m1_m3_full j (by omega) hf
    rw [hj_eq] at htrue
    have hfl := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (three_cycleOddSeq_ge_min (Or.inr rfl) C i₀ hmin) 22
    rw [htrue] at hfl; exact Bool.noConfusion hfl
  have ht3 := three_minus_t_ge_three C i₀
  have hcases : C.t i₀ = 5 ∨ C.t i₀ = 17 := by
    unfold isExcl3m1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h5) | h17
    · omega
    · exact Or.inl h5
    · exact Or.inr h17
  rcases hcases with h5 | h17
  · exact all_valleys_eq_of_fixed C i₀ h5 (fun i hi => (step_3m1_5 C i hi).2.2)
  · exfalso
    have ht1 : C.t (shiftIdx C.hm i₀ 1) = 41 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
      exact (step_3m1_17 C i₀ h17).2.2
    have ht2 : C.t (shiftIdx C.hm i₀ 2) = 17 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, shiftIdx_succ]
      exact (step_3m1_41 C (shiftIdx C.hm i₀ 1) ht1).2.2
    have ht3' : C.t (shiftIdx C.hm i₀ 3) = 41 := by
      have h3 : shiftIdx C.hm i₀ 3 = nextIdx C.hm (shiftIdx C.hm i₀ 2) := shiftIdx_succ C.hm i₀ 2
      rw [h3]; exact (step_3m1_17 C (shiftIdx C.hm i₀ 2) ht2).2.2
    rw [shiftIdx_m C.hm i₀] at ht3'
    omega

/-- **Theorem 4B.4 (`three_x_minus_one_four_cycles_complete_zero_sieve`)**:
Standalone ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 (-1) 4` in `ℕ⁺` is either `4×{5}` or
the `2`-fold winding of `{17, 41}` (`K = 14, S = 22`). -/
theorem three_x_minus_one_four_cycles_complete_zero_sieve (C : AxbMCycle 3 (-1) 4) :
    (∀ i, C.t i = 5) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 41 ∧ C.t 2 = 17 ∧ C.t 3 = 41) ∨
      (C.t 0 = 41 ∧ C.t 1 = 17 ∧ C.t 2 = 41 ∧ C.t 3 = 17)) ∧ C.K = 14 ∧ C.S = 22) := by
  have hK75 := three_x_four_cycle_K_le_75 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2lt, hprod, _, _⟩ := three_minus_product_and_linear_form C i₀ hmin
  have ht1917 : C.t i₀ < 1917 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 3) (d := 1) (m := 4) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 1917)
    (chunkSize := 80) (nChunks := 1)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2lt (by simpa using hprod) cert_Tmax_3m1_m4
  have hodd0 := C.ht_odd i₀
  have hexcl : isExcl3m1 (C.t i₀) = true := by
    by_contra hfalse
    have hf : isExcl3m1 (C.t i₀) = false := by cases h : isExcl3m1 (C.t i₀) <;> simp_all
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hf
    have htrue := cert_syr_3m1_m4_full j (by omega) hf
    rw [hj_eq] at htrue
    have hfl := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (three_cycleOddSeq_ge_min (Or.inr rfl) C i₀ hmin) 24
    rw [htrue] at hfl; exact Bool.noConfusion hfl
  have ht3 := three_minus_t_ge_three C i₀
  have hcases : C.t i₀ = 5 ∨ C.t i₀ = 17 := by
    unfold isExcl3m1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h5) | h17
    · omega
    · exact Or.inl h5
    · exact Or.inr h17
  rcases hcases with h5 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h5 (fun i hi => (step_3m1_5 C i hi).2.2))
  · right
    have h0123 : (C.t 0 = 17 ∧ C.t 1 = 41 ∧ C.t 2 = 17 ∧ C.t 3 = 41) ∨
        (C.t 0 = 41 ∧ C.t 1 = 17 ∧ C.t 2 = 41 ∧ C.t 3 = 17) := by
      have hn0 : nextIdx C.hm (0 : Fin 4) = 1 := by ext; rfl
      have hn1 : nextIdx C.hm (1 : Fin 4) = 2 := by ext; rfl
      have hn2 : nextIdx C.hm (2 : Fin 4) = 3 := by ext; rfl
      have hn3 : nextIdx C.hm (3 : Fin 4) = 0 := by ext; rfl
      fin_cases i₀
      · have h1 := (step_3m1_17 C 0 h17).2.2; rw [hn0] at h1
        have h2 := (step_3m1_41 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_3m1_17 C 2 h2).2.2; rw [hn2] at h3
        exact Or.inl ⟨h17, h1, h2, h3⟩
      · have h2 := (step_3m1_17 C 1 h17).2.2; rw [hn1] at h2
        have h3 := (step_3m1_41 C 2 h2).2.2; rw [hn2] at h3
        have h0 := (step_3m1_17 C 3 h3).2.2; rw [hn3] at h0
        exact Or.inr ⟨h0, h17, h2, h3⟩
      · have h3 := (step_3m1_17 C 2 h17).2.2; rw [hn2] at h3
        have h0 := (step_3m1_41 C 3 h3).2.2; rw [hn3] at h0
        have h1 := (step_3m1_17 C 0 h0).2.2; rw [hn0] at h1
        exact Or.inl ⟨h0, h1, h17, h3⟩
      · have h0 := (step_3m1_17 C 3 h17).2.2; rw [hn3] at h0
        have h1 := (step_3m1_41 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_3m1_17 C 1 h1).2.2; rw [hn1] at h2
        exact Or.inr ⟨h0, h1, h2, h17⟩
    refine ⟨h0123, ?_, ?_⟩
    · rcases h0123 with ⟨t0, t1, t2, t3⟩ | ⟨t0, t1, t2, t3⟩
      · have s0 := step_3m1_17 C 0 t0; have s1 := step_3m1_41 C 1 t1
        have s2 := step_3m1_17 C 2 t2; have s3 := step_3m1_41 C 3 t3
        unfold AxbMCycle.K; simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1]
      · have s0 := step_3m1_41 C 0 t0; have s1 := step_3m1_17 C 1 t1
        have s2 := step_3m1_41 C 2 t2; have s3 := step_3m1_17 C 3 t3
        unfold AxbMCycle.K; simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1]
    · rcases h0123 with ⟨t0, t1, t2, t3⟩ | ⟨t0, t1, t2, t3⟩
      · have s0 := step_3m1_17 C 0 t0; have s1 := step_3m1_41 C 1 t1
        have s2 := step_3m1_17 C 2 t2; have s3 := step_3m1_41 C 3 t3
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1, s0.2.1, s1.2.1, s2.2.1, s3.2.1]
      · have s0 := step_3m1_41 C 0 t0; have s1 := step_3m1_17 C 1 t1
        have s2 := step_3m1_41 C 2 t2; have s3 := step_3m1_17 C 3 t3
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_four, s0.1, s1.1, s2.1, s3.1, s0.2.1, s1.2.1, s2.2.1, s3.2.1]

theorem three_x_minus_one_no_primitive_three_four_zero_sieve :
    (∀ C : AxbMCycle 3 (-1) 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 3 (-1) 4, ¬ C.IsPrimitive) := by
  refine ⟨fun C => not_primitive_of_all_eq (by omega) C
    (three_x_minus_one_three_cycles_complete_zero_sieve C), ?_⟩
  intro C
  rcases three_x_minus_one_four_cycles_complete_zero_sieve C with h5 | ⟨h17, _, _⟩
  · exact not_primitive_of_all_eq (by omega) C h5
  · intro hinj
    have h02 : C.t (0 : Fin 4) = C.t (2 : Fin 4) := by
      rcases h17 with ⟨t0, _, t2, _⟩ | ⟨t0, _, t2, _⟩ <;> omega
    have heq := hinj h02
    have hval : (0 : ℕ) = 2 := congrArg Fin.val heq
    omega

/-! ### Exact Bridges to Committed `MCycle m` & `NegMCycle m` (ZERO-`N_0` Corollaries!) -/

/-- Exact bridge from committed `MCycle m` (`Collatz/MCycles.lean`) to `AxbMCycle 3 1 m`. -/
def mCycle_to_axbMCycle {m : ℕ} (C : MCycle m) : AxbMCycle 3 1 m where
  hm := C.hm
  t := C.x
  k := C.k
  l := C.ℓ
  ht_pos := C.x_pos
  ht_odd := C.x_mod_two
  hk_pos := C.hk
  hl_pos := C.hℓ
  hodd := fun i j hj => by
    have hform : ∀ d ≤ C.k i, compIterPM 3 1 d (C.x i) + 1 = C.h i * 2 ^ (C.k i - d) * 3 ^ d := by
      intro d hd
      induction d with
      | zero => simpa [compIterPM_zero] using C.hx_eq i
      | succ d ih =>
        have hprev := ih (by omega)
        have hodd_d : compIterPM 3 1 d (C.x i) % 2 = 1 := by
          have h2dvd : 2 ∣ 2 ^ (C.k i - d) := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q, hq⟩
          rw [hq] at hprev
          have : C.h i * (2 * q) * 3 ^ d = 2 * (C.h i * q * 3 ^ d) := by ring
          omega
        have hstep := compStepPM_odd_int (q := 3) (ε := 1) (by decide) hodd_d (Or.inl rfl)
        rw [compIterPM_succ]
        have hpow2 : 2 ^ (C.k i - d) = 2 * 2 ^ (C.k i - (d + 1)) := by
          have : C.k i - d = (C.k i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hstepN : 2 * compStepPM 3 1 (compIterPM 3 1 d (C.x i)) =
            3 * compIterPM 3 1 d (C.x i) + 1 := by omega
        have h2mul : 2 * (compStepPM 3 1 (compIterPM 3 1 d (C.x i)) + 1) =
            2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1)) := by
          calc 2 * (compStepPM 3 1 (compIterPM 3 1 d (C.x i)) + 1)
              = 3 * (compIterPM 3 1 d (C.x i) + 1) := by omega
            _ = 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d) := by rw [hprev, hpow2]
            _ = 2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1)) := by rw [pow_succ]; ring
        omega
    have hj_eq := hform j (le_of_lt hj)
    have h2dvd : 2 ∣ 2 ^ (C.k i - j) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hq] at hj_eq
    have : C.h i * (2 * q) * 3 ^ j = 2 * (C.h i * q * 3 ^ j) := by ring
    omega
  heven := fun i j h1 h2 => by
    have hpeak : compIterPM 3 1 (C.k i) (C.x i) = 2 ^ (C.ℓ i) * C.x (C.nextIdx i) := by
      have hform : ∀ d ≤ C.k i, compIterPM 3 1 d (C.x i) + 1 = C.h i * 2 ^ (C.k i - d) * 3 ^ d := by
        intro d hd
        induction d with
        | zero => simpa [compIterPM_zero] using C.hx_eq i
        | succ d ih =>
          have hprev := ih (by omega)
          have hodd_d : compIterPM 3 1 d (C.x i) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ (C.k i - d) := dvd_pow_self 2 (by omega)
            rcases h2dvd with ⟨q, hq⟩
            rw [hq] at hprev
            have : C.h i * (2 * q) * 3 ^ d = 2 * (C.h i * q * 3 ^ d) := by ring
            omega
          have hstep := compStepPM_odd_int (q := 3) (ε := 1) (by decide) hodd_d (Or.inl rfl)
          rw [compIterPM_succ]
          have hpow2 : 2 ^ (C.k i - d) = 2 * 2 ^ (C.k i - (d + 1)) := by
            have : C.k i - d = (C.k i - (d + 1)) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hstepN : 2 * compStepPM 3 1 (compIterPM 3 1 d (C.x i)) =
              3 * compIterPM 3 1 d (C.x i) + 1 := by omega
          have h2mul : 2 * (compStepPM 3 1 (compIterPM 3 1 d (C.x i)) + 1) =
              2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1)) := by
            calc 2 * (compStepPM 3 1 (compIterPM 3 1 d (C.x i)) + 1)
                = 3 * (compIterPM 3 1 d (C.x i) + 1) := by omega
              _ = 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d) := by rw [hprev, hpow2]
              _ = 2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1)) := by rw [pow_succ]; ring
          omega
      have hk_eq := hform (C.k i) (le_refl _)
      simp only [Nat.sub_self, pow_zero, mul_one] at hk_eq
      have hst := C.hstep i
      have hpos3 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by decide))
      change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at hst
      omega
    have hdesc : ∀ d ≤ C.ℓ i, compIterPM 3 1 (C.k i + d) (C.x i) =
        2 ^ (C.ℓ i - d) * C.x (C.nextIdx i) := by
      intro d hd
      induction d with
      | zero => simpa using hpeak
      | succ d ih =>
        have hprev := ih (by omega)
        have hev : compIterPM 3 1 (C.k i + d) (C.x i) % 2 = 0 := by
          have h2dvd : 2 ∣ 2 ^ (C.ℓ i - d) := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q, hq⟩
          rw [hprev, hq, mul_assoc]; omega
        rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ,
            compStepPM_even _ hev, hprev]
        have hpow2 : 2 ^ (C.ℓ i - d) = 2 * 2 ^ (C.ℓ i - (d + 1)) := by
          have : C.ℓ i - d = (C.ℓ i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hpow2, mul_assoc, Nat.mul_div_right _ (by decide)]
    have hj_eq := hdesc (j - C.k i) (by omega)
    rw [show C.k i + (j - C.k i) = j by omega] at hj_eq
    have h2dvd : 2 ∣ 2 ^ (C.ℓ i - (j - C.k i)) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hj_eq, hq, mul_assoc]; omega
  hclose := fun i => by
    have hpeak : compIterPM 3 1 (C.k i) (C.x i) = 2 ^ (C.ℓ i) * C.x (C.nextIdx i) := by
      have hform : ∀ d ≤ C.k i, compIterPM 3 1 d (C.x i) + 1 = C.h i * 2 ^ (C.k i - d) * 3 ^ d := by
        intro d hd
        induction d with
        | zero => simpa [compIterPM_zero] using C.hx_eq i
        | succ d ih =>
          have hprev := ih (by omega)
          have hodd_d : compIterPM 3 1 d (C.x i) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ (C.k i - d) := dvd_pow_self 2 (by omega)
            rcases h2dvd with ⟨q, hq⟩
            rw [hq] at hprev
            have : C.h i * (2 * q) * 3 ^ d = 2 * (C.h i * q * 3 ^ d) := by ring
            omega
          have hstep := compStepPM_odd_int (q := 3) (ε := 1) (by decide) hodd_d (Or.inl rfl)
          rw [compIterPM_succ]
          have hpow2 : 2 ^ (C.k i - d) = 2 * 2 ^ (C.k i - (d + 1)) := by
            have : C.k i - d = (C.k i - (d + 1)) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hstepN : 2 * compStepPM 3 1 (compIterPM 3 1 d (C.x i)) =
              3 * compIterPM 3 1 d (C.x i) + 1 := by omega
          have h2mul : 2 * (compStepPM 3 1 (compIterPM 3 1 d (C.x i)) + 1) =
              2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1)) := by
            calc 2 * (compStepPM 3 1 (compIterPM 3 1 d (C.x i)) + 1)
                = 3 * (compIterPM 3 1 d (C.x i) + 1) := by omega
              _ = 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d) := by rw [hprev, hpow2]
              _ = 2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1)) := by rw [pow_succ]; ring
          omega
      have hk_eq := hform (C.k i) (le_refl _)
      simp only [Nat.sub_self, pow_zero, mul_one] at hk_eq
      have hst := C.hstep i
      have hpos3 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by decide))
      change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at hst
      omega
    have hdesc : ∀ d ≤ C.ℓ i, compIterPM 3 1 (C.k i + d) (C.x i) =
        2 ^ (C.ℓ i - d) * C.x (C.nextIdx i) := by
      intro d hd
      induction d with
      | zero => simpa using hpeak
      | succ d ih =>
        have hprev := ih (by omega)
        have hev : compIterPM 3 1 (C.k i + d) (C.x i) % 2 = 0 := by
          have h2dvd : 2 ∣ 2 ^ (C.ℓ i - d) := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q, hq⟩
          rw [hprev, hq, mul_assoc]; omega
        rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ,
            compStepPM_even _ hev, hprev]
        have hpow2 : 2 ^ (C.ℓ i - d) = 2 * 2 ^ (C.ℓ i - (d + 1)) := by
          have : C.ℓ i - d = (C.ℓ i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hpow2, mul_assoc, Nat.mul_div_right _ (by decide)]
    simpa [MCycle.nextIdx, nextIdx] using hdesc (C.ℓ i) (le_refl _)

/-- Exact bridge from committed `NegMCycle m` (`Collatz/NegativeCollatzMCycles.lean`) to `AxbMCycle 3 (-1) m`. -/
def negMCycle_to_axbMCycle {m : ℕ} (C : NegMCycle m) : AxbMCycle 3 (-1) m where
  hm := C.hm
  t := C.x
  k := C.k
  l := C.ℓ
  ht_pos := fun i => by have := C.x_ge_three i; omega
  ht_odd := C.x_mod_two
  hk_pos := C.hk
  hl_pos := C.hℓ
  hodd := fun i j hj => by
    have hform : ∀ d ≤ C.k i, compIterPM 3 (-1) d (C.x i) = C.h i * 2 ^ (C.k i - d) * 3 ^ d + 1 := by
      intro d hd
      induction d with
      | zero => simpa [compIterPM_zero] using C.hx_eq i
      | succ d ih =>
        have hprev := ih (by omega)
        have hodd_d : compIterPM 3 (-1) d (C.x i) % 2 = 1 := by
          have h2dvd : 2 ∣ 2 ^ (C.k i - d) := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q, hq⟩
          rw [hprev, hq]
          have : C.h i * (2 * q) * 3 ^ d = 2 * (C.h i * q * 3 ^ d) := by ring
          omega
        have hstep := compStepPM_odd_int (q := 3) (ε := -1) (by decide) hodd_d (Or.inr rfl)
        rw [compIterPM_succ]
        have hpow2 : 2 ^ (C.k i - d) = 2 * 2 ^ (C.k i - (d + 1)) := by
          have : C.k i - d = (C.k i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hstepN : 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i)) =
            3 * compIterPM 3 (-1) d (C.x i) - 1 := by omega
        have h2mul : 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i)) =
            2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) := by
          calc 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i))
              = 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d + 1) - 1 := by rw [hstepN, hprev, hpow2]
            _ = 2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) := by
                have : 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d + 1) =
                    2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) + 1 := by rw [pow_succ]; ring
                omega
        omega
    have hj_eq := hform j (le_of_lt hj)
    have h2dvd : 2 ∣ 2 ^ (C.k i - j) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hj_eq, hq]
    have : C.h i * (2 * q) * 3 ^ j = 2 * (C.h i * q * 3 ^ j) := by ring
    omega
  heven := fun i j h1 h2 => by
    have hpeak : compIterPM 3 (-1) (C.k i) (C.x i) = 2 ^ (C.ℓ i) * C.x (C.nextIdx i) := by
      have hform : ∀ d ≤ C.k i, compIterPM 3 (-1) d (C.x i) = C.h i * 2 ^ (C.k i - d) * 3 ^ d + 1 := by
        intro d hd
        induction d with
        | zero => simpa [compIterPM_zero] using C.hx_eq i
        | succ d ih =>
          have hprev := ih (by omega)
          have hodd_d : compIterPM 3 (-1) d (C.x i) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ (C.k i - d) := dvd_pow_self 2 (by omega)
            rcases h2dvd with ⟨q, hq⟩
            rw [hprev, hq]
            have : C.h i * (2 * q) * 3 ^ d = 2 * (C.h i * q * 3 ^ d) := by ring
            omega
          have hstep := compStepPM_odd_int (q := 3) (ε := -1) (by decide) hodd_d (Or.inr rfl)
          rw [compIterPM_succ]
          have hpow2 : 2 ^ (C.k i - d) = 2 * 2 ^ (C.k i - (d + 1)) := by
            have : C.k i - d = (C.k i - (d + 1)) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hstepN : 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i)) =
              3 * compIterPM 3 (-1) d (C.x i) - 1 := by omega
          have h2mul : 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i)) =
              2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) := by
            calc 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i))
                = 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d + 1) - 1 := by rw [hstepN, hprev, hpow2]
              _ = 2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) := by
                  have : 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d + 1) =
                      2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) + 1 := by rw [pow_succ]; ring
                  omega
          omega
      have hk_eq := hform (C.k i) (le_refl _)
      simp only [Nat.sub_self, pow_zero, mul_one] at hk_eq
      exact hk_eq.trans (C.hstep i).symm
    have hdesc : ∀ d ≤ C.ℓ i, compIterPM 3 (-1) (C.k i + d) (C.x i) =
        2 ^ (C.ℓ i - d) * C.x (C.nextIdx i) := by
      intro d hd
      induction d with
      | zero => simpa using hpeak
      | succ d ih =>
        have hprev := ih (by omega)
        have hev : compIterPM 3 (-1) (C.k i + d) (C.x i) % 2 = 0 := by
          have h2dvd : 2 ∣ 2 ^ (C.ℓ i - d) := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q, hq⟩
          rw [hprev, hq, mul_assoc]; omega
        rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ,
            compStepPM_even _ hev, hprev]
        have hpow2 : 2 ^ (C.ℓ i - d) = 2 * 2 ^ (C.ℓ i - (d + 1)) := by
          have : C.ℓ i - d = (C.ℓ i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hpow2, mul_assoc, Nat.mul_div_right _ (by decide)]
    have hj_eq := hdesc (j - C.k i) (by omega)
    rw [show C.k i + (j - C.k i) = j by omega] at hj_eq
    have h2dvd : 2 ∣ 2 ^ (C.ℓ i - (j - C.k i)) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hj_eq, hq, mul_assoc]; omega
  hclose := fun i => by
    have hpeak : compIterPM 3 (-1) (C.k i) (C.x i) = 2 ^ (C.ℓ i) * C.x (C.nextIdx i) := by
      have hform : ∀ d ≤ C.k i, compIterPM 3 (-1) d (C.x i) = C.h i * 2 ^ (C.k i - d) * 3 ^ d + 1 := by
        intro d hd
        induction d with
        | zero => simpa [compIterPM_zero] using C.hx_eq i
        | succ d ih =>
          have hprev := ih (by omega)
          have hodd_d : compIterPM 3 (-1) d (C.x i) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ (C.k i - d) := dvd_pow_self 2 (by omega)
            rcases h2dvd with ⟨q, hq⟩
            rw [hprev, hq]
            have : C.h i * (2 * q) * 3 ^ d = 2 * (C.h i * q * 3 ^ d) := by ring
            omega
          have hstep := compStepPM_odd_int (q := 3) (ε := -1) (by decide) hodd_d (Or.inr rfl)
          rw [compIterPM_succ]
          have hpow2 : 2 ^ (C.k i - d) = 2 * 2 ^ (C.k i - (d + 1)) := by
            have : C.k i - d = (C.k i - (d + 1)) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hstepN : 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i)) =
              3 * compIterPM 3 (-1) d (C.x i) - 1 := by omega
          have h2mul : 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i)) =
              2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) := by
            calc 2 * compStepPM 3 (-1) (compIterPM 3 (-1) d (C.x i))
                = 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d + 1) - 1 := by rw [hstepN, hprev, hpow2]
              _ = 2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) := by
                  have : 3 * (C.h i * (2 * 2 ^ (C.k i - (d + 1))) * 3 ^ d + 1) =
                      2 * (C.h i * 2 ^ (C.k i - (d + 1)) * 3 ^ (d + 1) + 1) + 1 := by rw [pow_succ]; ring
                  omega
          omega
      have hk_eq := hform (C.k i) (le_refl _)
      simp only [Nat.sub_self, pow_zero, mul_one] at hk_eq
      exact hk_eq.trans (C.hstep i).symm
    have hdesc : ∀ d ≤ C.ℓ i, compIterPM 3 (-1) (C.k i + d) (C.x i) =
        2 ^ (C.ℓ i - d) * C.x (C.nextIdx i) := by
      intro d hd
      induction d with
      | zero => simpa using hpeak
      | succ d ih =>
        have hprev := ih (by omega)
        have hev : compIterPM 3 (-1) (C.k i + d) (C.x i) % 2 = 0 := by
          have h2dvd : 2 ∣ 2 ^ (C.ℓ i - d) := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q, hq⟩
          rw [hprev, hq, mul_assoc]; omega
        rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ,
            compStepPM_even _ hev, hprev]
        have hpow2 : 2 ^ (C.ℓ i - d) = 2 * 2 ^ (C.ℓ i - (d + 1)) := by
          have : C.ℓ i - d = (C.ℓ i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hpow2, mul_assoc, Nat.mul_div_right _ (by decide)]
    simpa [NegMCycle.nextIdx, nextIdx] using hdesc (C.ℓ i) (le_refl _)

/-- **Direct ZERO-`N_0`-Sieve Corollaries on Committed `MCycle m` & `NegMCycle m` (`m = 2, 3, 4`)**:
without using ANY `ReachesOne` or `2^{20}` bounded sieve! -/
theorem mCycle_and_negMCycle_two_three_four_zero_sieve :
    (∀ C : MCycle 2, ∀ i, C.x i = 1) ∧
    (∀ C : MCycle 3, ∀ i, C.x i = 1) ∧
    (∀ C : MCycle 4, ∀ i, C.x i = 1) ∧
    (∀ C : NegMCycle 2, (∀ i, C.x i = 5) ∨
      (((C.x 0 = 17 ∧ C.x 1 = 41) ∨ (C.x 0 = 41 ∧ C.x 1 = 17)) ∧ C.K = 7 ∧ C.S = 11)) ∧
    (∀ C : NegMCycle 3, ∀ i, C.x i = 5) ∧
    (∀ C : NegMCycle 4, (∀ i, C.x i = 5) ∨
      (((C.x 0 = 17 ∧ C.x 1 = 41 ∧ C.x 2 = 17 ∧ C.x 3 = 41) ∨
        (C.x 0 = 41 ∧ C.x 1 = 17 ∧ C.x 2 = 41 ∧ C.x 3 = 17)) ∧ C.K = 14 ∧ C.S = 22)) :=
  ⟨fun C => three_x_plus_one_two_cycles_complete_zero_sieve (mCycle_to_axbMCycle C),
   fun C => three_x_plus_one_three_cycles_complete_zero_sieve (mCycle_to_axbMCycle C),
   fun C => three_x_plus_one_four_cycles_complete_zero_sieve (mCycle_to_axbMCycle C),
   fun C => three_x_minus_one_two_cycles_complete_zero_sieve (negMCycle_to_axbMCycle C),
   fun C => three_x_minus_one_three_cycles_complete_zero_sieve (negMCycle_to_axbMCycle C),
   fun C => three_x_minus_one_four_cycles_complete_zero_sieve (negMCycle_to_axbMCycle C)⟩

end ThreeXStandaloneZeroSieve

/-!
## §5. Master Capstone
-/

section MasterCapstone

/-- **Master Capstone (`five_and_seven_x_one_four_and_five_cycles_master`)**:
Unconditional **ZERO-PNT, ZERO-Baker, ZERO-`N_0`-Sieve** complete classification of:
1. ALL `1 ≤ m ≤ 5` positive cycles of `5x + 1` (`{1}, {13}, {17, 43, 27}` ONLY!) and `5x - 1` (`{1}` ONLY!),
   including complete non-primitive winding classifications for `m = 4, 5`;
2. ALL `1 ≤ m ≤ 4` positive cycles of `7x + 1` (`{1}` ONLY!) and `7x - 1` (`∅` — ZERO!),
   including `AxbMCycle 7 (-1) 4 → False`;
3. Standalone ZERO-`N_0`-sieve complete `m = 2, 3, 4` classifications of `3x + 1` (ZERO primitive
   `2, 3, 4`-cycles) and `3x - 1` (`{17, …, 91}` UNIQUE primitive `2`-cycle, ZERO primitive `3, 4`-cycles),
   both for `AxbMCycle 3 (±1) m` and directly for committed `MCycle m` / `NegMCycle m`. -/
theorem five_and_seven_x_one_four_and_five_cycles_master :
    -- 1. 5x ± 1 complete 1 ≤ m ≤ 5 classification (plus full non-primitive m = 4, 5)
    ((∀ k S x₀, IsPrimitiveOneCyclePM 5 1 k S x₀ ↔
        (k = 2 ∧ S = 5 ∧ x₀ = 1) ∨ (k = 3 ∧ S = 7 ∧ x₀ = 13)) ∧
      (∀ C : AxbMCycle 5 1 2, C.IsPrimitive →
        ((C.t 0 = 17 ∧ C.t 1 = 27) ∨ (C.t 0 = 27 ∧ C.t 1 = 17)) ∧ C.K = 3 ∧ C.S = 7) ∧
      (∀ C : AxbMCycle 5 1 3, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 5 1 4, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 5 1 5, ¬ C.IsPrimitive) ∧
      (∀ k S x₀, IsPrimitiveOneCyclePM 5 (-1) k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1) ∧
      (∀ C : AxbMCycle 5 (-1) 2, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 5 (-1) 3, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 5 (-1) 4, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 5 (-1) 5, ¬ C.IsPrimitive)) ∧
    -- 2. 7x ± 1 complete 1 ≤ m ≤ 4 classification
    ((∀ k S x₀, IsSevenOneCycle 1 k S x₀ ↔ k = 1 ∧ S = 3 ∧ x₀ = 1) ∧
      (∀ C : AxbMCycle 7 1 2, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 7 1 3, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 7 1 4, ¬ C.IsPrimitive) ∧
      (∀ k S x₀, ¬ IsSevenOneCycle (-1) k S x₀) ∧
      (AxbMCycle 7 (-1) 2 → False) ∧
      (AxbMCycle 7 (-1) 3 → False) ∧
      (AxbMCycle 7 (-1) 4 → False)) ∧
    -- 3. Standalone ZERO-N_0-sieve 3x ± 1 m = 2, 3, 4 classification
    ((∀ C : AxbMCycle 3 1 2, ∀ i, C.t i = 1) ∧
      (∀ C : AxbMCycle 3 1 3, ∀ i, C.t i = 1) ∧
      (∀ C : AxbMCycle 3 1 4, ∀ i, C.t i = 1) ∧
      (threeXMinusOneTwoCycle17.K = 7 ∧ threeXMinusOneTwoCycle17.S = 11 ∧
        threeXMinusOneTwoCycle17.IsPrimitive) ∧
      (∀ C : AxbMCycle 3 (-1) 2, C.IsPrimitive →
        ((C.t 0 = 17 ∧ C.t 1 = 41) ∨ (C.t 0 = 41 ∧ C.t 1 = 17)) ∧ C.K = 7 ∧ C.S = 11) ∧
      (∀ C : AxbMCycle 3 (-1) 3, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 3 (-1) 4, ¬ C.IsPrimitive) ∧
      (∀ C : MCycle 2, ∀ i, C.x i = 1) ∧
      (∀ C : MCycle 3, ∀ i, C.x i = 1) ∧
      (∀ C : MCycle 4, ∀ i, C.x i = 1) ∧
      (∀ C : NegMCycle 2, (∀ i, C.x i = 5) ∨
        (((C.x 0 = 17 ∧ C.x 1 = 41) ∨ (C.x 0 = 41 ∧ C.x 1 = 17)) ∧ C.K = 7 ∧ C.S = 11)) ∧
      (∀ C : NegMCycle 3, ∀ i, C.x i = 5) ∧
      (∀ C : NegMCycle 4, (∀ i, C.x i = 5) ∨
        (((C.x 0 = 17 ∧ C.x 1 = 41 ∧ C.x 2 = 17 ∧ C.x 3 = 41) ∨
          (C.x 0 = 41 ∧ C.x 1 = 17 ∧ C.x 2 = 41 ∧ C.x 3 = 17)) ∧ C.K = 14 ∧ C.S = 22))) :=
  ⟨five_x_complete_classification_le_5,
   seven_x_complete_classification_le_4,
   ⟨three_x_plus_one_two_cycles_complete_zero_sieve,
    three_x_plus_one_three_cycles_complete_zero_sieve,
    three_x_plus_one_four_cycles_complete_zero_sieve,
    threeXMinusOneTwoCycle17_props,
    three_x_minus_one_primitive_two_cycles_zero_sieve,
    three_x_minus_one_no_primitive_three_four_zero_sieve.1,
    three_x_minus_one_no_primitive_three_four_zero_sieve.2,
    mCycle_and_negMCycle_two_three_four_zero_sieve.1,
    mCycle_and_negMCycle_two_three_four_zero_sieve.2.1,
    mCycle_and_negMCycle_two_three_four_zero_sieve.2.2.1,
    mCycle_and_negMCycle_two_three_four_zero_sieve.2.2.2.1,
    mCycle_and_negMCycle_two_three_four_zero_sieve.2.2.2.2.1,
    mCycle_and_negMCycle_two_three_four_zero_sieve.2.2.2.2.2⟩⟩

end MasterCapstone

end FiveAndSevenXOneFourAndFiveCycles

end
