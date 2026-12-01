module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.SubsteppedSixFactorRhinLog23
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
# Unconditional ZERO-PNT / ZERO-`N_0`-Sieve Next-Frontier `m`-Cycle Classifications:
# `3x ± 1` (`m = 5, 6`), `5x ± 1` (`m = 6`), and `7x ± 1` (`m = 5`)

This standalone module pushes unconditional positive `m`-cycle classification for `ax ± 1` maps to
the next frontier — with **ZERO Prime Number Theorem**, **ZERO Baker's theorem**, and **ZERO `N_0`
bounded `ReachesOne` / `2^{20}` sieve**, using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`) and default heartbeats:

1. **§0. Shared Bounds, Universal 3-Case Smooth-Log Unimodular Farey Engine, Chunked `T_max`,
   and `m`-Drop Syracuse Verifier**:
   - 15-digit `log3_bounds_15` (from 50-digit `Log23CF`) and 5-digit geometric valley-exponent
     bounds `geom_sum_bounds_next` for `(3, 5), (3, 6), (5, 6), (7, 5)`.
   - Universal 3-case unimodular Farey elimination engine `farey_unimod_elim_core` paired with
     smooth-rational log certificates `log_le_of_smooth_div` (all exponents `≤ 45`), eliminating
     every non-endpoint and endpoint simultaneously for all `a ∈ {3, 5, 7}` and both `b = ±1`.
   - Depth-safe chunked pure-`ℕ` `T_max` checkers (`checkTMaxPlusChunks`, `checkTMaxMinusChunks`)
     running up to `K_small = 1,628` in default heartbeats.
   - Balanced-binary `m`-drop early-exit Syracuse checker (`syrDropRunPow`, `syrCheckDrop`,
     `checkOddRangeDrop`), executing up to `2^5 = 32` steps in recursion depth `5` and
     unconditionally ruling out any odd start `x₀` that drops `< x₀` or consumes all `m` peak
     drops (`4 ∣ a x ± 1`) without returning to `x₀` (terminating in `≤ 31` steps with `v_2 ≤ 14`
     across all 8 maps).

2. **§1. ZERO-`N_0`-Sieve `3x ± 1` Complete Classification for `m = 5` & `m = 6`**
   (powered by `SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat`,
   `A = 8 log 10`, `B = 8.86`, with ZERO bounded `ReachesOne` sieve):
   - **`m = 5`**: `K_max = 1,935` → 3 unimodular Farey brackets (`[150..199]`, `[200..305]`,
     `[306..2,300]`) → `K_small = 149` → `T_max = 685 / 2,394` → `syrCheckDrop ≤ 17 / 21` steps:
     * `3x + 1`: `5×{1}` ONLY (**ZERO** primitive `5`-cycles).
     * `3x - 1`: `5×{5}` ONLY (**ZERO** primitive `5`-cycles; `{17, 41}` cannot close in odd `m = 5`).
   - **`m = 6`**: `K_max = 3,381` → 3 unimodular Farey brackets (`[317..358]`, `[359..664]`,
     `[665..3,630]`) → `K_small = 316` → `T_max = 5,868 / 2,873` → `syrCheckDrop ≤ 24 / 23` steps:
     * `3x + 1`: `6×{1}` ONLY (**ZERO** primitive `6`-cycles).
     * `3x - 1`: `6×{5}` or `3×{17, 41}` (`K = 21, S = 33`; **ZERO** primitive `6`-cycles).
   - Direct bridges `mCycle_to_axbMCycle` & `negMCycle_to_axbMCycle` lifting all 4 results directly
     to committed `MCycle 5`, `MCycle 6`, `NegMCycle 5`, and `NegMCycle 6`.

3. **§2. ZERO-PNT `5x ± 1` `m = 6` Complete Classification**
   (powered by `effective_linear_form_log2_log5_ge10`):
   - `K_max = 75,576` → 2 unimodular Farey brackets (`[1,629..2,717]`, `[2,718..76,572]`) →
     `K_small = 1,628` → `T_max = 12,278 / 2,796` → `syrCheckDrop ≤ 29 / 31` steps:
     * `5x + 1`: `6×{1}`, `6×{13}`, or `3×{17, 27}` (`K = 9, S = 21`; **ZERO** primitive `6`-cycles).
     * `5x - 1`: `6×{1}` ONLY (**ZERO** primitive `6`-cycles).

4. **§3. ZERO-PNT `7x ± 1` `m = 5` Complete Classification**
   (powered by `log2357_effective_linear_form_log2_log7`):
   - `K_max = 6,550,920` → 4 unimodular Farey brackets (`[1,269..1,821]`, `[1,822..2,392]`,
     `[2,393..5,356]`, `[5,357..7,893,842]`) → `K_small = 1,268` → `T_max = 4,249 / 1,432` →
     `syrCheckDrop ≤ 26 / 24` steps:
     * `7x + 1`: `5×{1}` ONLY (**ZERO** primitive `5`-cycles).
     * `7x - 1`: **`AxbMCycle 7 (-1) 5 → False`** (**EMPTY** — ZERO positive `5`-cycles at all!).

5. **§4. Master Capstone**: `six_cycles_and_seven_x_five_cycles_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles

namespace SixCyclesAndSevenXFiveCyclesZeroPNT

/-!
## §0. Shared Bounds, 3-Case Smooth-Log Unimodular Farey Engine, Chunked `T_max`, & `m`-Drop Verifier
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
`D(a, m) = ∑_{j=0}^{m-1} (log a / log 2)^j` for `(3, 5)`, `(3, 6)`, `(5, 6)`, and `(7, 5)`. -/
theorem geom_sum_bounds_next :
    (∑ j ∈ Finset.range 5, (Real.log 3 / Real.log 2) ^ j) < (1538935 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 6, (Real.log 3 / Real.log 2) ^ j) < (2539153 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 6, (Real.log 5 / Real.log 2) ^ j) < (11778895 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 5, (Real.log 7 / Real.log 2) ^ j) < (9592801 : ℝ) / 100000 := by
  obtain ⟨h2lo, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h3hi h5hi h7hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth3_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth5_pos : 0 < Real.log 5 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth7_pos : 0 < Real.log 7 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth3 : Real.log 3 / Real.log 2 < (158496251 : ℝ) / 10 ^ 8 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hth5 : Real.log 5 / Real.log 2 < (2321928095 : ℝ) / 10 ^ 9 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hth7 : Real.log 7 / Real.log 2 < (2807354923 : ℝ) / 10 ^ 9 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hpow_lt : ∀ {x y : ℝ} (n : ℕ), 0 < x → x < y → 1 ≤ n → x ^ n < y ^ n :=
    fun n hx hxy hn => pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3_2 := hpow_lt 2 hth3_pos hth3 (by omega)
    have h3_3 := hpow_lt 3 hth3_pos hth3 (by omega)
    have h3_4 := hpow_lt 4 hth3_pos hth3 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h3_2 h3_3 h3_4 ⊢; linarith
  · have h3_2 := hpow_lt 2 hth3_pos hth3 (by omega)
    have h3_3 := hpow_lt 3 hth3_pos hth3 (by omega)
    have h3_4 := hpow_lt 4 hth3_pos hth3 (by omega)
    have h3_5 := hpow_lt 5 hth3_pos hth3 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h3_2 h3_3 h3_4 h3_5 ⊢; linarith
  · have h5_2 := hpow_lt 2 hth5_pos hth5 (by omega)
    have h5_3 := hpow_lt 3 hth5_pos hth5 (by omega)
    have h5_4 := hpow_lt 4 hth5_pos hth5 (by omega)
    have h5_5 := hpow_lt 5 hth5_pos hth5 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h5_2 h5_3 h5_4 h5_5 ⊢; linarith
  · have h7_2 := hpow_lt 2 hth7_pos hth7 (by omega)
    have h7_3 := hpow_lt 3 hth7_pos hth7 (by omega)
    have h7_4 := hpow_lt 4 hth7_pos hth7 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at h7_2 h7_3 h7_4 ⊢; linarith

/-- Elementary smooth-rational tangent upper bound on `Real.log M`:
writing `R = num / den` with `num = 2^a2 * 3^a3 * 5^a5 * 7^a7` and `den = 3^b3 * 5^b5 * 7^b7`,
`log M ≤ log R + (M * den / num - 1)` with all exponents in `ℕ`. -/
private theorem log_le_of_smooth_div {M num den : ℝ} {a2 a3 a5 a7 b3 b5 b7 : ℕ}
    (hM_pos : 0 < M) (hnum_pos : 0 < num) (hden_pos : 0 < den)
    (hnum : num = (2 : ℝ) ^ a2 * (3 : ℝ) ^ a3 * (5 : ℝ) ^ a5 * (7 : ℝ) ^ a7)
    (hden : den = (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7) :
    Real.log M ≤ (a2 : ℝ) * Real.log 2 + ((a3 : ℝ) - (b3 : ℝ)) * Real.log 3 +
      ((a5 : ℝ) - (b5 : ℝ)) * Real.log 5 + ((a7 : ℝ) - (b7 : ℝ)) * Real.log 7 +
      (M * den / num - 1) := by
  have harg : M = (num / den) * (M * den / num) := by
    field_simp [ne_of_gt hnum_pos, ne_of_gt hden_pos]
  have hR_pos : 0 < num / den := div_pos hnum_pos hden_pos
  have hrat_pos : 0 < M * den / num := div_pos (mul_pos hM_pos hden_pos) hnum_pos
  have htan := Real.log_le_sub_one_of_pos hrat_pos
  have hlog_num : Real.log num = (a2 : ℝ) * Real.log 2 + (a3 : ℝ) * Real.log 3 +
      (a5 : ℝ) * Real.log 5 + (a7 : ℝ) * Real.log 7 := by
    rw [hnum,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog_den : Real.log den = (b3 : ℝ) * Real.log 3 + (b5 : ℝ) * Real.log 5 +
      (b7 : ℝ) * Real.log 7 := by
    rw [hden,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
  have hlogM : Real.log M = Real.log num - Real.log den + Real.log (M * den / num) := by
    conv_lhs => rw [harg]
    rw [Real.log_mul (ne_of_gt hR_pos) (ne_of_gt hrat_pos),
        Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
  rw [hlogM, hlog_num, hlog_den]
  linarith

/-- **Universal 3-Case Smooth-Log Unimodular Farey Elimination Core**:
for ANY `a ∈ {3, 5, 7}`, `m ≥ 1`, `K ≥ lo ≥ 1`, `u ≥ 2`, and unimodular bracket
`pL / qL < log_2 a < pR / qR` (`pR * qL = pL * qR + 1`) with `K ≤ qL + qR - 1`:
1. If `S * qL ≤ K * pL`, then `K * log a - S * log 2 ≥ lo * gL / qL > 0`, forcing `b = -1` and
   `u < m * qL / (lo * gL)`, contradicted by `log(m * qL / (lo * gL)) ≤ lo * log 2 / D < log u`.
2. If `K * pR ≤ S * qR`, then `S * log 2 - K * log a ≥ lo * gR / qR > 0`, forcing `b = +1` and
   `u < 1 + m * qR / (lo * gR)`, contradicted by `log(1 + m * qR / (lo * gR)) ≤ lo * log 2 / D < log u`.
3. Otherwise `K * pL < S * qL` and `S * qR < K * pR`, so unimodularity forces `K ≥ qL + qR`! -/
theorem farey_unimod_elim_core {a m K S u lo pL qL pR qR : ℕ} {D gL gR : ℝ}
    (hm : 1 ≤ m) (hlo_pos : 1 ≤ lo) (hu2 : 2 ≤ u) (hD_pos : 0 < D)
    (hKlog : (K : ℝ) * Real.log 2 < D * Real.log (u : ℝ))
    (hside :
      (0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ) ∧
        (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ) < (m : ℝ) / ((u : ℝ) - 1)) ∨
      (0 < (K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2 ∧
        (K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2 < (m : ℝ) / (u : ℝ)))
    (hqL_pos : 1 ≤ qL) (hqR_pos : 1 ≤ qR)
    (hunimod : pR * qL = pL * qR + 1)
    (hK_lo : lo ≤ K) (hK_hi : K ≤ qL + qR - 1)
    (hgapL : gL < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) (hgL_pos : 0 < gL)
    (hgapR : gR < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) (hgR_pos : 0 < gR)
    (hlogL : Real.log ((m : ℝ) * (qL : ℝ) / ((lo : ℝ) * gL)) ≤ (lo : ℝ) * Real.log 2 / D)
    (hlogR : Real.log (1 + (m : ℝ) * (qR : ℝ) / ((lo : ℝ) * gR)) ≤ (lo : ℝ) * Real.log 2 / D) :
    False := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hu1_pos : (0 : ℝ) < (u : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
    linarith
  have hloR_pos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo_pos
  have hKR_ge : (lo : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_lo
  have hlo_lt_logu : (lo : ℝ) * Real.log 2 / D < Real.log (u : ℝ) := by
    rw [div_lt_iff₀ hD_pos]
    have hmul : (lo : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hKR_ge (le_of_lt hlog2_pos)
    linarith
  by_cases hL : S * qL ≤ K * pL
  · -- Case 1: S / K ≤ pL / qL ⇒ K log a - S log 2 > lo * gL / qL > 0
    have hdiff_nn : (0 : ℝ) ≤ (K : ℝ) * (pL : ℝ) - (S : ℝ) * (qL : ℝ) := by
      have hR : (S : ℝ) * (qL : ℝ) ≤ (K : ℝ) * (pL : ℝ) := by exact_mod_cast hL
      linarith
    have hqL_R : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL_pos
    have hid : (qL : ℝ) * ((K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2) =
        ((K : ℝ) * (pL : ℝ) - (S : ℝ) * (qL : ℝ)) * Real.log 2 +
        (K : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by ring
    have h1 : (0 : ℝ) ≤ ((K : ℝ) * (pL : ℝ) - (S : ℝ) * (qL : ℝ)) * Real.log 2 :=
      mul_nonneg hdiff_nn (le_of_lt hlog2_pos)
    have h2 : (lo : ℝ) * gL < (K : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by
      calc (lo : ℝ) * gL ≤ (K : ℝ) * gL := mul_le_mul_of_nonneg_right hKR_ge (le_of_lt hgL_pos)
        _ < (K : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) :=
            mul_lt_mul_of_pos_left hgapL (lt_of_lt_of_le hloR_pos hKR_ge)
    have hlf_gt : (lo : ℝ) * gL / (qL : ℝ) < (K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2 := by
      rw [div_lt_iff₀ hqL_R, mul_comm]; linarith
    have hrate_pos : 0 < (lo : ℝ) * gL / (qL : ℝ) := by positivity
    rcases hside with ⟨hpos_plus, _⟩ | ⟨_, hub_minus⟩
    · linarith
    · have hML_pos : 0 < (m : ℝ) * (qL : ℝ) / ((lo : ℝ) * gL) := by positivity
      have hu_gt : (m : ℝ) * (qL : ℝ) / ((lo : ℝ) * gL) < (u : ℝ) :=
        (Real.log_lt_log_iff hML_pos hu_pos).mp (lt_of_le_of_lt hlogL hlo_lt_logu)
      have hcontr : (m : ℝ) / (u : ℝ) < (lo : ℝ) * gL / (qL : ℝ) := by
        rw [div_lt_div_iff₀ hu_pos hqL_R]
        have hmul := (div_lt_iff₀ (mul_pos hloR_pos hgL_pos)).mp hu_gt
        linarith
      linarith
  · by_cases hR : K * pR ≤ S * qR
    · -- Case 2: pR / qR ≤ S / K ⇒ S log 2 - K log a > lo * gR / qR > 0
      have hdiff_nn : (0 : ℝ) ≤ (S : ℝ) * (qR : ℝ) - (K : ℝ) * (pR : ℝ) := by
        have hRR : (K : ℝ) * (pR : ℝ) ≤ (S : ℝ) * (qR : ℝ) := by exact_mod_cast hR
        linarith
      have hqR_R : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR_pos
      have hid : (qR : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ)) =
          ((S : ℝ) * (qR : ℝ) - (K : ℝ) * (pR : ℝ)) * Real.log 2 +
          (K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by ring
      have h1 : (0 : ℝ) ≤ ((S : ℝ) * (qR : ℝ) - (K : ℝ) * (pR : ℝ)) * Real.log 2 :=
        mul_nonneg hdiff_nn (le_of_lt hlog2_pos)
      have h2 : (lo : ℝ) * gR < (K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by
        calc (lo : ℝ) * gR ≤ (K : ℝ) * gR := mul_le_mul_of_nonneg_right hKR_ge (le_of_lt hgR_pos)
          _ < (K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) :=
              mul_lt_mul_of_pos_left hgapR (lt_of_lt_of_le hloR_pos hKR_ge)
      have hlf_gt : (lo : ℝ) * gR / (qR : ℝ) < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ) := by
        rw [div_lt_iff₀ hqR_R, mul_comm]; linarith
      have hrate_pos : 0 < (lo : ℝ) * gR / (qR : ℝ) := by positivity
      rcases hside with ⟨_, hub_plus⟩ | ⟨hpos_minus, _⟩
      · have hMR_pos : 0 < 1 + (m : ℝ) * (qR : ℝ) / ((lo : ℝ) * gR) := by positivity
        have hu_gt : 1 + (m : ℝ) * (qR : ℝ) / ((lo : ℝ) * gR) < (u : ℝ) :=
          (Real.log_lt_log_iff hMR_pos hu_pos).mp (lt_of_le_of_lt hlogR hlo_lt_logu)
        have hcontr : (m : ℝ) / ((u : ℝ) - 1) < (lo : ℝ) * gR / (qR : ℝ) := by
          rw [div_lt_div_iff₀ hu1_pos hqR_R]
          have hsub : (m : ℝ) * (qR : ℝ) / ((lo : ℝ) * gR) < (u : ℝ) - 1 := by linarith
          have hmul := (div_lt_iff₀ (mul_pos hloR_pos hgR_pos)).mp hsub
          linarith
        linarith
      · linarith
    · -- Case 3: Strict interior pL / qL < S / K < pR / qR ⇒ K ≥ qL + qR
      have hgeL : K * pL ≤ S * qL := by omega
      have hleR : S * qR ≤ K * pR := by omega
      have hA : 1 ≤ S * qL - K * pL := by omega
      have hB : 1 ≤ K * pR - S * qR := by omega
      have hsum_id : (S * qL - K * pL) * qR + (K * pR - S * qR) * qL = K := by
        zify [hgeL, hleR]
        have hunimZ : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast hunimod
        calc ((S : ℤ) * qL - K * pL) * qR + (K * pR - S * qR) * qL
            = (K : ℤ) * ((pR : ℤ) * qL - pL * qR) := by ring
          _ = (K : ℤ) * 1 := by rw [hunimZ]; ring
          _ = (K : ℤ) := by ring
      have h1' : qR ≤ (S * qL - K * pL) * qR := Nat.le_mul_of_pos_left qR hA
      have h2' : qL ≤ (K * pR - S * qR) * qL := Nat.le_mul_of_pos_left qL hB
      omega

/-- Wrapper of `farey_unimod_elim_core` for `AxbMCycle a b m` with `5 ≤ a` odd. -/
theorem axb_farey_unimod_elim {a m : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (hm2 : 2 ≤ m)
    (C : AxbMCycle a b m) {D gL gR : ℝ} (hD_pos : 0 < D)
    (hD_ub : (∑ j ∈ Finset.range m, (Real.log (a : ℝ) / Real.log 2) ^ j) < D)
    {lo pL qL pR qR : ℕ}
    (hlo_pos : 1 ≤ lo) (hqL_pos : 1 ≤ qL) (hqR_pos : 1 ≤ qR)
    (hunimod : pR * qL = pL * qR + 1)
    (hK_lo : lo ≤ C.K) (hK_hi : C.K ≤ qL + qR - 1)
    (hgapL : gL < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) (hgL_pos : 0 < gL)
    (hgapR : gR < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) (hgR_pos : 0 < gR)
    (hlogL : Real.log ((m : ℝ) * (qL : ℝ) / ((lo : ℝ) * gL)) ≤ (lo : ℝ) * Real.log 2 / D)
    (hlogR : Real.log (1 + (m : ℝ) * (qR : ℝ) / ((lo : ℝ) * gR)) ≤ (lo : ℝ) * Real.log 2 / D) :
    False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha hb i₀
  have hu_log_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog : (C.K : ℝ) * Real.log 2 < D * Real.log (C.u i₀ : ℝ) :=
    lt_trans (C.K_mul_log2_lt_sum_geom_mul_log_u ha ha_odd hb hm2 i₀)
      (mul_lt_mul_of_pos_right hD_ub hu_log_pos)
  have hside :
      (0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) ∧
        (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) < (m : ℝ) / ((C.u i₀ : ℝ) - 1)) ∨
      (0 < (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 ∧
        (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ)) := by
    rcases hb with rfl | rfl
    · obtain ⟨_, _, hpos, hub⟩ := C.plus_product_and_linear_form ha ha_odd i₀ hmin
      exact Or.inl ⟨hpos, hub⟩
    · obtain ⟨_, _, hpos, hub⟩ := C.minus_product_and_linear_form ha ha_odd i₀ hmin
      exact Or.inr ⟨hpos, hub⟩
  exact farey_unimod_elim_core (by omega) hlo_pos hu2 hD_pos hKlog hside
    hqL_pos hqR_pos hunimod hK_lo hK_hi hgapL hgL_pos hgapR hgR_pos hlogL hlogR

/-! ### Chunked Depth-Safe Pure-`ℕ` `T_max` Verifiers (`b = +1` and `b = -1`) -/

/-- One block of `steps` iterations of the `b = +1` pure-`ℕ` `T_max` check, returning `some (aK', p2')`
on success so consecutive blocks chain with bounded recursion depth. -/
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

/-- Generic monotone `t_min < Tcert` bound for `b = +1` from `checkTMaxPlusChunks`. -/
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

/-- Generic monotone `t_min < Tcert` bound for `b = -1` from `checkTMaxMinusChunks`. -/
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

/-! ### Balanced-Binary `m`-Drop Early-Exit Syracuse Orbit Verifier (`syrDropRunPow`, `syrCheckDrop`) -/

/-- State of the balanced binary-tree `m`-drop Syracuse verifier. -/
inductive SyrDropState where
  | done : SyrDropState
  | fail : SyrDropState
  | running (cur dropsLeft : ℕ) : SyrDropState
  deriving DecidableEq

/-- Single `m`-drop Syracuse step: `.done` on drop `< x0` or on consuming the final (`≤ 1`) peak
drop (`4 ∣ a * cur ± 1`) without returning to `x0`; `.fail` on return `= x0` or excess `v_2`. -/
def syrDropStep1 (a : ℕ) (isPlus : Bool) (x0 : ℕ) : SyrDropState → SyrDropState
  | .done => .done
  | .fail => .fail
  | .running cur dropsLeft =>
    let y := if isPlus then a * cur + 1 else a * cur - 1
    let nxt := strip2Fast 4 y
    if nxt % 2 = 0 then .fail
    else if nxt < x0 then .done
    else if nxt == x0 then .fail
    else if y % 4 = 0 then
      if dropsLeft ≤ 1 then .done
      else .running nxt (dropsLeft - 1)
    else .running nxt dropsLeft

/-- Execute up to `2 ^ stepDepth` Syracuse steps in recursion depth `stepDepth` (short-circuiting
immediately on `.done` / `.fail`). -/
def syrDropRunPow (a : ℕ) (isPlus : Bool) (x0 : ℕ) : ℕ → SyrDropState → SyrDropState
  | 0, st => syrDropStep1 a isPlus x0 st
  | k + 1, st =>
    match syrDropRunPow a isPlus x0 k st with
    | .running cur' drops' => syrDropRunPow a isPlus x0 k (.running cur' drops')
    | other => other

/-- **`m`-Drop Early-Exit Syracuse Checker**:
returns `true` iff within `2 ^ stepDepth` odd Syracuse steps from `x0` (recursion depth `stepDepth`)
the orbit either drops `< x0` OR consumes all `m` peak drops (`4 ∣ a * cur ± 1`) without returning
to `x0`. -/
def syrCheckDrop (a : ℕ) (isPlus : Bool) (x0 stepDepth cur dropsLeft : ℕ) : Bool :=
  syrDropRunPow a isPlus x0 stepDepth (.running cur dropsLeft) == .done

/-- Balanced binary checker over odd integers `2 * j + 1` (`j ∈ [lo, hi]`) using `syrCheckDrop`. -/
def checkOddRangeDrop (a : ℕ) (isPlus : Bool) (stepDepth m : ℕ) (isExcl : ℕ → Bool)
    (lo hi : ℕ) : ℕ → Bool
  | 0 =>
    if lo > hi then true
    else if lo == hi then
      let x := 2 * lo + 1
      if isExcl x then true else syrCheckDrop a isPlus x stepDepth x m
    else false
  | f + 1 =>
    if lo > hi then true
    else if lo == hi then
      let x := 2 * lo + 1
      if isExcl x then true else syrCheckDrop a isPlus x stepDepth x m
    else
      let mid := (lo + hi) / 2
      checkOddRangeDrop a isPlus stepDepth m isExcl lo mid f &&
      checkOddRangeDrop a isPlus stepDepth m isExcl (mid + 1) hi f

theorem checkOddRangeDrop_sound (a : ℕ) (isPlus : Bool) (stepDepth m : ℕ) (isExcl : ℕ → Bool) :
    ∀ depth lo hi,
      checkOddRangeDrop a isPlus stepDepth m isExcl lo hi depth = true →
      ∀ j, lo ≤ j → j ≤ hi → isExcl (2 * j + 1) = false →
        syrCheckDrop a isPlus (2 * j + 1) stepDepth (2 * j + 1) m = true := by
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

private theorem syrDropStep1_sound {a m : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r)
    (r used : ℕ) (hused : used < m)
    (hblk : (cycleOddState C i₀ r).1 = shiftIdx C.hm i₀ used) :
    syrDropStep1 a (b == 1) (C.t i₀) (.running (cycleOddSeq C i₀ r) (m - used)) = .fail ∨
    ∃ used', used' < m ∧
      (cycleOddState C i₀ (r + 1)).1 = shiftIdx C.hm i₀ used' ∧
      syrDropStep1 a (b == 1) (C.t i₀) (.running (cycleOddSeq C i₀ r) (m - used)) =
        .running (cycleOddSeq C i₀ (r + 1)) (m - used') := by
  unfold syrDropStep1
  dsimp only
  set y := if b == 1 then a * cycleOddSeq C i₀ r + 1 else a * cycleOddSeq C i₀ r - 1
  set nxt := strip2Fast 4 y
  by_cases hev : nxt % 2 = 0
  · simp [hev]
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
    · simp [hhit]
    · have hbeq : (nxt == C.t i₀) = false := beq_false_of_ne hhit
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases hcases with ⟨_, _, hy4, hst'⟩ | ⟨_, _, hy4, hst'⟩
      · change y % 4 ≠ 0 at hy4
        simp only [hy4, ↓reduceIte]
        exact Or.inr ⟨used, hused, by rw [hst', hblk], by rw [hnxt_eq]⟩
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
        refine Or.inr ⟨used + 1, by omega, by rw [hst', hblk, ← shiftIdx_succ], ?_⟩
        rw [hnxt_eq, show m - used - 1 = m - (used + 1) by omega]

private theorem syrDropRunPow_sound {a m : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) :
    ∀ k r used, used < m →
      (cycleOddState C i₀ r).1 = shiftIdx C.hm i₀ used →
      syrDropRunPow a (b == 1) (C.t i₀) k (.running (cycleOddSeq C i₀ r) (m - used)) = .fail ∨
      ∃ used', used' < m ∧
        (cycleOddState C i₀ (r + 2 ^ k)).1 = shiftIdx C.hm i₀ used' ∧
        syrDropRunPow a (b == 1) (C.t i₀) k (.running (cycleOddSeq C i₀ r) (m - used)) =
          .running (cycleOddSeq C i₀ (r + 2 ^ k)) (m - used') := by
  intro k
  induction k with
  | zero =>
    intro r used hused hblk
    simpa [syrDropRunPow, pow_zero] using syrDropStep1_sound ha_odd hb C i₀ hge r used hused hblk
  | succ k ih =>
    intro r used hused hblk
    unfold syrDropRunPow
    rcases ih r used hused hblk with hfail | ⟨used₁, hused₁, hblk₁, hrun₁⟩
    · rw [hfail]; exact Or.inl rfl
    · rw [hrun₁]
      dsimp only
      rcases ih (r + 2 ^ k) used₁ hused₁ hblk₁ with hfail₂ | ⟨used₂, hused₂, hblk₂, hrun₂⟩
      · exact Or.inl hfail₂
      · have hsum : r + 2 ^ k + 2 ^ k = r + 2 ^ (k + 1) := by
          rw [Nat.add_assoc, ← two_mul, ← pow_succ']
        rw [hsum] at hblk₂ hrun₂
        exact Or.inr ⟨used₂, hused₂, hblk₂, hrun₂⟩

/-- **Soundness of `syrCheckDrop`**: for any `AxbMCycle a b m` staying `≥ C.t i₀`,
`syrCheckDrop a (b == 1) (C.t i₀) stepDepth (C.t i₀) m = false` for all `stepDepth`. -/
theorem syrCheckDrop_false_of_cycle {a m : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) (stepDepth : ℕ) :
    syrCheckDrop a (b == 1) (C.t i₀) stepDepth (C.t i₀) m = false := by
  unfold syrCheckDrop
  have h0 := syrDropRunPow_sound ha_odd hb C i₀ hge stepDepth 0 0 (by have := C.hm; omega)
    (by rw [shiftIdx_zero]; rfl)
  have hseq0 : cycleOddSeq C i₀ 0 = C.t i₀ := by
    unfold cycleOddSeq cycleOddState; simp [compIterPM_zero]
  rw [hseq0, Nat.sub_zero] at h0
  rcases h0 with hfail | ⟨_, _, _, hrun⟩
  · rw [hfail]; rfl
  · rw [hrun]; rfl

private theorem syrCheckDrop_false_of_cycle_plus {a m : ℕ}
    (ha_odd : a % 2 = 1) (C : AxbMCycle a 1 m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) (stepDepth : ℕ) :
    syrCheckDrop a true (C.t i₀) stepDepth (C.t i₀) m = false := by
  simpa [show ((1 : ℤ) == 1) = true by decide] using
    syrCheckDrop_false_of_cycle ha_odd (Or.inl rfl) C i₀ hge stepDepth

private theorem syrCheckDrop_false_of_cycle_minus {a m : ℕ}
    (ha_odd : a % 2 = 1) (C : AxbMCycle a (-1) m) (i₀ : Fin m)
    (hge : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r) (stepDepth : ℕ) :
    syrCheckDrop a false (C.t i₀) stepDepth (C.t i₀) m = false := by
  simpa [show ((-1 : ℤ) == 1) = false by decide] using
    syrCheckDrop_false_of_cycle ha_odd (Or.inr rfl) C i₀ hge stepDepth

end SharedEngines

/-!
## §1. ZERO-`N_0`-Sieve `3x ± 1` Complete Classifications for `m = 5` and `m = 6`
-/

section ThreeXFiveAndSixCycles

private theorem compIterPM_three_minus_one_fixed : ∀ j : ℕ, compIterPM 3 (-1) j 1 = 1
  | 0 => rfl
  | j + 1 => by
      rw [compIterPM_succ, compIterPM_three_minus_one_fixed j]
      decide

/-- Every valley `C.t i` of an `AxbMCycle 3 (-1) m` satisfies `3 ≤ C.t i`. -/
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

/-- Wrapper of `farey_unimod_elim_core` for `AxbMCycle 3 b m`. -/
theorem three_farey_unimod_elim {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1) (hm2 : 2 ≤ m)
    (C : AxbMCycle 3 b m) {D gL gR : ℝ} (hD_pos : 0 < D)
    (hD_ub : (∑ j ∈ Finset.range m, (Real.log 3 / Real.log 2) ^ j) < D)
    {lo pL qL pR qR : ℕ}
    (hlo_pos : 1 ≤ lo) (hqL_pos : 1 ≤ qL) (hqR_pos : 1 ≤ qR)
    (hunimod : pR * qL = pL * qR + 1)
    (hK_lo : lo ≤ C.K) (hK_hi : C.K ≤ qL + qR - 1)
    (hgapL : gL < (qL : ℝ) * Real.log 3 - (pL : ℝ) * Real.log 2) (hgL_pos : 0 < gL)
    (hgapR : gR < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log 3) (hgR_pos : 0 < gR)
    (hlogL : Real.log ((m : ℝ) * (qL : ℝ) / ((lo : ℝ) * gL)) ≤ (lo : ℝ) * Real.log 2 / D)
    (hlogR : Real.log (1 + (m : ℝ) * (qR : ℝ) / ((lo : ℝ) * gR)) ≤ (lo : ℝ) * Real.log 2 / D) :
    False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 : 2 ≤ C.u i₀ := three_u_ge_two hb C i₀
  have hu_log_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog : (C.K : ℝ) * Real.log 2 < D * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb hm2 C i₀)
      (mul_lt_mul_of_pos_right hD_ub hu_log_pos)
  have hside :
      (0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (3 : ℕ) ∧
        (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (3 : ℕ) < (m : ℝ) / ((C.u i₀ : ℝ) - 1)) ∨
      (0 < (C.K : ℝ) * Real.log (3 : ℕ) - (C.S : ℝ) * Real.log 2 ∧
        (C.K : ℝ) * Real.log (3 : ℕ) - (C.S : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ)) := by
    rcases hb with rfl | rfl
    · obtain ⟨_, _, hpos, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
      exact Or.inl ⟨by simpa using hpos, by simpa using hub⟩
    · obtain ⟨_, _, hpos, hub⟩ := three_minus_product_and_linear_form C i₀ hmin
      exact Or.inr ⟨by simpa using hpos, by simpa using hub⟩
  exact farey_unimod_elim_core (a := 3) (by omega) hlo_pos hu2 hD_pos hKlog hside
    hqL_pos hqR_pos hunimod hK_lo hK_hi
    (by simpa using hgapL) hgL_pos (by simpa using hgapR) hgR_pos hlogL hlogR

/-- Exponential-form bridge from committed `SubsteppedSixFactorRhinLog23` Family A
(`(10 : ℝ)^(-8) * K^(-8.86) ≤ |S log 2 - K log 3|`) to `K_lt_of_exp_cutoff`. -/
private theorem substepped_familyA_exp_bound {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  have hgap := three_abs_linear_form_lt hb C i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
    rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
  rw [div_eq_mul_inv, ← Real.rpow_neg hK_nn, ← h10_exp]
  exact le_trans hlf (le_of_lt hgap)

/-- Exact `{2, 3, 5}`-smooth identity `log ((10 / 9) * 5) = log 2 + 2 log 5 - 2 log 3`. -/
private theorem log_ten_ninths_mul_five :
    Real.log ((10 : ℝ) / 9 * (5 : ℝ)) = Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 := by
  have harg : (10 : ℝ) / 9 * (5 : ℝ) = ((2 : ℝ) * (5 : ℝ) ^ 2) / (3 : ℝ) ^ 2 := by norm_num
  rw [harg, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  push_cast; ring

/-- Exact `{2, 3, 5}`-smooth identity `log ((10 / 9) * 6) = 2 log 2 + log 5 - log 3`. -/
private theorem log_ten_ninths_mul_six :
    Real.log ((10 : ℝ) / 9 * (6 : ℝ)) = 2 * Real.log 2 + Real.log 5 - Real.log 3 := by
  have harg : (10 : ℝ) / 9 * (6 : ℝ) = ((2 : ℝ) ^ 2 * (5 : ℝ)) / (3 : ℝ) := by norm_num
  rw [harg, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  push_cast; ring

/-- Exclusion predicate for `3x - 1`: `{1, 5, 17}`. -/
def isExcl3m1 (x : ℕ) : Bool := (x == 1) || (x == 5) || (x == 17)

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

/-! ### Pillar 1: ZERO-`N_0`-Sieve `3x ± 1` `m = 5` (`K_max = 1,935`, `K_small = 149`) -/

/-- **ZERO-`N_0` `K ≤ 1,935` Cutoff for `3x ± 1` `5`-Cycles** via `SubsteppedSixFactorRhinLog23` Family A. -/
theorem three_x_five_cycle_K_le_1935 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 5) : C.K ≤ 1935 := by
  by_contra hgt
  have hK : 1936 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_next).1
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := three_u_ge_two hb C i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((1538935 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb (by omega) C i₀)
      (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (1936 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (three_u_ge_two hb C i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, _⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h5lo h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Smooth bound on log 1936 via R = 2^8 * 7^6 / 5^6 = 30118144 / 15625
  have hlog1936 := log_le_of_smooth_div (M := 1936) (num := 30118144) (den := 15625)
    (a2 := 8) (a3 := 0) (a5 := 0) (a7 := 6) (b3 := 0) (b5 := 6) (b7 := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hlog1936
  have hlogCm : Real.log ((10 : ℝ) / 9 * (5 : ℝ)) ≤
      Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 := le_of_eq log_ten_ninths_mul_five
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 5) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (1538935 : ℝ) / 100000)
    (K₀ := 1936) (logCm := Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (1936 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **Unimodular Farey Reduction for `3x ± 1` `5`-Cycles (`K ≤ 149`)**:
3 unimodular brackets `[150..199]`, `[200..305]`, `[306..2,300]` eliminate every `150 ≤ K ≤ 1,935`. -/
theorem three_x_five_cycle_K_le_149 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 5) : C.K ≤ 149 := by
  have hKmax := three_x_five_cycle_K_le_1935 hb C
  have hD := (geom_sum_bounds_next).1
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  by_contra hgt
  by_cases h1 : C.K ≤ 199
  · -- Bracket 1: [150..199], (84/53, 233/147)
    have hL := log_le_of_smooth_div (M := (5 : ℝ) * 53 / (150 * ((2088132 : ℝ) / 10 ^ 9)))
      (num := 2621440) (den := 3087)
      (a2 := 19) (a3 := 0) (a5 := 1) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 147 / (150 * ((7286636 : ℝ) / 10 ^ 9)))
      (num := 589824) (den := 875)
      (a2 := 16) (a3 := 2) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 3) (b7 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at hL hR
    exact three_farey_unimod_elim hb (by omega) C (by norm_num) hD
      (lo := 150) (pL := 84) (qL := 53) (pR := 233) (qR := 147)
      (gL := (2088132 : ℝ) / 10 ^ 9) (gR := (7286636 : ℝ) / 10 ^ 9)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h2 : C.K ≤ 305
    · -- Bracket 2: [200..305], (84/53, 401/253)
      have hL := log_le_of_smooth_div (M := (5 : ℝ) * 53 / (200 * ((2088132 : ℝ) / 10 ^ 9)))
        (num := 4194304) (den := 6615)
        (a2 := 22) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 3) (b5 := 1) (b7 := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 253 / (200 * ((3110371 : ℝ) / 10 ^ 9)))
        (num := 128000) (den := 63)
        (a2 := 10) (a3 := 0) (a5 := 3) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at hL hR
      exact three_farey_unimod_elim hb (by omega) C (by norm_num) hD
        (lo := 200) (pL := 84) (qL := 53) (pR := 401) (qR := 253)
        (gL := (2088132 : ℝ) / 10 ^ 9) (gR := (3110371 : ℝ) / 10 ^ 9)
        (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith)
    · -- Bracket 3: [306..2300], (1054/665, 2593/1636)
      have hL := log_le_of_smooth_div (M := (5 : ℝ) * 665 / (306 * ((43654 : ℝ) / 10 ^ 9)))
        (num := 33554432) (den := 135)
        (a2 := 25) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 3) (b5 := 1) (b7 := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 1636 / (306 * ((934930 : ℝ) / 10 ^ 9)))
        (num := 6422528) (den := 225)
        (a2 := 17) (a3 := 0) (a5 := 0) (a7 := 2) (b3 := 2) (b5 := 2) (b7 := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at hL hR
      exact three_farey_unimod_elim hb (by omega) C (by norm_num) hD
        (lo := 306) (pL := 1054) (qL := 665) (pR := 2593) (qR := 1636)
        (gL := (43654 : ℝ) / 10 ^ 9) (gR := (934930 : ℝ) / 10 ^ 9)
        (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith)

private theorem cert_Tmax_3p1_m5 : checkTMaxPlusChunks 3 1 5 686 75 2 0 1 1 = true := rfl
private theorem cert_Tmax_3m1_m5 : checkTMaxMinusChunks 3 1 5 2395 75 2 1 3 1 = true := rfl

private theorem cert_syr_3p1_m5_0 : checkOddRangeDrop 3 true 5 5 isExcl1 0 255 8 = true := rfl
private theorem cert_syr_3p1_m5_1 : checkOddRangeDrop 3 true 5 5 isExcl1 256 342 7 = true := rfl

private theorem cert_syr_3p1_m5_full :
    ∀ j ≤ 342, isExcl1 (2 * j + 1) = false →
      syrCheckDrop 3 true (2 * j + 1) 5 (2 * j + 1) 5 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 3 true 5 5 isExcl1 8 0 255 cert_syr_3p1_m5_0 j (by omega) h1 hexcl
  · exact checkOddRangeDrop_sound 3 true 5 5 isExcl1 7 256 342 cert_syr_3p1_m5_1 j (by omega) hj hexcl

private theorem cert_syr_3m1_m5_0 : checkOddRangeDrop 3 false 5 5 isExcl3m1 0 255 8 = true := rfl
private theorem cert_syr_3m1_m5_1 : checkOddRangeDrop 3 false 5 5 isExcl3m1 256 511 8 = true := rfl
private theorem cert_syr_3m1_m5_2 : checkOddRangeDrop 3 false 5 5 isExcl3m1 512 767 8 = true := rfl
private theorem cert_syr_3m1_m5_3 : checkOddRangeDrop 3 false 5 5 isExcl3m1 768 1023 8 = true := rfl
private theorem cert_syr_3m1_m5_4 : checkOddRangeDrop 3 false 5 5 isExcl3m1 1024 1196 8 = true := rfl

private theorem cert_syr_3m1_m5_full :
    ∀ j ≤ 1196, isExcl3m1 (2 * j + 1) = false →
      syrCheckDrop 3 false (2 * j + 1) 5 (2 * j + 1) 5 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 3 false 5 5 isExcl3m1 8 0 255 cert_syr_3m1_m5_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 3 false 5 5 isExcl3m1 8 256 511 cert_syr_3m1_m5_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 3 false 5 5 isExcl3m1 8 512 767 cert_syr_3m1_m5_2 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 1023
        · exact checkOddRangeDrop_sound 3 false 5 5 isExcl3m1 8 768 1023 cert_syr_3m1_m5_3 j (by omega) h4 hexcl
        · exact checkOddRangeDrop_sound 3 false 5 5 isExcl3m1 8 1024 1196 cert_syr_3m1_m5_4 j (by omega) hj hexcl

/-- **Theorem 1.1 (`three_x_plus_one_five_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 1 5` in `ℕ⁺` is `5×{1}` (`∀ i, C.t i = 1`). -/
theorem three_x_plus_one_five_cycles_complete_zero_sieve (C : AxbMCycle 3 1 5) :
    ∀ i, C.t i = 1 := by
  have hK149 := three_x_five_cycle_K_le_149 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h3lt, hprod, _, _⟩ := three_plus_product_and_linear_form C i₀ hmin
  have ht686 : C.t i₀ < 686 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 3) (d := 1) (m := 5) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 686)
    (chunkSize := 75) (nChunks := 2)
    (by omega) (by omega) C.m_le_K (by omega) h3lt (by simpa using hprod) cert_Tmax_3p1_m5
  have hodd0 := C.ht_odd i₀
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hexcl : isExcl1 (C.t i₀) = false := by unfold isExcl1; exact beq_false_of_ne hne1
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hexcl
    have htrue := cert_syr_3p1_m5_full j (by omega) hexcl
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (three_cycleOddSeq_ge_min (Or.inl rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Theorem 1.2 (`three_x_plus_one_no_primitive_five_cycle_zero_sieve`)**:
There are **ZERO (`∅`)** primitive positive `5`-cycles of `3x + 1` in `ℕ⁺` (ZERO `N_0` sieve!). -/
theorem three_x_plus_one_no_primitive_five_cycle_zero_sieve (C : AxbMCycle 3 1 5) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (three_x_plus_one_five_cycles_complete_zero_sieve C)

/-- **Theorem 1.3 (`three_x_minus_one_five_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 (-1) 5` in `ℕ⁺` is `5×{5}`
(`∀ i, C.t i = 5`; the `2`-cycle `{17, 41}` cannot close in odd `m = 5`). -/
theorem three_x_minus_one_five_cycles_complete_zero_sieve (C : AxbMCycle 3 (-1) 5) :
    ∀ i, C.t i = 5 := by
  have hK149 := three_x_five_cycle_K_le_149 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2lt, hprod, _, _⟩ := three_minus_product_and_linear_form C i₀ hmin
  have ht2395 : C.t i₀ < 2395 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 3) (d := 1) (m := 5) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 2395)
    (chunkSize := 75) (nChunks := 2)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2lt (by simpa using hprod) cert_Tmax_3m1_m5
  have hodd0 := C.ht_odd i₀
  have hexcl : isExcl3m1 (C.t i₀) = true := by
    by_contra hnf
    have hf : isExcl3m1 (C.t i₀) = false := by cases h : isExcl3m1 (C.t i₀) <;> simp_all
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hf
    have htrue := cert_syr_3m1_m5_full j (by omega) hf
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (three_cycleOddSeq_ge_min (Or.inr rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have hcases : C.t i₀ = 5 ∨ C.t i₀ = 17 := by
    have ht3 := three_minus_t_ge_three C i₀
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
    have ht3 : C.t (shiftIdx C.hm i₀ 3) = 41 := by
      have h3 : shiftIdx C.hm i₀ 3 = nextIdx C.hm (shiftIdx C.hm i₀ 2) := shiftIdx_succ C.hm i₀ 2
      rw [h3]
      exact (step_3m1_17 C (shiftIdx C.hm i₀ 2) ht2).2.2
    have ht4 : C.t (shiftIdx C.hm i₀ 4) = 17 := by
      have h4 : shiftIdx C.hm i₀ 4 = nextIdx C.hm (shiftIdx C.hm i₀ 3) := shiftIdx_succ C.hm i₀ 3
      rw [h4]
      exact (step_3m1_41 C (shiftIdx C.hm i₀ 3) ht3).2.2
    have ht5 : C.t (shiftIdx C.hm i₀ 5) = 41 := by
      have h5 : shiftIdx C.hm i₀ 5 = nextIdx C.hm (shiftIdx C.hm i₀ 4) := shiftIdx_succ C.hm i₀ 4
      rw [h5]
      exact (step_3m1_17 C (shiftIdx C.hm i₀ 4) ht4).2.2
    have hm5 : shiftIdx C.hm i₀ 5 = i₀ := shiftIdx_m C.hm i₀
    rw [hm5] at ht5; omega

/-- **Theorem 1.4 (`three_x_minus_one_no_primitive_five_cycle_zero_sieve`)**:
There are **ZERO (`∅`)** primitive positive `5`-cycles of `3x - 1` in `ℕ⁺` (ZERO `N_0` sieve!). -/
theorem three_x_minus_one_no_primitive_five_cycle_zero_sieve (C : AxbMCycle 3 (-1) 5) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (three_x_minus_one_five_cycles_complete_zero_sieve C)

/-! ### Pillar 2: ZERO-`N_0`-Sieve `3x ± 1` `m = 6` (`K_max = 3,381`, `K_small = 316`) -/

/-- **ZERO-`N_0` `K ≤ 3,381` Cutoff for `3x ± 1` `6`-Cycles** via `SubsteppedSixFactorRhinLog23` Family A. -/
theorem three_x_six_cycle_K_le_3381 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 6) : C.K ≤ 3381 := by
  by_contra hgt
  have hK : 3382 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_next).2.1
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := three_u_ge_two hb C i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((2539153 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_K_mul_log2_lt_sum_geom_mul_log_u hb (by omega) C i₀)
      (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (3382 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (three_u_ge_two hb C i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, _, h5hi, h7lo, _⟩ := log257_bounds_15
  obtain ⟨h3lo, _⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h5hi h7lo
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Smooth bound on log 3382 via R = 2^4 * 5^13 / 7^8 = 19531250000 / 5764801
  have hlog3382 := log_le_of_smooth_div (M := 3382) (num := 19531250000) (den := 5764801)
    (a2 := 4) (a3 := 0) (a5 := 13) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hlog3382
  have hlogCm : Real.log ((10 : ℝ) / 9 * (6 : ℝ)) ≤
      2 * Real.log 2 + Real.log 5 - Real.log 3 := le_of_eq log_ten_ninths_mul_six
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 6) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (2539153 : ℝ) / 100000)
    (K₀ := 3382) (logCm := 2 * Real.log 2 + Real.log 5 - Real.log 3)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (3382 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **Unimodular Farey Reduction for `3x ± 1` `6`-Cycles (`K ≤ 316`)**:
3 unimodular brackets `[317..358]`, `[359..664]`, `[665..3,630]` eliminate every `317 ≤ K ≤ 3,381`. -/
theorem three_x_six_cycle_K_le_316 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b 6) : C.K ≤ 316 := by
  have hKmax := three_x_six_cycle_K_le_3381 hb C
  have hD := (geom_sum_bounds_next).2.1
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  by_contra hgt
  by_cases h1 : C.K ≤ 358
  · -- Bracket 1: [317..358], (84/53, 485/306)
    have hL := log_le_of_smooth_div (M := (6 : ℝ) * 53 / (317 * ((2088132 : ℝ) / 10 ^ 9)))
      (num := 480) (den := 1)
      (a2 := 5) (a3 := 1) (a5 := 1) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hR := log_le_of_smooth_div (M := 1 + (6 : ℝ) * 306 / (317 * ((1022239 : ℝ) / 10 ^ 9)))
      (num := 51200) (den := 9)
      (a2 := 11) (a3 := 0) (a5 := 2) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at hL hR
    exact three_farey_unimod_elim hb (by omega) C (by norm_num) hD
      (lo := 317) (pL := 84) (qL := 53) (pR := 485) (qR := 306)
      (gL := (2088132 : ℝ) / 10 ^ 9) (gR := (1022239 : ℝ) / 10 ^ 9)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h2 : C.K ≤ 664
    · -- Bracket 2: [359..664], (569/359, 485/306)
      have hL := log_le_of_smooth_div (M := (6 : ℝ) * 359 / (359 * ((1065893 : ℝ) / 10 ^ 9)))
        (num := 702464) (den := 125)
        (a2 := 11) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 3) (b7 := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hR := log_le_of_smooth_div (M := 1 + (6 : ℝ) * 306 / (359 * ((1022239 : ℝ) / 10 ^ 9)))
        (num := 524288) (den := 105)
        (a2 := 19) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 1) (b5 := 1) (b7 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at hL hR
      exact three_farey_unimod_elim hb (by omega) C (by norm_num) hD
        (lo := 359) (pL := 569) (qL := 359) (pR := 485) (qR := 306)
        (gL := (1065893 : ℝ) / 10 ^ 9) (gR := (1022239 : ℝ) / 10 ^ 9)
        (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith)
    · -- Bracket 3: [665..3630], (1054/665, 4701/2966)
      have hL := log_le_of_smooth_div (M := (6 : ℝ) * 665 / (665 * ((43654 : ℝ) / 10 ^ 9)))
        (num := 47185920) (den := 343)
        (a2 := 20) (a3 := 2) (a5 := 1) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hR := log_le_of_smooth_div (M := 1 + (6 : ℝ) * 2966 / (665 * ((847622 : ℝ) / 10 ^ 9)))
        (num := 221184) (den := 7)
        (a2 := 13) (a3 := 3) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at hL hR
      exact three_farey_unimod_elim hb (by omega) C (by norm_num) hD
        (lo := 665) (pL := 1054) (qL := 665) (pR := 4701) (qR := 2966)
        (gL := (43654 : ℝ) / 10 ^ 9) (gR := (847622 : ℝ) / 10 ^ 9)
        (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith)

private theorem cert_Tmax_3p1_m6 : checkTMaxPlusChunks 3 1 6 5869 80 4 0 1 1 = true := rfl
private theorem cert_Tmax_3m1_m6 : checkTMaxMinusChunks 3 1 6 2874 80 4 1 3 1 = true := rfl

private theorem cert_syr_3p1_m6_0 : checkOddRangeDrop 3 true 5 6 isExcl1 0 255 8 = true := rfl
private theorem cert_syr_3p1_m6_1 : checkOddRangeDrop 3 true 5 6 isExcl1 256 511 8 = true := rfl
private theorem cert_syr_3p1_m6_2 : checkOddRangeDrop 3 true 5 6 isExcl1 512 767 8 = true := rfl
private theorem cert_syr_3p1_m6_3 : checkOddRangeDrop 3 true 5 6 isExcl1 768 1023 8 = true := rfl
private theorem cert_syr_3p1_m6_4 : checkOddRangeDrop 3 true 5 6 isExcl1 1024 1279 8 = true := rfl
private theorem cert_syr_3p1_m6_5 : checkOddRangeDrop 3 true 5 6 isExcl1 1280 1535 8 = true := rfl
private theorem cert_syr_3p1_m6_6 : checkOddRangeDrop 3 true 5 6 isExcl1 1536 1791 8 = true := rfl
private theorem cert_syr_3p1_m6_7 : checkOddRangeDrop 3 true 5 6 isExcl1 1792 2047 8 = true := rfl
private theorem cert_syr_3p1_m6_8 : checkOddRangeDrop 3 true 5 6 isExcl1 2048 2303 8 = true := rfl
private theorem cert_syr_3p1_m6_9 : checkOddRangeDrop 3 true 5 6 isExcl1 2304 2559 8 = true := rfl
private theorem cert_syr_3p1_m6_10 : checkOddRangeDrop 3 true 5 6 isExcl1 2560 2815 8 = true := rfl
private theorem cert_syr_3p1_m6_11 : checkOddRangeDrop 3 true 5 6 isExcl1 2816 2933 8 = true := rfl

private theorem cert_syr_3p1_m6_slab0 :
    ∀ j ≤ 1535, isExcl1 (2 * j + 1) = false →
      syrCheckDrop 3 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 0 255 cert_syr_3p1_m6_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 256 511 cert_syr_3p1_m6_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 512 767 cert_syr_3p1_m6_2 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 1023
        · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 768 1023 cert_syr_3p1_m6_3 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 1279
          · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 1024 1279 cert_syr_3p1_m6_4 j (by omega) h5 hexcl
          · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 1280 1535 cert_syr_3p1_m6_5 j (by omega) hj hexcl

private theorem cert_syr_3p1_m6_slab1 :
    ∀ j, 1536 ≤ j → j ≤ 2933 → isExcl1 (2 * j + 1) = false →
      syrCheckDrop 3 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hlo hj hexcl
  by_cases h1 : j ≤ 1791
  · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 1536 1791 cert_syr_3p1_m6_6 j hlo h1 hexcl
  · by_cases h2 : j ≤ 2047
    · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 1792 2047 cert_syr_3p1_m6_7 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 2303
      · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 2048 2303 cert_syr_3p1_m6_8 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 2559
        · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 2304 2559 cert_syr_3p1_m6_9 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 2815
          · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 2560 2815 cert_syr_3p1_m6_10 j (by omega) h5 hexcl
          · exact checkOddRangeDrop_sound 3 true 5 6 isExcl1 8 2816 2933 cert_syr_3p1_m6_11 j (by omega) hj hexcl

private theorem cert_syr_3m1_m6_0 : checkOddRangeDrop 3 false 5 6 isExcl3m1 0 255 8 = true := rfl
private theorem cert_syr_3m1_m6_1 : checkOddRangeDrop 3 false 5 6 isExcl3m1 256 511 8 = true := rfl
private theorem cert_syr_3m1_m6_2 : checkOddRangeDrop 3 false 5 6 isExcl3m1 512 767 8 = true := rfl
private theorem cert_syr_3m1_m6_3 : checkOddRangeDrop 3 false 5 6 isExcl3m1 768 1023 8 = true := rfl
private theorem cert_syr_3m1_m6_4 : checkOddRangeDrop 3 false 5 6 isExcl3m1 1024 1279 8 = true := rfl
private theorem cert_syr_3m1_m6_5 : checkOddRangeDrop 3 false 5 6 isExcl3m1 1280 1436 8 = true := rfl

private theorem cert_syr_3m1_m6_full :
    ∀ j ≤ 1436, isExcl3m1 (2 * j + 1) = false →
      syrCheckDrop 3 false (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 3 false 5 6 isExcl3m1 8 0 255 cert_syr_3m1_m6_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 3 false 5 6 isExcl3m1 8 256 511 cert_syr_3m1_m6_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 3 false 5 6 isExcl3m1 8 512 767 cert_syr_3m1_m6_2 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 1023
        · exact checkOddRangeDrop_sound 3 false 5 6 isExcl3m1 8 768 1023 cert_syr_3m1_m6_3 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 1279
          · exact checkOddRangeDrop_sound 3 false 5 6 isExcl3m1 8 1024 1279 cert_syr_3m1_m6_4 j (by omega) h5 hexcl
          · exact checkOddRangeDrop_sound 3 false 5 6 isExcl3m1 8 1280 1436 cert_syr_3m1_m6_5 j (by omega) hj hexcl

/-- **Theorem 1.5 (`three_x_plus_one_six_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 1 6` in `ℕ⁺` is `6×{1}` (`∀ i, C.t i = 1`). -/
theorem three_x_plus_one_six_cycles_complete_zero_sieve (C : AxbMCycle 3 1 6) :
    ∀ i, C.t i = 1 := by
  have hK316 := three_x_six_cycle_K_le_316 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h3lt, hprod, _, _⟩ := three_plus_product_and_linear_form C i₀ hmin
  have ht5869 : C.t i₀ < 5869 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 3) (d := 1) (m := 6) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 5869)
    (chunkSize := 80) (nChunks := 4)
    (by omega) (by omega) C.m_le_K (by omega) h3lt (by simpa using hprod) cert_Tmax_3p1_m6
  have hodd0 := C.ht_odd i₀
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hexcl : isExcl1 (C.t i₀) = false := by unfold isExcl1; exact beq_false_of_ne hne1
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hexcl
    have htrue : syrCheckDrop 3 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
      by_cases h15 : j ≤ 1535
      · exact cert_syr_3p1_m6_slab0 j h15 hexcl
      · exact cert_syr_3p1_m6_slab1 j (by omega) (by omega) hexcl
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (three_cycleOddSeq_ge_min (Or.inl rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Theorem 1.6 (`three_x_plus_one_no_primitive_six_cycle_zero_sieve`)**:
There are **ZERO (`∅`)** primitive positive `6`-cycles of `3x + 1` in `ℕ⁺` (ZERO `N_0` sieve!). -/
theorem three_x_plus_one_no_primitive_six_cycle_zero_sieve (C : AxbMCycle 3 1 6) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (three_x_plus_one_six_cycles_complete_zero_sieve C)

/-- **Theorem 1.7 (`three_x_minus_one_six_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N_0`-sieve proof that EVERY `AxbMCycle 3 (-1) 6` in `ℕ⁺` is either `6×{5}`
(`∀ i, C.t i = 5`) OR the `3`-fold winding of `{17, 25, 37, 55, 41, 61, 91}` (`K = 21, S = 33`). -/
theorem three_x_minus_one_six_cycles_complete_zero_sieve (C : AxbMCycle 3 (-1) 6) :
    (∀ i, C.t i = 5) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 41 ∧ C.t 2 = 17 ∧ C.t 3 = 41 ∧ C.t 4 = 17 ∧ C.t 5 = 41) ∨
      (C.t 0 = 41 ∧ C.t 1 = 17 ∧ C.t 2 = 41 ∧ C.t 3 = 17 ∧ C.t 4 = 41 ∧ C.t 5 = 17)) ∧
      C.K = 21 ∧ C.S = 33) := by
  have hK316 := three_x_six_cycle_K_le_316 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2lt, hprod, _, _⟩ := three_minus_product_and_linear_form C i₀ hmin
  have ht2874 : C.t i₀ < 2874 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 3) (d := 1) (m := 6) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 2874)
    (chunkSize := 80) (nChunks := 4)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2lt (by simpa using hprod) cert_Tmax_3m1_m6
  have hodd0 := C.ht_odd i₀
  have hexcl : isExcl3m1 (C.t i₀) = true := by
    by_contra hnf
    have hf : isExcl3m1 (C.t i₀) = false := by cases h : isExcl3m1 (C.t i₀) <;> simp_all
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hf
    have htrue := cert_syr_3m1_m6_full j (by omega) hf
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (three_cycleOddSeq_ge_min (Or.inr rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have hcases : C.t i₀ = 5 ∨ C.t i₀ = 17 := by
    have ht3 := three_minus_t_ge_three C i₀
    unfold isExcl3m1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h5) | h17
    · omega
    · exact Or.inl h5
    · exact Or.inr h17
  rcases hcases with h5 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h5 (fun i hi => (step_3m1_5 C i hi).2.2))
  · right
    have h05 : (C.t 0 = 17 ∧ C.t 1 = 41 ∧ C.t 2 = 17 ∧ C.t 3 = 41 ∧ C.t 4 = 17 ∧ C.t 5 = 41) ∨
        (C.t 0 = 41 ∧ C.t 1 = 17 ∧ C.t 2 = 41 ∧ C.t 3 = 17 ∧ C.t 4 = 41 ∧ C.t 5 = 17) := by
      have hn0 : nextIdx C.hm (0 : Fin 6) = 1 := by ext; rfl
      have hn1 : nextIdx C.hm (1 : Fin 6) = 2 := by ext; rfl
      have hn2 : nextIdx C.hm (2 : Fin 6) = 3 := by ext; rfl
      have hn3 : nextIdx C.hm (3 : Fin 6) = 4 := by ext; rfl
      have hn4 : nextIdx C.hm (4 : Fin 6) = 5 := by ext; rfl
      have hn5 : nextIdx C.hm (5 : Fin 6) = 0 := by ext; rfl
      fin_cases i₀
      · have h1 := (step_3m1_17 C 0 h17).2.2; rw [hn0] at h1
        have h2 := (step_3m1_41 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_3m1_17 C 2 h2).2.2; rw [hn2] at h3
        have h4 := (step_3m1_41 C 3 h3).2.2; rw [hn3] at h4
        have h5 := (step_3m1_17 C 4 h4).2.2; rw [hn4] at h5
        exact Or.inl ⟨h17, h1, h2, h3, h4, h5⟩
      · have h2 := (step_3m1_17 C 1 h17).2.2; rw [hn1] at h2
        have h3 := (step_3m1_41 C 2 h2).2.2; rw [hn2] at h3
        have h4 := (step_3m1_17 C 3 h3).2.2; rw [hn3] at h4
        have h5 := (step_3m1_41 C 4 h4).2.2; rw [hn4] at h5
        have h0 := (step_3m1_17 C 5 h5).2.2; rw [hn5] at h0
        exact Or.inr ⟨h0, h17, h2, h3, h4, h5⟩
      · have h3 := (step_3m1_17 C 2 h17).2.2; rw [hn2] at h3
        have h4 := (step_3m1_41 C 3 h3).2.2; rw [hn3] at h4
        have h5 := (step_3m1_17 C 4 h4).2.2; rw [hn4] at h5
        have h0 := (step_3m1_41 C 5 h5).2.2; rw [hn5] at h0
        have h1 := (step_3m1_17 C 0 h0).2.2; rw [hn0] at h1
        exact Or.inl ⟨h0, h1, h17, h3, h4, h5⟩
      · have h4 := (step_3m1_17 C 3 h17).2.2; rw [hn3] at h4
        have h5 := (step_3m1_41 C 4 h4).2.2; rw [hn4] at h5
        have h0 := (step_3m1_17 C 5 h5).2.2; rw [hn5] at h0
        have h1 := (step_3m1_41 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_3m1_17 C 1 h1).2.2; rw [hn1] at h2
        exact Or.inr ⟨h0, h1, h2, h17, h4, h5⟩
      · have h5 := (step_3m1_17 C 4 h17).2.2; rw [hn4] at h5
        have h0 := (step_3m1_41 C 5 h5).2.2; rw [hn5] at h0
        have h1 := (step_3m1_17 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_3m1_41 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_3m1_17 C 2 h2).2.2; rw [hn2] at h3
        exact Or.inl ⟨h0, h1, h2, h3, h17, h5⟩
      · have h0 := (step_3m1_17 C 5 h17).2.2; rw [hn5] at h0
        have h1 := (step_3m1_41 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_3m1_17 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_3m1_41 C 2 h2).2.2; rw [hn2] at h3
        have h4 := (step_3m1_17 C 3 h3).2.2; rw [hn3] at h4
        exact Or.inr ⟨h0, h1, h2, h3, h4, h17⟩
    refine ⟨h05, ?_, ?_⟩
    · rcases h05 with ⟨t0, t1, t2, t3, t4, t5⟩ | ⟨t0, t1, t2, t3, t4, t5⟩
      · have s0 := step_3m1_17 C 0 t0; have s1 := step_3m1_41 C 1 t1
        have s2 := step_3m1_17 C 2 t2; have s3 := step_3m1_41 C 3 t3
        have s4 := step_3m1_17 C 4 t4; have s5 := step_3m1_41 C 5 t5
        unfold AxbMCycle.K; simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1]
      · have s0 := step_3m1_41 C 0 t0; have s1 := step_3m1_17 C 1 t1
        have s2 := step_3m1_41 C 2 t2; have s3 := step_3m1_17 C 3 t3
        have s4 := step_3m1_41 C 4 t4; have s5 := step_3m1_17 C 5 t5
        unfold AxbMCycle.K; simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1]
    · rcases h05 with ⟨t0, t1, t2, t3, t4, t5⟩ | ⟨t0, t1, t2, t3, t4, t5⟩
      · have s0 := step_3m1_17 C 0 t0; have s1 := step_3m1_41 C 1 t1
        have s2 := step_3m1_17 C 2 t2; have s3 := step_3m1_41 C 3 t3
        have s4 := step_3m1_17 C 4 t4; have s5 := step_3m1_41 C 5 t5
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1,
              s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1]
      · have s0 := step_3m1_41 C 0 t0; have s1 := step_3m1_17 C 1 t1
        have s2 := step_3m1_41 C 2 t2; have s3 := step_3m1_17 C 3 t3
        have s4 := step_3m1_41 C 4 t4; have s5 := step_3m1_17 C 5 t5
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1,
              s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1]

/-- **Theorem 1.8 (`three_x_minus_one_no_primitive_six_cycle_zero_sieve`)**:
There are **ZERO (`∅`)** primitive positive `6`-cycles of `3x - 1` in `ℕ⁺` (ZERO `N_0` sieve!). -/
theorem three_x_minus_one_no_primitive_six_cycle_zero_sieve (C : AxbMCycle 3 (-1) 6) :
    ¬ C.IsPrimitive := by
  rcases three_x_minus_one_six_cycles_complete_zero_sieve C with h5 | ⟨h17, _, _⟩
  · exact not_primitive_of_all_eq (by omega) C h5
  · intro hinj
    have h02 : C.t (0 : Fin 6) = C.t (2 : Fin 6) := by
      rcases h17 with ⟨t0, _, t2, _, _, _⟩ | ⟨t0, _, t2, _, _, _⟩ <;> omega
    have hval : (0 : ℕ) = 2 := congrArg Fin.val (hinj h02)
    omega

/-! ### Direct Bridges to Committed `MCycle m` and `NegMCycle m` (`m = 5, 6`) -/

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

/-- **Direct ZERO-`N_0`-Sieve Classification on Committed `MCycle 5/6` & `NegMCycle 5/6`**:
without using ANY `ReachesOne` or `2^{20}` bounded sieve! -/
theorem mCycle_and_negMCycle_five_six_zero_sieve :
    (∀ C : MCycle 5, ∀ i, C.x i = 1) ∧
    (∀ C : MCycle 6, ∀ i, C.x i = 1) ∧
    (∀ C : NegMCycle 5, ∀ i, C.x i = 5) ∧
    (∀ C : NegMCycle 6, (∀ i, C.x i = 5) ∨
      (((C.x 0 = 17 ∧ C.x 1 = 41 ∧ C.x 2 = 17 ∧ C.x 3 = 41 ∧ C.x 4 = 17 ∧ C.x 5 = 41) ∨
        (C.x 0 = 41 ∧ C.x 1 = 17 ∧ C.x 2 = 41 ∧ C.x 3 = 17 ∧ C.x 4 = 41 ∧ C.x 5 = 17)) ∧
        C.K = 21 ∧ C.S = 33)) :=
  ⟨fun C => three_x_plus_one_five_cycles_complete_zero_sieve (mCycle_to_axbMCycle C),
   fun C => three_x_plus_one_six_cycles_complete_zero_sieve (mCycle_to_axbMCycle C),
   fun C => three_x_minus_one_five_cycles_complete_zero_sieve (negMCycle_to_axbMCycle C),
   fun C => three_x_minus_one_six_cycles_complete_zero_sieve (negMCycle_to_axbMCycle C)⟩

end ThreeXFiveAndSixCycles

/-!
## §2. ZERO-PNT `5x ± 1` `m = 6` Complete Classification (`K_max = 75,576`, `K_small = 1,628`)
-/

section FiveXSixCycles

/-- **ZERO-PNT Unconditional `K ≤ 75,576` Cutoff for `5x ± 1` `6`-Cycles**
(using `effective_linear_form_log2_log5_ge10`). -/
theorem five_x_six_cycle_K_le_75576 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 6) : C.K ≤ 75576 := by
  by_contra hgt
  have hK : 75577 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_next).2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((11778895 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (75577 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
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
      (6 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [← h10_exp, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, _⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h5lo h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Smooth bound on log 75577 via R = 2^10 * 7^8 / 5^7 = 5903156224 / 78125
  have hlog75577 := log_le_of_smooth_div (M := 75577) (num := 5903156224) (den := 78125)
    (a2 := 10) (a3 := 0) (a5 := 0) (a7 := 8) (b3 := 0) (b5 := 7) (b7 := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hlog75577
  have hlogCm : Real.log ((10 : ℝ) / 9 * (6 : ℝ)) ≤
      2 * Real.log 2 + Real.log 5 - Real.log 3 := le_of_eq log_ten_ninths_mul_six
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 6) (u := C.u i₀)
    (A := 85 * Real.log 10) (B := 22) (D := (11778895 : ℝ) / 100000)
    (K₀ := 75577) (logCm := 2 * Real.log 2 + Real.log 5 - Real.log 3)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (75577 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Unimodular Farey Reduction for `5x ± 1` `6`-Cycles (`K ≤ 1,628`)**:
ONLY 2 unimodular brackets `[1,629..2,717]` (`4818/2075 < log_2 5 < 1493/643`) and
`[2,718..76,572]` (`128326/55267 < log_2 5 < 49471/21306`) eliminate every `1,629 ≤ K ≤ 75,576`. -/
theorem five_x_six_cycle_K_le_1628 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 6) : C.K ≤ 1628 := by
  have hKmax := five_x_six_cycle_K_le_75576 hb C
  have hD := (geom_sum_bounds_next).2.2.1
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  by_contra hgt
  by_cases h1 : C.K ≤ 2717
  · -- Bracket 1: [1629..2717], (4818/2075, 1493/643)
    have hL := log_le_of_smooth_div (M := (6 : ℝ) * 2075 / (1629 * ((552362 : ℝ) / 10 ^ 9)))
      (num := 13824) (den := 1)
      (a2 := 9) (a3 := 3) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hR := log_le_of_smooth_div (M := 1 + (6 : ℝ) * 643 / (1629 * ((162880 : ℝ) / 10 ^ 9)))
      (num := 131072) (den := 9)
      (a2 := 17) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at hL hR
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C
      (D := (11778895 : ℝ) / 100000) (by norm_num) (by simpa using hD)
      (lo := 1629) (pL := 4818) (qL := 2075) (pR := 1493) (qR := 643)
      (gL := (552362 : ℝ) / 10 ^ 9) (gR := (162880 : ℝ) / 10 ^ 9)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
  · -- Bracket 2: [2718..76572], (128326/55267, 49471/21306)
    have hL := log_le_of_smooth_div (M := (6 : ℝ) * 55267 / (2718 * ((13959 : ℝ) / 10 ^ 9)))
      (num := 26214400) (den := 3)
      (a2 := 20) (a3 := 0) (a5 := 2) (a7 := 0) (b3 := 1) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hR := log_le_of_smooth_div (M := 1 + (6 : ℝ) * 21306 / (2718 * ((7160061 : ℝ) / 10 ^ 12)))
      (num := 1610612736) (den := 245)
      (a2 := 29) (a3 := 1) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 1) (b7 := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at hL hR
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C
      (D := (11778895 : ℝ) / 100000) (by norm_num) (by simpa using hD)
      (lo := 2718) (pL := 128326) (qL := 55267) (pR := 49471) (qR := 21306)
      (gL := (13959 : ℝ) / 10 ^ 9) (gR := (7160061 : ℝ) / 10 ^ 12)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)

private theorem cert_Tmax_5p1_m6 : checkTMaxPlusChunks 5 3 6 12279 82 20 0 1 1 = true := rfl
private theorem cert_Tmax_5m1_m6 : checkTMaxMinusChunks 5 3 6 2797 82 20 1 5 1 = true := rfl

private theorem cert_syr_5p1_m6_0 : checkOddRangeDrop 5 true 5 6 isExcl5p1 0 255 8 = true := rfl
private theorem cert_syr_5p1_m6_1 : checkOddRangeDrop 5 true 5 6 isExcl5p1 256 511 8 = true := rfl
private theorem cert_syr_5p1_m6_2 : checkOddRangeDrop 5 true 5 6 isExcl5p1 512 767 8 = true := rfl
private theorem cert_syr_5p1_m6_3 : checkOddRangeDrop 5 true 5 6 isExcl5p1 768 1023 8 = true := rfl
private theorem cert_syr_5p1_m6_4 : checkOddRangeDrop 5 true 5 6 isExcl5p1 1024 1279 8 = true := rfl
private theorem cert_syr_5p1_m6_5 : checkOddRangeDrop 5 true 5 6 isExcl5p1 1280 1535 8 = true := rfl
private theorem cert_syr_5p1_m6_6 : checkOddRangeDrop 5 true 5 6 isExcl5p1 1536 1791 8 = true := rfl
private theorem cert_syr_5p1_m6_7 : checkOddRangeDrop 5 true 5 6 isExcl5p1 1792 2047 8 = true := rfl
private theorem cert_syr_5p1_m6_8 : checkOddRangeDrop 5 true 5 6 isExcl5p1 2048 2303 8 = true := rfl
private theorem cert_syr_5p1_m6_9 : checkOddRangeDrop 5 true 5 6 isExcl5p1 2304 2559 8 = true := rfl
private theorem cert_syr_5p1_m6_10 : checkOddRangeDrop 5 true 5 6 isExcl5p1 2560 2815 8 = true := rfl
private theorem cert_syr_5p1_m6_11 : checkOddRangeDrop 5 true 5 6 isExcl5p1 2816 3071 8 = true := rfl
private theorem cert_syr_5p1_m6_12 : checkOddRangeDrop 5 true 5 6 isExcl5p1 3072 3327 8 = true := rfl
private theorem cert_syr_5p1_m6_13 : checkOddRangeDrop 5 true 5 6 isExcl5p1 3328 3583 8 = true := rfl
private theorem cert_syr_5p1_m6_14 : checkOddRangeDrop 5 true 5 6 isExcl5p1 3584 3839 8 = true := rfl
private theorem cert_syr_5p1_m6_15 : checkOddRangeDrop 5 true 5 6 isExcl5p1 3840 4095 8 = true := rfl
private theorem cert_syr_5p1_m6_16 : checkOddRangeDrop 5 true 5 6 isExcl5p1 4096 4351 8 = true := rfl
private theorem cert_syr_5p1_m6_17 : checkOddRangeDrop 5 true 5 6 isExcl5p1 4352 4607 8 = true := rfl
private theorem cert_syr_5p1_m6_18 : checkOddRangeDrop 5 true 5 6 isExcl5p1 4608 4863 8 = true := rfl
private theorem cert_syr_5p1_m6_19 : checkOddRangeDrop 5 true 5 6 isExcl5p1 4864 5119 8 = true := rfl
private theorem cert_syr_5p1_m6_20 : checkOddRangeDrop 5 true 5 6 isExcl5p1 5120 5375 8 = true := rfl
private theorem cert_syr_5p1_m6_21 : checkOddRangeDrop 5 true 5 6 isExcl5p1 5376 5631 8 = true := rfl
private theorem cert_syr_5p1_m6_22 : checkOddRangeDrop 5 true 5 6 isExcl5p1 5632 5887 8 = true := rfl
private theorem cert_syr_5p1_m6_23 : checkOddRangeDrop 5 true 5 6 isExcl5p1 5888 6138 8 = true := rfl

private theorem cert_syr_5p1_m6_slab0 :
    ∀ j ≤ 2047, isExcl5p1 (2 * j + 1) = false →
      syrCheckDrop 5 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 0 255 cert_syr_5p1_m6_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 256 511 cert_syr_5p1_m6_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 512 767 cert_syr_5p1_m6_2 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 1023
        · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 768 1023 cert_syr_5p1_m6_3 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 1279
          · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 1024 1279 cert_syr_5p1_m6_4 j (by omega) h5 hexcl
          · by_cases h6 : j ≤ 1535
            · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 1280 1535 cert_syr_5p1_m6_5 j (by omega) h6 hexcl
            · by_cases h7 : j ≤ 1791
              · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 1536 1791 cert_syr_5p1_m6_6 j (by omega) h7 hexcl
              · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 1792 2047 cert_syr_5p1_m6_7 j (by omega) hj hexcl

private theorem cert_syr_5p1_m6_slab1 :
    ∀ j, 2048 ≤ j → j ≤ 4095 → isExcl5p1 (2 * j + 1) = false →
      syrCheckDrop 5 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hlo hj hexcl
  by_cases h1 : j ≤ 2303
  · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 2048 2303 cert_syr_5p1_m6_8 j hlo h1 hexcl
  · by_cases h2 : j ≤ 2559
    · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 2304 2559 cert_syr_5p1_m6_9 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 2815
      · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 2560 2815 cert_syr_5p1_m6_10 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 3071
        · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 2816 3071 cert_syr_5p1_m6_11 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 3327
          · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 3072 3327 cert_syr_5p1_m6_12 j (by omega) h5 hexcl
          · by_cases h6 : j ≤ 3583
            · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 3328 3583 cert_syr_5p1_m6_13 j (by omega) h6 hexcl
            · by_cases h7 : j ≤ 3839
              · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 3584 3839 cert_syr_5p1_m6_14 j (by omega) h7 hexcl
              · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 3840 4095 cert_syr_5p1_m6_15 j (by omega) hj hexcl

private theorem cert_syr_5p1_m6_slab2 :
    ∀ j, 4096 ≤ j → j ≤ 6138 → isExcl5p1 (2 * j + 1) = false →
      syrCheckDrop 5 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hlo hj hexcl
  by_cases h1 : j ≤ 4351
  · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 4096 4351 cert_syr_5p1_m6_16 j hlo h1 hexcl
  · by_cases h2 : j ≤ 4607
    · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 4352 4607 cert_syr_5p1_m6_17 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 4863
      · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 4608 4863 cert_syr_5p1_m6_18 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 5119
        · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 4864 5119 cert_syr_5p1_m6_19 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 5375
          · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 5120 5375 cert_syr_5p1_m6_20 j (by omega) h5 hexcl
          · by_cases h6 : j ≤ 5631
            · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 5376 5631 cert_syr_5p1_m6_21 j (by omega) h6 hexcl
            · by_cases h7 : j ≤ 5887
              · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 5632 5887 cert_syr_5p1_m6_22 j (by omega) h7 hexcl
              · exact checkOddRangeDrop_sound 5 true 5 6 isExcl5p1 8 5888 6138 cert_syr_5p1_m6_23 j (by omega) hj hexcl

private theorem cert_syr_5m1_m6_0 : checkOddRangeDrop 5 false 5 6 isExcl1 0 255 8 = true := rfl
private theorem cert_syr_5m1_m6_1 : checkOddRangeDrop 5 false 5 6 isExcl1 256 511 8 = true := rfl
private theorem cert_syr_5m1_m6_2 : checkOddRangeDrop 5 false 5 6 isExcl1 512 767 8 = true := rfl
private theorem cert_syr_5m1_m6_3 : checkOddRangeDrop 5 false 5 6 isExcl1 768 1023 8 = true := rfl
private theorem cert_syr_5m1_m6_4 : checkOddRangeDrop 5 false 5 6 isExcl1 1024 1279 8 = true := rfl
private theorem cert_syr_5m1_m6_5 : checkOddRangeDrop 5 false 5 6 isExcl1 1280 1397 8 = true := rfl

private theorem cert_syr_5m1_m6_full :
    ∀ j ≤ 1397, isExcl1 (2 * j + 1) = false →
      syrCheckDrop 5 false (2 * j + 1) 5 (2 * j + 1) 6 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 5 false 5 6 isExcl1 8 0 255 cert_syr_5m1_m6_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 5 false 5 6 isExcl1 8 256 511 cert_syr_5m1_m6_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 5 false 5 6 isExcl1 8 512 767 cert_syr_5m1_m6_2 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 1023
        · exact checkOddRangeDrop_sound 5 false 5 6 isExcl1 8 768 1023 cert_syr_5m1_m6_3 j (by omega) h4 hexcl
        · by_cases h5 : j ≤ 1279
          · exact checkOddRangeDrop_sound 5 false 5 6 isExcl1 8 1024 1279 cert_syr_5m1_m6_4 j (by omega) h5 hexcl
          · exact checkOddRangeDrop_sound 5 false 5 6 isExcl1 8 1280 1397 cert_syr_5m1_m6_5 j (by omega) hj hexcl

/-- **Theorem 2.1 (`five_x_plus_one_six_cycles_complete`)**:
Complete ZERO-PNT unconditional classification of EVERY `AxbMCycle 5 1 6` in `ℕ⁺`:
either `6×{1}`, or `6×{13}`, or the `3`-fold winding of the unique primitive `2`-cycle
`{17, 43, 27}` (`K = 9, S = 21`). -/
theorem five_x_plus_one_six_cycles_complete (C : AxbMCycle 5 1 6) :
    (∀ i, C.t i = 1) ∨
    (∀ i, C.t i = 13) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27 ∧ C.t 4 = 17 ∧ C.t 5 = 27) ∨
      (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17 ∧ C.t 4 = 27 ∧ C.t 5 = 17)) ∧
      C.K = 9 ∧ C.S = 21) := by
  have hK1628 := five_x_six_cycle_K_le_1628 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨haK_lt, hprod, _, _⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht12279 : C.t i₀ < 12279 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 5) (d := 3) (m := 6) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 12279)
    (chunkSize := 82) (nChunks := 20)
    (by omega) (by omega) C.m_le_K (by omega) haK_lt hprod cert_Tmax_5p1_m6
  have hodd0 := C.ht_odd i₀
  have hexcl : isExcl5p1 (C.t i₀) = true := by
    by_contra hnf
    have hf : isExcl5p1 (C.t i₀) = false := by cases h : isExcl5p1 (C.t i₀) <;> simp_all
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hf
    have htrue : syrCheckDrop 5 true (2 * j + 1) 5 (2 * j + 1) 6 = true := by
      by_cases h20 : j ≤ 2047
      · exact cert_syr_5p1_m6_slab0 j h20 hf
      · by_cases h40 : j ≤ 4095
        · exact cert_syr_5p1_m6_slab1 j (by omega) h40 hf
        · exact cert_syr_5p1_m6_slab2 j (by omega) (by omega) hf
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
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
    have h05 : (C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27 ∧ C.t 4 = 17 ∧ C.t 5 = 27) ∨
        (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17 ∧ C.t 4 = 27 ∧ C.t 5 = 17) := by
      have hn0 : nextIdx C.hm (0 : Fin 6) = 1 := by ext; rfl
      have hn1 : nextIdx C.hm (1 : Fin 6) = 2 := by ext; rfl
      have hn2 : nextIdx C.hm (2 : Fin 6) = 3 := by ext; rfl
      have hn3 : nextIdx C.hm (3 : Fin 6) = 4 := by ext; rfl
      have hn4 : nextIdx C.hm (4 : Fin 6) = 5 := by ext; rfl
      have hn5 : nextIdx C.hm (5 : Fin 6) = 0 := by ext; rfl
      fin_cases i₀
      · have h1 := (step_5p1_17 C 0 h17).2.2; rw [hn0] at h1
        have h2 := (step_5p1_27 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_5p1_17 C 2 h2).2.2; rw [hn2] at h3
        have h4 := (step_5p1_27 C 3 h3).2.2; rw [hn3] at h4
        have h5 := (step_5p1_17 C 4 h4).2.2; rw [hn4] at h5
        exact Or.inl ⟨h17, h1, h2, h3, h4, h5⟩
      · have h2 := (step_5p1_17 C 1 h17).2.2; rw [hn1] at h2
        have h3 := (step_5p1_27 C 2 h2).2.2; rw [hn2] at h3
        have h4 := (step_5p1_17 C 3 h3).2.2; rw [hn3] at h4
        have h5 := (step_5p1_27 C 4 h4).2.2; rw [hn4] at h5
        have h0 := (step_5p1_17 C 5 h5).2.2; rw [hn5] at h0
        exact Or.inr ⟨h0, h17, h2, h3, h4, h5⟩
      · have h3 := (step_5p1_17 C 2 h17).2.2; rw [hn2] at h3
        have h4 := (step_5p1_27 C 3 h3).2.2; rw [hn3] at h4
        have h5 := (step_5p1_17 C 4 h4).2.2; rw [hn4] at h5
        have h0 := (step_5p1_27 C 5 h5).2.2; rw [hn5] at h0
        have h1 := (step_5p1_17 C 0 h0).2.2; rw [hn0] at h1
        exact Or.inl ⟨h0, h1, h17, h3, h4, h5⟩
      · have h4 := (step_5p1_17 C 3 h17).2.2; rw [hn3] at h4
        have h5 := (step_5p1_27 C 4 h4).2.2; rw [hn4] at h5
        have h0 := (step_5p1_17 C 5 h5).2.2; rw [hn5] at h0
        have h1 := (step_5p1_27 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_5p1_17 C 1 h1).2.2; rw [hn1] at h2
        exact Or.inr ⟨h0, h1, h2, h17, h4, h5⟩
      · have h5 := (step_5p1_17 C 4 h17).2.2; rw [hn4] at h5
        have h0 := (step_5p1_27 C 5 h5).2.2; rw [hn5] at h0
        have h1 := (step_5p1_17 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_5p1_27 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_5p1_17 C 2 h2).2.2; rw [hn2] at h3
        exact Or.inl ⟨h0, h1, h2, h3, h17, h5⟩
      · have h0 := (step_5p1_17 C 5 h17).2.2; rw [hn5] at h0
        have h1 := (step_5p1_27 C 0 h0).2.2; rw [hn0] at h1
        have h2 := (step_5p1_17 C 1 h1).2.2; rw [hn1] at h2
        have h3 := (step_5p1_27 C 2 h2).2.2; rw [hn2] at h3
        have h4 := (step_5p1_17 C 3 h3).2.2; rw [hn3] at h4
        exact Or.inr ⟨h0, h1, h2, h3, h4, h17⟩
    refine ⟨h05, ?_, ?_⟩
    · rcases h05 with ⟨t0, t1, t2, t3, t4, t5⟩ | ⟨t0, t1, t2, t3, t4, t5⟩
      · have s0 := step_5p1_17 C 0 t0; have s1 := step_5p1_27 C 1 t1
        have s2 := step_5p1_17 C 2 t2; have s3 := step_5p1_27 C 3 t3
        have s4 := step_5p1_17 C 4 t4; have s5 := step_5p1_27 C 5 t5
        unfold AxbMCycle.K; simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1]
      · have s0 := step_5p1_27 C 0 t0; have s1 := step_5p1_17 C 1 t1
        have s2 := step_5p1_27 C 2 t2; have s3 := step_5p1_17 C 3 t3
        have s4 := step_5p1_27 C 4 t4; have s5 := step_5p1_17 C 5 t5
        unfold AxbMCycle.K; simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1]
    · rcases h05 with ⟨t0, t1, t2, t3, t4, t5⟩ | ⟨t0, t1, t2, t3, t4, t5⟩
      · have s0 := step_5p1_17 C 0 t0; have s1 := step_5p1_27 C 1 t1
        have s2 := step_5p1_17 C 2 t2; have s3 := step_5p1_27 C 3 t3
        have s4 := step_5p1_17 C 4 t4; have s5 := step_5p1_27 C 5 t5
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1,
              s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1]
      · have s0 := step_5p1_27 C 0 t0; have s1 := step_5p1_17 C 1 t1
        have s2 := step_5p1_27 C 2 t2; have s3 := step_5p1_17 C 3 t3
        have s4 := step_5p1_27 C 4 t4; have s5 := step_5p1_17 C 5 t5
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_six, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1,
              s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1]

/-- **Theorem 2.2 (`five_x_plus_one_no_primitive_six_cycle`)**:
There are **ZERO (`∅`)** primitive positive `6`-cycles of `5x + 1` in all of `ℕ⁺`! -/
theorem five_x_plus_one_no_primitive_six_cycle (C : AxbMCycle 5 1 6) :
    ¬ C.IsPrimitive := by
  rcases five_x_plus_one_six_cycles_complete C with h1 | h13 | ⟨h17, _, _⟩
  · exact not_primitive_of_all_eq (by omega) C h1
  · exact not_primitive_of_all_eq (by omega) C h13
  · intro hinj
    have h02 : C.t (0 : Fin 6) = C.t (2 : Fin 6) := by
      rcases h17 with ⟨t0, _, t2, _, _, _⟩ | ⟨t0, _, t2, _, _, _⟩ <;> omega
    have hval : (0 : ℕ) = 2 := congrArg Fin.val (hinj h02)
    omega

/-- **Theorem 2.3 (`five_x_minus_one_six_cycles_complete`)**:
Every `AxbMCycle 5 (-1) 6` in `ℕ⁺` is the `6`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem five_x_minus_one_six_cycles_complete (C : AxbMCycle 5 (-1) 6) :
    ∀ i, C.t i = 1 := by
  have hK1628 := five_x_six_cycle_K_le_1628 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2S_lt, hprod, _, _⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht2797 : C.t i₀ < 2797 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 5) (d := 3) (m := 6) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 2797)
    (chunkSize := 82) (nChunks := 20)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2S_lt hprod cert_Tmax_5m1_m6
  have hodd0 := C.ht_odd i₀
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hexcl : isExcl1 (C.t i₀) = false := by unfold isExcl1; exact beq_false_of_ne hne1
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hexcl
    have htrue := cert_syr_5m1_m6_full j (by omega) hexcl
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5m1_1 C i hi).2.2)

/-- **Theorem 2.4 (`five_x_minus_one_no_primitive_six_cycle`)**:
There are **ZERO (`∅`)** primitive positive `6`-cycles of `5x - 1` in all of `ℕ⁺`! -/
theorem five_x_minus_one_no_primitive_six_cycle (C : AxbMCycle 5 (-1) 6) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (five_x_minus_one_six_cycles_complete C)

end FiveXSixCycles

/-!
## §3. ZERO-PNT `7x ± 1` `m = 5` Complete Classification (`K_max = 6,550,920`, `K_small = 1,268`)
-/

section SevenXFiveCycles

/-- **ZERO-PNT Unconditional `K ≤ 6,550,920` Cutoff for `7x ± 1` `5`-Cycles**
(using `log2357_effective_linear_form_log2_log7`). -/
theorem seven_x_five_cycle_K_le_6550920 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 5) : C.K ≤ 6550920 := by
  by_contra hgt
  have hK : 6550921 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_next).2.2.2
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((9592801 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (6550921 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := log2357_effective_linear_form_log2_log7 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hbound : Real.exp (-(16100 : ℝ)) / (C.K : ℝ) ^ (1990 : ℝ) ≤
      (5 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
    rw [div_eq_mul_inv, ← Real.rpow_neg hK_nn]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, _, h5hi, _, _⟩ := log257_bounds_15
  obtain ⟨h3lo, _⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h5hi
  -- Smooth bound on log 6550921 via R = 2^18 * 5^2 = 6553600
  have hlog6550921 := log_le_of_smooth_div (M := 6550921) (num := 6553600) (den := 1)
    (a2 := 18) (a3 := 0) (a5 := 2) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hlog6550921
  have hlogCm : Real.log ((10 : ℝ) / 9 * (5 : ℝ)) ≤
      Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 := le_of_eq log_ten_ninths_mul_five
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 5) (u := C.u i₀)
    (A := 16100) (B := 1990) (D := (9592801 : ℝ) / 100000)
    (K₀ := 6550921) (logCm := Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by linarith)
  have hKR : (6550921 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Unimodular Farey Reduction for `7x ± 1` `5`-Cycles (`K ≤ 1,268`)**:
4 unimodular brackets `[1,269..1,821]`, `[1,822..2,392]`, `[2,393..5,356]`, `[5,357..7,893,842]`
eliminate every `1,269 ≤ K ≤ 6,550,920`. -/
theorem seven_x_five_cycle_K_le_1268 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 5) : C.K ≤ 1268 := by
  have hKmax := seven_x_five_cycle_K_le_6550920 hb C
  have hD := (geom_sum_bounds_next).2.2.2
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  by_contra hgt
  by_cases h1 : C.K ≤ 1821
  · -- Bracket 1: [1269..1821], (3512/1251, 1603/571)
    have hL := log_le_of_smooth_div (M := (5 : ℝ) * 1251 / (1269 * ((698341 : ℝ) / 10 ^ 9)))
      (num := 7056) (den := 1)
      (a2 := 4) (a3 := 2) (a5 := 0) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 571 / (1269 * ((235327 : ℝ) / 10 ^ 9)))
      (num := 28672) (den := 3)
      (a2 := 12) (a3 := 0) (a5 := 0) (a7 := 1) (b3 := 1) (b5 := 0) (b7 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at hL hR
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C
      (D := (9592801 : ℝ) / 100000) (by norm_num) (by simpa using hD)
      (lo := 1269) (pL := 3512) (qL := 1251) (pR := 1603) (qR := 571)
      (gL := (698341 : ℝ) / 10 ^ 9) (gR := (235327 : ℝ) / 10 ^ 9)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h2 : C.K ≤ 2392
    · -- Bracket 2: [1822..2392], (5115/1822, 1603/571)
      have hL := log_le_of_smooth_div (M := (5 : ℝ) * 1822 / (1822 * ((463014 : ℝ) / 10 ^ 9)))
        (num := 10800) (den := 1)
        (a2 := 4) (a3 := 3) (a5 := 2) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 571 / (1822 * ((235327 : ℝ) / 10 ^ 9)))
        (num := 2097152) (den := 315)
        (a2 := 21) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 2) (b5 := 1) (b7 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at hL hR
      exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C
        (D := (9592801 : ℝ) / 100000) (by norm_num) (by simpa using hD)
        (lo := 1822) (pL := 5115) (qL := 1822) (pR := 1603) (qR := 571)
        (gL := (463014 : ℝ) / 10 ^ 9) (gR := (235327 : ℝ) / 10 ^ 9)
        (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith)
    · by_cases h3 : C.K ≤ 5356
      · -- Bracket 3: [2393..5356], (6718/2393, 8321/2964)
        have hL := log_le_of_smooth_div (M := (5 : ℝ) * 2393 / (2393 * ((227687 : ℝ) / 10 ^ 9)))
          (num := 21952) (den := 1)
          (a2 := 6) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 2964 / (2393 * ((7639345 : ℝ) / 10 ^ 12)))
          (num := 1073741824) (den := 1323)
          (a2 := 30) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 3) (b5 := 0) (b7 := 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        push_cast at hL hR
        exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C
          (D := (9592801 : ℝ) / 100000) (by norm_num) (by simpa using hD)
          (lo := 2393) (pL := 6718) (qL := 2393) (pR := 8321) (qR := 2964)
          (gL := (227687 : ℝ) / 10 ^ 9) (gR := (7639345 : ℝ) / 10 ^ 12)
          (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
          (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith)
      · -- Bracket 4: [5357..7893842], (11717119/4173722, 10443700/3720121)
        have hL := log_le_of_smooth_div (M := (5 : ℝ) * 4173722 / (5357 * ((60995 : ℝ) / 10 ^ 12)))
          (num := 1717986918400) (den := 27)
          (a2 := 36) (a3 := 0) (a5 := 2) (a7 := 0) (b3 := 3) (b5 := 0) (b7 := 0)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * 3720121 / (5357 * ((86383 : ℝ) / 10 ^ 12)))
          (num := 35184372088832) (den := 875)
          (a2 := 45) (a3 := 0) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 3) (b7 := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        push_cast at hL hR
        exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C
          (D := (9592801 : ℝ) / 100000) (by norm_num) (by simpa using hD)
          (lo := 5357) (pL := 11717119) (qL := 4173722) (pR := 10443700) (qR := 3720121)
          (gL := (60995 : ℝ) / 10 ^ 12) (gR := (86383 : ℝ) / 10 ^ 12)
          (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
          (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith)

private theorem cert_Tmax_7p1_m5 : checkTMaxPlusChunks 7 5 5 4250 85 15 0 1 1 = true := rfl
private theorem cert_Tmax_7m1_m5 : checkTMaxMinusChunks 7 5 5 1433 85 15 1 7 1 = true := rfl

private theorem cert_syr_7p1_m5_0 : checkOddRangeDrop 7 true 5 5 isExcl1 0 255 8 = true := rfl
private theorem cert_syr_7p1_m5_1 : checkOddRangeDrop 7 true 5 5 isExcl1 256 511 8 = true := rfl
private theorem cert_syr_7p1_m5_2 : checkOddRangeDrop 7 true 5 5 isExcl1 512 767 8 = true := rfl
private theorem cert_syr_7p1_m5_3 : checkOddRangeDrop 7 true 5 5 isExcl1 768 1023 8 = true := rfl
private theorem cert_syr_7p1_m5_4 : checkOddRangeDrop 7 true 5 5 isExcl1 1024 1279 8 = true := rfl
private theorem cert_syr_7p1_m5_5 : checkOddRangeDrop 7 true 5 5 isExcl1 1280 1535 8 = true := rfl
private theorem cert_syr_7p1_m5_6 : checkOddRangeDrop 7 true 5 5 isExcl1 1536 1791 8 = true := rfl
private theorem cert_syr_7p1_m5_7 : checkOddRangeDrop 7 true 5 5 isExcl1 1792 2047 8 = true := rfl
private theorem cert_syr_7p1_m5_8 : checkOddRangeDrop 7 true 5 5 isExcl1 2048 2124 7 = true := rfl

private theorem cert_syr_7p1_m5_slab0 :
    ∀ j ≤ 1023, isExcl1 (2 * j + 1) = false →
      syrCheckDrop 7 true (2 * j + 1) 5 (2 * j + 1) 5 = true := by
  intro j hj hexcl
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 0 255 cert_syr_7p1_m5_0 j (by omega) h1 hexcl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 256 511 cert_syr_7p1_m5_1 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 767
      · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 512 767 cert_syr_7p1_m5_2 j (by omega) h3 hexcl
      · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 768 1023 cert_syr_7p1_m5_3 j (by omega) hj hexcl

private theorem cert_syr_7p1_m5_slab1 :
    ∀ j, 1024 ≤ j → j ≤ 2124 → isExcl1 (2 * j + 1) = false →
      syrCheckDrop 7 true (2 * j + 1) 5 (2 * j + 1) 5 = true := by
  intro j hlo hj hexcl
  by_cases h1 : j ≤ 1279
  · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 1024 1279 cert_syr_7p1_m5_4 j hlo h1 hexcl
  · by_cases h2 : j ≤ 1535
    · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 1280 1535 cert_syr_7p1_m5_5 j (by omega) h2 hexcl
    · by_cases h3 : j ≤ 1791
      · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 1536 1791 cert_syr_7p1_m5_6 j (by omega) h3 hexcl
      · by_cases h4 : j ≤ 2047
        · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 8 1792 2047 cert_syr_7p1_m5_7 j (by omega) h4 hexcl
        · exact checkOddRangeDrop_sound 7 true 5 5 isExcl1 7 2048 2124 cert_syr_7p1_m5_8 j (by omega) hj hexcl

private theorem cert_syr_7m1_m5_0 : checkOddRangeDrop 7 false 5 5 isExclNone 0 255 8 = true := rfl
private theorem cert_syr_7m1_m5_1 : checkOddRangeDrop 7 false 5 5 isExclNone 256 511 8 = true := rfl
private theorem cert_syr_7m1_m5_2 : checkOddRangeDrop 7 false 5 5 isExclNone 512 715 8 = true := rfl

private theorem cert_syr_7m1_m5_full :
    ∀ j ≤ 715, syrCheckDrop 7 false (2 * j + 1) 5 (2 * j + 1) 5 = true := by
  intro j hj
  by_cases h1 : j ≤ 255
  · exact checkOddRangeDrop_sound 7 false 5 5 isExclNone 8 0 255 cert_syr_7m1_m5_0 j (by omega) h1 rfl
  · by_cases h2 : j ≤ 511
    · exact checkOddRangeDrop_sound 7 false 5 5 isExclNone 8 256 511 cert_syr_7m1_m5_1 j (by omega) h2 rfl
    · exact checkOddRangeDrop_sound 7 false 5 5 isExclNone 8 512 715 cert_syr_7m1_m5_2 j (by omega) hj rfl

/-- **Theorem 3.1 (`seven_x_plus_one_five_cycles_complete`)**:
Every `AxbMCycle 7 1 5` in `ℕ⁺` is the `5`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem seven_x_plus_one_five_cycles_complete (C : AxbMCycle 7 1 5) :
    ∀ i, C.t i = 1 := by
  have hK1268 := seven_x_five_cycle_K_le_1268 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨haK_lt, hprod, _, _⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht4250 : C.t i₀ < 4250 := t_min_lt_of_checkTMaxPlusChunks_raw
    (a := 7) (d := 5) (m := 5) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 4250)
    (chunkSize := 85) (nChunks := 15)
    (by omega) (by omega) C.m_le_K (by omega) haK_lt hprod cert_Tmax_7p1_m5
  have hodd0 := C.ht_odd i₀
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hexcl : isExcl1 (C.t i₀) = false := by unfold isExcl1; exact beq_false_of_ne hne1
    set j := C.t i₀ / 2
    have hj_eq : 2 * j + 1 = C.t i₀ := by omega
    rw [← hj_eq] at hexcl
    have htrue : syrCheckDrop 7 true (2 * j + 1) 5 (2 * j + 1) 5 = true := by
      by_cases h10 : j ≤ 1023
      · exact cert_syr_7p1_m5_slab0 j h10 hexcl
      · exact cert_syr_7p1_m5_slab1 j (by omega) (by omega) hexcl
    rw [hj_eq] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_7p1_1 C i hi).2.2)

/-- **Theorem 3.2 (`seven_x_plus_one_no_primitive_five_cycle`)**:
There are **ZERO (`∅`)** primitive positive `5`-cycles of `7x + 1` in all of `ℕ⁺`! -/
theorem seven_x_plus_one_no_primitive_five_cycle (C : AxbMCycle 7 1 5) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (seven_x_plus_one_five_cycles_complete C)

/-- **Theorem 3.3 (`seven_x_minus_one_no_five_cycle`)**:
There are **ZERO (`∅`)** positive `5`-cycles of `7x - 1` in all of `ℕ⁺`
(not even non-primitive windings exist!). -/
theorem seven_x_minus_one_no_five_cycle (C : AxbMCycle 7 (-1) 5) : False := by
  have hK1268 := seven_x_five_cycle_K_le_1268 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨h2S_lt, hprod, _, _⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have ht1433 : C.t i₀ < 1433 := t_min_lt_of_checkTMaxMinusChunks_raw
    (a := 7) (d := 5) (m := 5) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 1433)
    (chunkSize := 85) (nChunks := 15)
    (by omega) (by omega) C.K_pos C.m_le_K (by omega) h2S_lt hprod cert_Tmax_7m1_m5
  have hodd0 := C.ht_odd i₀
  set j := C.t i₀ / 2
  have hj_eq : 2 * j + 1 = C.t i₀ := by omega
  have htrue := cert_syr_7m1_m5_full j (by omega)
  rw [hj_eq] at htrue
  have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
    (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 5
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end SevenXFiveCycles

/-!
## §4. Master Capstone
-/

section MasterCapstone

/-- **Master Capstone (`six_cycles_and_seven_x_five_cycles_zero_pnt_master`)**:
Unconditional **ZERO-PNT, ZERO-Baker, ZERO-`N_0`-Sieve** next-frontier complete classification of:
1. **`3x ± 1` (`m = 5, 6`)** via `SubsteppedSixFactorRhinLog23` Family A (both `AxbMCycle 3 (±1) m`
   and committed `MCycle m` / `NegMCycle m`):
   - `3x + 1`: ONLY `5×{1}` / `6×{1}` (ZERO primitive `5, 6`-cycles);
   - `3x - 1`: ONLY `5×{5}` for `m = 5`, and ONLY `6×{5}` or `3×{17, 41}` (`K = 21, S = 33`) for
     `m = 6` (ZERO primitive `5, 6`-cycles).
2. **`5x ± 1` (`m = 6`)** via `EffectiveLog235AndFiveXOneCycles`:
   - `5x + 1`: ONLY `6×{1}`, `6×{13}`, or `3×{17, 27}` (`K = 9, S = 21`; ZERO primitive `6`-cycles);
   - `5x - 1`: ONLY `6×{1}` (ZERO primitive `6`-cycles).
3. **`7x ± 1` (`m = 5`)** via `EffectiveLog2357AndSevenXOneCycles`:
   - `7x + 1`: ONLY `5×{1}` (ZERO primitive `5`-cycles);
   - `7x - 1`: **`AxbMCycle 7 (-1) 5 → False`** (**EMPTY** — ZERO positive `5`-cycles at all!). -/
theorem six_cycles_and_seven_x_five_cycles_zero_pnt_master :
    -- 1. ZERO-N_0-sieve 3x ± 1 m = 5, 6 (AxbMCycle + committed MCycle / NegMCycle)
    ((∀ C : AxbMCycle 3 1 5, ∀ i, C.t i = 1) ∧
      (∀ C : AxbMCycle 3 1 5, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 3 (-1) 5, ∀ i, C.t i = 5) ∧
      (∀ C : AxbMCycle 3 (-1) 5, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 3 1 6, ∀ i, C.t i = 1) ∧
      (∀ C : AxbMCycle 3 1 6, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 3 (-1) 6, (∀ i, C.t i = 5) ∨
        (((C.t 0 = 17 ∧ C.t 1 = 41 ∧ C.t 2 = 17 ∧ C.t 3 = 41 ∧ C.t 4 = 17 ∧ C.t 5 = 41) ∨
          (C.t 0 = 41 ∧ C.t 1 = 17 ∧ C.t 2 = 41 ∧ C.t 3 = 17 ∧ C.t 4 = 41 ∧ C.t 5 = 17)) ∧
          C.K = 21 ∧ C.S = 33)) ∧
      (∀ C : AxbMCycle 3 (-1) 6, ¬ C.IsPrimitive) ∧
      (∀ C : MCycle 5, ∀ i, C.x i = 1) ∧
      (∀ C : MCycle 6, ∀ i, C.x i = 1) ∧
      (∀ C : NegMCycle 5, ∀ i, C.x i = 5) ∧
      (∀ C : NegMCycle 6, (∀ i, C.x i = 5) ∨
        (((C.x 0 = 17 ∧ C.x 1 = 41 ∧ C.x 2 = 17 ∧ C.x 3 = 41 ∧ C.x 4 = 17 ∧ C.x 5 = 41) ∨
          (C.x 0 = 41 ∧ C.x 1 = 17 ∧ C.x 2 = 41 ∧ C.x 3 = 17 ∧ C.x 4 = 41 ∧ C.x 5 = 17)) ∧
          C.K = 21 ∧ C.S = 33))) ∧
    -- 2. ZERO-PNT 5x ± 1 m = 6
    ((∀ C : AxbMCycle 5 1 6,
        (∀ i, C.t i = 1) ∨ (∀ i, C.t i = 13) ∨
        (((C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27 ∧ C.t 4 = 17 ∧ C.t 5 = 27) ∨
          (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17 ∧ C.t 4 = 27 ∧ C.t 5 = 17)) ∧
          C.K = 9 ∧ C.S = 21)) ∧
      (∀ C : AxbMCycle 5 1 6, ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 5 (-1) 6, ∀ i, C.t i = 1) ∧
      (∀ C : AxbMCycle 5 (-1) 6, ¬ C.IsPrimitive)) ∧
    -- 3. ZERO-PNT 7x ± 1 m = 5
    ((∀ C : AxbMCycle 7 1 5, ∀ i, C.t i = 1) ∧
      (∀ C : AxbMCycle 7 1 5, ¬ C.IsPrimitive) ∧
      (AxbMCycle 7 (-1) 5 → False)) :=
  ⟨⟨three_x_plus_one_five_cycles_complete_zero_sieve,
    three_x_plus_one_no_primitive_five_cycle_zero_sieve,
    three_x_minus_one_five_cycles_complete_zero_sieve,
    three_x_minus_one_no_primitive_five_cycle_zero_sieve,
    three_x_plus_one_six_cycles_complete_zero_sieve,
    three_x_plus_one_no_primitive_six_cycle_zero_sieve,
    three_x_minus_one_six_cycles_complete_zero_sieve,
    three_x_minus_one_no_primitive_six_cycle_zero_sieve,
    mCycle_and_negMCycle_five_six_zero_sieve.1,
    mCycle_and_negMCycle_five_six_zero_sieve.2.1,
    mCycle_and_negMCycle_five_six_zero_sieve.2.2.1,
    mCycle_and_negMCycle_five_six_zero_sieve.2.2.2⟩,
   ⟨five_x_plus_one_six_cycles_complete,
    five_x_plus_one_no_primitive_six_cycle,
    five_x_minus_one_six_cycles_complete,
    five_x_minus_one_no_primitive_six_cycle⟩,
   ⟨seven_x_plus_one_five_cycles_complete,
    seven_x_plus_one_no_primitive_five_cycle,
    seven_x_minus_one_no_five_cycle⟩⟩

end MasterCapstone

end SixCyclesAndSevenXFiveCyclesZeroPNT

end
