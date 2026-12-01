module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.SubsteppedSixFactorRhinLog23
public import Collatz.Log23CF
public import Collatz.MCycles
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Unconditional ZERO-PNT / ZERO-Baker / ZERO-`N_0`-Sieve Next-Frontier `m`-Cycles:
# `9x ± 1` (`1 ≤ m ≤ 5`), `7x - 1` (`m = 6, 7`), and `3x + 1` (`m = 7`)

This standalone module establishes three completely unconditional **ZERO-PNT**, **ZERO-Baker**,
and **ZERO-`N_0`-sieve** positive `m`-cycle classification and elimination theorems using ONLY
committed `d5db95d` linear forms (`SubsteppedSixFactorRhinLog23` and
`EffectiveLog2357AndSevenXOneCycles`), default Lean heartbeats, and strictly standard Lean
foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§0. Shared High-Precision Log Bounds, Universal Unimodular Farey Engine, Fixed-Point
   Fractional-Gap `T_max` Verifier, & `m`-Drop Syracuse Engine**:
   - 25-digit rational brackets on `log 2`, `log 3`, and `log 7` (deriving `log (8 / 7)` to 25
     digits via `log2357_atanh_rat_bounds` at `x = 1/15, N = 10` paired with 50-digit `Log23CF`).
   - Certified rational upper bounds on geometric valley-exponent sums `D(a, m)` for
     `(9, 1..5)`, `(7, 6..7)`, and `(3, 7)`.
   - Universal 3-case unimodular Farey elimination engine `farey_unimod_elim_core` paired with
     smooth-rational log certificates `log_le_of_smooth_div`.
   - **64-Bit Fixed-Point Fractional-Gap `T_max` Verifier** (`checkFPGapPlusRange`,
     `checkFPGapMinusRange`, scale `M = 10^{12}`): replaces multi-thousand-bit `a^K` / `2^S`
     exponentiation with depth-`11` balanced-binary fixed-point gap checks on `17`-digit `ℕ`s,
     certifying `t_min < T_cert` up to `K_small = 13,396` in milliseconds!
   - Balanced-binary `m`-drop early-exit Syracuse checker (`syrDropRunPow`, `syrCheckDrop`,
     `checkOddRangeDrop`) with `strip2Fast 5` (handling `v_2 ≤ 20` and up to `2^5 = 32` odd steps).

2. **§1. Complete ZERO-PNT Classification of `9x ± 1` (`1 ≤ m ≤ 5`)**
   (powered by `SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat` via
   `|S log 2 - K log 9| = |S log 2 - (2 K) log 3|` — ZERO new linear form!):
   - 1-line `3 ∤ x` coprimality elimination (`nine_cycle_not_dvd_three`): `9x ± 1 ≡ ±1 (mod 3)`
     excludes every multiple of `3` from every positive cycle.
   - Exact `K_max → K_small → T_max` chains across ALL `m = 1, 2, 3, 4, 5`:
     * `m = 1`: `K_max = 93 → K_small = 6` (`2` br) `→ T_max = 1 / 10`;
     * `m = 2`: `K_max = 481 → K_small = 22` (`4` br) `→ T_max = 3 / 21`;
     * `m = 3`: `K_max = 1,900 → K_small = 162` (`2` br) `→ T_max = 419 / 102`;
     * `m = 4`: `K_max = 6,940 → K_small = 709` (`2` br) `→ T_max = 558 / 6,545`;
     * `m = 5`: `K_max = 24,575 → K_small = 2,082` (`2` br) `→ T_max = 842 / 8,181`.
   - **`9x + 1`**: **EMPTY (`∅`)** — ZERO positive `m`-cycles in `ℕ⁺` for ALL `1 ≤ m ≤ 5`!
   - **`9x - 1`**: **ONLY `{1}`** (`k = 1, l = 2, S = 3`, explicit witness `nineXMinusOneCycle1`)
     for ALL `1 ≤ m ≤ 5` — ZERO primitive `m`-cycles for ALL `2 ≤ m ≤ 5`!

3. **§2. ZERO-PNT `7x - 1` Higher-Cycle Elimination (`m = 6, 7`)**
   (powered by `EffectiveLog2357AndSevenXOneCycles.log2357_effective_linear_form_log2_log7`):
   - `m = 6`: `K_max = 19,297,523 → K_small = 5,083` (`2` br) `→ T_max^- = 5,270` (`≤ 29` steps):
     **`AxbMCycle 7 (-1) 6 → False`** (EMPTY!).
   - `m = 7`: `K_max = 56,593,645 → K_small = 13,396` (`2` br) `→ T_max^- = 6,837` (`≤ 31` steps):
     **`AxbMCycle 7 (-1) 7 → False`** (EMPTY!).
   - Combined with committed `1 ≤ m ≤ 3`, proves ZERO positive `7x - 1` cycles for ALL
     `m ∈ {1, 2, 3, 6, 7}`!

4. **§3. ZERO-`N_0`-Sieve `3x + 1` `m = 7` Complete Classification**
   (powered by `SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat`):
   - `K_max = 5,785 → K_small = 709` (`1` br) `→ T_max^+ = 6,847` (`≤ 30` steps):
   - **`3x + 1`**: ONLY `7×{1}` (`∀ i, C.t i = 1`, ZERO primitive `7`-cycles) on BOTH
     `AxbMCycle 3 1 7` and committed `MCycle 7`, with **ZERO `N_0` bounded `ReachesOne` sieve**!

5. **§4. Master Capstone**: `nine_and_seven_x_minus_higher_cycles_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles

namespace NineAndSevenXMinusHigherCyclesZeroPNT

/-!
## §0. Shared 25-Digit Log Bounds, Unimodular Farey Engine, Fixed-Point `T_max`, & `m`-Drop Verifier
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

/-- **25-Digit Elementary Rational Bounds on `log 2`, `log 3`, and `log 7`**:
`log 2` and `log 3` follow directly from 50-digit `Log23CF`; `log 7 = 3 log 2 - log (8 / 7)`
uses `log2357_atanh_rat_bounds` at `x = 1/15, N = 10` (error `< 2 × 10^{-26}`). -/
theorem log237_bounds_25 :
    ((6931471805599453094172321 : ℚ) / 10 ^ 25 : ℝ) < Real.log 2 ∧
      Real.log 2 < ((6931471805599453094172322 : ℚ) / 10 ^ 25 : ℝ) ∧
    ((10986122886681096913952452 : ℚ) / 10 ^ 25 : ℝ) < Real.log 3 ∧
      Real.log 3 < ((10986122886681096913952453 : ℚ) / 10 ^ 25 : ℝ) ∧
    ((19459101490553133051053526 : ℚ) / 10 ^ 25 : ℝ) < Real.log 7 ∧
      Real.log 7 < ((19459101490553133051053530 : ℚ) / 10 ^ 25 : ℝ) := by
  have h2lo : ((6931471805599453094172321 : ℚ) / 10 ^ 25 : ℝ) < Real.log 2 := by
    refine lt_trans ?_ log2_gt_lo
    unfold log2NumLo; push_cast; norm_num
  have h2hi : Real.log 2 < ((6931471805599453094172322 : ℚ) / 10 ^ 25 : ℝ) := by
    refine lt_trans log2_lt_hi ?_
    unfold log2NumHi; push_cast; norm_num
  have h3lo : ((10986122886681096913952452 : ℚ) / 10 ^ 25 : ℝ) < Real.log 3 := by
    refine lt_trans ?_ log3_gt_lo
    unfold log3NumLo; push_cast; norm_num
  have h3hi : Real.log 3 < ((10986122886681096913952453 : ℚ) / 10 ^ 25 : ℝ) := by
    refine lt_trans log3_lt_hi ?_
    unfold log3NumHi; push_cast; norm_num
  have h87 := log2357_atanh_rat_bounds (x := 1 / 15) (by norm_num) (by norm_num) 10
    (lo := (1335313926245226231463436 : ℚ) / 10 ^ 25)
    (hi := (1335313926245226231463437 : ℚ) / 10 ^ 25)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h87_arg : (1 + ((1 / 15 : ℚ) : ℝ)) / (1 - ((1 / 15 : ℚ) : ℝ)) = 8 / 7 := by
    push_cast; norm_num
  rw [h87_arg, Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h87
  push_cast at h2lo h2hi h3lo h3hi h87 ⊢
  refine ⟨h2lo, h2hi, h3lo, h3hi, by linarith, by linarith⟩

/-- Exact identity `Real.log 9 = 2 * Real.log 3`. -/
theorem log_nine_eq_two_mul_log_three : Real.log (9 : ℝ) = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

/-- Certified rational upper bounds on the geometric valley-exponent sums
`D(a, m) = ∑_{j=0}^{m-1} (log a / log 2)^j` for `(9, 2..5)`, `(7, 6..7)`, and `(3, 7)`. -/
theorem geom_sum_bounds_frontier :
    (∑ j ∈ Finset.range 2, (Real.log 9 / Real.log 2) ^ j) < (416993 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 3, (Real.log 9 / Real.log 2) ^ j) < (284367 : ℝ) / 20000 ∧
    (∑ j ∈ Finset.range 4, (Real.log 9 / Real.log 2) ^ j) < (4607111 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 5, (Real.log 9 / Real.log 2) ^ j) < (7352097 : ℝ) / 50000 ∧
    (∑ j ∈ Finset.range 6, (Real.log 7 / Real.log 2) ^ j) < (27030397 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 7, (Real.log 7 / Real.log 2) ^ j) < (37991959 : ℝ) / 50000 ∧
    (∑ j ∈ Finset.range 7, (Real.log 3 / Real.log 2) ^ j) < (2062231 : ℝ) / 50000 := by
  obtain ⟨h2lo, _, _, _, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h3hi h7hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth3_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth7_pos : 0 < Real.log 7 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth9_pos : 0 < Real.log 9 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth3 : Real.log 3 / Real.log 2 < (158496251 : ℝ) / 10 ^ 8 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hth9 : Real.log 9 / Real.log 2 < (316992501 : ℝ) / 10 ^ 8 := by
    rw [log_nine_eq_two_mul_log_three, div_lt_iff₀ hlog2_pos]; linarith
  have hth7 : Real.log 7 / Real.log 2 < (2807354923 : ℝ) / 10 ^ 9 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith
  have hpow_lt : ∀ {x y : ℝ} (n : ℕ), 0 < x → x < y → 1 ≤ n → x ^ n < y ^ n :=
    fun n hx hxy hn => pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)
  have h9_2 := hpow_lt 2 hth9_pos hth9 (by omega)
  have h9_3 := hpow_lt 3 hth9_pos hth9 (by omega)
  have h9_4 := hpow_lt 4 hth9_pos hth9 (by omega)
  have h7_2 := hpow_lt 2 hth7_pos hth7 (by omega)
  have h7_3 := hpow_lt 3 hth7_pos hth7 (by omega)
  have h7_4 := hpow_lt 4 hth7_pos hth7 (by omega)
  have h7_5 := hpow_lt 5 hth7_pos hth7 (by omega)
  have h7_6 := hpow_lt 6 hth7_pos hth7 (by omega)
  have h3_2 := hpow_lt 2 hth3_pos hth3 (by omega)
  have h3_3 := hpow_lt 3 hth3_pos hth3 (by omega)
  have h3_4 := hpow_lt 4 hth3_pos hth3 (by omega)
  have h3_5 := hpow_lt 5 hth3_pos hth3 (by omega)
  have h3_6 := hpow_lt 6 hth3_pos hth3 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp only [pow_one]
    norm_num at hth9 ⊢; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp only [pow_one]
    norm_num at hth9 h9_2 ⊢; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at hth9 h9_2 h9_3 ⊢; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    simp only [pow_one]; norm_num at hth9 h9_2 h9_3 h9_4 ⊢; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at hth7 h7_2 h7_3 h7_4 h7_5 ⊢; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at hth7 h7_2 h7_3 h7_4 h7_5 h7_6 ⊢; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one]; norm_num at hth3 h3_2 h3_3 h3_4 h3_5 h3_6 ⊢; linarith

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
for ANY `a ∈ {3, 7, 9}`, `m ≥ 1`, `K ≥ lo ≥ 1`, `u ≥ 2`, and unimodular bracket
`pL / qL < log_2 a < pR / qR` (`pR * qL = pL * qR + 1`) with `K ≤ qL + qR - 1`:
1. `S * qL ≤ K * pL` forces `b = -1` and contradicts `log(m qL / (lo gL)) ≤ lo log 2 / D < log u`.
2. `K * pR ≤ S * qR` forces `b = +1` and contradicts `log(1 + m qR / (lo gR)) ≤ lo log 2 / D < log u`.
3. Otherwise strict interior `pL / qL < S / K < pR / qR` forces `K ≥ qL + qR` by unimodularity! -/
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
  · have hdiff_nn : (0 : ℝ) ≤ (K : ℝ) * (pL : ℝ) - (S : ℝ) * (qL : ℝ) := by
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
    · have hdiff_nn : (0 : ℝ) ≤ (S : ℝ) * (qR : ℝ) - (K : ℝ) * (pR : ℝ) := by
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
    · have hgeL : K * pL ≤ S * qL := by omega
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

/-- Wrapper of `farey_unimod_elim_core` for `AxbMCycle a b m` with `5 ≤ a` odd and `2 ≤ m`. -/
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

/-! ### 64-Bit Fixed-Point Fractional-Gap `T_max` Verifiers (`b = +1` and `b = -1`) -/

/-- Balanced-binary pure-`ℕ` verifier certifying `K * U + C ≤ M * ((K * L) / M + 1)`
for all `K ∈ [lo, hi]` (scale `M = 10^{12}`, `L / M < log_2 a < U / M`). -/
def checkFPGapPlusRange (L U M C lo hi : ℕ) : ℕ → Bool
  | 0 =>
    if lo > hi then true
    else if lo == hi then decide (lo * U + C ≤ M * ((lo * L) / M + 1))
    else false
  | f + 1 =>
    if lo > hi then true
    else if lo == hi then decide (lo * U + C ≤ M * ((lo * L) / M + 1))
    else
      let mid := (lo + hi) / 2
      checkFPGapPlusRange L U M C lo mid f &&
      checkFPGapPlusRange L U M C (mid + 1) hi f

theorem checkFPGapPlusRange_sound (L U M C : ℕ) :
    ∀ depth lo hi,
      checkFPGapPlusRange L U M C lo hi depth = true →
      ∀ K, lo ≤ K → K ≤ hi → K * U + C ≤ M * ((K * L) / M + 1) := by
  intro depth
  induction depth with
  | zero =>
    intro lo hi htrue K hlo hhi
    unfold checkFPGapPlusRange at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hK : K = lo := by omega
      subst hK
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at htrue
      exact htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq; simp [hb] at htrue
  | succ f ih =>
    intro lo hi htrue K hlo hhi
    unfold checkFPGapPlusRange at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hK : K = lo := by omega
      subst hK
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at htrue
      exact htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htrue
      set mid := (lo + hi) / 2
      by_cases hKm : K ≤ mid
      · exact ih lo mid htrue.1 K hlo hKm
      · exact ih (mid + 1) hi htrue.2 K (by omega) hhi

/-- Balanced-binary pure-`ℕ` verifier certifying `M * ((K * U) / M) + C ≤ K * L`
for all `K ∈ [lo, hi]` (scale `M = 10^{12}`, `L / M < log_2 a < U / M`). -/
def checkFPGapMinusRange (L U M C lo hi : ℕ) : ℕ → Bool
  | 0 =>
    if lo > hi then true
    else if lo == hi then decide (M * ((lo * U) / M) + C ≤ lo * L)
    else false
  | f + 1 =>
    if lo > hi then true
    else if lo == hi then decide (M * ((lo * U) / M) + C ≤ lo * L)
    else
      let mid := (lo + hi) / 2
      checkFPGapMinusRange L U M C lo mid f &&
      checkFPGapMinusRange L U M C (mid + 1) hi f

theorem checkFPGapMinusRange_sound (L U M C : ℕ) :
    ∀ depth lo hi,
      checkFPGapMinusRange L U M C lo hi depth = true →
      ∀ K, lo ≤ K → K ≤ hi → M * ((K * U) / M) + C ≤ K * L := by
  intro depth
  induction depth with
  | zero =>
    intro lo hi htrue K hlo hhi
    unfold checkFPGapMinusRange at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hK : K = lo := by omega
      subst hK
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at htrue
      exact htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq; simp [hb] at htrue
  | succ f ih =>
    intro lo hi htrue K hlo hhi
    unfold checkFPGapMinusRange at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hK : K = lo := by omega
      subst hK
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at htrue
      exact htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htrue
      set mid := (lo + hi) / 2
      by_cases hKm : K ≤ mid
      · exact ih lo mid htrue.1 K hlo hKm
      · exact ih (mid + 1) hi htrue.2 K (by omega) hhi

/-- **Soundness of Fixed-Point Fractional-Gap `T_max` Bound (`b = +1`)**:
from `L / M < log a / log 2 < U / M`, `K * U + C ≤ M * ((K * L) / M + 1)`, and
`0 < S log 2 - K log a < m / (d * t₀)`, deduces `t₀ < Tcert` in pure real arithmetic. -/
theorem t_min_lt_of_fpGap_plus {a d m K S t₀ Tcert L U M C : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M) (hC : 1 ≤ C) (ht0 : 1 ≤ t₀)
    (hL : (L : ℝ) * Real.log 2 < (M : ℝ) * Real.log (a : ℝ))
    (hU : (M : ℝ) * Real.log (a : ℝ) < (U : ℝ) * Real.log 2)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ))
    (hub : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ) < (m : ℝ) / ((d : ℝ) * (t₀ : ℝ)))
    (hgap : K * U + C ≤ M * ((K * L) / M + 1))
    (hnum : (m : ℝ) * (M : ℝ) ≤ (d : ℝ) * (Tcert : ℝ) * (C : ℝ) * Real.log 2) :
    t₀ < Tcert := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKL_lt_MS_R : ((K * L : ℕ) : ℝ) < ((M * S : ℕ) : ℝ) := by
    have h1 : (K : ℝ) * (L : ℝ) * Real.log 2 < (K : ℝ) * (M : ℝ) * Real.log (a : ℝ) := by
      nlinarith
    have h2 : (K : ℝ) * (M : ℝ) * Real.log (a : ℝ) < (M : ℝ) * (S : ℝ) * Real.log 2 := by
      nlinarith
    push_cast; nlinarith
  have hKL_lt_MS : K * L < M * S := by exact_mod_cast hKL_lt_MS_R
  have hS_ge : (K * L) / M + 1 ≤ S := by
    by_contra hlt
    have hle : S ≤ (K * L) / M := by omega
    have h1 : M * S ≤ M * ((K * L) / M) := Nat.mul_le_mul_left M hle
    have h2 : M * ((K * L) / M) ≤ K * L := Nat.mul_div_le (K * L) M
    omega
  have hC_le_R : (C : ℝ) ≤ (M : ℝ) * (S : ℝ) - (K : ℝ) * (U : ℝ) := by
    have h1 : K * U + C ≤ M * S := le_trans hgap (Nat.mul_le_mul_left M hS_ge)
    have h1R : ((K * U + C : ℕ) : ℝ) ≤ ((M * S : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R; linarith
  have hClf : (C : ℝ) * Real.log 2 < (M : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ)) := by
    have h1 : (C : ℝ) * Real.log 2 ≤ ((M : ℝ) * (S : ℝ) - (K : ℝ) * (U : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hC_le_R (le_of_lt hlog2_pos)
    nlinarith
  have hdt0_pos : (0 : ℝ) < (d : ℝ) * (t₀ : ℝ) := by positivity
  have hmul : (d : ℝ) * (t₀ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ)) < (m : ℝ) := by
    rwa [lt_div_iff₀ hdt0_pos, mul_comm] at hub
  have hlt_R : (d : ℝ) * (t₀ : ℝ) * (C : ℝ) * Real.log 2 < (d : ℝ) * (Tcert : ℝ) * (C : ℝ) * Real.log 2 := by
    have hstep1 : (d : ℝ) * (t₀ : ℝ) * ((C : ℝ) * Real.log 2) <
        (d : ℝ) * (t₀ : ℝ) * ((M : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ))) :=
      mul_lt_mul_of_pos_left hClf hdt0_pos
    have hstep2 : (M : ℝ) * ((d : ℝ) * (t₀ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log (a : ℝ))) <
        (M : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_left hmul hMR_pos
    linarith
  have hCR_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ht0_lt_R : (t₀ : ℝ) < (Tcert : ℝ) := by
    nlinarith [mul_pos (mul_pos hdR_pos hCR_pos) hlog2_pos]
  exact_mod_cast ht0_lt_R

/-- **Soundness of Fixed-Point Fractional-Gap `T_max` Bound (`b = -1`)**:
from `L / M < log a / log 2 < U / M`, `M * ((K * U) / M) + C ≤ K * L`, and
`0 < K log a - S log 2 < m / (d * t₀ - 1)`, deduces `t₀ < Tcert` in pure real arithmetic. -/
theorem t_min_lt_of_fpGap_minus {a d m K S t₀ Tcert L U M C : ℕ}
    (hd : 2 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M) (hC : 1 ≤ C) (ht0 : 1 ≤ t₀)
    (hL : (L : ℝ) * Real.log 2 < (M : ℝ) * Real.log (a : ℝ))
    (hU : (M : ℝ) * Real.log (a : ℝ) < (U : ℝ) * Real.log 2)
    (hpos : 0 < (K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2)
    (hub : (K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2 < (m : ℝ) / ((d : ℝ) * (t₀ : ℝ) - 1))
    (hgap : M * ((K * U) / M) + C ≤ K * L)
    (hnum : (m : ℝ) * (M : ℝ) ≤ ((d : ℝ) * (Tcert : ℝ) - 1) * (C : ℝ) * Real.log 2) :
    t₀ < Tcert := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hMS_lt_KU_R : ((M * S : ℕ) : ℝ) < ((K * U : ℕ) : ℝ) := by
    have h1 : (M : ℝ) * (S : ℝ) * Real.log 2 < (M : ℝ) * (K : ℝ) * Real.log (a : ℝ) := by
      nlinarith
    have h2 : (M : ℝ) * (K : ℝ) * Real.log (a : ℝ) < (K : ℝ) * (U : ℝ) * Real.log 2 := by
      nlinarith
    push_cast; nlinarith
  have hMS_lt_KU : M * S < K * U := by exact_mod_cast hMS_lt_KU_R
  have hS_le : S ≤ (K * U) / M := by
    by_contra hgt
    have hge : (K * U) / M + 1 ≤ S := by omega
    have h1 : M * ((K * U) / M + 1) ≤ M * S := Nat.mul_le_mul_left M hge
    have hdiv := Nat.div_add_mod (K * U) M
    have hmod := Nat.mod_lt (K * U) (by omega : 0 < M)
    have h2 : K * U < M * ((K * U) / M + 1) := by rw [Nat.mul_add, mul_one]; omega
    omega
  have hC_le_R : (C : ℝ) ≤ (K : ℝ) * (L : ℝ) - (M : ℝ) * (S : ℝ) := by
    have h1 : M * S + C ≤ K * L := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left M hS_le) C) hgap
    have h1R : ((M * S + C : ℕ) : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R; linarith
  have hClf : (C : ℝ) * Real.log 2 < (M : ℝ) * ((K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2) := by
    have h1 : (C : ℝ) * Real.log 2 ≤ ((K : ℝ) * (L : ℝ) - (M : ℝ) * (S : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hC_le_R (le_of_lt hlog2_pos)
    nlinarith
  have hdt0_sub_pos : (0 : ℝ) < (d : ℝ) * (t₀ : ℝ) - 1 := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have htR : (1 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht0
    nlinarith
  have hmul : ((d : ℝ) * (t₀ : ℝ) - 1) * ((K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2) < (m : ℝ) := by
    rwa [lt_div_iff₀ hdt0_sub_pos, mul_comm] at hub
  have hlt_R : ((d : ℝ) * (t₀ : ℝ) - 1) * (C : ℝ) * Real.log 2 <
      ((d : ℝ) * (Tcert : ℝ) - 1) * (C : ℝ) * Real.log 2 := by
    have hstep1 : ((d : ℝ) * (t₀ : ℝ) - 1) * ((C : ℝ) * Real.log 2) <
        ((d : ℝ) * (t₀ : ℝ) - 1) * ((M : ℝ) * ((K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2)) :=
      mul_lt_mul_of_pos_left hClf hdt0_sub_pos
    have hstep2 : (M : ℝ) * (((d : ℝ) * (t₀ : ℝ) - 1) * ((K : ℝ) * Real.log (a : ℝ) - (S : ℝ) * Real.log 2)) <
        (M : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_left hmul hMR_pos
    linarith
  have hCR_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht0_lt_R : (t₀ : ℝ) < (Tcert : ℝ) := by
    nlinarith [mul_pos hCR_pos hlog2_pos, mul_pos (mul_pos hdR_pos hCR_pos) hlog2_pos]
  exact_mod_cast ht0_lt_R

/-- Fixed-point `10^{12}` brackets for `log_2(3)`, `log_2(7)`, and `log_2(9)`. -/
theorem fp_log2_brackets_12 :
    (1584962500721 : ℝ) * Real.log 2 < (1000000000000 : ℝ) * Real.log 3 ∧
      (1000000000000 : ℝ) * Real.log 3 < (1584962500722 : ℝ) * Real.log 2 ∧
    (2807354922057 : ℝ) * Real.log 2 < (1000000000000 : ℝ) * Real.log 7 ∧
      (1000000000000 : ℝ) * Real.log 7 < (2807354922058 : ℝ) * Real.log 2 ∧
    (3169925001442 : ℝ) * Real.log 2 < (1000000000000 : ℝ) * Real.log 9 ∧
      (1000000000000 : ℝ) * Real.log 9 < (3169925001443 : ℝ) * Real.log 2 := by
  obtain ⟨h2lo, h2hi, _, _, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h7lo h7hi ⊢
  rw [log_nine_eq_two_mul_log_three]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Balanced-Binary `m`-Drop Early-Exit Syracuse Orbit Verifier (`strip2Fast 5`, `v_2 ≤ 20`) -/

/-- State of the balanced binary-tree `m`-drop Syracuse verifier. -/
inductive SyrDropState where
  | done : SyrDropState
  | fail : SyrDropState
  | running (cur dropsLeft : ℕ) : SyrDropState
  deriving DecidableEq

/-- Single `m`-drop Syracuse step using `strip2Fast 5` (handles `v_2 ≤ 20`, covering `9x + 1`
`max v_2 = 18`, `9x - 1` & `7x - 1` `max v_2 = 16`, and `3x + 1` `max v_2 = 14`). -/
def syrDropStep1 (a : ℕ) (isPlus : Bool) (x0 : ℕ) : SyrDropState → SyrDropState
  | .done => .done
  | .fail => .fail
  | .running cur dropsLeft =>
    let y := if isPlus then a * cur + 1 else a * cur - 1
    let nxt := strip2Fast 5 y
    if nxt % 2 = 0 then .fail
    else if nxt < x0 then .done
    else if nxt == x0 then .fail
    else if y % 4 = 0 then
      if dropsLeft ≤ 1 then .done
      else .running nxt (dropsLeft - 1)
    else .running nxt dropsLeft

/-- Execute up to `2 ^ stepDepth` Syracuse steps in recursion depth `stepDepth`. -/
def syrDropRunPow (a : ℕ) (isPlus : Bool) (x0 : ℕ) : ℕ → SyrDropState → SyrDropState
  | 0, st => syrDropStep1 a isPlus x0 st
  | k + 1, st =>
    match syrDropRunPow a isPlus x0 k st with
    | .running cur' drops' => syrDropRunPow a isPlus x0 k (.running cur' drops')
    | other => other

/-- **`m`-Drop Early-Exit Syracuse Checker**: returns `true` iff within `2 ^ stepDepth` odd
Syracuse steps from `x0` the orbit either drops `< x0` OR consumes all `m` peak drops
(`4 ∣ a * cur ± 1`) without returning to `x0`. -/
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
    · have hb : (lo == hi) = false := beq_false_of_ne heq; simp [hb] at htrue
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
  set nxt := strip2Fast 5 y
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
## §1. Complete ZERO-PNT Classification of `9x ± 1` (`1 ≤ m ≤ 5`)
-/

section NineXCycles

/-- **1-Line `3 ∤ x` Coprimality Theorem (`nine_cycle_not_dvd_three`)**:
Since `9 x ± 1 ≡ ±1 (mod 3)`, NO positive valley `C.t i` of ANY `9x ± 1` `m`-cycle is
divisible by `3`. -/
theorem nine_cycle_not_dvd_three {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 9 b m) (i : Fin m) : ¬ (3 ∣ C.t i) := by
  obtain ⟨i₀, hi₀⟩ := (nextIdx_bijective C.hm).surjective i
  have hpeak := C.peak_eq_pow_mul_next i₀
  rw [hi₀] at hpeak
  have hk1 : 1 ≤ C.k i₀ := C.hk_pos i₀
  set k' := C.k i₀ - 1
  have hk_eq : C.k i₀ = k' + 1 := by omega
  have hodd : compIterPM 9 b k' (C.t i₀) % 2 = 1 := C.hodd i₀ k' (by omega)
  have hstep := compStepPM_odd_int (q := 9) (by decide) hodd hb
  have hpeak' : compStepPM 9 b (compIterPM 9 b k' (C.t i₀)) = 2 ^ C.l i₀ * C.t i := by
    rw [← compIterPM_succ, ← hk_eq]; exact hpeak
  rw [hpeak'] at hstep
  rintro ⟨q, hq⟩
  rw [hq] at hstep
  push_cast at hstep
  have hmul : 2 * ((2 : ℤ) ^ C.l i₀ * (3 * (q : ℤ))) = 3 * (2 * (2 : ℤ) ^ C.l i₀ * (q : ℤ)) := by ring
  rw [hmul] at hstep
  rcases hb with rfl | rfl <;> omega

/-- **Linear-Form Bridge for `9x ± 1`**:
Because `|S log 2 - K log 9| = |S log 2 - (2 K) log 3|`, committed
`SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat` gives an unconditional
ZERO-PNT linear form lower bound for `9x ± 1` with ZERO new Padé/Rhin construction! -/
private theorem nine_substepped_familyA_exp_bound {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 9 b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    Real.exp (-(8 * Real.log 10 + ((886 : ℝ) / 100) * Real.log 2)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  have h2K_pos : 1 ≤ 2 * C.K := by have := C.K_pos; omega
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat (2 * C.K) C.S h2K_pos
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hlog9 : ((C.K : ℝ)) * Real.log (9 : ℕ) = ((2 * C.K : ℕ) : ℝ) * Real.log 3 := by
    push_cast; rw [log_nine_eq_two_mul_log_three]; ring
  rw [hlog9] at hgap
  have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
  have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
    rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
  have h2_exp : (2 : ℝ) ^ (-(886 / 100 : ℝ)) = Real.exp (-(((886 : ℝ) / 100) * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hmul_rpow : ((2 * C.K : ℕ) : ℝ) ^ (-(886 / 100 : ℝ)) =
      (2 : ℝ) ^ (-(886 / 100 : ℝ)) * (C.K : ℝ) ^ (-(886 / 100 : ℝ)) := by
    push_cast
    exact Real.mul_rpow (by positivity) (le_of_lt hK_pos)
  rw [hmul_rpow, h10_exp, h2_exp, Real.rpow_neg (le_of_lt hK_pos), ← mul_assoc,
      ← Real.exp_add, ← div_eq_mul_inv] at hlf
  have hrew : -(8 * Real.log 10) + -((886 : ℝ) / 100 * Real.log 2) =
      -(8 * Real.log 10 + (886 : ℝ) / 100 * Real.log 2) := by ring
  rw [hrew] at hlf
  exact le_trans hlf (le_of_lt hgap)

/-- Helper `Real.log 10 = Real.log 2 + Real.log 5`. -/
private theorem log_ten_eq : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

/-- Explicit `1`-cycle witness for `9x - 1`: `x₀ = 1` (`1 → 4 → 2 → 1`, `k = 1, l = 2, K = 1, S = 3`). -/
def nineXMinusOneCycle1 : AxbMCycle 9 (-1) 1 where
  hm := le_refl 1
  t := fun _ => 1
  k := fun _ => 1
  l := fun _ => 2
  ht_pos := fun _ => le_refl 1
  ht_odd := fun _ => rfl
  hk_pos := fun _ => le_refl 1
  hl_pos := fun _ => by decide
  hodd := fun _ j hj => by
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  heven := fun _ j h1 h2 => by
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl <;> decide
  hclose := fun _ => by decide

/-- Valley determinism for `9x - 1` at `1`: if `C.t i = 1`, then `C.k i = 1`, `C.l i = 2`,
and `C.t (nextIdx C.hm i) = 1`. -/
theorem nine_minus_valley_step_one {m : ℕ} (C : AxbMCycle 9 (-1) m) (i : Fin m)
    (h1 : C.t i = 1) : C.k i = 1 ∧ C.l i = 2 ∧ C.t (nextIdx C.hm i) = 1 := by
  have hk1 : C.k i = 1 := by
    by_contra hne
    have hge2 : 2 ≤ C.k i := by have := C.hk_pos i; omega
    have hodd1 := C.hodd i 1 (by omega)
    rw [h1] at hodd1
    have hval : compIterPM 9 (-1) 1 1 = 4 := by decide
    rw [hval] at hodd1; omega
  have hl2 : C.l i = 2 := by
    have hl1 : 1 ≤ C.l i := C.hl_pos i
    by_cases h1l : C.l i = 1
    · have hcl := C.hclose i
      rw [h1, hk1, h1l] at hcl
      have hval : compIterPM 9 (-1) (1 + 1) 1 = 2 := by decide
      rw [hval] at hcl
      have hodd := C.ht_odd (nextIdx C.hm i)
      rw [← hcl] at hodd; omega
    · by_contra hne2
      have hge3 : 3 ≤ C.l i := by omega
      have hev3 := C.heven i 3 (by omega) (by omega)
      rw [h1] at hev3
      have hval : compIterPM 9 (-1) 3 1 = 1 := by decide
      rw [hval] at hev3; omega
  have hnxt : C.t (nextIdx C.hm i) = 1 := by
    have hcl := C.hclose i
    rw [h1, hk1, hl2] at hcl
    have hval : compIterPM 9 (-1) (1 + 2) 1 = 1 := by decide
    rw [hval] at hcl; exact hcl.symm
  exact ⟨hk1, hl2, hnxt⟩

/-! ### 1A. `9x ± 1` `K_max` Cutoffs for `m = 1, 2, 3, 4, 5` -/

theorem nine_x_m1_K_le_93 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 1) : C.K ≤ 93 := by
  by_contra hgt
  have hK : 94 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hi0 : i₀ = 0 := Subsingleton.elim i₀ 0
  have hKeq : C.K = C.k i₀ := by unfold AxbMCycle.K; rw [Fin.sum_univ_one, hi0]
  have h2le : ((2 ^ C.K : ℕ) : ℝ) ≤ (C.u i₀ : ℝ) := by
    rw [hKeq]; exact_mod_cast C.pow_two_le_u (by omega) (by decide) hb i₀
  have hKlog0 : (C.K : ℝ) * Real.log 2 ≤ Real.log (C.u i₀ : ℝ) := by
    have := Real.log_le_log (by positivity) h2le
    simpa [Real.log_pow] using this
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((100001 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) := by
    nlinarith
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (94 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := nine_substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  have hlogK := log_le_of_smooth_div (M := (94 : ℝ)) (num := (2 : ℝ) ^ 9 * (3 : ℝ) ^ 2)
    (den := (7 : ℝ) ^ 2) (a2 := 9) (a3 := 2) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 2)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 1) (num := (2 : ℝ) ^ 1 * (5 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 2) (a2 := 1) (a3 := 0) (a5 := 1) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (1 : ℕ)) ≤ (105362 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 1) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2)
    (B := (886 : ℝ) / 100) (D := (100001 : ℝ) / 100000) (K₀ := 94) (logCm := (105362 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by rw [log_ten_eq]; norm_num at hlogK ⊢; linarith)
  have : C.K < 94 := by exact_mod_cast hlt
  omega

theorem nine_x_m2_K_le_481 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 2) : C.K ≤ 481 := by
  by_contra hgt
  have hK : 482 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((416993 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (482 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := nine_substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  have hlogK := log_le_of_smooth_div (M := (482 : ℝ)) (num := (3 : ℝ) ^ 3 * (5 : ℝ) ^ 3)
    (den := (7 : ℝ) ^ 1) (a2 := 0) (a3 := 3) (a5 := 3) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 1)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 2) (num := (2 : ℝ) ^ 2 * (5 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 2) (a2 := 2) (a3 := 0) (a5 := 1) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (2 : ℕ)) ≤ (798509 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 2) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2)
    (B := (886 : ℝ) / 100) (D := (416993 : ℝ) / 100000) (K₀ := 482) (logCm := (798509 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by rw [log_ten_eq]; norm_num at hlogK ⊢; linarith)
  have : C.K < 482 := by exact_mod_cast hlt
  omega

theorem nine_x_m3_K_le_1900 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 3) : C.K ≤ 1900 := by
  by_contra hgt
  have hK : 1901 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((284367 : ℝ) / 20000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (1901 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := nine_substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  have hlogK := log_le_of_smooth_div (M := (1901 : ℝ)) (num := (2 : ℝ) ^ 17 * (7 : ℝ) ^ 2)
    (den := (3 : ℝ) ^ 3 * (5 : ℝ) ^ 3) (a2 := 17) (a3 := 0) (a5 := 0) (a7 := 2) (b3 := 3) (b5 := 3) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 3) (num := (2 : ℝ) ^ 1 * (5 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 1) (a2 := 1) (a3 := 0) (a5 := 1) (a7 := 0) (b3 := 1) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (3 : ℕ)) ≤ (1203974 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 3) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2)
    (B := (886 : ℝ) / 100) (D := (284367 : ℝ) / 20000) (K₀ := 1901) (logCm := (1203974 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by rw [log_ten_eq]; norm_num at hlogK ⊢; linarith)
  have : C.K < 1901 := by exact_mod_cast hlt
  omega

theorem nine_x_m4_K_le_6940 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 4) : C.K ≤ 6940 := by
  by_contra hgt
  have hK : 6941 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((4607111 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (6941 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := nine_substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  have hlogK := log_le_of_smooth_div (M := (6941 : ℝ)) (num := (2 : ℝ) ^ 13 * (7 : ℝ) ^ 3)
    (den := (3 : ℝ) ^ 4 * (5 : ℝ) ^ 1) (a2 := 13) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 4) (b5 := 1) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 4) (num := (2 : ℝ) ^ 3 * (5 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 2) (a2 := 3) (a3 := 0) (a5 := 1) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (4 : ℕ)) ≤ (1491656 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 4) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2)
    (B := (886 : ℝ) / 100) (D := (4607111 : ℝ) / 100000) (K₀ := 6941) (logCm := (1491656 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by rw [log_ten_eq]; norm_num at hlogK ⊢; linarith)
  have : C.K < 6941 := by exact_mod_cast hlt
  omega

theorem nine_x_m5_K_le_24575 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 5) : C.K ≤ 24575 := by
  by_contra hgt
  have hK : 24576 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((7352097 : ℝ) / 50000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (24576 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hbound := nine_substepped_familyA_exp_bound hb C i₀ hmin
  obtain ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7lo h7hi
  have hlogK := log_le_of_smooth_div (M := (24576 : ℝ)) (num := (2 : ℝ) ^ 13 * (3 : ℝ) ^ 1)
    (den := 1) (a2 := 13) (a3 := 1) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 5) (num := (2 : ℝ) ^ 1 * (5 : ℝ) ^ 2)
    (den := (3 : ℝ) ^ 2) (a2 := 1) (a3 := 0) (a5 := 2) (a7 := 0) (b3 := 2) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (5 : ℕ)) ≤ (1714800 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 5) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2)
    (B := (886 : ℝ) / 100) (D := (7352097 : ℝ) / 50000) (K₀ := 24576) (logCm := (1714800 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by rw [log_ten_eq]; norm_num at hlogK ⊢; linarith)
  have : C.K < 24576 := by exact_mod_cast hlt
  omega

/-! ### 1B. `9x ± 1` Farey Bracket Reductions (`K_max → K_small = 6, 22, 162, 709, 2082`) -/

theorem nine_x_m1_K_le_6 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 1) : C.K ≤ 6 := by
  have hK93 := nine_x_m1_K_le_93 hb C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hi0 : i₀ = 0 := Subsingleton.elim i₀ 0
  have hKeq : C.K = C.k i₀ := by unfold AxbMCycle.K; rw [Fin.sum_univ_one, hi0]
  have h2le : ((2 ^ C.K : ℕ) : ℝ) ≤ (C.u i₀ : ℝ) := by
    rw [hKeq]; exact_mod_cast C.pow_two_le_u (by omega) (by decide) hb i₀
  have hKlog0 : (C.K : ℝ) * Real.log 2 ≤ Real.log (C.u i₀ : ℝ) := by
    have := Real.log_le_log (by positivity) h2le
    simpa [Real.log_pow] using this
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two (by omega) hb i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((100001 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) := by nlinarith
  have hside :
      (0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (9 : ℕ) ∧
        (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (9 : ℕ) < (1 : ℝ) / ((C.u i₀ : ℝ) - 1)) ∨
      (0 < (C.K : ℝ) * Real.log (9 : ℕ) - (C.S : ℝ) * Real.log 2 ∧
        (C.K : ℝ) * Real.log (9 : ℕ) - (C.S : ℝ) * Real.log 2 < (1 : ℝ) / (C.u i₀ : ℝ)) := by
    rcases hb with rfl | rfl
    · obtain ⟨_, _, hpos, hub⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
      exact Or.inl ⟨by simpa using hpos, by simpa using hub⟩
    · obtain ⟨_, _, hpos, hub⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
      exact Or.inr ⟨by simpa using hpos, by simpa using hub⟩
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by push_cast; exact log_nine_eq_two_mul_log_three
  have hK10 : C.K ≤ 10 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (1 : ℝ) * (53 : ℕ) / ((11 : ℕ) * ((20881 : ℝ) / 5000000)))
      (num := (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
      (a2 := 0) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (1 : ℝ) * (47 : ℕ) / ((11 : ℕ) * ((93747 : ℝ) / 10000000)))
      (num := (3 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
      (a2 := 0) (a3 := 2) (a5 := 0) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact farey_unimod_elim_core (a := 9) (m := 1) (K := C.K) (S := C.S) (lo := 11) (pL := 168) (qL := 53) (pR := 149) (qR := 47)
      (D := (100001 : ℝ) / 100000) (gL := (20881 : ℝ) / 5000000) (gR := (93747 : ℝ) / 10000000)
      (by omega) (by omega) hu2 (by norm_num) hKlog (by simpa using hside) (by omega) (by omega) (by decide)
      (by omega) (by omega) (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div (M := (1 : ℝ) * (6 : ℕ) / ((7 : ℕ) * ((13551 : ℝ) / 1000000)))
    (num := (3 : ℝ) ^ 2 * (7 : ℝ) ^ 1) (den := 1)
    (a2 := 0) (a3 := 2) (a5 := 0) (a7 := 1) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div (M := 1 + (1 : ℝ) * (5 : ℕ) / ((7 : ℕ) * ((10423 : ℝ) / 100000)))
    (num := (7 : ℝ) ^ 1) (den := 1)
    (a2 := 0) (a3 := 0) (a5 := 0) (a7 := 1) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact farey_unimod_elim_core (a := 9) (m := 1) (K := C.K) (S := C.S) (lo := 7) (pL := 19) (qL := 6) (pR := 16) (qR := 5)
    (D := (100001 : ℝ) / 100000) (gL := (13551 : ℝ) / 1000000) (gR := (10423 : ℝ) / 100000)
    (by omega) (by omega) hu2 (by norm_num) hKlog (by simpa using hside) (by omega) (by omega) (by decide)
    (by omega) (by omega) (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

theorem nine_x_m2_K_le_22 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 2) : C.K ≤ 22 := by
  have hK481 := nine_x_m2_K_le_481 hb C
  have hD := (geom_sum_bounds_frontier).1
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by push_cast; exact log_nine_eq_two_mul_log_three
  have hK52 : C.K ≤ 52 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (2 : ℝ) * (359 : ℕ) / ((53 : ℕ) * ((21317 : ℝ) / 10000000)))
      (num := (2 : ℝ) ^ 2 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 2) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (2 : ℝ) * (153 : ℕ) / ((53 : ℕ) * ((5111 : ℝ) / 5000000)))
      (num := (2 : ℝ) ^ 4 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 4) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (416993 : ℝ) / 100000)
      (gL := (21317 : ℝ) / 10000000) (gR := (5111 : ℝ) / 5000000)
      (by norm_num) (by simpa using hD) (lo := 53) (pL := 1138) (qL := 359) (pR := 485) (qR := 153)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  have hK34 : C.K ≤ 34 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (2 : ℝ) * (6 : ℕ) / ((35 : ℕ) * ((13551 : ℝ) / 1000000)))
      (num := (5 : ℝ) ^ 2) (den := 1)
      (a2 := 0) (a3 := 0) (a5 := 2) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (2 : ℝ) * (47 : ℕ) / ((35 : ℕ) * ((93747 : ℝ) / 10000000)))
      (num := (2 : ℝ) ^ 1 * (3 : ℝ) ^ 1 * (7 : ℝ) ^ 2) (den := 1)
      (a2 := 1) (a3 := 1) (a5 := 0) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (416993 : ℝ) / 100000)
      (gL := (13551 : ℝ) / 1000000) (gR := (93747 : ℝ) / 10000000)
      (by norm_num) (by simpa using hD) (lo := 35) (pL := 19) (qL := 6) (pR := 149) (qR := 47)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  have hK23 : C.K ≤ 23 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (2 : ℝ) * (6 : ℕ) / ((24 : ℕ) * ((13551 : ℝ) / 1000000)))
      (num := (5 : ℝ) ^ 1 * (7 : ℝ) ^ 1) (den := 1)
      (a2 := 0) (a3 := 0) (a5 := 1) (a7 := 1) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (2 : ℝ) * (29 : ℕ) / ((24 : ℕ) * ((50027 : ℝ) / 1000000)))
      (num := (7 : ℝ) ^ 2) (den := 1)
      (a2 := 0) (a3 := 0) (a5 := 0) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (416993 : ℝ) / 100000)
      (gL := (13551 : ℝ) / 1000000) (gR := (50027 : ℝ) / 1000000)
      (by norm_num) (by simpa using hD) (lo := 24) (pL := 19) (qL := 6) (pR := 92) (qR := 29)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div (M := (2 : ℝ) * (6 : ℕ) / ((23 : ℕ) * ((13551 : ℝ) / 1000000)))
    (num := (5 : ℝ) ^ 1 * (7 : ℝ) ^ 1) (den := 1)
    (a2 := 0) (a3 := 0) (a5 := 1) (a7 := 1) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div (M := 1 + (2 : ℝ) * (23 : ℕ) / ((23 : ℕ) * ((31789 : ℝ) / 500000)))
    (num := (5 : ℝ) ^ 1 * (7 : ℝ) ^ 1) (den := 1)
    (a2 := 0) (a3 := 0) (a5 := 1) (a7 := 1) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (416993 : ℝ) / 100000)
    (gL := (13551 : ℝ) / 1000000) (gR := (31789 : ℝ) / 500000)
    (by norm_num) (by simpa using hD) (lo := 23) (pL := 19) (qL := 6) (pR := 73) (qR := 23)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

theorem nine_x_m3_K_le_162 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 3) : C.K ≤ 162 := by
  have hK1900 := nine_x_m3_K_le_1900 hb C
  have hD := (geom_sum_bounds_frontier).2.1
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by push_cast; exact log_nine_eq_two_mul_log_three
  have hK235 : C.K ≤ 235 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (3 : ℝ) * (665 : ℕ) / ((236 : ℕ) * ((21827 : ℝ) / 250000000)))
      (num := (2 : ℝ) ^ 6 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 6) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (3 : ℝ) * (1483 : ℕ) / ((236 : ℕ) * ((42381 : ℝ) / 50000000)))
      (num := (2 : ℝ) ^ 6 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 6) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (284367 : ℝ) / 20000)
      (gL := (21827 : ℝ) / 250000000) (gR := (42381 : ℝ) / 50000000)
      (by norm_num) (by simpa using hD) (lo := 236) (pL := 2108) (qL := 665) (pR := 4701) (qR := 1483)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div (M := (3 : ℝ) * (206 : ℕ) / ((163 : ℕ) * ((1577 : ℝ) / 500000)))
    (num := (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 0) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div (M := 1 + (3 : ℝ) * (153 : ℕ) / ((163 : ℕ) * ((5111 : ℝ) / 5000000)))
    (num := (2 : ℝ) ^ 3 * (7 : ℝ) ^ 3) (den := 1)
    (a2 := 3) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (284367 : ℝ) / 20000)
    (gL := (1577 : ℝ) / 500000) (gR := (5111 : ℝ) / 5000000)
    (by norm_num) (by simpa using hD) (lo := 163) (pL := 653) (qL := 206) (pR := 485) (qR := 153)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

theorem nine_x_m4_K_le_709 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 4) : C.K ≤ 709 := by
  have hK6940 := nine_x_m4_K_le_6940 hb C
  have hD := (geom_sum_bounds_frontier).2.2.1
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by push_cast; exact log_nine_eq_two_mul_log_three
  have hK818 : C.K ≤ 818 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (4 : ℝ) * (665 : ℕ) / ((819 : ℕ) * ((21827 : ℝ) / 250000000)))
      (num := (2 : ℝ) ^ 5 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
      (a2 := 5) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (4 : ℝ) * (6803 : ℕ) / ((819 : ℕ) * ((2983 : ℝ) / 20000000)))
      (num := (2 : ℝ) ^ 7 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 7) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (4607111 : ℝ) / 100000)
      (gL := (21827 : ℝ) / 250000000) (gR := (2983 : ℝ) / 20000000)
      (by norm_num) (by simpa using hD) (lo := 819) (pL := 2108) (qL := 665) (pR := 21565) (qR := 6803)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div (M := (4 : ℝ) * (665 : ℕ) / ((710 : ℕ) * ((21827 : ℝ) / 250000000)))
    (num := (2 : ℝ) ^ 5 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 5) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div (M := 1 + (4 : ℝ) * (818 : ℕ) / ((710 : ℕ) * ((93493 : ℝ) / 100000000)))
    (num := (2 : ℝ) ^ 2 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 2) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (4607111 : ℝ) / 100000)
    (gL := (21827 : ℝ) / 250000000) (gR := (93493 : ℝ) / 100000000)
    (by norm_num) (by simpa using hD) (lo := 710) (pL := 2108) (qL := 665) (pR := 2593) (qR := 818)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

theorem nine_x_m5_K_le_2082 {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 9 b 5) : C.K ≤ 2082 := by
  have hK24575 := nine_x_m5_K_le_24575 hb C
  have hD := (geom_sum_bounds_frontier).2.2.2.1
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by push_cast; exact log_nine_eq_two_mul_log_three
  have hK3190 : C.K ≤ 3190 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div (M := (5 : ℝ) * (8133 : ℕ) / ((3191 : ℕ) * ((25459 : ℝ) / 1000000000)))
      (num := (2 : ℝ) ^ 8 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 8) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * (23734 : ℕ) / ((3191 : ℕ) * ((10929 : ℝ) / 1000000000)))
      (num := (2 : ℝ) ^ 11 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 11) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (7352097 : ℝ) / 50000)
      (gL := (25459 : ℝ) / 1000000000) (gR := (10929 : ℝ) / 1000000000)
      (by norm_num) (by simpa using hD) (lo := 3191) (pL := 25781) (qL := 8133) (pR := 75235) (qR := 23734)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by rw [hlog9]; norm_num; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div (M := (5 : ℝ) * (665 : ℕ) / ((2083 : ℕ) * ((21827 : ℝ) / 250000000)))
    (num := (2 : ℝ) ^ 4 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 4) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div (M := 1 + (5 : ℝ) * (2813 : ℕ) / ((2083 : ℕ) * ((673 : ℝ) / 1000000)))
    (num := (2 : ℝ) ^ 3 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 3) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (7352097 : ℝ) / 50000)
    (gL := (21827 : ℝ) / 250000000) (gR := (673 : ℝ) / 1000000)
    (by norm_num) (by simpa using hD) (lo := 2083) (pL := 2108) (qL := 665) (pR := 8917) (qR := 2813)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by rw [hlog9]; norm_num; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

/-! ### 1C. `9x ± 1` Fixed-Point `T_max` Certificates & `m`-Drop Syracuse Certificates (`1 ≤ m ≤ 5`) -/

private theorem cert_fp_9p1_m1 : checkFPGapPlusRange 3169925001442 3169925001443 (10^12) 150374992785 1 6 3 = true := rfl
private theorem cert_fp_9m1_m1 : checkFPGapMinusRange 3169925001442 3169925001443 (10^12) 19550008652 1 6 3 = true := rfl
private theorem cert_fp_9p1_m2 : checkFPGapPlusRange 3169925001442 3169925001443 (10^12) 111274975469 2 22 5 = true := rfl
private theorem cert_fp_9m1_m2 : checkFPGapMinusRange 3169925001442 3169925001443 (10^12) 19550008652 2 22 5 = true := rfl
private theorem cert_fp_9p1_m3 : checkFPGapPlusRange 3169925001442 3169925001443 (10^12) 1474779221 3 162 8 = true := rfl
private theorem cert_fp_9m1_m3 : checkFPGapMinusRange 3169925001442 3169925001443 (10^12) 6025076426 3 162 8 = true := rfl
private theorem cert_fp_9p1_m4 : checkFPGapPlusRange 3169925001442 3169925001443 (10^12) 1474779221 4 709 10 = true := rfl
private theorem cert_fp_9m1_m4 : checkFPGapMinusRange 3169925001442 3169925001443 (10^12) 125958930 4 709 10 = true := rfl
private theorem cert_fp_9p1_m5 : checkFPGapPlusRange 3169925001442 3169925001443 (10^12) 1222860031 5 2082 12 = true := rfl
private theorem cert_fp_9m1_m5 : checkFPGapMinusRange 3169925001442 3169925001443 (10^12) 125958930 5 2082 12 = true := rfl

private def isExcl9Plus (x : ℕ) : Bool := x % 3 == 0
private def isExcl9Minus (x : ℕ) : Bool := (x == 1) || (x % 3 == 0)

private theorem cert_syr_9p1_m1 : checkOddRangeDrop 9 true 2 1 isExcl9Plus 0 0 1 = true := rfl
private theorem cert_syr_9p1_m2 : checkOddRangeDrop 9 true 3 2 isExcl9Plus 0 1 2 = true := rfl
private theorem cert_syr_9p1_m3 : checkOddRangeDrop 9 true 4 3 isExcl9Plus 0 209 8 = true := rfl
private theorem cert_syr_9p1_m4 : checkOddRangeDrop 9 true 5 4 isExcl9Plus 0 278 9 = true := rfl
private theorem cert_syr_9p1_m5 : checkOddRangeDrop 9 true 5 5 isExcl9Plus 0 420 9 = true := rfl

private theorem cert_syr_9m1_m1 : checkOddRangeDrop 9 false 2 1 isExcl9Minus 0 4 3 = true := rfl
private theorem cert_syr_9m1_m2 : checkOddRangeDrop 9 false 4 2 isExcl9Minus 0 10 4 = true := rfl
private theorem cert_syr_9m1_m3 : checkOddRangeDrop 9 false 4 3 isExcl9Minus 0 50 6 = true := rfl

private theorem cert_syr_9m1_m4_c0 : checkOddRangeDrop 9 false 5 4 isExcl9Minus 0 819 10 = true := rfl
private theorem cert_syr_9m1_m4_c1 : checkOddRangeDrop 9 false 5 4 isExcl9Minus 820 1639 10 = true := rfl
private theorem cert_syr_9m1_m4_c2 : checkOddRangeDrop 9 false 5 4 isExcl9Minus 1640 2459 10 = true := rfl
private theorem cert_syr_9m1_m4_c3 : checkOddRangeDrop 9 false 5 4 isExcl9Minus 2460 3272 10 = true := rfl

private theorem cert_syr_9m1_m5_c0 : checkOddRangeDrop 9 false 5 5 isExcl9Minus 0 1023 10 = true := rfl
private theorem cert_syr_9m1_m5_c1 : checkOddRangeDrop 9 false 5 5 isExcl9Minus 1024 2047 10 = true := rfl
private theorem cert_syr_9m1_m5_c2 : checkOddRangeDrop 9 false 5 5 isExcl9Minus 2048 3071 10 = true := rfl
private theorem cert_syr_9m1_m5_c3 : checkOddRangeDrop 9 false 5 5 isExcl9Minus 3072 4090 10 = true := rfl

/-- Generic `9x + 1` valley upper bound from fixed-point gap certificate. -/
private theorem nine_plus_t_min_lt {m Ksmall Cgap depth : ℕ} (Tcert : ℕ)
    (C : AxbMCycle 9 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hKle : C.K ≤ Ksmall) (hC : 1 ≤ Cgap)
    (hfp : checkFPGapPlusRange 3169925001442 3169925001443 (10^12) Cgap m Ksmall depth = true)
    (hnum : (m : ℝ) * (1000000000000 : ℝ) ≤ (7 : ℝ) * (Tcert : ℝ) * (Cgap : ℝ) * Real.log 2) :
    C.t i₀ < Tcert := by
  obtain ⟨_, _, hpos, hub⟩ := C.plus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) - 1 = (7 : ℝ) * (C.t i₀ : ℝ) := by
    have := C.u_plus_eq (by omega) i₀; push_cast [this]; ring
  rw [hu_eq] at hub
  obtain ⟨_, _, _, _, hL9, hU9⟩ := fp_log2_brackets_12
  exact t_min_lt_of_fpGap_plus (a := 9) (d := 7) (m := m) (K := C.K) (S := C.S)
    (t₀ := C.t i₀) (Tcert := Tcert) (L := 3169925001442) (U := 3169925001443) (M := 10^12) (C := Cgap)
    (by omega) C.K_pos (by norm_num) hC (C.ht_pos i₀)
    (by push_cast; exact hL9) (by push_cast; exact hU9) hpos hub
    (checkFPGapPlusRange_sound _ _ _ _ depth m Ksmall hfp C.K C.m_le_K hKle)
    (by push_cast; exact hnum)

/-- Generic `9x - 1` valley upper bound from fixed-point gap certificate. -/
private theorem nine_minus_t_min_lt {m Ksmall Cgap depth : ℕ} (Tcert : ℕ)
    (C : AxbMCycle 9 (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hKle : C.K ≤ Ksmall) (hC : 1 ≤ Cgap)
    (hfp : checkFPGapMinusRange 3169925001442 3169925001443 (10^12) Cgap m Ksmall depth = true)
    (hnum : (m : ℝ) * (1000000000000 : ℝ) ≤ ((7 : ℝ) * (Tcert : ℝ) - 1) * (Cgap : ℝ) * Real.log 2) :
    C.t i₀ < Tcert := by
  obtain ⟨_, _, hpos, hub⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) = (7 : ℝ) * (C.t i₀ : ℝ) - 1 := by
    have h1 := C.u_minus_eq (by omega) i₀
    have ht1 := C.ht_pos i₀
    have h2 : (C.u i₀ : ℤ) = 7 * (C.t i₀ : ℤ) - 1 := by omega
    exact_mod_cast h2
  rw [hu_eq] at hub
  obtain ⟨_, _, _, _, hL9, hU9⟩ := fp_log2_brackets_12
  exact t_min_lt_of_fpGap_minus (a := 9) (d := 7) (m := m) (K := C.K) (S := C.S)
    (t₀ := C.t i₀) (Tcert := Tcert) (L := 3169925001442) (U := 3169925001443) (M := 10^12) (C := Cgap)
    (by omega) C.K_pos (by norm_num) hC (C.ht_pos i₀)
    (by push_cast; exact hL9) (by push_cast; exact hU9) hpos hub
    (checkFPGapMinusRange_sound _ _ _ _ depth m Ksmall hfp C.K C.m_le_K hKle)
    (by push_cast; exact hnum)

private theorem isExcl9Plus_false_of_not_dvd3 {x : ℕ} (hnd : ¬ (3 ∣ x)) : isExcl9Plus x = false := by
  unfold isExcl9Plus
  exact beq_false_of_ne (fun h => hnd (Nat.dvd_of_mod_eq_zero h))

private theorem isExcl9Minus_false_of_ne1_not_dvd3 {x : ℕ} (hne1 : x ≠ 1) (hnd : ¬ (3 ∣ x)) :
    isExcl9Minus x = false := by
  unfold isExcl9Minus
  rw [beq_false_of_ne hne1, beq_false_of_ne (fun h => hnd (Nat.dvd_of_mod_eq_zero h))]; rfl

/-! ### 1D. Complete ZERO-PNT Classification Theorems for `9x + 1` and `9x - 1` (`1 ≤ m ≤ 5`) -/

/-- **Theorem 1.1 (`nine_x_plus_one_no_cycles_1_to_5`)**:
`9x + 1` has **ZERO (`∅`)** positive `m`-cycles in all of `ℕ⁺` for ALL `m ∈ {1, 2, 3, 4, 5}`! -/
theorem nine_x_plus_one_no_cycles_1_to_5 :
    (AxbMCycle 9 1 1 → False) ∧
    (AxbMCycle 9 1 2 → False) ∧
    (AxbMCycle 9 1 3 → False) ∧
    (AxbMCycle 9 1 4 → False) ∧
    (AxbMCycle 9 1 5 → False) := by
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_plus_t_min_lt 2 C i₀ hmin (nine_x_m1_K_le_6 (Or.inl rfl) C) (by omega)
      cert_fp_9p1_m1 (by norm_num; linarith)
    have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
    have hnd := nine_cycle_not_dvd_three (Or.inl rfl) C i₀
    have htrue := checkOddRangeDrop_sound 9 true 2 1 isExcl9Plus 1 0 0 cert_syr_9p1_m1 j
      (by omega) (by omega) (by rw [hj]; exact isExcl9Plus_false_of_not_dvd3 hnd)
    rw [hj] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 2
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_plus_t_min_lt 4 C i₀ hmin (nine_x_m2_K_le_22 (Or.inl rfl) C) (by omega)
      cert_fp_9p1_m2 (by norm_num; linarith)
    have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
    have hnd := nine_cycle_not_dvd_three (Or.inl rfl) C i₀
    have htrue := checkOddRangeDrop_sound 9 true 3 2 isExcl9Plus 2 0 1 cert_syr_9p1_m2 j
      (by omega) (by omega) (by rw [hj]; exact isExcl9Plus_false_of_not_dvd3 hnd)
    rw [hj] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 3
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_plus_t_min_lt 420 C i₀ hmin (nine_x_m3_K_le_162 (Or.inl rfl) C) (by omega)
      cert_fp_9p1_m3 (by norm_num; linarith)
    have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
    have hnd := nine_cycle_not_dvd_three (Or.inl rfl) C i₀
    have htrue := checkOddRangeDrop_sound 9 true 4 3 isExcl9Plus 8 0 209 cert_syr_9p1_m3 j
      (by omega) (by omega) (by rw [hj]; exact isExcl9Plus_false_of_not_dvd3 hnd)
    rw [hj] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 4
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_plus_t_min_lt 559 C i₀ hmin (nine_x_m4_K_le_709 (Or.inl rfl) C) (by omega)
      cert_fp_9p1_m4 (by norm_num; linarith)
    have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
    have hnd := nine_cycle_not_dvd_three (Or.inl rfl) C i₀
    have htrue := checkOddRangeDrop_sound 9 true 5 4 isExcl9Plus 9 0 278 cert_syr_9p1_m4 j
      (by omega) (by omega) (by rw [hj]; exact isExcl9Plus_false_of_not_dvd3 hnd)
    rw [hj] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_plus_t_min_lt 843 C i₀ hmin (nine_x_m5_K_le_2082 (Or.inl rfl) C) (by omega)
      cert_fp_9p1_m5 (by norm_num; linarith)
    have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
    have hnd := nine_cycle_not_dvd_three (Or.inl rfl) C i₀
    have htrue := checkOddRangeDrop_sound 9 true 5 5 isExcl9Plus 9 0 420 cert_syr_9p1_m5 j
      (by omega) (by omega) (by rw [hj]; exact isExcl9Plus_false_of_not_dvd3 hnd)
    rw [hj] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (cycleOddSeq_ge_min (by omega) (by decide) (Or.inl rfl) C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- **Theorem 1.2 (`nine_x_minus_one_complete_1_to_5`)**:
For ALL `m ∈ {1, 2, 3, 4, 5}`, EVERY positive `AxbMCycle 9 (-1) m` consists solely of `{1}`
(`∀ i, C.t i = 1`, `C.K = m`, `C.S = 3 * m`):
- Unique `1`-cycle: `nineXMinusOneCycle1` (`t = 1, K = 1, S = 3`);
- **ZERO (`∅`)** primitive `m`-cycles for ALL `m ∈ {2, 3, 4, 5}`! -/
theorem nine_x_minus_one_complete_1_to_5 :
    (nineXMinusOneCycle1.K = 1 ∧ nineXMinusOneCycle1.S = 3 ∧ nineXMinusOneCycle1.t 0 = 1) ∧
    (∀ C : AxbMCycle 9 (-1) 1, C.t 0 = 1 ∧ C.K = 1 ∧ C.S = 3) ∧
    (∀ C : AxbMCycle 9 (-1) 2, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 9 (-1) 3, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 9 (-1) 4, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 9 (-1) 5, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) := by
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_minus_t_min_lt 11 C i₀ hmin (nine_x_m1_K_le_6 (Or.inr rfl) C) (by omega)
      cert_fp_9m1_m1 (by norm_num; linarith)
    have h1 : C.t i₀ = 1 := by
      by_contra hne1
      have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
      have hnd := nine_cycle_not_dvd_three (Or.inr rfl) C i₀
      have htrue := checkOddRangeDrop_sound 9 false 2 1 isExcl9Minus 3 0 4 cert_syr_9m1_m1 j
        (by omega) (by omega) (by rw [hj]; exact isExcl9Minus_false_of_ne1_not_dvd3 hne1 hnd)
      rw [hj] at htrue
      have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
        (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 2
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hi0 : i₀ = 0 := Subsingleton.elim i₀ 0
    rw [hi0] at h1
    obtain ⟨hk1, hl2, _⟩ := nine_minus_valley_step_one C 0 h1
    have hK : C.K = 1 := by unfold AxbMCycle.K; rw [Fin.sum_univ_one, hk1]
    have hL : C.L = 2 := by unfold AxbMCycle.L; rw [Fin.sum_univ_one, hl2]
    exact ⟨h1, hK, by unfold AxbMCycle.S; omega⟩
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_minus_t_min_lt 22 C i₀ hmin (nine_x_m2_K_le_22 (Or.inr rfl) C) (by omega)
      cert_fp_9m1_m2 (by norm_num; linarith)
    have h1 : C.t i₀ = 1 := by
      by_contra hne1
      have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
      have hnd := nine_cycle_not_dvd_three (Or.inr rfl) C i₀
      have htrue := checkOddRangeDrop_sound 9 false 4 2 isExcl9Minus 4 0 10 cert_syr_9m1_m2 j
        (by omega) (by omega) (by rw [hj]; exact isExcl9Minus_false_of_ne1_not_dvd3 hne1 hnd)
      rw [hj] at htrue
      have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
        (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 4
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (nine_minus_valley_step_one C i hi).2.2)
    exact ⟨hall, not_primitive_of_all_eq (by omega) C hall⟩
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_minus_t_min_lt 103 C i₀ hmin (nine_x_m3_K_le_162 (Or.inr rfl) C) (by omega)
      cert_fp_9m1_m3 (by norm_num; linarith)
    have h1 : C.t i₀ = 1 := by
      by_contra hne1
      have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
      have hnd := nine_cycle_not_dvd_three (Or.inr rfl) C i₀
      have htrue := checkOddRangeDrop_sound 9 false 4 3 isExcl9Minus 6 0 50 cert_syr_9m1_m3 j
        (by omega) (by omega) (by rw [hj]; exact isExcl9Minus_false_of_ne1_not_dvd3 hne1 hnd)
      rw [hj] at htrue
      have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
        (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 4
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (nine_minus_valley_step_one C i hi).2.2)
    exact ⟨hall, not_primitive_of_all_eq (by omega) C hall⟩
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_minus_t_min_lt 6546 C i₀ hmin (nine_x_m4_K_le_709 (Or.inr rfl) C) (by omega)
      cert_fp_9m1_m4 (by norm_num; linarith)
    have h1 : C.t i₀ = 1 := by
      by_contra hne1
      have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
      have hnd := nine_cycle_not_dvd_three (Or.inr rfl) C i₀
      have hexcl : isExcl9Minus (2 * j + 1) = false := by
        rw [hj]; exact isExcl9Minus_false_of_ne1_not_dvd3 hne1 hnd
      have htrue : syrCheckDrop 9 false (2 * j + 1) 5 (2 * j + 1) 4 = true := by
        by_cases h0 : j ≤ 819
        · exact checkOddRangeDrop_sound 9 false 5 4 isExcl9Minus 10 0 819 cert_syr_9m1_m4_c0 j (by omega) h0 hexcl
        · by_cases h1' : j ≤ 1639
          · exact checkOddRangeDrop_sound 9 false 5 4 isExcl9Minus 10 820 1639 cert_syr_9m1_m4_c1 j (by omega) h1' hexcl
          · by_cases h2' : j ≤ 2459
            · exact checkOddRangeDrop_sound 9 false 5 4 isExcl9Minus 10 1640 2459 cert_syr_9m1_m4_c2 j (by omega) h2' hexcl
            · exact checkOddRangeDrop_sound 9 false 5 4 isExcl9Minus 10 2460 3272 cert_syr_9m1_m4_c3 j (by omega) (by omega) hexcl
      rw [hj] at htrue
      have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
        (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 5
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (nine_minus_valley_step_one C i hi).2.2)
    exact ⟨hall, not_primitive_of_all_eq (by omega) C hall⟩
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have ht := nine_minus_t_min_lt 8182 C i₀ hmin (nine_x_m5_K_le_2082 (Or.inr rfl) C) (by omega)
      cert_fp_9m1_m5 (by norm_num; linarith)
    have h1 : C.t i₀ = 1 := by
      by_contra hne1
      have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
      have hnd := nine_cycle_not_dvd_three (Or.inr rfl) C i₀
      have hexcl : isExcl9Minus (2 * j + 1) = false := by
        rw [hj]; exact isExcl9Minus_false_of_ne1_not_dvd3 hne1 hnd
      have htrue : syrCheckDrop 9 false (2 * j + 1) 5 (2 * j + 1) 5 = true := by
        by_cases h0 : j ≤ 1023
        · exact checkOddRangeDrop_sound 9 false 5 5 isExcl9Minus 10 0 1023 cert_syr_9m1_m5_c0 j (by omega) h0 hexcl
        · by_cases h1' : j ≤ 2047
          · exact checkOddRangeDrop_sound 9 false 5 5 isExcl9Minus 10 1024 2047 cert_syr_9m1_m5_c1 j (by omega) h1' hexcl
          · by_cases h2' : j ≤ 3071
            · exact checkOddRangeDrop_sound 9 false 5 5 isExcl9Minus 10 2048 3071 cert_syr_9m1_m5_c2 j (by omega) h2' hexcl
            · exact checkOddRangeDrop_sound 9 false 5 5 isExcl9Minus 10 3072 4090 cert_syr_9m1_m5_c3 j (by omega) (by omega) hexcl
      rw [hj] at htrue
      have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
        (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 5
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (nine_minus_valley_step_one C i hi).2.2)
    exact ⟨hall, not_primitive_of_all_eq (by omega) C hall⟩

end NineXCycles

/-!
## §2. ZERO-PNT `7x - 1` Higher-Cycle Elimination (`m = 6` and `m = 7`)
-/

section SevenXMinusHigherCycles

/-- **ZERO-PNT Unconditional `K ≤ 19,297,523` Cutoff for `7x ± 1` `6`-Cycles**
(via committed `log2357_effective_linear_form_log2_log7`). -/
theorem seven_x_six_cycle_K_le_19297523 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 6) : C.K ≤ 19297523 := by
  by_contra hgt
  have hK : 19297524 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.2.2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((27030397 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (19297524 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := log2357_effective_linear_form_log2_log7 (k := C.K) C.K_pos C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hbound : Real.exp (-(16100 : ℝ)) / (C.K : ℝ) ^ (1990 : ℝ) ≤ (6 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv] at hlf
    exact le_trans hlf (le_of_lt (by simpa using hgap))
  obtain ⟨h2lo, h2hi, _, h5hi, h7lo, _⟩ := log257_bounds_15
  obtain ⟨h3lo, _⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h5hi h7lo
  have hlogK := log_le_of_smooth_div (M := (19297524 : ℝ)) (num := (2 : ℝ) ^ 32 * (5 : ℝ) ^ 3)
    (den := (3 : ℝ) ^ 4 * (7 : ℝ) ^ 3) (a2 := 32) (a3 := 0) (a5 := 3) (a7 := 0) (b3 := 4) (b5 := 0) (b7 := 3)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 6) (num := (2 : ℝ) ^ 2 * (5 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 1) (a2 := 2) (a3 := 0) (a5 := 1) (a7 := 0) (b3 := 1) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (6 : ℕ)) ≤ (1897121 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 6) (u := C.u i₀)
    (A := 16100) (B := 1990) (D := (27030397 : ℝ) / 100000) (K₀ := 19297524)
    (logCm := (1897121 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by norm_num at hlogK ⊢; linarith)
  have : C.K < 19297524 := by exact_mod_cast hlt
  omega

/-- **2-Bracket Farey Reduction for `7x ± 1` `6`-Cycles**: `19,297,523 → K ≤ 5,083`. -/
theorem seven_x_six_cycle_K_le_5083 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 6) : C.K ≤ 5083 := by
  have hKmax := seven_x_six_cycle_K_le_19297523 hb C
  have hD := (geom_sum_bounds_frontier).2.2.2.2.1
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi⟩ := log3_bounds_15
  obtain ⟨h2lo25, h2hi25, _, _, h7lo25, h7hi25⟩ := log237_bounds_25
  push_cast at h2lo h2hi h3hi h5hi h7hi h2lo25 h2hi25 h7lo25 h7hi25
  have hK10120 : C.K ≤ 10120 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div
      (M := (6 : ℝ) * (12067565 : ℕ) / ((10121 : ℕ) * ((12357 : ℝ) / 250000000000)))
      (num := (2 : ℝ) ^ 27 * (3 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 27) (a3 := 1) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div
      (M := 1 + (6 : ℝ) * (7893843 : ℕ) / ((10121 : ℕ) * ((5021 : ℝ) / 200000000000)))
      (num := (2 : ℝ) ^ 29 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 29) (a3 := 0) (a5 := 0) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (27030397 : ℝ) / 100000)
      (gL := (12357 : ℝ) / 250000000000) (gR := (5021 : ℝ) / 200000000000)
      (by norm_num) (by simpa using hD)
      (lo := 10121) (pL := 33877938) (qL := 12067565) (pR := 22160819) (qR := 7893843)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div
    (M := (6 : ℝ) * (8321 : ℕ) / ((5084 : ℕ) * ((531 : ℝ) / 2500000)))
    (num := (2 : ℝ) ^ 6 * (3 : ℝ) ^ 1 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 6) (a3 := 1) (a5 := 1) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div
    (M := 1 + (6 : ℝ) * (2964 : ℕ) / ((5084 : ℕ) * ((76393 : ℝ) / 10000000000)))
    (num := (2 : ℝ) ^ 8 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
    (a2 := 8) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (27030397 : ℝ) / 100000)
    (gL := (531 : ℝ) / 2500000) (gR := (76393 : ℝ) / 10000000000)
    (by norm_num) (by simpa using hD)
    (lo := 5084) (pL := 23360) (qL := 8321) (pR := 8321) (qR := 2964)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num)
    (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

/-- **ZERO-PNT Unconditional `K ≤ 56,593,645` Cutoff for `7x ± 1` `7`-Cycles**
(via committed `log2357_effective_linear_form_log2_log7`). -/
theorem seven_x_seven_cycle_K_le_56593645 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 7) : C.K ≤ 56593645 := by
  by_contra hgt
  have hK : 56593646 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.2.2.2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((37991959 : ℝ) / 50000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (56593646 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := log2357_effective_linear_form_log2_log7 (k := C.K) C.K_pos C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hbound : Real.exp (-(16100 : ℝ)) / (C.K : ℝ) ^ (1990 : ℝ) ≤ (7 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv] at hlf
    exact le_trans hlf (le_of_lt (by simpa using hgap))
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  have hlogK := log_le_of_smooth_div (M := (56593646 : ℝ)) (num := (2 : ℝ) ^ 21 * (3 : ℝ) ^ 3)
    (den := 1) (a2 := 21) (a3 := 3) (a5 := 0) (a7 := 0) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 7) (num := (2 : ℝ) ^ 1 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 2) (a2 := 1) (a3 := 0) (a5 := 1) (a7 := 1) (b3 := 2) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (7 : ℕ)) ≤ (2051272 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 7) (u := C.u i₀)
    (A := 16100) (B := 1990) (D := (37991959 : ℝ) / 50000) (K₀ := 56593646)
    (logCm := (2051272 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by norm_num at hlogK ⊢; linarith)
  have : C.K < 56593646 := by exact_mod_cast hlt
  omega

/-- **2-Bracket Farey Reduction for `7x ± 1` `7`-Cycles**: `56,593,645 → K ≤ 13,396`. -/
theorem seven_x_seven_cycle_K_le_13396 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 7) : C.K ≤ 13396 := by
  have hKmax := seven_x_seven_cycle_K_le_56593645 hb C
  have hD := (geom_sum_bounds_frontier).2.2.2.2.2.1
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi⟩ := log3_bounds_15
  obtain ⟨h2lo25, h2hi25, _, _, h7lo25, h7hi25⟩ := log237_bounds_25
  push_cast at h2lo h2hi h3hi h5hi h7hi h2lo25 h2hi25 h7lo25 h7hi25
  have hK32523 : C.K ≤ 32523 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_div
      (M := (7 : ℝ) * (47816659 : ℕ) / ((32524 : ℕ) * ((23541 : ℝ) / 1000000000000)))
      (num := (2 : ℝ) ^ 28 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 28) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hlogR := log_le_of_smooth_div
      (M := 1 + (7 : ℝ) * (27855251 : ℕ) / ((32524 : ℕ) * ((39113 : ℝ) / 50000000000000)))
      (num := (2 : ℝ) ^ 32 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
      (a2 := 32) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (37991959 : ℝ) / 50000)
      (gL := (23541 : ℝ) / 1000000000000) (gR := (39113 : ℝ) / 50000000000000)
      (by norm_num) (by simpa using hD)
      (lo := 32524) (pL := 134238333) (qL := 47816659) (pR := 78199576) (qR := 27855251)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num)
      (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_div
    (M := (7 : ℝ) * (32033 : ℕ) / ((13397 : ℕ) * ((15129 : ℝ) / 100000000)))
    (num := (2 : ℝ) ^ 6 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 3) (den := 1)
    (a2 := 6) (a3 := 0) (a5 := 1) (a7 := 3) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div
    (M := 1 + (7 : ℝ) * (2964 : ℕ) / ((13397 : ℕ) * ((76393 : ℝ) / 10000000000)))
    (num := (2 : ℝ) ^ 7 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 1) (den := 1)
    (a2 := 7) (a3 := 2) (a5 := 2) (a7 := 1) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact axb_farey_unimod_elim (by omega) (by decide) hb (by omega) C (D := (37991959 : ℝ) / 50000)
    (gL := (15129 : ℝ) / 100000000) (gR := (76393 : ℝ) / 10000000000)
    (by norm_num) (by simpa using hD)
    (lo := 13397) (pL := 89928) (qL := 32033) (pR := 8321) (qR := 2964)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num)
    (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

/-! ### 2B. Fixed-Point Gap `T_max^-` & `m`-Drop Syracuse Certificates for `7x - 1` (`m = 6, 7`) -/

private theorem cert_fp_7m1_m6_c0 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 328482401 6 1700 11 = true := rfl
private theorem cert_fp_7m1_m6_c1 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 328482401 1701 3400 11 = true := rfl
private theorem cert_fp_7m1_m6_c2 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 328482401 3401 5083 11 = true := rfl

private theorem cert_fp_7m1_m7_c0 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 7 2000 11 = true := rfl
private theorem cert_fp_7m1_m7_c1 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 2001 4000 11 = true := rfl
private theorem cert_fp_7m1_m7_c2 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 4001 6000 11 = true := rfl
private theorem cert_fp_7m1_m7_c3 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 6001 8000 11 = true := rfl
private theorem cert_fp_7m1_m7_c4 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 8001 10000 11 = true := rfl
private theorem cert_fp_7m1_m7_c5 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 10001 12000 11 = true := rfl
private theorem cert_fp_7m1_m7_c6 : checkFPGapMinusRange 2807354922057 2807354922058 (10^12) 295413245 12001 13396 11 = true := rfl

private theorem cert_syr_7m1_m6_c0 : checkOddRangeDrop 7 false 5 6 (fun _ => false) 0 659 10 = true := rfl
private theorem cert_syr_7m1_m6_c1 : checkOddRangeDrop 7 false 5 6 (fun _ => false) 660 1319 10 = true := rfl
private theorem cert_syr_7m1_m6_c2 : checkOddRangeDrop 7 false 5 6 (fun _ => false) 1320 1979 10 = true := rfl
private theorem cert_syr_7m1_m6_c3 : checkOddRangeDrop 7 false 5 6 (fun _ => false) 1980 2634 10 = true := rfl

private theorem cert_syr_7m1_m7_c0 : checkOddRangeDrop 7 false 5 7 (fun _ => false) 0 855 10 = true := rfl
private theorem cert_syr_7m1_m7_c1 : checkOddRangeDrop 7 false 5 7 (fun _ => false) 856 1711 10 = true := rfl
private theorem cert_syr_7m1_m7_c2 : checkOddRangeDrop 7 false 5 7 (fun _ => false) 1712 2567 10 = true := rfl
private theorem cert_syr_7m1_m7_c3 : checkOddRangeDrop 7 false 5 7 (fun _ => false) 2568 3418 10 = true := rfl

/-- **Theorem 2.1 (`seven_x_minus_one_no_six_cycle`)**:
There are **ZERO (`∅`)** positive `6`-cycles of `7x - 1` in all of `ℕ⁺`! -/
theorem seven_x_minus_one_no_six_cycle (C : AxbMCycle 7 (-1) 6) : False := by
  have hK := seven_x_six_cycle_K_le_5083 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) = (5 : ℝ) * (C.t i₀ : ℝ) - 1 := by
    have h1 := C.u_minus_eq (by omega) i₀; have ht1 := C.ht_pos i₀
    exact_mod_cast (by omega : (C.u i₀ : ℤ) = 5 * (C.t i₀ : ℤ) - 1)
  rw [hu_eq] at hub
  obtain ⟨_, _, hL7, hU7, _, _⟩ := fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have hgap : (10^12) * ((C.K * 2807354922058) / (10^12)) + 328482401 ≤ C.K * 2807354922057 := by
    have hKm := C.m_le_K
    by_cases h0 : C.K ≤ 1700
    · exact checkFPGapMinusRange_sound _ _ _ _ 11 6 1700 cert_fp_7m1_m6_c0 C.K hKm h0
    · by_cases h1 : C.K ≤ 3400
      · exact checkFPGapMinusRange_sound _ _ _ _ 11 1701 3400 cert_fp_7m1_m6_c1 C.K (by omega) h1
      · exact checkFPGapMinusRange_sound _ _ _ _ 11 3401 5083 cert_fp_7m1_m6_c2 C.K (by omega) hK
  have ht := t_min_lt_of_fpGap_minus (a := 7) (d := 5) (m := 6) (K := C.K) (S := C.S)
    (t₀ := C.t i₀) (Tcert := 5271) (L := 2807354922057) (U := 2807354922058) (M := 10^12)
    (C := 328482401) (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL7) (by push_cast; exact hU7) hpos hub hgap
    (by norm_num; linarith)
  have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
  have htrue : syrCheckDrop 7 false (2 * j + 1) 5 (2 * j + 1) 6 = true := by
    by_cases h0 : j ≤ 659
    · exact checkOddRangeDrop_sound 7 false 5 6 (fun _ => false) 10 0 659 cert_syr_7m1_m6_c0 j (by omega) h0 rfl
    · by_cases h1 : j ≤ 1319
      · exact checkOddRangeDrop_sound 7 false 5 6 (fun _ => false) 10 660 1319 cert_syr_7m1_m6_c1 j (by omega) h1 rfl
      · by_cases h2 : j ≤ 1979
        · exact checkOddRangeDrop_sound 7 false 5 6 (fun _ => false) 10 1320 1979 cert_syr_7m1_m6_c2 j (by omega) h2 rfl
        · exact checkOddRangeDrop_sound 7 false 5 6 (fun _ => false) 10 1980 2634 cert_syr_7m1_m6_c3 j (by omega) (by omega) rfl
  rw [hj] at htrue
  have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
    (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 5
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- **Theorem 2.2 (`seven_x_minus_one_no_seven_cycle`)**:
There are **ZERO (`∅`)** positive `7`-cycles of `7x - 1` in all of `ℕ⁺`! -/
theorem seven_x_minus_one_no_seven_cycle (C : AxbMCycle 7 (-1) 7) : False := by
  have hK := seven_x_seven_cycle_K_le_13396 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := C.minus_product_and_linear_form (by omega) (by decide) i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) = (5 : ℝ) * (C.t i₀ : ℝ) - 1 := by
    have h1 := C.u_minus_eq (by omega) i₀; have ht1 := C.ht_pos i₀
    exact_mod_cast (by omega : (C.u i₀ : ℤ) = 5 * (C.t i₀ : ℤ) - 1)
  rw [hu_eq] at hub
  obtain ⟨_, _, hL7, hU7, _, _⟩ := fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have hgap : (10^12) * ((C.K * 2807354922058) / (10^12)) + 295413245 ≤ C.K * 2807354922057 := by
    have hKm := C.m_le_K
    by_cases h0 : C.K ≤ 2000
    · exact checkFPGapMinusRange_sound _ _ _ _ 11 7 2000 cert_fp_7m1_m7_c0 C.K hKm h0
    · by_cases h1 : C.K ≤ 4000
      · exact checkFPGapMinusRange_sound _ _ _ _ 11 2001 4000 cert_fp_7m1_m7_c1 C.K (by omega) h1
      · by_cases h2 : C.K ≤ 6000
        · exact checkFPGapMinusRange_sound _ _ _ _ 11 4001 6000 cert_fp_7m1_m7_c2 C.K (by omega) h2
        · by_cases h3 : C.K ≤ 8000
          · exact checkFPGapMinusRange_sound _ _ _ _ 11 6001 8000 cert_fp_7m1_m7_c3 C.K (by omega) h3
          · by_cases h4 : C.K ≤ 10000
            · exact checkFPGapMinusRange_sound _ _ _ _ 11 8001 10000 cert_fp_7m1_m7_c4 C.K (by omega) h4
            · by_cases h5 : C.K ≤ 12000
              · exact checkFPGapMinusRange_sound _ _ _ _ 11 10001 12000 cert_fp_7m1_m7_c5 C.K (by omega) h5
              · exact checkFPGapMinusRange_sound _ _ _ _ 11 12001 13396 cert_fp_7m1_m7_c6 C.K (by omega) hK
  have ht := t_min_lt_of_fpGap_minus (a := 7) (d := 5) (m := 7) (K := C.K) (S := C.S)
    (t₀ := C.t i₀) (Tcert := 6838) (L := 2807354922057) (U := 2807354922058) (M := 10^12)
    (C := 295413245) (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL7) (by push_cast; exact hU7) hpos hub hgap
    (by norm_num; linarith)
  have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
  have htrue : syrCheckDrop 7 false (2 * j + 1) 5 (2 * j + 1) 7 = true := by
    by_cases h0 : j ≤ 855
    · exact checkOddRangeDrop_sound 7 false 5 7 (fun _ => false) 10 0 855 cert_syr_7m1_m7_c0 j (by omega) h0 rfl
    · by_cases h1 : j ≤ 1711
      · exact checkOddRangeDrop_sound 7 false 5 7 (fun _ => false) 10 856 1711 cert_syr_7m1_m7_c1 j (by omega) h1 rfl
      · by_cases h2 : j ≤ 2567
        · exact checkOddRangeDrop_sound 7 false 5 7 (fun _ => false) 10 1712 2567 cert_syr_7m1_m7_c2 j (by omega) h2 rfl
        · exact checkOddRangeDrop_sound 7 false 5 7 (fun _ => false) 10 2568 3418 cert_syr_7m1_m7_c3 j (by omega) (by omega) rfl
  rw [hj] at htrue
  have hfalse := syrCheckDrop_false_of_cycle_minus (by decide) C i₀
    (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin) 5
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- **Theorem 2.3 (`seven_x_minus_one_no_cycles_1_2_3_6_7`)**:
Bundling committed `1, 2, 3`-cycle elimination with our new `6, 7`-cycle eliminations,
`7x - 1` has ZERO positive `m`-cycles for ALL `m ∈ {1, 2, 3, 6, 7}`! -/
theorem seven_x_minus_one_no_cycles_1_2_3_6_7 :
    (AxbMCycle 7 (-1) 1 → False) ∧
    (AxbMCycle 7 (-1) 2 → False) ∧
    (AxbMCycle 7 (-1) 3 → False) ∧
    (AxbMCycle 7 (-1) 6 → False) ∧
    (AxbMCycle 7 (-1) 7 → False) :=
  ⟨fun C => sevenMinusOne_no_positive_one_cycle C.K C.S (C.t 0) (C.to_isSevenOneCycle (Or.inr rfl)),
   seven_x_minus_one_no_two_cycle,
   seven_x_minus_one_no_three_cycle,
   seven_x_minus_one_no_six_cycle,
   seven_x_minus_one_no_seven_cycle⟩

end SevenXMinusHigherCycles

/-!
## §3. ZERO-`N_0`-Sieve `3x + 1` `m = 7` Complete Classification (`K_max = 5,785 → K_small = 709 → T_max^+ = 6,847`)
-/

section ThreeXPlusSevenCycles

private theorem three_plus_u_eq {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) :
    C.u i = C.t i + 1 := by
  unfold AxbMCycle.u
  have hnn : 0 ≤ (((3 - 2 : ℕ) : ℤ) * (C.t i : ℤ) + 1) := by omega
  have := Int.toNat_of_nonneg hnn
  omega

private theorem three_plus_u_ge_two {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) : 2 ≤ C.u i := by
  rw [three_plus_u_eq]; have := C.ht_pos i; omega

private theorem three_plus_ascending_invariant {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) :
    ∀ j ≤ C.k i, (2 : ℤ) ^ j * ((compIterPM 3 1 j (C.t i) : ℤ) + 1) = (3 : ℤ) ^ j * (C.u i : ℤ) := by
  intro j hj
  induction j with
  | zero => simp [compIterPM_zero, three_plus_u_eq]
  | succ j ih =>
    have hodd_j : compIterPM 3 1 j (C.t i) % 2 = 1 := C.hodd i j (by omega)
    have hstep := compStepPM_odd_int (q := 3) (by decide) hodd_j (Or.inl rfl)
    have hih := ih (by omega)
    rw [compIterPM_succ]
    calc (2 : ℤ) ^ (j + 1) * ((compStepPM 3 1 (compIterPM 3 1 j (C.t i)) : ℤ) + 1)
        = (2 : ℤ) ^ j * (2 * (compStepPM 3 1 (compIterPM 3 1 j (C.t i)) : ℤ) + 2) := by ring
      _ = (2 : ℤ) ^ j * ((3 * (compIterPM 3 1 j (C.t i) : ℤ) + 1) + 2) := by
          rw [hstep]; push_cast; ring
      _ = 3 * ((2 : ℤ) ^ j * ((compIterPM 3 1 j (C.t i) : ℤ) + 1)) := by ring
      _ = 3 * ((3 : ℤ) ^ j * (C.u i : ℤ)) := by rw [hih]
      _ = (3 : ℤ) ^ (j + 1) * (C.u i : ℤ) := by ring

private theorem three_plus_block_equation {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) :
    2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) + 1) = 3 ^ C.k i * (C.t i + 1) := by
  have hasc := three_plus_ascending_invariant C i (C.k i) (le_refl _)
  rw [C.peak_eq_pow_mul_next i, three_plus_u_eq] at hasc
  exact_mod_cast hasc

private theorem three_plus_pow_two_le_u {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) :
    2 ^ C.k i ≤ C.u i := by
  have heq := three_plus_block_equation C i
  rw [← three_plus_u_eq] at heq
  have hdvd : 2 ^ C.k i ∣ 3 ^ C.k i * C.u i := ⟨2 ^ C.l i * C.t (nextIdx C.hm i) + 1, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ C.k i) (3 ^ C.k i) :=
    ((by decide : Nat.Coprime 2 3).pow_left (C.k i)).pow_right (C.k i)
  have hu2 := three_plus_u_ge_two C i
  exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)

private theorem three_plus_inter_valley_step {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) :
    2 ^ C.k i * C.u (nextIdx C.hm i) < 3 ^ C.k i * C.u i := by
  have heq := three_plus_block_equation C i
  rw [← three_plus_u_eq] at heq
  rw [three_plus_u_eq C (nextIdx C.hm i), ← heq]
  have h2l : 2 ≤ 2 ^ C.l i := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ C.l i := Nat.pow_le_pow_right (by decide) (C.hl_pos i)
  have ht1 := C.ht_pos (nextIdx C.hm i)
  exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (Nat.two_pow_pos _)

private theorem three_plus_log_u_next_lt {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m) :
    Real.log (C.u (nextIdx C.hm i) : ℝ) < (Real.log 3 / Real.log 2) * Real.log (C.u i : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_i_pos : (0 : ℝ) < (C.u i : ℝ) := by have := three_plus_u_ge_two C i; positivity
  have hu_nxt_pos : (0 : ℝ) < (C.u (nextIdx C.hm i) : ℝ) := by
    have := three_plus_u_ge_two C (nextIdx C.hm i); positivity
  have h2_le : ((2 ^ C.k i : ℕ) : ℝ) ≤ (C.u i : ℝ) := by exact_mod_cast three_plus_pow_two_le_u C i
  have hk_log : (C.k i : ℝ) * Real.log 2 ≤ Real.log (C.u i : ℝ) := by
    have := Real.log_le_log (by positivity) h2_le; simpa [Real.log_pow] using this
  have hstepR : ((2 ^ C.k i * C.u (nextIdx C.hm i) : ℕ) : ℝ) <
      ((3 ^ C.k i * C.u i : ℕ) : ℝ) := by exact_mod_cast three_plus_inter_valley_step C i
  have hlog_step : (C.k i : ℝ) * Real.log 2 + Real.log (C.u (nextIdx C.hm i) : ℝ) <
      (C.k i : ℝ) * Real.log 3 + Real.log (C.u i : ℝ) := by
    have h1 := Real.log_lt_log (by push_cast; positivity) hstepR
    push_cast at h1
    rw [Real.log_mul (by positivity) (ne_of_gt hu_nxt_pos),
        Real.log_mul (by positivity) (ne_of_gt hu_i_pos),
        Real.log_pow, Real.log_pow] at h1
    exact h1
  have hdiff_pos : 0 < Real.log 3 / Real.log 2 - 1 := by
    rw [sub_pos, one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmul : (C.k i : ℝ) * (Real.log 3 - Real.log 2) ≤
      (Real.log 3 / Real.log 2 - 1) * Real.log (C.u i : ℝ) := by
    have hfact : (C.k i : ℝ) * (Real.log 3 - Real.log 2) =
        (Real.log 3 / Real.log 2 - 1) * ((C.k i : ℝ) * Real.log 2) := by
      field_simp [ne_of_gt hlog2_pos]
    rw [hfact]; exact mul_le_mul_of_nonneg_left hk_log (le_of_lt hdiff_pos)
  linarith

private theorem three_plus_K_mul_log2_lt_sum_geom_mul_log_u {m : ℕ} (hm2 : 2 ≤ m)
    (C : AxbMCycle 3 1 m) (i₀ : Fin m) :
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
      have hstep := three_plus_log_u_next_lt C (shiftIdx C.hm i₀ j)
      calc Real.log (C.u (nextIdx C.hm (shiftIdx C.hm i₀ j)) : ℝ)
          ≤ (Real.log 3 / Real.log 2) * Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) := le_of_lt hstep
        _ ≤ (Real.log 3 / Real.log 2) * ((Real.log 3 / Real.log 2) ^ j * Real.log (C.u i₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hth_pos)
        _ = (Real.log 3 / Real.log 2) ^ (j + 1) * Real.log (C.u i₀ : ℝ) := by ring
  have hK_eq : (C.K : ℝ) = ∑ j ∈ Finset.range m, (C.k (shiftIdx C.hm i₀ j) : ℝ) := by
    unfold AxbMCycle.K; rw [Nat.cast_sum]
    have hbij := shiftIdx_bijective C.hm i₀
    have h1 : ∑ i : Fin m, (C.k i : ℝ) = ∑ r : Fin m, (C.k (shiftIdx C.hm i₀ r.1) : ℝ) :=
      (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => (C.k (shiftIdx C.hm i₀ j) : ℝ))]
  rw [hK_eq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    have h2le : ((2 ^ C.k (shiftIdx C.hm i₀ j) : ℕ) : ℝ) ≤ (C.u (shiftIdx C.hm i₀ j) : ℝ) := by
      exact_mod_cast three_plus_pow_two_le_u C (shiftIdx C.hm i₀ j)
    have hkl : (C.k (shiftIdx C.hm i₀ j) : ℝ) * Real.log 2 ≤ Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) := by
      have := Real.log_le_log (by positivity) h2le; simpa [Real.log_pow] using this
    exact le_trans hkl (hshift_le j)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have h2le : ((2 ^ C.k (shiftIdx C.hm i₀ 1) : ℕ) : ℝ) ≤ (C.u (shiftIdx C.hm i₀ 1) : ℝ) := by
      exact_mod_cast three_plus_pow_two_le_u C (shiftIdx C.hm i₀ 1)
    have hkl : (C.k (shiftIdx C.hm i₀ 1) : ℝ) * Real.log 2 ≤ Real.log (C.u (shiftIdx C.hm i₀ 1) : ℝ) := by
      have := Real.log_le_log (by positivity) h2le; simpa [Real.log_pow] using this
    have hshift1 : shiftIdx C.hm i₀ 1 = nextIdx C.hm i₀ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
    have hlt := three_plus_log_u_next_lt C i₀
    rw [← hshift1] at hlt
    simpa [pow_one] using lt_of_le_of_lt hkl hlt

private theorem finset_prod_lt_prod_nat_3 {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℕ} (hne : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hs_lt := ih hs (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (f a) (le_of_lt hs_lt))
        (Nat.mul_lt_mul_of_pos_right ha_lt (lt_of_le_of_lt (Nat.zero_le _) hs_lt))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simpa using ha_lt

private theorem three_plus_product_and_linear_form {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    3 ^ C.K < 2 ^ C.S ∧
    2 ^ C.S * (C.t i₀) ^ m < 3 ^ C.K * (C.t i₀ + 1) ^ m ∧
    0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ∧
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  have hu_eq : ∀ i, C.u i = C.t i + 1 := three_plus_u_eq C
  have hblkN : ∀ i, 2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i) + 1) = 3 ^ C.k i * (C.t i + 1) :=
    three_plus_block_equation C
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
      refine finset_prod_lt_prod_nat_3 hne (fun i _ => ?_)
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
      refine finset_prod_lt_prod_nat_3 hne (fun i _ => ?_)
      rw [pow_add, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow2S, hpow3K, hprod_t_eq] at hlt_prod
    have hmono : (∏ i : Fin m, (C.t i + 1)) * (C.t i₀) ^ m ≤ (∏ i : Fin m, C.t i) * (C.t i₀ + 1) ^ m := by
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
    push_cast at hl; rw [Real.log_pow, Real.log_pow] at hl; linarith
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
    have hmul : (m : ℝ) * (Real.log ((C.t i₀ : ℝ) + 1) - Real.log (C.t i₀ : ℝ)) ≤ (m : ℝ) / (C.t i₀ : ℝ) := by
      calc (m : ℝ) * (Real.log ((C.t i₀ : ℝ) + 1) - Real.log (C.t i₀ : ℝ))
          ≤ (m : ℝ) * (1 / (C.t i₀ : ℝ)) := mul_le_mul_of_nonneg_left hdiv_log (Nat.cast_nonneg _)
        _ = (m : ℝ) / (C.t i₀ : ℝ) := by ring
    linarith
  exact ⟨h3lt2, hprod_ineq, hlog_pos, hlog_ub⟩

private theorem three_plus_cycleOddSeq_ge_min {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) : ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r := by
  intro r
  unfold cycleOddSeq
  set i := (cycleOddState C i₀ r).1
  set j := (cycleOddState C i₀ r).2
  have hj : j < C.k i := cycleOddState_lt C i₀ r
  have hmono : ∀ d ≤ C.k i, C.t i ≤ compIterPM 3 1 d (C.t i) := by
    intro d hd
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      have hodd := C.hodd i d (by omega)
      have hstep := compStepPM_odd_int (q := 3) (by decide) hodd (Or.inl rfl)
      have hge1 : 1 ≤ compIterPM 3 1 d (C.t i) := le_trans (C.ht_pos i) (ih (by omega))
      rw [compIterPM_succ]
      have hinc : compIterPM 3 1 d (C.t i) ≤ compStepPM 3 1 (compIterPM 3 1 d (C.t i)) := by omega
      exact le_trans (ih (by omega)) hinc
  exact le_trans (hmin i) (hmono j (le_of_lt hj))

private theorem three_plus_valley_step_one {m : ℕ} (C : AxbMCycle 3 1 m) (i : Fin m)
    (h1 : C.t i = 1) : C.t (nextIdx C.hm i) = 1 := by
  have hk1 : C.k i = 1 := by
    by_contra hne
    have hge2 : 2 ≤ C.k i := by have := C.hk_pos i; omega
    have hodd1 := C.hodd i 1 (by omega)
    rw [h1] at hodd1
    have hval : compIterPM 3 1 1 1 = 2 := by decide
    rw [hval] at hodd1; omega
  have hl1 : C.l i = 1 := by
    by_contra hne
    have hge2 : 2 ≤ C.l i := by have := C.hl_pos i; omega
    have hev2 := C.heven i 2 (by omega) (by omega)
    rw [h1] at hev2
    have hval : compIterPM 3 1 2 1 = 1 := by decide
    rw [hval] at hev2; omega
  have hcl := C.hclose i
  rw [h1, hk1, hl1] at hcl
  have hval : compIterPM 3 1 (1 + 1) 1 = 1 := by decide
  rw [hval] at hcl; exact hcl.symm

/-- **ZERO-`N_0`-Sieve `K ≤ 5,785` Cutoff for `3x + 1` `7`-Cycles**
(via `SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat`). -/
theorem three_plus_seven_cycle_K_le_5785 (C : AxbMCycle 3 1 7) : C.K ≤ 5785 := by
  by_contra hgt
  have hK : 5786 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.2.2.2.2.2
  have hKlog0 := three_plus_K_mul_log2_lt_sum_geom_mul_log_u (by omega) C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := three_plus_u_ge_two C i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((2062231 : ℝ) / 50000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (5786 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (three_plus_u_ge_two C i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  obtain ⟨_, _, hpos, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
  have hbound : Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (7 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
      rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
          show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
    rw [h10_exp, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, abs_of_pos hpos] at hlf
    exact le_trans hlf (le_of_lt hub)
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5lo h5hi h7hi
  have hlogK := log_le_of_smooth_div (M := (5786 : ℝ)) (num := (2 : ℝ) ^ 13 * (3 : ℝ) ^ 2 * (7 : ℝ) ^ 2)
    (den := (5 : ℝ) ^ 4) (a2 := 13) (a3 := 2) (a5 := 0) (a7 := 2) (b3 := 0) (b5 := 4) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm := log_le_of_smooth_div (M := (10 : ℝ) / 9 * 7) (num := (2 : ℝ) ^ 1 * (5 : ℝ) ^ 1 * (7 : ℝ) ^ 1)
    (den := (3 : ℝ) ^ 2) (a2 := 1) (a3 := 0) (a5 := 1) (a7 := 1) (b3 := 2) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogCm' : Real.log ((10 : ℝ) / 9 * (7 : ℕ)) ≤ (2051272 : ℝ) / 1000000 := by
    norm_num at hlogCm ⊢; linarith
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 7) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := (886 : ℝ) / 100) (D := (2062231 : ℝ) / 50000) (K₀ := 5786)
    (logCm := (2051272 : ℝ) / 1000000)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num) hKlog hbound hlogCm'
    (by linarith) (by rw [log_ten_eq]; norm_num at hlogK ⊢; linarith)
  have : C.K < 5786 := by exact_mod_cast hlt
  omega

/-- **1-Bracket Farey Reduction for `3x + 1` `7`-Cycles**: `5,785 → K ≤ 709`. -/
theorem three_plus_seven_cycle_K_le_709 (C : AxbMCycle 3 1 7) : C.K ≤ 709 := by
  have hK5785 := three_plus_seven_cycle_K_le_5785 C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds_frontier).2.2.2.2.2.2
  have hu2 := three_plus_u_ge_two C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((2062231 : ℝ) / 50000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans (three_plus_K_mul_log2_lt_sum_geom_mul_log_u (by omega) C i₀)
      (mul_lt_mul_of_pos_right hD hu_pos)
  obtain ⟨_, _, hpos, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
  have hside :
      (0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (3 : ℕ) ∧
        (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (3 : ℕ) < (7 : ℝ) / ((C.u i₀ : ℝ) - 1)) ∨
      (0 < (C.K : ℝ) * Real.log (3 : ℕ) - (C.S : ℝ) * Real.log 2 ∧
        (C.K : ℝ) * Real.log (3 : ℕ) - (C.S : ℝ) * Real.log 2 < (7 : ℝ) / (C.u i₀ : ℝ)) :=
    Or.inl ⟨by simpa using hpos, by simpa using hub⟩
  obtain ⟨h2lo, h2hi, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨h3lo, h3hi⟩ := log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi
  by_contra hgt
  have hlogL := log_le_of_smooth_div (M := (7 : ℝ) * (665 : ℕ) / ((710 : ℕ) * ((21827 : ℝ) / 500000000)))
    (num := (2 : ℝ) ^ 7 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 7) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hlogR := log_le_of_smooth_div (M := 1 + (7 : ℝ) * (5626 : ℕ) / ((710 : ℕ) * ((673 : ℝ) / 1000000)))
    (num := (2 : ℝ) ^ 6 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) (den := 1)
    (a2 := 6) (a3 := 0) (a5 := 2) (a7 := 2) (b3 := 0) (b5 := 0) (b7 := 0)
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact farey_unimod_elim_core (a := 3) (m := 7) (lo := 710) (pL := 1054) (qL := 665)
    (pR := 8917) (qR := 5626) (D := (2062231 : ℝ) / 50000)
    (gL := (21827 : ℝ) / 500000000) (gR := (673 : ℝ) / 1000000)
    (by omega) (by omega) hu2 (by norm_num) hKlog hside
    (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num)
    (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

private theorem cert_fp_3p1_m7 : checkFPGapPlusRange 1584962500721 1584962500722 (10^12) 1474779068 7 709 10 = true := rfl

private theorem cert_syr_3p1_m7_c0 : checkOddRangeDrop 3 true 5 7 (fun x => x == 1) 0 855 10 = true := rfl
private theorem cert_syr_3p1_m7_c1 : checkOddRangeDrop 3 true 5 7 (fun x => x == 1) 856 1711 10 = true := rfl
private theorem cert_syr_3p1_m7_c2 : checkOddRangeDrop 3 true 5 7 (fun x => x == 1) 1712 2567 10 = true := rfl
private theorem cert_syr_3p1_m7_c3 : checkOddRangeDrop 3 true 5 7 (fun x => x == 1) 2568 3423 10 = true := rfl

/-- **Theorem 3.1 (`three_x_plus_one_seven_cycles_complete_zero_sieve`)**:
WITHOUT ANY `N_0` bounded `ReachesOne` sieve, EVERY positive `AxbMCycle 3 1 7` satisfies
`∀ i, C.t i = 1` (hence `¬ C.IsPrimitive` — ZERO primitive positive `7`-cycles of `3x + 1`!). -/
theorem three_x_plus_one_seven_cycles_complete_zero_sieve (C : AxbMCycle 3 1 7) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  have hK := three_plus_seven_cycle_K_le_709 C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) - 1 = (1 : ℝ) * (C.t i₀ : ℝ) := by
    have := three_plus_u_eq C i₀; push_cast [this]; ring
  rw [hu_eq] at hub
  obtain ⟨hL3, hU3, _, _, _, _⟩ := fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have ht := t_min_lt_of_fpGap_plus (a := 3) (d := 1) (m := 7) (K := C.K) (S := C.S)
    (t₀ := C.t i₀) (Tcert := 6848) (L := 1584962500721) (U := 1584962500722) (M := 10^12)
    (C := 1474779068) (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL3) (by push_cast; exact hU3)
    (by simpa using hpos) (by simpa using hub)
    (checkFPGapPlusRange_sound _ _ _ _ 10 7 709 cert_fp_3p1_m7 C.K C.m_le_K hK)
    (by norm_num; linarith)
  have h1 : C.t i₀ = 1 := by
    by_contra hne1
    have hodd := C.ht_odd i₀; set j := C.t i₀ / 2; have hj : 2 * j + 1 = C.t i₀ := by omega
    have hexcl : ((2 * j + 1) == 1) = false := by rw [hj]; exact beq_false_of_ne hne1
    have htrue : syrCheckDrop 3 true (2 * j + 1) 5 (2 * j + 1) 7 = true := by
      by_cases h0 : j ≤ 855
      · exact checkOddRangeDrop_sound 3 true 5 7 (fun x => x == 1) 10 0 855 cert_syr_3p1_m7_c0 j (by omega) h0 hexcl
      · by_cases h1' : j ≤ 1711
        · exact checkOddRangeDrop_sound 3 true 5 7 (fun x => x == 1) 10 856 1711 cert_syr_3p1_m7_c1 j (by omega) h1' hexcl
        · by_cases h2' : j ≤ 2567
          · exact checkOddRangeDrop_sound 3 true 5 7 (fun x => x == 1) 10 1712 2567 cert_syr_3p1_m7_c2 j (by omega) h2' hexcl
          · exact checkOddRangeDrop_sound 3 true 5 7 (fun x => x == 1) 10 2568 3423 cert_syr_3p1_m7_c3 j (by omega) (by omega) hexcl
    rw [hj] at htrue
    have hfalse := syrCheckDrop_false_of_cycle_plus (by decide) C i₀
      (three_plus_cycleOddSeq_ge_min C i₀ hmin) 5
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => three_plus_valley_step_one C i hi)
  exact ⟨hall, not_primitive_of_all_eq (by omega) C hall⟩

/-- Direct bridge lifting committed `MCycle m` (from `Collatz.MCycles`) to `AxbMCycle 3 1 m`. -/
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
    have hcur := hform j (le_of_lt hj)
    have h2dvd : 2 ∣ 2 ^ (C.k i - j) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hq] at hcur
    have : C.h i * (2 * q) * 3 ^ j = 2 * (C.h i * q * 3 ^ j) := by ring
    omega
  heven := fun i j h1 h2 => by
    have hpeak : compIterPM 3 1 (C.k i) (C.x i) = 2 ^ C.ℓ i * C.x (nextIdx C.hm i) := by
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
      have hk := hform (C.k i) (le_refl _)
      simp only [Nat.sub_self, pow_zero, mul_one] at hk
      have htrans := C.hstep i
      have hpos : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (by positivity)
      have hidx : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin m) = nextIdx C.hm i := rfl
      rw [hidx] at htrans
      omega
    have hdesc : ∀ d ≤ C.ℓ i, compIterPM 3 1 (C.k i + d) (C.x i) =
        2 ^ (C.ℓ i - d) * C.x (nextIdx C.hm i) := by
      intro d hd
      induction d with
      | zero => simpa using hpeak
      | succ d ih =>
        have hprev := ih (by omega)
        have hpow2 : 2 ^ (C.ℓ i - d) = 2 * 2 ^ (C.ℓ i - (d + 1)) := by
          have : C.ℓ i - d = (C.ℓ i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hev_d : compIterPM 3 1 (C.k i + d) (C.x i) % 2 = 0 := by
          rw [hprev, hpow2, mul_assoc]; omega
        rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ,
            compStepPM_even _ hev_d, hprev, hpow2, mul_assoc, Nat.mul_div_right _ (by decide)]
    set d := j - C.k i
    have hjeq : j = C.k i + d := by omega
    rw [hjeq, hdesc d (by omega)]
    have h2dvd : 2 ∣ 2 ^ (C.ℓ i - d) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hq, mul_assoc]; omega
  hclose := fun i => by
    have hpeak : compIterPM 3 1 (C.k i) (C.x i) = 2 ^ C.ℓ i * C.x (nextIdx C.hm i) := by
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
      have hk := hform (C.k i) (le_refl _)
      simp only [Nat.sub_self, pow_zero, mul_one] at hk
      have htrans := C.hstep i
      have hpos : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (by positivity)
      have hidx : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin m) = nextIdx C.hm i := rfl
      rw [hidx] at htrans
      omega
    have hdesc : ∀ d ≤ C.ℓ i, compIterPM 3 1 (C.k i + d) (C.x i) =
        2 ^ (C.ℓ i - d) * C.x (nextIdx C.hm i) := by
      intro d hd
      induction d with
      | zero => simpa using hpeak
      | succ d ih =>
        have hprev := ih (by omega)
        have hpow2 : 2 ^ (C.ℓ i - d) = 2 * 2 ^ (C.ℓ i - (d + 1)) := by
          have : C.ℓ i - d = (C.ℓ i - (d + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hev_d : compIterPM 3 1 (C.k i + d) (C.x i) % 2 = 0 := by
          rw [hprev, hpow2, mul_assoc]; omega
        rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ,
            compStepPM_even _ hev_d, hprev, hpow2, mul_assoc, Nat.mul_div_right _ (by decide)]
    simpa [Nat.sub_self] using hdesc (C.ℓ i) (le_refl _)

/-- **Theorem 3.2 (`mCycle_seven_all_one_zero_sieve`)**:
Direct lift to committed `MCycle 7`: EVERY `C : MCycle 7` has `∀ i, C.x i = 1`
(ZERO primitive positive `7`-cycles of `3x + 1`, WITHOUT ANY `N_0` sieve!). -/
theorem mCycle_seven_all_one_zero_sieve (C : MCycle 7) :
    (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x :=
  three_x_plus_one_seven_cycles_complete_zero_sieve (mCycle_to_axbMCycle C)

end ThreeXPlusSevenCycles

/-!
## §4. Master Capstone (`nine_and_seven_x_minus_higher_cycles_zero_pnt_master`)
-/

section MasterCapstone

/-- **Master Capstone (`nine_and_seven_x_minus_higher_cycles_zero_pnt_master`)**:
Complete unconditional **ZERO-PNT**, **ZERO-Baker**, and **ZERO-`N_0`-sieve** classification of:
1. **`9x ± 1` (`1 ≤ m ≤ 5`)**: `3 ∤ C.t i` universally; **`9x + 1` EMPTY (`∅`)** for ALL
   `1 ≤ m ≤ 5`; **`9x - 1` ONLY `{1}`** (`nineXMinusOneCycle1`: `K = 1, S = 3`) for ALL
   `1 ≤ m ≤ 5` (**ZERO** primitive `m`-cycles for `2 ≤ m ≤ 5`);
2. **`7x - 1` (`m ∈ {1, 2, 3, 6, 7}`)**: **EMPTY (`∅`)** — ZERO positive `6`-cycles and
   ZERO positive `7`-cycles (combined with committed `m = 1, 2, 3`);
3. **`3x + 1` (`m = 7`, ZERO `N_0` sieve)**: ONLY `7×{1}` (`∀ i, C.t i = 1`, **ZERO** primitive
   `7`-cycles) on BOTH `AxbMCycle 3 1 7` and committed `MCycle 7`! -/
theorem nine_and_seven_x_minus_higher_cycles_zero_pnt_master :
    -- 1. 9x ± 1 (1 <= m <= 5): coprimality, 9x + 1 empty, 9x - 1 uniquely {1}
    ((∀ {m : ℕ} {b : ℤ}, (b = 1 ∨ b = -1) → ∀ (C : AxbMCycle 9 b m) (i : Fin m), ¬ (3 ∣ C.t i)) ∧
      (AxbMCycle 9 1 1 → False) ∧ (AxbMCycle 9 1 2 → False) ∧ (AxbMCycle 9 1 3 → False) ∧
      (AxbMCycle 9 1 4 → False) ∧ (AxbMCycle 9 1 5 → False) ∧
      (nineXMinusOneCycle1.K = 1 ∧ nineXMinusOneCycle1.S = 3 ∧ nineXMinusOneCycle1.t 0 = 1) ∧
      (∀ C : AxbMCycle 9 (-1) 1, C.t 0 = 1 ∧ C.K = 1 ∧ C.S = 3) ∧
      (∀ C : AxbMCycle 9 (-1) 2, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 9 (-1) 3, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 9 (-1) 4, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
      (∀ C : AxbMCycle 9 (-1) 5, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive)) ∧
    -- 2. 7x - 1 (m in {1, 2, 3, 6, 7}): EMPTY (zero positive cycles)
    ((AxbMCycle 7 (-1) 1 → False) ∧ (AxbMCycle 7 (-1) 2 → False) ∧
      (AxbMCycle 7 (-1) 3 → False) ∧ (AxbMCycle 7 (-1) 6 → False) ∧
      (AxbMCycle 7 (-1) 7 → False)) ∧
    -- 3. 3x + 1 (m = 7, ZERO N_0 sieve): uniquely {1} on AxbMCycle 3 1 7 and MCycle 7
    ((∀ C : AxbMCycle 3 1 7, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
      (∀ C : MCycle 7, (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x)) :=
  ⟨⟨fun hb C i => nine_cycle_not_dvd_three hb C i,
    nine_x_plus_one_no_cycles_1_to_5.1,
    nine_x_plus_one_no_cycles_1_to_5.2.1,
    nine_x_plus_one_no_cycles_1_to_5.2.2.1,
    nine_x_plus_one_no_cycles_1_to_5.2.2.2.1,
    nine_x_plus_one_no_cycles_1_to_5.2.2.2.2,
    nine_x_minus_one_complete_1_to_5.1,
    nine_x_minus_one_complete_1_to_5.2.1,
    nine_x_minus_one_complete_1_to_5.2.2.1,
    nine_x_minus_one_complete_1_to_5.2.2.2.1,
    nine_x_minus_one_complete_1_to_5.2.2.2.2.1,
    nine_x_minus_one_complete_1_to_5.2.2.2.2.2⟩,
   seven_x_minus_one_no_cycles_1_2_3_6_7,
   ⟨three_x_plus_one_seven_cycles_complete_zero_sieve,
    mCycle_seven_all_one_zero_sieve⟩⟩

end MasterCapstone

end NineAndSevenXMinusHigherCyclesZeroPNT

end
