module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Log23CF
public import Collatz.StoppingTimeEquality
public import Collatz.StoppingTimePowerSaving
public import Collatz.CollatzLargeAndModerateDeviations
public import Collatz.TwoAdicMultifractalDimension
public import Collatz.MatthewsWattsMaps
public import Collatz.RhinLog23

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Garner (1981) Unconditional Stopping-Time Equality (`K_garner = 5,754`) & Korec (1994) Sharp Dyadic Power-Saving Descent (`∀ θ > log 3 / log 4`)

Building on `Collatz.StoppingTimeEquality`, `Collatz.StoppingTimePowerSaving`, `Collatz.Log23CF`,
`Collatz.CollatzLargeAndModerateDeviations`, `Collatz.TwoAdicMultifractalDimension`, and
`Collatz.MatthewsWattsMaps`, this module establishes four unconditional results in Lean 4 using
strictly standard foundations and default compiler limits:

1. **§1 — Garner (1981) Surviving-Terras Affine Bound & Exact Critical Threshold `garnerNcrit k`**:
   - Exact coefficient-stopping odd-count uniqueness: whenever `k = coeffStoppingTime n`, the
     final step is even (`compIter (k - 1) n % 2 = 0` for `k ≥ 2`) and
     `compOddCount k n = garnerOddCount k := Nat.floor (k * Real.log 2 / Real.log 3)` is
     uniquely determined by `k`, with `2^(k - 1) < 3^(garnerOddCount k) < 2^k` for `k ≥ 2`.
   - Sharp surviving-Terras additive constant bound `compConst k n ≤ s * 3^(s - 1)`
     (`garner_surviving_compConst_le`).
   - Exact Garner criterion `garner_eq_of_gt_garnerNcrit`: for `n ≥ 2` with
     `HasFiniteCoeffStoppingTime n`, `garnerNcrit (coeffStoppingTime n) < n` automatically implies
     `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`.
   - Certified 26-step Terras threshold `garnerNcrit_le_31_of_le_26` (`garnerNcrit 8 = 31`).

2. **§2 — Korec (1994) Sharp Dyadic Power-Saving Descent `inf_k T^k(n) < n^θ` (`∀ θ > log 3 / log 4`)**:
   - Exact non-asymptotic binomial Chernoff upper bound
     `sum_choose_ge_le_two_rpow_binEntropy2`: for all `k : ℕ` and `p ∈ (1 / 2, 1)`,
     `∑_{m ≥ p k} C(k, m) ≤ 2^(k * binEntropy2 p)` (zero Stirling prefactor!).
   - **Korec's (1994) Sharp Dyadic Power-Saving Theorem** (`korec_sharp_dyadic_power_saving`):
     via dyadic shells `[2^j, 2^(j + 1) - 1]` with `k = j` (eliminating the `2^k / X` remainder
     penalty completely), for EVERY `θ ∈ (Real.log 3 / Real.log 4, 1]` and EVERY `ε > 0`,
     `∃ C > 0, ∀ X ≥ 2, #{n ∈ [1, X] | ∀ k ≥ 1, (T^[k] n : ℝ) ≥ n^θ} ≤ C * X^(binEntropy2 (θ * log 2 / log 3) + ε)`.
   - Exact degree-8 Taylor-polynomial lower and upper bounds on `binRate ((1 + v) / 2)` certifying
     all explicit rational Korec milestones:
     * `79248 / 100000 < Real.log 3 / Real.log 4 < 79249 / 100000 < 4 / 5`,
     * `5004 / 100000 < 1 - binEntropy2 (Real.log 2 / Real.log 3) < 5005 / 100000` (beating `1 / 20`),
     * `θ = 1`: `≤ C * X^(binEntropy2 (log 2 / log 3))` (zero `+ ε`!), hence `≤ C * X^(94996 / 100000)` and `≤ C * X^(19 / 20)`,
     * `θ = 9 / 10`: `≤ C * X^(75 / 76)`,
     * `θ = 17 / 20`: `≤ C * X^(262 / 263)`,
     * `θ = 4 / 5`: `≤ C * X^(1 - 6 / 100000)`.
   - **Sharpness of `θ_crit = log 3 / log 4`** (`korec_threshold_sharpness`): for every
     `θ < Real.log 3 / Real.log 4`, the integers `n ∈ [1, X]` achieving
     `3^(compOddCount (Nat.log 2 X) n) < 2^(Nat.log 2 X) * X^(θ - 1)` have density tending to `0`
     (in particular `< 1 / 2` for all sufficiently large `X`).

3. **§3 — Unconditional Pure-Kernel Garner Jump (`K_garner = 5,754`) & Exact-Entropy Density `1`**:
   - Pure-kernel `rfl` certification of `HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`
     for EVERY `n ∈ [2, 1,179,647]` (`stoppingTime_eq_coeffStoppingTime_le_1179647`), using a
     balance-tracked (`485 * s - 306 * k`) depth-16 Terras prefix tree (`11.8×` past `100,000`).
   - Combined with the exact Farey neighbor pair `(4701 / 2966, 1054 / 665)` (`4701 * 665 - 1054 * 2966 = 1`,
     mediant `5755 / 3631`), proves **100% unconditionally** `garner_stoppingTime_eq_of_le_5754`:
     for EVERY `n ≥ 2` (to infinity) with `coeffStoppingTime n ≤ 5754`,
     `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n` (`3.74×` jump past `1,538`,
     zero Barina, zero PNT, zero Baker).
   - **Exact-Entropy Power-Saving Density `1` (`ε = 0`)**: combining the sharp dyadic Terras
     survival bound with `RhinLog23` (`stoppingTime_eq_of_coeffStoppingTime_poly_le`), proves
     `garner_eq_exact_entropy_power_saving`:
     `#{n ∈ [2, X] | ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n)} ≤ C * X^(binEntropy2 (Real.log 2 / Real.log 3))`,
     strictly improving `X^(19 / 20)` to `X^(94996 / 100000)` and every `X^(1 - δ)` for
     `δ ≤ 1 - binEntropy2 (Real.log 2 / Real.log 3)`.

4. **§4 — Generalized `3x + d` & Contractive Matthews–Watts Korec Threshold + Master Theorem**:
   - Universal additive-constant bound for every Matthews–Watts map `M`:
     `(M.d - 1) * (mwConst M w).natAbs ≤ M.maxAbsR * (mwProd M w).natAbs * (M.d ^ k - 1)`.
   - Exact Korec threshold `mwKorecThreshold M := (1 / M.d) * ∑_i log(|M.m i|) / log(M.d)`
     with exact equivalence `mwKorecThreshold M < 1 ↔ M.IsContractive`.
   - **Universal Coprime Matthews–Watts Korec Power-Saving Descent** (`mw_korec_power_saving`):
     for EVERY coprime `M` and EVERY `θ > mwKorecThreshold M`, there exist `δ > 0, C > 0` with
     `#{n ∈ [1, X] | ∀ k ≥ 1, (n : ℝ)^θ ≤ |(mwIter M k n : ℝ)|} ≤ C * X^(1 - δ)`.
   - Sharp dyadic Korec descent for generalized odd `3x + d` maps (`threeXPlusDMW d`, exact same
     threshold `Real.log 3 / Real.log 4` and exact same `binEntropy2 (θ * log 2 / log 3) + ε`
     exponent for every odd `d ≥ 1`), plus explicit thresholds for `collatzMW`,
     `matthewsWattsContractive3`, custom `d = 3` contractive maps `m = (1, 2, 4)` and `(1, 2, 5)`,
     and expansive `fiveNPlusOneMW`, culminating in `garner_korec_power_saving_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Garner (1981) Surviving-Terras Affine Bound & Exact Critical Threshold `garnerNcrit k`
-/

section GarnerAffineCriterion

/-- The unique odd-step count `s = ⌊k * log 2 / log 3⌋₊` forced at any coefficient-stopping
step `k = coeffStoppingTime n`. -/
noncomputable def garnerOddCount (k : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) * Real.log 2 / Real.log 3)

/-- Exact Garner (1981) critical threshold `N_crit(k) = ⌊s * 3^(s - 1) / (2^k - 3^s)⌋` where
`s = garnerOddCount k`. For every `n ≥ 2` with `coeffStoppingTime n = k` and `n > garnerNcrit k`,
the actual stopping time equals `k` automatically. -/
noncomputable def garnerNcrit (k : ℕ) : ℕ :=
  let s := garnerOddCount k
  (s * 3 ^ (s - 1)) / (2 ^ k - 3 ^ s)

private theorem two_pow_ne_three_pow {k s : ℕ} (hk : 1 ≤ k) : 2 ^ k ≠ 3 ^ s := by
  intro h
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rw [h] at h2dvd
  have hodd : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hodd_s := hodd s
  have hev : 3 ^ s % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  omega

/-- For every `k ≥ 1`, `3 ^ garnerOddCount k < 2 ^ k`. -/
theorem pow_three_garnerOddCount_lt {k : ℕ} (hk : 1 ≤ k) :
    3 ^ garnerOddCount k < 2 ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set s := garnerOddCount k
  have hs_le : (s : ℝ) ≤ (k : ℝ) * Real.log 2 / Real.log 3 :=
    Nat.floor_le (by positivity)
  have hmul : (s : ℝ) * Real.log 3 ≤ (k : ℝ) * Real.log 2 :=
    (le_div_iff₀ hlog3).mp hs_le
  have hexp : (3 : ℝ) ^ s ≤ (2 : ℝ) ^ k := by
    have h1 : Real.exp ((s : ℝ) * Real.log 3) ≤ Real.exp ((k : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr hmul
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
  have hle_nat : 3 ^ s ≤ 2 ^ k := by exact_mod_cast hexp
  have hne : 2 ^ k ≠ 3 ^ s := two_pow_ne_three_pow hk
  omega

/-- For every `k : ℕ`, `2 ^ k < 3 ^ (garnerOddCount k + 1)`. -/
theorem pow_two_lt_pow_three_garnerOddCount_succ (k : ℕ) :
    2 ^ k < 3 ^ (garnerOddCount k + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set s := garnerOddCount k
  have hs_lt : (k : ℝ) * Real.log 2 / Real.log 3 < (s : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : (k : ℝ) * Real.log 2 < ((s + 1 : ℕ) : ℝ) * Real.log 3 := by
    have h1 := (div_lt_iff₀ hlog3).mp hs_lt
    push_cast; exact h1
  have hexp : (2 : ℝ) ^ k < (3 : ℝ) ^ (s + 1) := by
    have h1 : Real.exp ((k : ℝ) * Real.log 2) < Real.exp (((s + 1 : ℕ) : ℝ) * Real.log 3) :=
      Real.exp_lt_exp.mpr hmul
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h1
  exact_mod_cast hexp

/-- Characterization of `garnerOddCount k` by pure integer power inequalities:
`s = garnerOddCount k` if and only if `3^s ≤ 2^k` and `2^k < 3^(s + 1)`. -/
theorem garnerOddCount_eq_iff {k s : ℕ} :
    garnerOddCount k = s ↔ 3 ^ s ≤ 2 ^ k ∧ 2 ^ k < 3 ^ (s + 1) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rintro rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [garnerOddCount]
    · exact ⟨le_of_lt (pow_three_garnerOddCount_lt hk),
        pow_two_lt_pow_three_garnerOddCount_succ k⟩
  · rintro ⟨hle, hlt⟩
    unfold garnerOddCount
    rw [Nat.floor_eq_iff (by positivity)]
    have hleR : (3 : ℝ) ^ s ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
    have hltR : (2 : ℝ) ^ k < (3 : ℝ) ^ (s + 1) := by exact_mod_cast hlt
    have hlog_le : (s : ℝ) * Real.log 3 ≤ (k : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hleR
      simpa only [Real.log_pow] using h1
    have hlog_lt : (k : ℝ) * Real.log 2 < ((s + 1 : ℕ) : ℝ) * Real.log 3 := by
      have h1 := Real.log_lt_log (by positivity) hltR
      simpa only [Real.log_pow] using h1
    refine ⟨(le_div_iff₀ hlog3).mpr hlog_le, (div_lt_iff₀ hlog3).mpr ?_⟩
    push_cast at hlog_lt
    exact hlog_lt

private theorem compOddCount_succ_right_gk (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + if compIter k n % 2 = 0 then 0 else 1 := by
  induction k generalizing n with
  | zero => simp [compOddCount, compIter_zero]; rfl
  | succ k ih =>
    conv_lhs => rw [compOddCount]
    conv_rhs => rw [compOddCount]
    rw [ih (compStep n), compIter_succ]
    omega

/-- At any coefficient-stopping time `k = coeffStoppingTime n ≥ 2`, the final step is even
(`compIter (k - 1) n % 2 = 0`), the odd count is unchanged at the last step, and
`2^(k - 1) < 3^(compOddCount k n) < 2^k`. -/
theorem coeffStoppingTime_last_step_even {n : ℕ} (hc : HasFiniteCoeffStoppingTime n)
    (hk2 : 2 ≤ coeffStoppingTime n) :
    compIter (coeffStoppingTime n - 1) n % 2 = 0 ∧
      compOddCount (coeffStoppingTime n - 1) n = compOddCount (coeffStoppingTime n) n ∧
      2 ^ (coeffStoppingTime n - 1) < 3 ^ compOddCount (coeffStoppingTime n) n := by
  set k := coeffStoppingTime n
  have hk_eq : k - 1 + 1 = k := by omega
  have hlt : 3 ^ compOddCount k n < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
  have hge : 2 ^ (k - 1) ≤ 3 ^ compOddCount (k - 1) n :=
    pow_two_le_pow_three_of_lt_coeffStoppingTime hc (by omega) (by omega)
  have hstep : compOddCount k n =
      compOddCount (k - 1) n + if compIter (k - 1) n % 2 = 0 then 0 else 1 := by
    conv_lhs => rw [← hk_eq]
    exact compOddCount_succ_right_gk (k - 1) n
  have heven : compIter (k - 1) n % 2 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hstep
    have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← hk_eq, pow_succ']
    have hpow3 : 3 ^ compOddCount k n = 3 * 3 ^ compOddCount (k - 1) n := by
      rw [hstep, pow_succ']
    omega
  have hodd_eq : compOddCount (k - 1) n = compOddCount k n := by
    simp only [heven, ↓reduceIte, add_zero] at hstep
    exact hstep.symm
  have hstrict : 2 ^ (k - 1) < 3 ^ compOddCount k n := by
    rw [← hodd_eq]
    have hne := two_pow_ne_three_pow (k := k - 1) (s := compOddCount (k - 1) n) (by omega)
    omega
  exact ⟨heven, hodd_eq, hstrict⟩

/-- **Uniqueness of the Odd-Step Count at the Coefficient Stopping Time**:
for every `n` with `hc : HasFiniteCoeffStoppingTime n`,
`compOddCount (coeffStoppingTime n) n = garnerOddCount (coeffStoppingTime n)`. -/
theorem compOddCount_coeffStoppingTime_eq_garnerOddCount {n : ℕ}
    (hc : HasFiniteCoeffStoppingTime n) :
    compOddCount (coeffStoppingTime n) n = garnerOddCount (coeffStoppingTime n) := by
  set k := coeffStoppingTime n
  have hk1 : 1 ≤ k := coeffStoppingTime_pos hc
  have hlt : 3 ^ compOddCount k n < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
  symm
  rw [garnerOddCount_eq_iff]
  refine ⟨le_of_lt hlt, ?_⟩
  by_cases hk2 : 2 ≤ k
  · have hstrict : 2 ^ (k - 1) < 3 ^ compOddCount k n :=
      (coeffStoppingTime_last_step_even hc hk2).2.2
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
    have h3s : 3 ^ (compOddCount k n + 1) = 3 * 3 ^ compOddCount k n := pow_succ' 3 _
    omega
  · have hk_eq1 : k = 1 := by omega
    rw [hk_eq1] at hlt ⊢
    have hodd0 : compOddCount 1 n = 0 := by
      by_contra hne
      have h1 : 1 ≤ compOddCount 1 n := by omega
      have h3 : 3 ^ 1 ≤ 3 ^ compOddCount 1 n := Nat.pow_le_pow_right (by decide) h1
      omega
    rw [hodd0]; decide

/-- **Garner (1981) Surviving-Terras Affine Constant Bound**:
for every `n` with `hc : HasFiniteCoeffStoppingTime n`, letting `k = coeffStoppingTime n` and
`s = compOddCount k n`, we have `compConst k n ≤ s * 3 ^ (s - 1)`. -/
theorem garner_surviving_compConst_le {n : ℕ} (hc : HasFiniteCoeffStoppingTime n) :
    compConst (coeffStoppingTime n) n ≤
      compOddCount (coeffStoppingTime n) n * 3 ^ (compOddCount (coeffStoppingTime n) n - 1) := by
  have h3 := three_mul_compConst_le_of_coeffStoppingTime hc
  set k := coeffStoppingTime n
  generalize hs : compOddCount k n = s at h3 ⊢
  cases s with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, zero_mul] at h3 ⊢
    omega
  | succ s' =>
    have hpow : 3 ^ (s' + 1) = 3 * 3 ^ s' := pow_succ' 3 s'
    rw [hpow] at h3
    simp only [Nat.add_sub_cancel]
    have hmul : 3 * compConst k n ≤ 3 * ((s' + 1) * 3 ^ s') := by
      calc 3 * compConst k n ≤ (s' + 1) * (3 * 3 ^ s') := h3
        _ = 3 * ((s' + 1) * 3 ^ s') := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- **Exact Garner Stopping-Time Equality Criterion (Multiplicative Form)**:
if `(2^k - 3^s) * n > s * 3^(s - 1)` at `k = coeffStoppingTime n`, `s = compOddCount k n`,
then `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem garner_eq_of_mul_gt {n : ℕ} (hc : HasFiniteCoeffStoppingTime n)
    (hgt : compOddCount (coeffStoppingTime n) n * 3 ^ (compOddCount (coeffStoppingTime n) n - 1) <
      (2 ^ coeffStoppingTime n - 3 ^ compOddCount (coeffStoppingTime n) n) * n) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  rw [stoppingTime_eq_coeffStoppingTime_iff hc]
  have hle := garner_surviving_compConst_le hc
  rw [mul_comm (2 ^ coeffStoppingTime n - 3 ^ compOddCount (coeffStoppingTime n) n) n] at hgt
  exact lt_of_le_of_lt hle hgt

/-- **Exact Garner Stopping-Time Equality Criterion (`n > garnerNcrit k`)**:
for every `n` with `hc : HasFiniteCoeffStoppingTime n`, if `garnerNcrit (coeffStoppingTime n) < n`,
then `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem garner_eq_of_gt_garnerNcrit {n : ℕ} (hc : HasFiniteCoeffStoppingTime n)
    (hgt : garnerNcrit (coeffStoppingTime n) < n) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  have hs_eq : compOddCount (coeffStoppingTime n) n = garnerOddCount (coeffStoppingTime n) :=
    compOddCount_coeffStoppingTime_eq_garnerOddCount hc
  have hk1 : 1 ≤ coeffStoppingTime n := coeffStoppingTime_pos hc
  have hpow : 3 ^ garnerOddCount (coeffStoppingTime n) < 2 ^ coeffStoppingTime n :=
    pow_three_garnerOddCount_lt hk1
  have hden_pos : 0 < 2 ^ coeffStoppingTime n - 3 ^ garnerOddCount (coeffStoppingTime n) := by omega
  apply garner_eq_of_mul_gt hc
  rw [hs_eq]
  set num := garnerOddCount (coeffStoppingTime n) * 3 ^ (garnerOddCount (coeffStoppingTime n) - 1)
  set den := 2 ^ coeffStoppingTime n - 3 ^ garnerOddCount (coeffStoppingTime n)
  have hdiv_lt : num / den < n := hgt
  have h1 : num / den + 1 ≤ n := hdiv_lt
  have hdm : den * (num / den) + num % den = num := Nat.div_add_mod num den
  have hmod : num % den < den := Nat.mod_lt num hden_pos
  have hmul : den * (num / den + 1) ≤ den * n := Nat.mul_le_mul_left den h1
  rw [Nat.mul_succ] at hmul
  omega

/-- Pure-kernel helper computing `garnerOddCount k` by scanning `s` up to `k`. -/
private def findGarnerS (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if 3 ^ (s + 1) ≤ 2 ^ k then s + 1 else findGarnerS k s

private theorem findGarnerS_spec (k : ℕ) :
    ∀ m, 2 ^ k < 3 ^ (m + 1) →
      3 ^ findGarnerS k m ≤ 2 ^ k ∧ 2 ^ k < 3 ^ (findGarnerS k m + 1) := by
  intro m
  induction m with
  | zero =>
    intro hlt
    simp only [findGarnerS, pow_zero]
    exact ⟨Nat.one_le_two_pow, hlt⟩
  | succ m ih =>
    intro hlt
    simp only [findGarnerS]
    split_ifs with h
    · exact ⟨h, hlt⟩
    · exact ih (by omega)

private theorem garnerOddCount_eq_findGarnerS (k : ℕ) :
    garnerOddCount k = findGarnerS k k := by
  rw [garnerOddCount_eq_iff]
  apply findGarnerS_spec k k
  have h1 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have h2 : 3 ^ k < 3 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_pow k 3 (by decide); omega
  omega

private def garnerNcritComp (k : ℕ) : ℕ :=
  let s := findGarnerS k k
  (s * 3 ^ (s - 1)) / (2 ^ k - 3 ^ s)

private theorem garnerNcrit_eq_comp (k : ℕ) : garnerNcrit k = garnerNcritComp k := by
  unfold garnerNcrit garnerNcritComp
  rw [garnerOddCount_eq_findGarnerS k]

private def checkGarnerNcritLe31 : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.ble (garnerNcritComp (k + 1)) 31 && checkGarnerNcritLe31 k

private theorem checkGarnerNcritLe31_rfl : checkGarnerNcritLe31 26 = true := rfl

private theorem checkGarnerNcritLe31_sound (K : ℕ) (h : checkGarnerNcritLe31 K = true) :
    ∀ k, 1 ≤ k → k ≤ K → garnerNcrit k ≤ 31 := by
  induction K with
  | zero => intro k hk1 hk0; omega
  | succ K ih =>
    simp only [checkGarnerNcritLe31, Bool.and_eq_true, Nat.ble_eq] at h
    intro k hk1 hkK
    rcases eq_or_lt_of_le hkK with rfl | hlt
    · rw [garnerNcrit_eq_comp]; exact h.1
    · exact ih h.2 k hk1 (by omega)

/-- Exact evaluation at the record step `k = 8` (`s = 5`, `2^8 - 3^5 = 13`, `5 * 3^4 / 13 = 31`). -/
theorem garnerNcrit_eight : garnerNcrit 8 = 31 := by
  rw [garnerNcrit_eq_comp]; rfl

/-- **Certified 26-Step Terras Garner Threshold**: `max_{1 ≤ k ≤ 26} garnerNcrit k = 31`, so
every integer `n ≥ 32` with `coeffStoppingTime n ≤ 26` automatically satisfies
`stoppingTime n = coeffStoppingTime n`. -/
theorem garnerNcrit_le_31_of_le_26 {k : ℕ} (hk1 : 1 ≤ k) (hk26 : k ≤ 26) :
    garnerNcrit k ≤ 31 :=
  checkGarnerNcritLe31_sound 26 checkGarnerNcritLe31_rfl k hk1 hk26

/-- Immediate corollary of the 26-step threshold: every `n ≥ 32` with `coeffStoppingTime n ≤ 26`
satisfies `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem garner_eq_of_ge_32_of_le_26 {n : ℕ} (hn : 32 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n) (hle : coeffStoppingTime n ≤ 26) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  apply garner_eq_of_gt_garnerNcrit hc
  have h31 := garnerNcrit_le_31_of_le_26 (coeffStoppingTime_pos hc) hle
  omega

end GarnerAffineCriterion

/-!
## §2. Korec (1994) Sharp Dyadic Power-Saving Descent (`∀ θ > log 3 / log 4`) & Milestones
-/

section KorecSharpDyadicDescent

/-- **3-Line Unconditional Compressed-Iterate Upper Bound**:
for EVERY `k, n : ℕ`, `(compIter k n : ℝ) < 3^(compOddCount k n) * (n / 2^k + 1)`. -/
theorem compIter_lt_three_pow_mul_div_add_one (k n : ℕ) :
    (compIter k n : ℝ) <
      (3 : ℝ) ^ compOddCount k n * ((n : ℝ) / (2 : ℝ) ^ k + 1) := by
  have haff : (2 : ℝ) ^ k * (compIter k n : ℝ) =
      (3 : ℝ) ^ compOddCount k n * (n : ℝ) + (compConst k n : ℝ) := by
    exact_mod_cast comp_affine k n
  have hconst : (compConst k n : ℝ) < (3 : ℝ) ^ compOddCount k n * (2 : ℝ) ^ k := by
    exact_mod_cast compConst_lt_three_pow_mul_two_pow k n
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (2 : ℝ) ^ k * (compIter k n : ℝ) <
      (2 : ℝ) ^ k * ((3 : ℝ) ^ compOddCount k n * ((n : ℝ) / (2 : ℝ) ^ k + 1)) := by
    have hrhs : (2 : ℝ) ^ k * ((3 : ℝ) ^ compOddCount k n * ((n : ℝ) / (2 : ℝ) ^ k + 1)) =
        (3 : ℝ) ^ compOddCount k n * (n : ℝ) + (3 : ℝ) ^ compOddCount k n * (2 : ℝ) ^ k := by
      field_simp [h2k_pos.ne']
    linarith only [haff, hconst, hrhs]
  exact lt_of_mul_lt_mul_left hmul h2k_pos.le

/-- Helper relating `binEntropy2` to `Real.exp (-k * binRate p)`:
`(2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) = (2 : ℝ) ^ k * Real.exp (-(k : ℝ) * binRate p)`. -/
private theorem two_rpow_mul_binEntropy2_eq (k : ℕ) (p : ℝ) :
    (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) =
      (2 : ℝ) ^ k * Real.exp (-((k : ℝ) * binRate p)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow2 : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow2, ← Real.exp_add]
  congr 1
  unfold binEntropy2
  field_simp [hlog2_pos.ne']
  ring

/-- **Exact Non-Asymptotic Upper-Tail Binomial Chernoff Bound (Constant = 1)**:
for EVERY `k : ℕ` and EVERY `p ∈ (1 / 2, 1)`,
`∑_{m ∈ range (k + 1), p * k ≤ m} C(k, m) ≤ 2^(k * binEntropy2 p)`. -/
theorem sum_choose_ge_le_two_rpow_binEntropy2 (k : ℕ) {p : ℝ}
    (hp_half : (1 / 2 : ℝ) < p) (hp_one : p < 1) :
    (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
      (Nat.choose k m : ℝ)) ≤ (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) := by
  have hp0 : 0 < p := by linarith only [hp_half]
  have h1p : 0 < 1 - p := by linarith only [hp_one]
  set r : ℝ := p / (1 - p)
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div h1p]
    linarith only [hp_half]
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
  set c : ℝ := ((1 - p) / p) ^ (p * (k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos h1p hp0) _
  have hterm : ∀ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
      (Nat.choose k m : ℝ) ≤ (Nat.choose k m : ℝ) * (r ^ m * c) := by
    intro m hm
    have hge : p * (k : ℝ) ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2
    have hprod_ge1 : (1 : ℝ) ≤ r ^ m * c := by
      have hrm : r ^ m = r ^ (m : ℝ) := (Real.rpow_natCast r m).symm
      have hc_eq : c = r ^ (-(p * (k : ℝ))) := by
        dsimp only [c, r]
        rw [Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le, inv_div]
      rw [hrm, hc_eq, ← Real.rpow_add hr_pos]
      exact Real.one_le_rpow hr_gt1.le (by linarith only [hge])
    calc (Nat.choose k m : ℝ) = (Nat.choose k m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Nat.choose k m : ℝ) * (r ^ m * c) :=
          mul_le_mul_of_nonneg_left hprod_ge1 (Nat.cast_nonneg _)
  have hsum_le :
      (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
        (Nat.choose k m : ℝ)) ≤
      (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * r ^ m) * c := by
    calc (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
          (Nat.choose k m : ℝ))
        ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
            (Nat.choose k m : ℝ) * (r ^ m * c) := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * (r ^ m * c) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m _ _; positivity
      _ = (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * r ^ m) * c := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
  have hbinom : ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * r ^ m = (r + 1) ^ k := by
    have h1 := add_pow r (1 : ℝ) k
    rw [h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have hr1 : r + 1 = (1 - p)⁻¹ := by
    dsimp only [r]
    field_simp [h1p.ne']
    ring
  have hrhs_eq : (r + 1) ^ k * c = (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) := by
    rw [hr1, two_rpow_mul_binEntropy2_eq]
    have hpow2 : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hinv_pow : ((1 - p)⁻¹) ^ k = Real.exp (-((k : ℝ) * Real.log (1 - p))) := by
      rw [inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h1p]
    have hc_exp : c = Real.exp ((p * (k : ℝ)) * (Real.log (1 - p) - Real.log p)) := by
      dsimp only [c]
      rw [Real.rpow_def_of_pos (div_pos h1p hp0), Real.log_div h1p.ne' hp0.ne', mul_comm]
    rw [hinv_pow, hc_exp, hpow2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [binRate_eq_log_two_sub_binEntropy hp0 hp_one]
    unfold binEntropy
    ring
  rw [hbinom, hrhs_eq] at hsum_le
  exact hsum_le

/-- **Exact Non-Asymptotic Lower-Tail Binomial Chernoff Bound (Constant = 1)**:
for EVERY `k : ℕ` and EVERY `p ∈ (0, 1 / 2)`,
`∑_{m ∈ range (k + 1), m ≤ p * k} C(k, m) ≤ 2^(k * binEntropy2 p)`. -/
theorem sum_choose_le_le_two_rpow_binEntropy2 (k : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < (1 / 2 : ℝ)) :
    (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => (m : ℝ) ≤ p * (k : ℝ)),
      (Nat.choose k m : ℝ)) ≤ (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p) := by
  have h1p_half : (1 / 2 : ℝ) < 1 - p := by linarith only [hp_half]
  have h1p_one : 1 - p < 1 := by linarith only [hp0]
  have hsym_ent : binEntropy2 (1 - p) = binEntropy2 p := by
    rw [binEntropy2_eq (by linarith only [hp_half]) h1p_one,
      binEntropy2_eq hp0 (by linarith only [hp_half])]
    have hsub : 1 - (1 - p) = p := by ring
    rw [hsub]; ring
  rw [← hsym_ent]
  have hbij :
      (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => (m : ℝ) ≤ p * (k : ℝ)),
        (Nat.choose k m : ℝ)) =
      (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => (1 - p) * (k : ℝ) ≤ (m : ℝ)),
        (Nat.choose k m : ℝ)) := by
    refine Finset.sum_nbij (fun m => k - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      refine ⟨by omega, ?_⟩
      have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]; linarith only [hm.2]
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      dsimp only at h
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨k - m, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]; linarith only [hm.2]
      · dsimp only; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rw [Nat.choose_symm (by omega)]
  rw [hbij]
  exact sum_choose_ge_le_two_rpow_binEntropy2 k h1p_half h1p_one

/-- Exact residue-bijection counting on the dyadic shell `[2^j, 2^(j + 1) - 1]`:
because `I_j = [2^j, 2^(j + 1) - 1]` contains exactly one integer in every residue class
mod `2^j`, the count of `n ∈ I_j` with `compOddCount j n = m` is EXACTLY `Nat.choose j m`
with ZERO rounding error! -/
theorem card_dyadic_shell_compOddCount_eq (j m : ℕ) :
    ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun n => compOddCount j n = m)).card =
      Nat.choose j m := by
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [← card_compOddCount_eq j m]
  refine Finset.card_bij (fun n hn => ⟨n - 2 ^ j, ?_⟩) ?_ ?_ ?_
  · have hIcc := (Finset.mem_filter.mp hn).1
    have h1 := (Finset.mem_Icc.mp hIcc).1
    have h2 := (Finset.mem_Icc.mp hIcc).2
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hn ⊢
    have hadd : n = (n - 2 ^ j) + 2 ^ j * 1 := by omega
    have hodd := compOddCount_add_pow_two j (n - 2 ^ j) 1
    rw [← hadd] at hodd
    rw [← hodd]; exact hn.2
  · intro n₁ hn₁ n₂ hn₂ h
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
    have hval : n₁ - 2 ^ j = n₂ - 2 ^ j := congrArg Fin.val h
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    refine ⟨r.1 + 2 ^ j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by have := r.isLt; omega⟩, ?_⟩
      have hodd := compOddCount_add_pow_two j r.1 1
      rw [mul_one] at hodd
      rw [hodd]; exact hr
    · apply Fin.ext; dsimp only; omega

/-- **Exact Zero-Rounding Dyadic-Shell Tail Bound**:
for EVERY `j : ℕ` and EVERY `p ∈ (1 / 2, 1)`,
`#{n ∈ [2^j, 2^(j + 1) - 1] | p * j ≤ compOddCount j n} ≤ 2^(j * binEntropy2 p)`. -/
theorem card_dyadic_shell_compOddCount_ge_le (j : ℕ) {p : ℝ}
    (hp_half : (1 / 2 : ℝ) < p) (hp_one : p < 1) :
    (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
        (fun n => p * (j : ℝ) ≤ (compOddCount j n : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ ((j : ℝ) * binEntropy2 p) := by
  let M : Finset ℕ := (Finset.range (j + 1)).filter (fun m : ℕ => p * (j : ℝ) ≤ (m : ℝ))
  have hpart :
      (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n => p * (j : ℝ) ≤ (compOddCount j n : ℝ)) =
      M.biUnion (fun m =>
        (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun n => compOddCount j n = m)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, M, Finset.mem_range]
    constructor
    · rintro ⟨hIcc, hge⟩
      exact ⟨compOddCount j n, ⟨Nat.lt_succ_of_le (compOddCount_le j n), hge⟩, hIcc, rfl⟩
    · rintro ⟨m, ⟨_, hge⟩, hIcc, heq⟩
      exact ⟨hIcc, heq ▸ hge⟩
  have hdisj : Set.PairwiseDisjoint (↑M : Set ℕ)
      (fun m => (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun n => compOddCount j n = m)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hrew :
      ∑ m ∈ M,
        (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
            (fun n => compOddCount j n = m)).card : ℝ) =
      ∑ m ∈ M, (Nat.choose j m : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [card_dyadic_shell_compOddCount_eq]
  rw [hrew]
  exact sum_choose_ge_le_two_rpow_binEntropy2 j hp_half hp_one

/-- Helper: finite geometric sum over dyadic shells `j = 0..L` with base `2^β > 1` (`β > 0`):
`∑ j ∈ range (L + 1), (2 : ℝ)^((j : ℝ) * β) ≤ (2^β / (2^β - 1)) * (2^L)^β`. -/
private theorem sum_dyadic_rpow_le (L : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β) ≤
      ((2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) * ((2 : ℝ) ^ L) ^ β := by
  set r : ℝ := (2 : ℝ) ^ β
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) hβ
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
  have hterm : ∀ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β) = r ^ j := by
    intro j _
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ β) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hid : ∀ N : ℕ, (r - 1) * ∑ j ∈ Finset.range (N + 1), r ^ j = r ^ (N + 1) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_le : ∑ j ∈ Finset.range (L + 1), r ^ j ≤ r ^ (L + 1) / (r - 1) := by
    rw [le_div_iff₀ hr_sub_pos, mul_comm, hid L]
    linarith only
  have hrL_eq : r ^ L = ((2 : ℝ) ^ L) ^ β := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ β) L, ← Real.rpow_natCast (2 : ℝ) L,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm]
  have hpow_eq : r ^ (L + 1) / (r - 1) = (r / (r - 1)) * ((2 : ℝ) ^ L) ^ β := by
    rw [pow_succ', ← hrL_eq]; ring
  linarith only [hsum_le, hpow_eq]

/-- Helper: `[1, X]` is covered by the dyadic shells `⋃_{j=0}^{Nat.log 2 X} [2^j, 2^(j + 1) - 1]`. -/
private theorem Icc_one_subset_dyadic_shells (X : ℕ) :
    Finset.Icc 1 X ⊆
      (Finset.range (Nat.log 2 X + 1)).biUnion (fun j => Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)) := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
  rw [Finset.mem_biUnion]
  refine ⟨Nat.log 2 n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnX)), ?_⟩
  rw [Finset.mem_Icc]
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  omega

/-- Helper: `log 3 / log 4 = (1 / 2) * (log 3 / log 2)` and `log 4 = 2 * log 2`. -/
theorem log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]; norm_num

/-- Helper: `log 3 / log 4 < 1` and `1 / 2 < log 2 / log 3 < 1`. -/
theorem korec_log2_div_log3_bounds :
    (1 / 2 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2lt3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h3lt4 : Real.log 3 < 2 * Real.log 2 := by
    rw [← log_four_eq_two_mul_log_two]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, (div_lt_one hlog3).mpr h2lt3⟩
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog3]
  linarith only [h3lt4]

/-- **Dyadic Core Engine**: for ANY `θ ∈ (Real.log 3 / Real.log 4, 1]` and ANY
`p ∈ (1 / 2, θ * Real.log 2 / Real.log 3)`, there exists `C > 0` such that for ALL `X ≥ 1`,
`#{n ∈ [1, X] | ∀ k ≥ 1, (n : ℝ)^θ ≤ (compIter k n : ℝ)} ≤ C * X^(binEntropy2 p)`. -/
theorem korec_dyadic_of_p {θ p : ℝ} (hθ1 : θ ≤ 1)
    (hp_half : (1 / 2 : ℝ) < p) (hp_lt : p < θ * Real.log 2 / Real.log 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 p) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ_pos : 0 < θ := by
    have hmul : 0 < θ * Real.log 2 / Real.log 3 :=
      lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (lt_trans hp_half hp_lt)
    have h1 := (lt_div_iff₀ hlog3).mp hmul
    rw [zero_mul] at h1
    exact pos_of_mul_pos_left h1 hlog2.le
  have hp_lt1 : p < 1 := by
    have h1 : θ * Real.log 2 / Real.log 3 ≤ Real.log 2 / Real.log 3 := by
      have hmul : θ * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hθ1 hlog2.le
      rw [one_mul] at hmul
      exact div_le_div_of_nonneg_right hmul hlog3.le
    exact lt_trans (lt_of_lt_of_le hp_lt h1) korec_log2_div_log3_bounds.2
  have hp0 : 0 < p := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hp_half
  -- Strict positive exponent margin `η = θ - p * log 3 / log 2 > 0`:
  set η : ℝ := θ - p * Real.log 3 / Real.log 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    have h1 : p * Real.log 3 < θ * Real.log 2 := (lt_div_iff₀ hlog3).mp hp_lt
    have h2 : p * Real.log 3 / Real.log 2 < θ := (div_lt_iff₀ hlog2).mpr h1
    linarith only [h2]
  -- Pick shell cutoff `J₀ ≥ 1` so `3 ≤ (2 : ℝ) ^ (J₀ * η)`:
  set J₀ : ℕ := Nat.ceil (Real.log 3 / (η * Real.log 2)) + 1
  have hJ₀_pos : 1 ≤ J₀ := Nat.succ_le_succ (Nat.zero_le _)
  have h3_le_pow : ∀ j : ℕ, J₀ ≤ j → (3 : ℝ) ≤ ((2 : ℝ) ^ j) ^ η := by
    intro j hj
    have hden : 0 < η * Real.log 2 := mul_pos hη_pos hlog2
    have h1 : Real.log 3 / (η * Real.log 2) ≤ (j : ℝ) := by
      have hc : Real.log 3 / (η * Real.log 2) ≤ (Nat.ceil (Real.log 3 / (η * Real.log 2)) : ℝ) :=
        Nat.le_ceil _
      have hjR : (Nat.ceil (Real.log 3 / (η * Real.log 2)) : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast hj
      linarith only [hc, hjR]
    have h2 : Real.log 3 ≤ (j : ℝ) * (η * Real.log 2) := (div_le_iff₀ hden).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h3
    calc (3 : ℝ) ≤ Real.exp ((j : ℝ) * (η * Real.log 2)) := h3
      _ = ((2 : ℝ) ^ j) ^ η := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j), Real.log_pow]
          congr 1; ring
  -- `β = binEntropy2 p ∈ (0, 1)`:
  set β : ℝ := binEntropy2 p
  have hβ_pos : 0 < β := by
    dsimp only [β]
    rw [← binEntropy2_one]
    exact binEntropy2_strictAntiOn ⟨hp_half.le, hp_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hp_lt1
  have hr_gt1 : 1 < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ_pos
  set C : ℝ := (2 : ℝ) ^ J₀ + (2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ J₀ := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1) := div_pos (by positivity) (sub_pos.mpr hr_gt1)
    linarith only [h1, h2]
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  set L : ℕ := Nat.log 2 X
  let E := (Finset.Icc 1 X).filter (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))
  have hcov : E ⊆ (Finset.range (L + 1)).biUnion
      (fun j => (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
        (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    have hmem := Icc_one_subset_dyadic_shells X hnI
    rw [Finset.mem_biUnion] at hmem ⊢
    rcases hmem with ⟨j, hj, hnj⟩
    exact ⟨j, hj, Finset.mem_filter.mpr ⟨hnj, hbad⟩⟩
  have hcard_sum : (E.card : ℝ) ≤
      ∑ j ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) := by
    have h1 : E.card ≤ ∑ j ∈ Finset.range (L + 1),
        ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    exact_mod_cast h1
  -- Split `j < J₀` (total cardinality `< 2^J₀`) vs `J₀ ≤ j` (Chernoff bound `2^(j * β)`):
  have hsplit_sum :
      ∑ j ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
      (∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀), (2 : ℝ) ^ j) +
      (∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β)) := by
    have hterm_le : ∀ j ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
        (if j < J₀ then (2 : ℝ) ^ j else 0) + (2 : ℝ) ^ ((j : ℝ) * β) := by
      intro j _
      by_cases hj : j < J₀
      · simp only [hj, ↓reduceIte]
        have hle1 : ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card ≤
            (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card := Finset.card_filter_le _ _
        have hIcc_card : (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
          rw [Nat.card_Icc]
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
          omega
        have hcast : (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤ (2 : ℝ) ^ j := by
          exact_mod_cast (hIcc_card ▸ hle1)
        linarith only [hcast, show (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * β) by positivity]
      · simp only [hj, ↓reduceIte, zero_add]
        have hj_ge : J₀ ≤ j := Nat.le_of_not_lt hj
        have hsub :
            (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
              (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ)) ⊆
            (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
              (fun n : ℕ => p * (j : ℝ) ≤ (compOddCount j n : ℝ)) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
          refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
          by_contra hlt_odd
          push Not at hlt_odd
          have hj1 : 1 ≤ j := le_trans hJ₀_pos hj_ge
          have hge_n : (n : ℝ) ^ θ ≤ (compIter j n : ℝ) := hbad j hj1
          have h1 : 2 ^ j ≤ n := (Finset.mem_Icc.mp hnI).1
          have h2 : n < 2 ^ (j + 1) := by
            have := (Finset.mem_Icc.mp hnI).2
            have h2pos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
            omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            exact_mod_cast (show 0 < n by omega)
          have h2j_le_n : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast h1
          have hn_div_lt2 : (n : ℝ) / (2 : ℝ) ^ j < 2 := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
            have h2R : (n : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast h2
            rw [pow_succ'] at h2R; exact h2R
          have hiter_lt := compIter_lt_three_pow_mul_div_add_one j n
          have h3pow_lt : (3 : ℝ) ^ compOddCount j n < (3 : ℝ) ^ (p * (j : ℝ)) := by
            rw [← Real.rpow_natCast (3 : ℝ)]
            exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hlt_odd
          have h3pj_eq : (3 : ℝ) ^ (p * (j : ℝ)) = ((2 : ℝ) ^ j) ^ (p * Real.log 3 / Real.log 2) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
              Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j), Real.log_pow]
            congr 1; field_simp [hlog2.ne']
          have h3_le_nη : (3 : ℝ) ≤ (n : ℝ) ^ η :=
            le_trans (h3_le_pow j hj_ge)
              (Real.rpow_le_rpow (by positivity) h2j_le_n hη_pos.le)
          have hbase_le : ((2 : ℝ) ^ j) ^ (p * Real.log 3 / Real.log 2) ≤
              (n : ℝ) ^ (p * Real.log 3 / Real.log 2) :=
            Real.rpow_le_rpow (by positivity) h2j_le_n (by positivity)
          have hprod_le : (3 : ℝ) ^ (p * (j : ℝ)) * 3 ≤ (n : ℝ) ^ θ := by
            rw [h3pj_eq]
            calc ((2 : ℝ) ^ j) ^ (p * Real.log 3 / Real.log 2) * 3
                ≤ (n : ℝ) ^ (p * Real.log 3 / Real.log 2) * (n : ℝ) ^ η :=
                  mul_le_mul hbase_le h3_le_nη (by norm_num) (by positivity)
              _ = (n : ℝ) ^ (p * Real.log 3 / Real.log 2 + η) :=
                  (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ θ := by congr 1; dsimp only [η]; ring
          have hstrict : (compIter j n : ℝ) < (n : ℝ) ^ θ := by
            calc (compIter j n : ℝ)
                < (3 : ℝ) ^ compOddCount j n * ((n : ℝ) / (2 : ℝ) ^ j + 1) := hiter_lt
              _ < (3 : ℝ) ^ (p * (j : ℝ)) * 3 := by
                  have hdiv1 : (n : ℝ) / (2 : ℝ) ^ j + 1 < 3 := by linarith only [hn_div_lt2]
                  exact mul_lt_mul'' h3pow_lt hdiv1 (by positivity) (by positivity)
              _ ≤ (n : ℝ) ^ θ := hprod_le
          linarith only [hge_n, hstrict]
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (card_dyadic_shell_compOddCount_ge_le j hp_half hp_lt1)
    calc ∑ j ∈ Finset.range (L + 1),
          (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ)
        ≤ ∑ j ∈ Finset.range (L + 1), ((if j < J₀ then (2 : ℝ) ^ j else 0) + (2 : ℝ) ^ ((j : ℝ) * β)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ Finset.range (L + 1), (if j < J₀ then (2 : ℝ) ^ j else 0)) +
          (∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β)) := Finset.sum_add_distrib
      _ = (∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀), (2 : ℝ) ^ j) +
          (∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β)) := by
          rw [Finset.sum_filter]
  -- Bound the two sums:
  have hsmall : ∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀), (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J₀ := by
    have hsub : (Finset.range (L + 1)).filter (fun j => j < J₀) ⊆ Finset.range J₀ := by
      intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hle1 : ∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀), (2 : ℝ) ^ j ≤
        ∑ j ∈ Finset.range J₀, (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hgeom : ∑ j ∈ Finset.range J₀, (2 : ℝ) ^ j = (2 : ℝ) ^ J₀ - 1 := by
      induction J₀ with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    linarith only [hle1, hgeom]
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h1_le_Xβ : (1 : ℝ) ≤ (X : ℝ) ^ β := Real.one_le_rpow hX_ge1 hβ_pos.le
  have hsmall_X : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ J₀ * (X : ℝ) ^ β := by
    calc (2 : ℝ) ^ J₀ = (2 : ℝ) ^ J₀ * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ J₀ * (X : ℝ) ^ β := mul_le_mul_of_nonneg_left h1_le_Xβ (by positivity)
  have h2L_le_X : (2 : ℝ) ^ L ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hmain : ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β) ≤
      ((2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) * (X : ℝ) ^ β := by
    calc ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β)
        ≤ ((2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) * ((2 : ℝ) ^ L) ^ β := sum_dyadic_rpow_le L hβ_pos
      _ ≤ ((2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) * (X : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) h2L_le_X hβ_pos.le)
            (div_nonneg (by positivity) (sub_nonneg.mpr hr_gt1.le))
  have hC_eq : C * (X : ℝ) ^ β =
      (2 : ℝ) ^ J₀ * (X : ℝ) ^ β + ((2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) * (X : ℝ) ^ β := by
    dsimp only [C]; ring
  linarith only [hcard_sum, hsplit_sum, hsmall, hsmall_X, hmain, hC_eq]

/-- **Korec (1994) Sharp Dyadic Power-Saving Descent Theorem (`∀ θ ∈ (log 3 / log 4, 1]`)**:
for EVERY `θ` with `Real.log 3 / Real.log 4 < θ ≤ 1` and EVERY `ε > 0`, there exists `C > 0`
such that for ALL `X ≥ 1`,
`#{n ∈ Finset.Icc 1 X | ∀ k ≥ 1, (n : ℝ)^θ ≤ (compIter k n : ℝ)} ≤ C * X^(binEntropy2 (θ * log 2 / log 3) + ε)`. -/
theorem korec_sharp_dyadic_power_saving {θ ε : ℝ}
    (hθ_lo : Real.log 3 / Real.log 4 < θ) (hθ_hi : θ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) + ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p₀ : ℝ := θ * Real.log 2 / Real.log 3
  have hp₀_half : (1 / 2 : ℝ) < p₀ := by
    dsimp only [p₀]
    rw [log_four_eq_two_mul_log_two] at hθ_lo
    have h1 : Real.log 3 < θ * (2 * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hθ_lo
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog3]
    linarith only [h1]
  have hp₀_lt1 : p₀ < 1 := by
    dsimp only [p₀]
    have h1 : θ * Real.log 2 / Real.log 3 ≤ Real.log 2 / Real.log 3 := by
      have hmul : θ * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hθ_hi hlog2.le
      rw [one_mul] at hmul
      exact div_le_div_of_nonneg_right hmul hlog3.le
    exact lt_of_le_of_lt h1 korec_log2_div_log3_bounds.2
  -- By continuity of `binEntropy2` at `p₀ ∈ (1/2, 1)`, pick `p ∈ (1/2, p₀)` with `H₂(p) < H₂(p₀) + ε`:
  have hcont : ContinuousAt binEntropy2 p₀ :=
    continuousOn_binEntropy2.continuousAt (Icc_mem_nhds (by linarith only [hp₀_half]) hp₀_lt1)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
  set p : ℝ := max ((1 / 2 + p₀) / 2) (p₀ - δ / 2)
  have hp_half : (1 / 2 : ℝ) < p := by
    have h1 : (1 / 2 : ℝ) < (1 / 2 + p₀) / 2 := by linarith only [hp₀_half]
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hp_lt : p < p₀ := by
    apply max_lt
    · linarith only [hp₀_half]
    · linarith only [hδ_pos]
  have hdist : dist p p₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp_lt)]
    have hp_ge : p₀ - δ / 2 ≤ p := le_max_right _ _
    linarith only [hp_ge, hδ_pos]
  have hH_lt : binEntropy2 p < binEntropy2 p₀ + ε := by
    have h1 := hδ hdist
    rw [Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).2]
  obtain ⟨C, hC_pos, hC⟩ := korec_dyadic_of_p hθ_hi hp_half hp_lt
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  exact le_trans (hC X hX)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hH_lt.le) hC_pos.le)

/-- **Exact Zero-`ε` Dyadic Terras Coefficient-Stopping Survival Bound**:
for ALL `X ≥ 2`, the number of `n ∈ [2, X]` failing `HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ Nat.log 2 X`
is bounded by `C * X^(binEntropy2 (Real.log 2 / Real.log 3))` with ZERO `+ ε`! -/
theorem dyadic_terras_coeff_survival_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n => ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ Nat.log 2 X))).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p₀ : ℝ := Real.log 2 / Real.log 3
  have hp₀_half : (1 / 2 : ℝ) < p₀ := korec_log2_div_log3_bounds.1
  have hp₀_lt1 : p₀ < 1 := korec_log2_div_log3_bounds.2
  set β : ℝ := binEntropy2 p₀
  have hβ_pos : 0 < β := by
    dsimp only [β]
    rw [← binEntropy2_one]
    exact binEntropy2_strictAntiOn ⟨hp₀_half.le, hp₀_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hp₀_lt1
  have hr_gt1 : 1 < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ_pos
  set C : ℝ := (2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)
  have hC_pos : 0 < C := div_pos (by positivity) (sub_pos.mpr hr_gt1)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  set L : ℕ := Nat.log 2 X
  let E := (Finset.Icc 2 X).filter
    (fun n => ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ L))
  have hcov : E ⊆ (Finset.range (L + 1)).biUnion
      (fun j => (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
        (fun n => p₀ * (j : ℝ) ≤ (compOddCount j n : ℝ))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hnI).2
    set j : ℕ := Nat.log 2 n
    have hj1 : 1 ≤ j := by
      have h1 : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn2
      have h2 : Nat.log 2 2 = 1 := by decide
      dsimp only [j]; omega
    have hjL : j ≤ L := Nat.log_mono_right hnX
    have hnj : n ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1) := by
      rw [Finset.mem_Icc]
      have h1 : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) n
      omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjL), Finset.mem_filter.mpr ⟨hnj, ?_⟩⟩
    by_contra hlt_odd
    push Not at hlt_odd
    have hmul : (compOddCount j n : ℝ) * Real.log 3 < (j : ℝ) * Real.log 2 := by
      have h1 : (compOddCount j n : ℝ) < (j : ℝ) * Real.log 2 / Real.log 3 := by
        have heq : p₀ * (j : ℝ) = (j : ℝ) * Real.log 2 / Real.log 3 := by dsimp only [p₀]; ring
        linarith only [hlt_odd, heq]
      exact (lt_div_iff₀ hlog3).mp h1
    have hpowR : (3 : ℝ) ^ compOddCount j n < (2 : ℝ) ^ j := by
      have h1 := Real.exp_lt_exp.mpr hmul
      rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    have hpow : 3 ^ compOddCount j n < 2 ^ j := by exact_mod_cast hpowR
    have hc : HasFiniteCoeffStoppingTime n := ⟨j, hj1, hpow⟩
    have hle : coeffStoppingTime n ≤ j := coeffStoppingTime_le hj1 hpow
    exact hnot ⟨hc, le_trans hle hjL⟩
  have hcard_sum : (E.card : ℝ) ≤
      ∑ j ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n => p₀ * (j : ℝ) ≤ (compOddCount j n : ℝ))).card : ℝ) := by
    have h1 : E.card ≤ ∑ j ∈ Finset.range (L + 1),
        ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter
          (fun n => p₀ * (j : ℝ) ≤ (compOddCount j n : ℝ))).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    exact_mod_cast h1
  have h2L_le_X : (2 : ℝ) ^ L ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  calc (E.card : ℝ)
      ≤ ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ ((j : ℝ) * β) :=
        le_trans hcard_sum (Finset.sum_le_sum fun j _ =>
          card_dyadic_shell_compOddCount_ge_le j hp₀_half hp₀_lt1)
    _ ≤ C * ((2 : ℝ) ^ L) ^ β := sum_dyadic_rpow_le L hβ_pos
    _ ≤ C * (X : ℝ) ^ β :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) h2L_le_X hβ_pos.le) hC_pos.le

/-! ### Exact Degree-8 Taylor Polynomial Bounds on `binRate` & Certified Rational Korec Milestones -/

private theorem hasDerivAt_log_one_add {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
  simpa only [one_div] using h1.log ht.ne'

private theorem hasDerivAt_log_one_sub {t : ℝ} (ht : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
  exact (h1.log ht.ne').congr_deriv (by ring)

private theorem hasDerivAt_binRateHalf {t : ℝ} (ht1 : 0 < 1 + t) (ht2 : 0 < 1 - t) :
    HasDerivAt
      (fun s : ℝ => ((1 + s) / 2) * Real.log (1 + s) + ((1 - s) / 2) * Real.log (1 - s))
      ((1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) t := by
  have ha1 : HasDerivAt (fun s : ℝ => (1 + s) / 2) (1 / 2 : ℝ) t :=
    ((hasDerivAt_id t).const_add (1 : ℝ)).div_const (2 : ℝ)
  have hb1 : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-(1 / 2 : ℝ)) t :=
    (((hasDerivAt_id t).const_sub (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  have hsum := (ha1.mul (hasDerivAt_log_one_add ht1)).add (hb1.mul (hasDerivAt_log_one_sub ht2))
  refine hsum.congr_deriv ?_
  rw [Real.log_div ht1.ne' ht2.ne']
  field_simp [ht1.ne', ht2.ne']
  ring

private theorem hasDerivAt_binRateHalf' {t : ℝ} (ht1 : 0 < 1 + t) (ht2 : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s)))
      (1 / (1 - t ^ 2)) t := by
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith only [ht1, ht2]
  have hsub := ((hasDerivAt_log_one_add ht1).sub (hasDerivAt_log_one_sub ht2)).const_mul (1 / 2 : ℝ)
  have heq : (fun s : ℝ => (1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s))) =ᶠ[nhds t]
      (fun s : ℝ => (1 / 2 : ℝ) * (Real.log (1 + s) - Real.log (1 - s))) := by
    filter_upwards [Ioo_mem_nhds (by linarith only [ht1] : -1 < t) (by linarith only [ht2] : t < 1)]
      with s hs
    rw [Real.log_div (by linarith only [hs.1]) (by linarith only [hs.2])]
  refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [ht1.ne', ht2.ne', hden]
  ring

/-- Exact degree-8 Taylor polynomial lower bound on `binRate ((1 + v) / 2)` for `v ∈ (0, 1)`:
`v^2 / 2 + v^4 / 12 + v^6 / 30 + v^8 / 56 < binRate ((1 + v) / 2)`. -/
theorem binRate_half_add_gt_poly8 {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    v ^ 2 / 2 + v ^ 4 / 12 + v ^ 6 / 30 + v ^ 8 / 56 < binRate ((1 + v) / 2) := by
  let f : ℝ → ℝ := fun t =>
    ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t)
  let P : ℝ → ℝ := fun t => t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30 + t ^ 8 / 56
  let f' : ℝ → ℝ := fun t => (1 / 2) * Real.log ((1 + t) / (1 - t))
  let P' : ℝ → ℝ := fun t => t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7
  have hf_eq : binRate ((1 + v) / 2) = f v := by
    have h0 : 0 < (1 + v) / 2 := by linarith only [hv0]
    have h1 : (1 + v) / 2 < 1 := by linarith only [hv1]
    have hsub : 1 - (1 + v) / 2 = (1 - v) / 2 := by ring
    unfold binRate
    simp only [not_le.mpr h0, not_le.mpr h1, ↓reduceIte, hsub]
    rw [Real.log_div (by linarith only [hv0]) (by norm_num),
      Real.log_div (by linarith only [hv1]) (by norm_num)]
    dsimp only [f]; ring
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) v, HasDerivAt (fun s => f s - P s) (f' t - P' t) t := by
    intro t ht
    have hf_d : HasDerivAt f (f' t) t :=
      hasDerivAt_binRateHalf (by linarith only [ht.1]) (by linarith only [ht.2, hv1])
    have hP_d : HasDerivAt P (P' t) t := by
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h4 := (hasDerivAt_pow 4 t).div_const (12 : ℝ)
      have h6 := (hasDerivAt_pow 6 t).div_const (30 : ℝ)
      have h8 := (hasDerivAt_pow 8 t).div_const (56 : ℝ)
      exact (((h2.add h4).add h6).add h8).congr_deriv (by dsimp only [P']; norm_num; ring)
    exact hf_d.sub hP_d
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt (fun s => f' s - P' s) (t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith only [ht.1]
    have ht2 : 0 < 1 - t := by linarith only [ht.2, hv1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith only [ht1, ht2]
    have hf'_d : HasDerivAt f' (1 / (1 - t ^ 2)) t := hasDerivAt_binRateHalf' ht1 ht2
    have hP'_d : HasDerivAt P' (1 + t ^ 2 + t ^ 4 + t ^ 6) t := by
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      have h7 := (hasDerivAt_pow 7 t).div_const (7 : ℝ)
      exact (((h1.add h3).add h5).add h7).congr_deriv (by norm_num)
    exact (hf'_d.sub hP'_d).congr_deriv (by field_simp [hden]; ring)
  have hmono2 : StrictMonoOn (fun s => f' s - P' s) (Set.Icc 0 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 v)
      (fun t ht => (hderiv2 t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv2 t ⟨ht.1.le, ht.2.le⟩).deriv]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht.1, ht.2, hv1]
    exact div_pos (pow_pos ht.1 8) h1t2
  have hmono1 : StrictMonoOn (fun s => f s - P s) (Set.Icc 0 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 v)
      (fun t ht => (hderiv1 t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv1 t ⟨ht.1.le, ht.2.le⟩).deriv]
    have h0 : f' 0 - P' 0 = 0 := by dsimp only [f', P']; norm_num
    have hlt := hmono2 ⟨le_rfl, hv0.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    linarith only [h0, hlt]
  have h0 : f 0 - P 0 = 0 := by dsimp only [f, P]; norm_num
  have hlt : f 0 - P 0 < f v - P v := hmono1 ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
  have hPv_lt : P v < f v := by linarith only [h0, hlt]
  rw [hf_eq]
  exact hPv_lt

/-- Exact degree-8 Taylor polynomial + geometric tail upper bound on `binRate ((1 + v) / 2)` for
`v ∈ (0, 1)`:
`binRate ((1 + v) / 2) < v^2 / 2 + v^4 / 12 + v^6 / 30 + v^8 / 56 + v^10 / (90 * (1 - v^2))`. -/
theorem binRate_half_add_lt_poly8_add_tail {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    binRate ((1 + v) / 2) <
      v ^ 2 / 2 + v ^ 4 / 12 + v ^ 6 / 30 + v ^ 8 / 56 + v ^ 10 / (90 * (1 - v ^ 2)) := by
  have hv2_pos : 0 < 1 - v ^ 2 := by nlinarith only [hv0, hv1]
  let f : ℝ → ℝ := fun t =>
    ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t)
  let U : ℝ → ℝ := fun t =>
    t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30 + t ^ 8 / 56 + t ^ 10 / (90 * (1 - v ^ 2))
  let f' : ℝ → ℝ := fun t => (1 / 2) * Real.log ((1 + t) / (1 - t))
  let U' : ℝ → ℝ := fun t =>
    t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - v ^ 2))
  have hf_eq : binRate ((1 + v) / 2) = f v := by
    have h0 : 0 < (1 + v) / 2 := by linarith only [hv0]
    have h1 : (1 + v) / 2 < 1 := by linarith only [hv1]
    have hsub : 1 - (1 + v) / 2 = (1 - v) / 2 := by ring
    unfold binRate
    simp only [not_le.mpr h0, not_le.mpr h1, ↓reduceIte, hsub]
    rw [Real.log_div (by linarith only [hv0]) (by norm_num),
      Real.log_div (by linarith only [hv1]) (by norm_num)]
    dsimp only [f]; ring
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) v, HasDerivAt (fun s => U s - f s) (U' t - f' t) t := by
    intro t ht
    have hf_d : HasDerivAt f (f' t) t :=
      hasDerivAt_binRateHalf (by linarith only [ht.1]) (by linarith only [ht.2, hv1])
    have hU_d : HasDerivAt U (U' t) t := by
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h4 := (hasDerivAt_pow 4 t).div_const (12 : ℝ)
      have h6 := (hasDerivAt_pow 6 t).div_const (30 : ℝ)
      have h8 := (hasDerivAt_pow 8 t).div_const (56 : ℝ)
      have h10 := (hasDerivAt_pow 10 t).div_const (90 * (1 - v ^ 2))
      exact ((((h2.add h4).add h6).add h8).add h10).congr_deriv
        (by dsimp only [U']; norm_num; field_simp [hv2_pos.ne']; ring)
    exact hU_d.sub hf_d
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt (fun s => U' s - f' s)
        (t ^ 8 * (v ^ 2 - t ^ 2) / ((1 - v ^ 2) * (1 - t ^ 2))) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith only [ht.1]
    have ht2 : 0 < 1 - t := by linarith only [ht.2, hv1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith only [ht1, ht2]
    have hf'_d : HasDerivAt f' (1 / (1 - t ^ 2)) t := hasDerivAt_binRateHalf' ht1 ht2
    have hU'_d : HasDerivAt U' (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 / (1 - v ^ 2)) t := by
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      have h7 := (hasDerivAt_pow 7 t).div_const (7 : ℝ)
      have h9 := (hasDerivAt_pow 9 t).div_const (9 * (1 - v ^ 2))
      exact ((((h1.add h3).add h5).add h7).add h9).congr_deriv
        (by norm_num; field_simp [hv2_pos.ne'])
    exact (hU'_d.sub hf'_d).congr_deriv (by field_simp [hv2_pos.ne', hden]; ring)
  have hmono2 : StrictMonoOn (fun s => U' s - f' s) (Set.Icc 0 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 v)
      (fun t ht => (hderiv2 t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv2 t ⟨ht.1.le, ht.2.le⟩).deriv]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht.1, ht.2, hv1]
    have hv_gt_t : 0 < v ^ 2 - t ^ 2 := by nlinarith only [ht.1, ht.2]
    exact div_pos (mul_pos (pow_pos ht.1 8) hv_gt_t) (mul_pos hv2_pos h1t2)
  have hmono1 : StrictMonoOn (fun s => U s - f s) (Set.Icc 0 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 v)
      (fun t ht => (hderiv1 t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv1 t ⟨ht.1.le, ht.2.le⟩).deriv]
    have h0 : U' 0 - f' 0 = 0 := by dsimp only [U', f']; norm_num
    have hlt := hmono2 ⟨le_rfl, hv0.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    linarith only [h0, hlt]
  have h0 : U 0 - f 0 = 0 := by dsimp only [U, f]; norm_num
  have hlt : U 0 - f 0 < U v - f v := hmono1 ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
  have hf_lt : f v < U v := by linarith only [h0, hlt]
  rw [hf_eq]
  exact hf_lt

/-- Fast clean 9-digit rational brackets for `Real.log 2` and `Real.log 3` derived from `Log23CF`. -/
private theorem log2_bracket_9 :
    (693147180 : ℝ) / 1000000000 < Real.log 2 ∧ Real.log 2 < (693147181 : ℝ) / 1000000000 := by
  have hlo := log2_gt_lo
  have hhi := log2_lt_hi
  unfold log2NumLo at hlo
  unfold log2NumHi at hhi
  constructor
  · exact lt_trans (by norm_num) hlo
  · exact lt_trans hhi (by norm_num)

private theorem log3_bracket_9 :
    (1098612288 : ℝ) / 1000000000 < Real.log 3 ∧ Real.log 3 < (1098612289 : ℝ) / 1000000000 := by
  have hlo := log3_gt_lo
  have hhi := log3_lt_hi
  unfold log3NumLo at hlo
  unfold log3NumHi at hhi
  constructor
  · exact lt_trans (by norm_num) hlo
  · exact lt_trans hhi (by norm_num)

/-- **Certified Korec Critical Threshold Bracket**:
`79248 / 100000 < Real.log 3 / Real.log 4 < 79249 / 100000 < 4 / 5`. -/
theorem log3_div_log4_bracket :
    (79248 : ℝ) / 100000 < Real.log 3 / Real.log 4 ∧
      Real.log 3 / Real.log 4 < (79249 : ℝ) / 100000 ∧
      Real.log 3 / Real.log 4 < (4 : ℝ) / 5 := by
  have hlog2 := log2_bracket_9
  have hlog3 := log3_bracket_9
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [log_four_eq_two_mul_log_two]
  have h1 : (79248 : ℝ) / 100000 < Real.log 3 / (2 * Real.log 2) := by
    rw [lt_div_iff₀ (by linarith only [hlog2.1])]
    nlinarith only [hlog2.2, hlog3.1]
  have h2 : Real.log 3 / (2 * Real.log 2) < (79249 : ℝ) / 100000 := by
    rw [div_lt_iff₀ (by linarith only [hlog2.1])]
    nlinarith only [hlog2.1, hlog3.2]
  exact ⟨h1, h2, lt_trans h2 (by norm_num)⟩

private theorem one_sub_binEntropy2_eq (p : ℝ) :
    1 - binEntropy2 p = binRate p / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binEntropy2
  field_simp [hlog2.ne']
  ring

/-- Helper: certify `B < 1 - binEntropy2 p` from a rational `v₀ ∈ (0, 2 * p - 1]` with `P₈(v₀) > B * log2_hi`. -/
private theorem one_sub_binEntropy2_gt_of_poly8 {p v₀ B : ℝ}
    (hp1 : p < 1) (hv0 : 0 < v₀) (hv_le : v₀ ≤ 2 * p - 1)
    (hcert : B * ((693147181 : ℝ) / 1000000000) ≤
      v₀ ^ 2 / 2 + v₀ ^ 4 / 12 + v₀ ^ 6 / 30 + v₀ ^ 8 / 56) :
    B < 1 - binEntropy2 p := by
  have hlog2 := log2_bracket_9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set v : ℝ := 2 * p - 1
  have hv_pos : 0 < v := lt_of_lt_of_le hv0 hv_le
  have hv_lt1 : v < 1 := by dsimp only [v]; linarith only [hp1]
  have hv0_lt1 : v₀ < 1 := lt_of_le_of_lt hv_le hv_lt1
  have hp_eq : p = (1 + v) / 2 := by dsimp only [v]; ring
  have hpoly_mono :
      v₀ ^ 2 / 2 + v₀ ^ 4 / 12 + v₀ ^ 6 / 30 + v₀ ^ 8 / 56 ≤
      v ^ 2 / 2 + v ^ 4 / 12 + v ^ 6 / 30 + v ^ 8 / 56 := by
    have h2 : v₀ ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hv0.le hv_le 2
    have h4 : v₀ ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hv0.le hv_le 4
    have h6 : v₀ ^ 6 ≤ v ^ 6 := pow_le_pow_left₀ hv0.le hv_le 6
    have h8 : v₀ ^ 8 ≤ v ^ 8 := pow_le_pow_left₀ hv0.le hv_le 8
    linarith only [h2, h4, h6, h8]
  have hbr_gt := binRate_half_add_gt_poly8 hv_pos hv_lt1
  rw [← hp_eq] at hbr_gt
  rw [one_sub_binEntropy2_eq, lt_div_iff₀ hlog2_pos]
  by_cases hB : 0 ≤ B
  · have hmul : B * Real.log 2 ≤ B * ((693147181 : ℝ) / 1000000000) :=
      mul_le_mul_of_nonneg_left hlog2.2.le hB
    linarith only [hmul, hcert, hpoly_mono, hbr_gt]
  · have hbr_pos : 0 < binRate p := lt_trans (by positivity) hbr_gt
    have hBneg : B * Real.log 2 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hB) hlog2_pos
    linarith only [hBneg, hbr_pos]

/-- **Certified Two-Sided Sharp Bracket for `δ*(1) = 1 - H_2(log 2 / log 3)`**:
`5004 / 100000 < 1 - binEntropy2 (Real.log 2 / Real.log 3) < 5005 / 100000`
(in particular `1 / 20 < 1 - binEntropy2 (Real.log 2 / Real.log 3)`!). -/
theorem delta_one_bracket :
    (5004 : ℝ) / 100000 < 1 - binEntropy2 (Real.log 2 / Real.log 3) ∧
      1 - binEntropy2 (Real.log 2 / Real.log 3) < (5005 : ℝ) / 100000 ∧
      (1 : ℝ) / 20 < 1 - binEntropy2 (Real.log 2 / Real.log 3) := by
  have hlog2 := log2_bracket_9
  have hlog3 := log3_bracket_9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp_lo : (6309297 : ℝ) / 10000000 < Real.log 2 / Real.log 3 := by
    rw [lt_div_iff₀ hlog3_pos]
    nlinarith only [hlog2.1, hlog3.2]
  have hp_hi : Real.log 2 / Real.log 3 < (6309298 : ℝ) / 10000000 := by
    rw [div_lt_iff₀ hlog3_pos]
    nlinarith only [hlog2.2, hlog3.1]
  have hlo : (5004 : ℝ) / 100000 < 1 - binEntropy2 (Real.log 2 / Real.log 3) := by
    refine one_sub_binEntropy2_gt_of_poly8 (v₀ := (2618594 : ℝ) / 10000000)
      korec_log2_div_log3_bounds.2 (by norm_num) (by linarith only [hp_lo]) (by norm_num)
  have hhi : 1 - binEntropy2 (Real.log 2 / Real.log 3) < (5005 : ℝ) / 100000 := by
    set v : ℝ := 2 * (Real.log 2 / Real.log 3) - 1
    set v₁ : ℝ := (2618596 : ℝ) / 10000000
    have hv_pos : 0 < v := by dsimp only [v]; linarith only [hp_lo]
    have hv_le : v ≤ v₁ := by dsimp only [v, v₁]; linarith only [hp_hi]
    have hv1_lt1 : v₁ < 1 := by dsimp only [v₁]; norm_num
    have hv_lt1 : v < 1 := lt_of_le_of_lt hv_le hv1_lt1
    have hp_eq : Real.log 2 / Real.log 3 = (1 + v) / 2 := by dsimp only [v]; ring
    have hub := binRate_half_add_lt_poly8_add_tail hv_pos hv_lt1
    rw [← hp_eq] at hub
    have h2 : v ^ 2 ≤ v₁ ^ 2 := pow_le_pow_left₀ hv_pos.le hv_le 2
    have h4 : v ^ 4 ≤ v₁ ^ 4 := pow_le_pow_left₀ hv_pos.le hv_le 4
    have h6 : v ^ 6 ≤ v₁ ^ 6 := pow_le_pow_left₀ hv_pos.le hv_le 6
    have h8 : v ^ 8 ≤ v₁ ^ 8 := pow_le_pow_left₀ hv_pos.le hv_le 8
    have h10 : v ^ 10 ≤ v₁ ^ 10 := pow_le_pow_left₀ hv_pos.le hv_le 10
    have hden_ge : 0 < 90 * (1 - v₁ ^ 2) := by dsimp only [v₁]; norm_num
    have hden_le : 90 * (1 - v₁ ^ 2) ≤ 90 * (1 - v ^ 2) := by linarith only [h2]
    have htail : v ^ 10 / (90 * (1 - v ^ 2)) ≤ v₁ ^ 10 / (90 * (1 - v₁ ^ 2)) :=
      div_le_div₀ (by positivity) h10 hden_ge hden_le
    have hcert : v₁ ^ 2 / 2 + v₁ ^ 4 / 12 + v₁ ^ 6 / 30 + v₁ ^ 8 / 56 +
        v₁ ^ 10 / (90 * (1 - v₁ ^ 2)) ≤ ((5005 : ℝ) / 100000) * ((693147180 : ℝ) / 1000000000) := by
      dsimp only [v₁]; norm_num
    rw [one_sub_binEntropy2_eq, div_lt_iff₀ hlog2_pos]
    have hmul : ((5005 : ℝ) / 100000) * ((693147180 : ℝ) / 1000000000) <
        ((5005 : ℝ) / 100000) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2.1 (by norm_num)
    have hpoly_le :
        v ^ 2 / 2 + v ^ 4 / 12 + v ^ 6 / 30 + v ^ 8 / 56 + v ^ 10 / (90 * (1 - v ^ 2)) ≤
        v₁ ^ 2 / 2 + v₁ ^ 4 / 12 + v₁ ^ 6 / 30 + v₁ ^ 8 / 56 + v₁ ^ 10 / (90 * (1 - v₁ ^ 2)) :=
      add_le_add
        (add_le_add
          (add_le_add
            (add_le_add (div_le_div_of_nonneg_right h2 (by norm_num))
              (div_le_div_of_nonneg_right h4 (by norm_num)))
            (div_le_div_of_nonneg_right h6 (by norm_num)))
          (div_le_div_of_nonneg_right h8 (by norm_num)))
        htail
    exact lt_trans (lt_of_lt_of_le hub (le_trans hpoly_le hcert)) hmul
  exact ⟨hlo, hhi, lt_trans (by norm_num) hlo⟩

/-- **Certified Korec Milestone at `θ = 9 / 10`**: `δ*(9 / 10) > 1 / 76`. -/
theorem delta_nine_tenths_gt :
    (1 : ℝ) / 76 < 1 - binEntropy2 ((9 / 10 : ℝ) * Real.log 2 / Real.log 3) := by
  have hlog2 := log2_bracket_9
  have hlog3 := log3_bracket_9
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp_lo : (5678367 : ℝ) / 10000000 < (9 / 10 : ℝ) * Real.log 2 / Real.log 3 := by
    rw [lt_div_iff₀ hlog3_pos]; nlinarith only [hlog2.1, hlog3.2]
  have hp_lt1 : (9 / 10 : ℝ) * Real.log 2 / Real.log 3 < 1 := by
    rw [div_lt_one hlog3_pos]; nlinarith only [hlog2.2, hlog3.1]
  refine one_sub_binEntropy2_gt_of_poly8 (v₀ := (1356734 : ℝ) / 10000000)
    hp_lt1 (by norm_num) (by linarith only [hp_lo]) (by norm_num)

/-- **Certified Korec Milestone at `θ = 17 / 20` (`0.85`)**: `δ*(17 / 20) > 1 / 263`. -/
theorem delta_seventeen_twentieths_gt :
    (1 : ℝ) / 263 < 1 - binEntropy2 ((17 / 20 : ℝ) * Real.log 2 / Real.log 3) := by
  have hlog2 := log2_bracket_9
  have hlog3 := log3_bracket_9
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp_lo : (5362902 : ℝ) / 10000000 < (17 / 20 : ℝ) * Real.log 2 / Real.log 3 := by
    rw [lt_div_iff₀ hlog3_pos]; nlinarith only [hlog2.1, hlog3.2]
  have hp_lt1 : (17 / 20 : ℝ) * Real.log 2 / Real.log 3 < 1 := by
    rw [div_lt_one hlog3_pos]; nlinarith only [hlog2.2, hlog3.1]
  refine one_sub_binEntropy2_gt_of_poly8 (v₀ := (725804 : ℝ) / 10000000)
    hp_lt1 (by norm_num) (by linarith only [hp_lo]) (by norm_num)

/-- **Certified Korec Milestone at `θ = 4 / 5` (`0.80`)**: `δ*(4 / 5) > 6 / 100000`. -/
theorem delta_four_fifths_gt :
    (6 : ℝ) / 100000 < 1 - binEntropy2 ((4 / 5 : ℝ) * Real.log 2 / Real.log 3) := by
  have hlog2 := log2_bracket_9
  have hlog3 := log3_bracket_9
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp_lo : (5047438 : ℝ) / 10000000 < (4 / 5 : ℝ) * Real.log 2 / Real.log 3 := by
    rw [lt_div_iff₀ hlog3_pos]; nlinarith only [hlog2.1, hlog3.2]
  have hp_lt1 : (4 / 5 : ℝ) * Real.log 2 / Real.log 3 < 1 := by
    rw [div_lt_one hlog3_pos]; nlinarith only [hlog2.2, hlog3.1]
  refine one_sub_binEntropy2_gt_of_poly8 (v₀ := (94876 : ℝ) / 10000000)
    hp_lt1 (by norm_num) (by linarith only [hp_lo]) (by norm_num)

/-- **Explicit Korec Power-Saving Corollary at `θ = 1`**:
`#{n ∈ [2, X] | ∀ k ≥ 1, n ≤ compIter k n} ≤ C * X^(94996 / 100000)` (strictly beating `X^(19 / 20)`!). -/
theorem korec_milestone_one :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n => ∀ k : ℕ, 1 ≤ k → n ≤ compIter k n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((94996 : ℝ) / 100000)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n => ∀ k : ℕ, 1 ≤ k → n ≤ compIter k n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20)) := by
  have hθ_lo : Real.log 3 / Real.log 4 < (1 : ℝ) := lt_trans log3_div_log4_bracket.2.2 (by norm_num)
  have hH_lt : binEntropy2 ((1 : ℝ) * Real.log 2 / Real.log 3) < (94996 : ℝ) / 100000 := by
    rw [one_mul]; linarith only [delta_one_bracket.1]
  set ε : ℝ := (94996 : ℝ) / 100000 - binEntropy2 ((1 : ℝ) * Real.log 2 / Real.log 3)
  have hε : 0 < ε := sub_pos.mpr hH_lt
  obtain ⟨C, hC_pos, hC⟩ := korec_sharp_dyadic_power_saving hθ_lo le_rfl hε
  have hexp : binEntropy2 ((1 : ℝ) * Real.log 2 / Real.log 3) + ε = (94996 : ℝ) / 100000 := by
    dsimp only [ε]; ring
  rw [hexp] at hC
  have hbound : ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n => ∀ k : ℕ, 1 ≤ k → n ≤ compIter k n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((94996 : ℝ) / 100000) := by
    intro X hX
    have hsub :
        (Finset.Icc 2 X).filter (fun n => ∀ k : ℕ, 1 ≤ k → n ≤ compIter k n) ⊆
        (Finset.Icc 1 X).filter (fun n => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ (1 : ℝ) ≤ (compIter k n : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hge⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn2, hnX⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnX⟩, fun k hk => ?_⟩
      rw [Real.rpow_one]; exact_mod_cast hge k hk
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hC X (by omega))
  refine ⟨⟨C, hC_pos, hbound⟩, ⟨C, hC_pos, fun X hX => ?_⟩⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  exact le_trans (hbound X hX)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) hC_pos.le)

/-- **Explicit Korec Power-Saving Corollary at `θ = 9 / 10`**: `≤ C * X^(75 / 76)`. -/
theorem korec_milestone_nine_tenths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ ((9 : ℝ) / 10) ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ ((75 : ℝ) / 76) := by
  have hθ_lo : Real.log 3 / Real.log 4 < (9 / 10 : ℝ) :=
    lt_trans log3_div_log4_bracket.2.2 (by norm_num)
  have hH_lt : binEntropy2 ((9 / 10 : ℝ) * Real.log 2 / Real.log 3) < (75 : ℝ) / 76 := by
    linarith only [delta_nine_tenths_gt]
  set ε : ℝ := (75 : ℝ) / 76 - binEntropy2 ((9 / 10 : ℝ) * Real.log 2 / Real.log 3)
  obtain ⟨C, hC_pos, hC⟩ := korec_sharp_dyadic_power_saving hθ_lo (by norm_num) (sub_pos.mpr hH_lt)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hexp : binEntropy2 ((9 / 10 : ℝ) * Real.log 2 / Real.log 3) + ε = (75 : ℝ) / 76 := by
    dsimp only [ε]; ring
  rw [← hexp]
  exact hC X hX

/-- **Explicit Korec Power-Saving Corollary at `θ = 17 / 20`**: `≤ C * X^(262 / 263)`. -/
theorem korec_milestone_seventeen_twentieths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ ((17 : ℝ) / 20) ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ ((262 : ℝ) / 263) := by
  have hθ_lo : Real.log 3 / Real.log 4 < (17 / 20 : ℝ) :=
    lt_trans log3_div_log4_bracket.2.2 (by norm_num)
  have hH_lt : binEntropy2 ((17 / 20 : ℝ) * Real.log 2 / Real.log 3) < (262 : ℝ) / 263 := by
    linarith only [delta_seventeen_twentieths_gt]
  set ε : ℝ := (262 : ℝ) / 263 - binEntropy2 ((17 / 20 : ℝ) * Real.log 2 / Real.log 3)
  obtain ⟨C, hC_pos, hC⟩ := korec_sharp_dyadic_power_saving hθ_lo (by norm_num) (sub_pos.mpr hH_lt)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hexp : binEntropy2 ((17 / 20 : ℝ) * Real.log 2 / Real.log 3) + ε = (262 : ℝ) / 263 := by
    dsimp only [ε]; ring
  rw [← hexp]
  exact hC X hX

/-- **Explicit Korec Power-Saving Corollary at `θ = 4 / 5`**: `≤ C * X^(1 - 6 / 100000)`. -/
theorem korec_milestone_four_fifths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - (6 : ℝ) / 100000) := by
  have hθ_lo : Real.log 3 / Real.log 4 < (4 / 5 : ℝ) := log3_div_log4_bracket.2.2
  have hH_lt : binEntropy2 ((4 / 5 : ℝ) * Real.log 2 / Real.log 3) < 1 - (6 : ℝ) / 100000 := by
    linarith only [delta_four_fifths_gt]
  set ε : ℝ := (1 - (6 : ℝ) / 100000) - binEntropy2 ((4 / 5 : ℝ) * Real.log 2 / Real.log 3)
  obtain ⟨C, hC_pos, hC⟩ := korec_sharp_dyadic_power_saving hθ_lo (by norm_num) (sub_pos.mpr hH_lt)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hexp : binEntropy2 ((4 / 5 : ℝ) * Real.log 2 / Real.log 3) + ε = 1 - (6 : ℝ) / 100000 := by
    dsimp only [ε]; ring
  rw [← hexp]
  exact hC X hX

/-- **Sharpness of Korec's Critical Threshold `θ_crit = Real.log 3 / Real.log 4`**:
for EVERY `θ < Real.log 3 / Real.log 4`, at the maximal `2`-adic horizon `k = Nat.log 2 X`,
the density of `n ∈ [1, X]` achieving multiplicative contraction
`3^(compOddCount k n) < 2^k * X^(θ - 1)` tends to `0` as `X → ∞` (in particular is `< 1 / 2`
for all sufficiently large `X`). -/
theorem korec_threshold_sharpness {θ : ℝ} (hθ : θ < Real.log 3 / Real.log 4) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n =>
          (3 : ℝ) ^ compOddCount (Nat.log 2 X) n <
            (2 : ℝ) ^ Nat.log 2 X * (X : ℝ) ^ (θ - 1))).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ_lt1 : θ < 1 := lt_trans hθ (lt_trans log3_div_log4_bracket.2.2 (by norm_num))
  -- Pick `p ∈ (max 0 (θ * log 2 / log 3), 1 / 2)`:
  have hθp_lt : θ * Real.log 2 / Real.log 3 < (1 / 2 : ℝ) := by
    rw [log_four_eq_two_mul_log_two] at hθ
    have h1 : θ * (2 * Real.log 2) < Real.log 3 := (lt_div_iff₀ (by positivity)).mp hθ
    rw [div_lt_div_iff₀ hlog3 (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1]
  set p : ℝ := (max 0 (θ * Real.log 2 / Real.log 3) + 1 / 2) / 2
  have hp0 : 0 < p := by
    dsimp only [p]
    have : 0 ≤ max 0 (θ * Real.log 2 / Real.log 3) := le_max_left _ _
    linarith only [this]
  have hp_half : p < (1 / 2 : ℝ) := by
    dsimp only [p]
    have hmax : max 0 (θ * Real.log 2 / Real.log 3) < 1 / 2 := max_lt (by norm_num) hθp_lt
    linarith only [hmax]
  have hp_ge : θ * Real.log 2 / Real.log 3 ≤ p := by
    dsimp only [p]
    have h1 : θ * Real.log 2 / Real.log 3 ≤ max 0 (θ * Real.log 2 / Real.log 3) := le_max_right _ _
    have h2 : max 0 (θ * Real.log 2 / Real.log 3) < 1 / 2 := max_lt (by norm_num) hθp_lt
    linarith only [h1, h2]
  set β : ℝ := binEntropy2 p
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    rw [← binEntropy2_half]
    exact binEntropy2_strictMonoOn ⟨hp0.le, hp_half.le⟩ ⟨by norm_num, le_rfl⟩ hp_half
  have hβ_nn : 0 ≤ β := binEntropy2_nonneg hp0.le (by linarith only [hp_half])
  -- Show for all `X ≥ 2`: density ≤ 3 * X^(β - 1) → 0!
  have hub_tendsto : Filter.Tendsto (fun X : ℕ => 3 * (X : ℝ) ^ (β - 1)) Filter.atTop (nhds 0) := by
    have hpos : 0 < 1 - β := sub_pos.mpr hβ_lt1
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 - β))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hpos
    have h2 : Filter.Tendsto (fun X : ℕ => ((X : ℝ) ^ (β - 1))) Filter.atTop (nhds 0) := by
      have heq : -(1 - β) = β - 1 := by ring
      rw [heq] at h1
      exact h1.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using tendsto_const_nhds.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with X _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 2] with X hX
    set k : ℕ := Nat.log 2 X
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have h2k_le_X : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hX_lt_2k1 : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have h2k_le_XR : (2 : ℝ) ^ k ≤ (X : ℝ) := by exact_mod_cast h2k_le_X
    -- Any `n` in the filter satisfies `compOddCount k n ≤ p * k`:
    have hsub :
        (Finset.Icc 1 X).filter (fun n =>
          (3 : ℝ) ^ compOddCount k n < (2 : ℝ) ^ k * (X : ℝ) ^ (θ - 1)) ⊆
        (Finset.Icc 1 X).filter (fun n => (compOddCount k n : ℝ) ≤ p * (k : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hlt⟩
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      have hX_rpow : (X : ℝ) ^ (θ - 1) ≤ ((2 : ℝ) ^ k) ^ (θ - 1) := by
        have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h1 : ((2 : ℝ) ^ k) ^ (1 - θ) ≤ (X : ℝ) ^ (1 - θ) :=
          Real.rpow_le_rpow hpos2k.le h2k_le_XR (sub_nonneg.mpr hθ_lt1.le)
        have hneg_eq : θ - 1 = -(1 - θ) := by ring
        rw [hneg_eq, Real.rpow_neg hX_pos.le, Real.rpow_neg hpos2k.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos2k _) h1
      have hlt2 : (3 : ℝ) ^ compOddCount k n < (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (θ - 1) :=
        lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hX_rpow (by positivity))
      have hrhs_eq : (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (θ - 1) = ((2 : ℝ) ^ k) ^ θ := by
        have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        calc (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (θ - 1)
            = ((2 : ℝ) ^ k) ^ (1 : ℝ) * ((2 : ℝ) ^ k) ^ (θ - 1) := by rw [Real.rpow_one]
          _ = ((2 : ℝ) ^ k) ^ (1 + (θ - 1)) := (Real.rpow_add hpos2k _ _).symm
          _ = ((2 : ℝ) ^ k) ^ θ := by congr 1; ring
      rw [hrhs_eq] at hlt2
      have hlog_lt := Real.log_lt_log (by positivity) hlt2
      rw [Real.log_pow, Real.log_rpow (by positivity), Real.log_pow] at hlog_lt
      have hdiv_lt : (compOddCount k n : ℝ) < (θ * Real.log 2 / Real.log 3) * (k : ℝ) := by
        have hrew : (θ * Real.log 2 / Real.log 3) * (k : ℝ) = (θ * ((k : ℝ) * Real.log 2)) / Real.log 3 := by
          ring
        rw [hrew, lt_div_iff₀ hlog3]
        exact hlog_lt
      exact le_trans hdiv_lt.le (mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg k))
    -- Count `n ∈ [1, X]` with `compOddCount k n ≤ p * k` by partitioning by `n % 2^k`:
    let R : Finset (Fin (2 ^ k)) :=
      Finset.univ.filter (fun r => (compOddCount k r.1 : ℝ) ≤ p * (k : ℝ))
    have hR_card : (R.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * β) := by
      let M : Finset ℕ := (Finset.range (k + 1)).filter (fun m : ℕ => (m : ℝ) ≤ p * (k : ℝ))
      have hR_part : R = M.biUnion (fun m => Finset.univ.filter (fun r : Fin (2 ^ k) => compOddCount k r.1 = m)) := by
        ext r
        simp only [R, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hle; exact ⟨compOddCount k r.1, ⟨Nat.lt_succ_of_le (compOddCount_le k r.1), hle⟩, rfl⟩
        · rintro ⟨m, ⟨_, hle⟩, heq⟩; exact heq ▸ hle
      have hdisj : Set.PairwiseDisjoint (↑M : Set ℕ)
          (fun m => Finset.univ.filter (fun r : Fin (2 ^ k) => compOddCount k r.1 = m)) := by
        intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro r h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hR_part, Finset.card_biUnion hdisj, Nat.cast_sum]
      have hrew : ∑ m ∈ M,
          ((Finset.univ.filter (fun r : Fin (2 ^ k) => compOddCount k r.1 = m)).card : ℝ) =
          ∑ m ∈ M, (Nat.choose k m : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [card_compOddCount_eq]
      rw [hrew]
      exact sum_choose_le_le_two_rpow_binEntropy2 k hp0 hp_half
    -- Every residue class mod `2^k` hits `[1, X]` at most `X / 2^k + 1 ≤ 3` times:
    have hcard_le_3R :
        ((Finset.Icc 1 X).filter (fun n => (compOddCount k n : ℝ) ≤ p * (k : ℝ))).card ≤ 3 * R.card := by
      have hq_le2 : X / 2 ^ k + 1 ≤ 3 := by
        have hq_lt2 : X / 2 ^ k < 2 := by
          apply Nat.div_lt_of_lt_mul
          simpa [pow_succ] using hX_lt_2k1
        omega
      let S := (Finset.Icc 1 X).filter (fun n => (compOddCount k n : ℝ) ≤ p * (k : ℝ))
      let rem : ℕ → Fin (2 ^ k) := fun n => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩
      have hmaps : ∀ n ∈ S, rem n ∈ R := by
        intro n hn
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, rem]
        rw [compOddCount_mod]
        exact (Finset.mem_filter.mp hn).2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ r ∈ R, (S.filter (fun n => rem n = r)).card
          ≤ ∑ _r ∈ R, (X / 2 ^ k + 1) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hinj : (S.filter (fun n => rem n = r)).card ≤ (Finset.range (X / 2 ^ k + 1)).card := by
              refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ k) ?_ ?_
              · intro n hn
                simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc, Finset.mem_range] at hn ⊢
                exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.1.2)
              · intro n₁ hn₁ n₂ hn₂ hdiv
                simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
                have hr1 : n₁ % 2 ^ k = r.1 := congrArg Fin.val hn₁.2
                have hr2 : n₂ % 2 ^ k = r.1 := congrArg Fin.val hn₂.2
                have h1 := Nat.div_add_mod n₁ (2 ^ k)
                have h2 := Nat.div_add_mod n₂ (2 ^ k)
                dsimp only at hdiv
                rw [← h1, ← h2, hdiv, hr1, hr2]
            simpa [Finset.card_range] using hinj
        _ = R.card * (X / 2 ^ k + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ R.card * 3 := Nat.mul_le_mul_left _ hq_le2
        _ = 3 * R.card := mul_comm _ _
    have h2kβ_le : (2 : ℝ) ^ ((k : ℝ) * β) ≤ (X : ℝ) ^ β := by
      have heq : (2 : ℝ) ^ ((k : ℝ) * β) = ((2 : ℝ) ^ k) ^ β := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) h2k_le_XR hβ_nn
    have hnum_le :
        (((Finset.Icc 1 X).filter (fun n =>
          (3 : ℝ) ^ compOddCount k n < (2 : ℝ) ^ k * (X : ℝ) ^ (θ - 1))).card : ℝ) ≤
        3 * (X : ℝ) ^ β := by
      have h1 : (((Finset.Icc 1 X).filter (fun n =>
          (3 : ℝ) ^ compOddCount k n < (2 : ℝ) ^ k * (X : ℝ) ^ (θ - 1))).card : ℝ) ≤
          3 * (R.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) hcard_le_3R
      calc _ ≤ 3 * (R.card : ℝ) := h1
        _ ≤ 3 * (2 : ℝ) ^ ((k : ℝ) * β) := mul_le_mul_of_nonneg_left hR_card (by norm_num)
        _ ≤ 3 * (X : ℝ) ^ β := mul_le_mul_of_nonneg_left h2kβ_le (by norm_num)
    calc (((Finset.Icc 1 X).filter (fun n =>
            (3 : ℝ) ^ compOddCount k n < (2 : ℝ) ^ k * (X : ℝ) ^ (θ - 1))).card : ℝ) / (X : ℝ)
        ≤ (3 * (X : ℝ) ^ β) / (X : ℝ) := div_le_div_of_nonneg_right hnum_le hX_pos.le
      _ = 3 * (X : ℝ) ^ (β - 1) := by
          rw [mul_div_assoc, Real.rpow_sub hX_pos, Real.rpow_one]

/-- Corollary of `korec_threshold_sharpness`: for any `θ < Real.log 3 / Real.log 4`,
the density of `n ∈ [1, X]` achieving `3^(compOddCount (Nat.log 2 X) n) < 2^(Nat.log 2 X) * X^(θ - 1)`
is eventually strictly below `1 / 2`. -/
theorem korec_threshold_sharpness_lt_half {θ : ℝ} (hθ : θ < Real.log 3 / Real.log 4) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Icc 1 X).filter (fun n =>
        (3 : ℝ) ^ compOddCount (Nat.log 2 X) n <
          (2 : ℝ) ^ Nat.log 2 X * (X : ℝ) ^ (θ - 1))).card : ℝ) / (X : ℝ) < (1 / 2 : ℝ) := by
  have ht := korec_threshold_sharpness hθ
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨X₀, hX₀⟩ := ht (1 / 2) (by norm_num)
  refine ⟨X₀, fun X hX => ?_⟩
  have h1 := hX₀ X hX
  rw [Real.dist_eq, sub_zero] at h1
  exact (abs_lt.mp h1).2

end KorecSharpDyadicDescent

/-!
## §3. Unconditional Pure-Kernel Garner Jump (`K_garner = 5,754`) & Exact-Entropy Density `1`
-/

section UnconditionalGarnerAndDensityOne

/-- Exact 50-digit log certificate: `306 * log 3 < 485 * log 2`. -/
private theorem log3_306_lt_log2_485 :
    (306 : ℝ) * Real.log 3 < (485 : ℝ) * Real.log 2 := by
  have h := mul_log2_sub_mul_log3_gt_of_nat
    (p := 485) (q := 306) (c := 102000000000000000000000000000000000000000000000)
    (by decide) (Nat.le_of_ble_eq_true rfl)
  have hpos : (0 : ℝ) <
      ((102000000000000000000000000000000000000000000000 : ℕ) : ℝ) / ((10 : ℝ) ^ 50) := by
    positivity
  linarith only [h, hpos]

/-- Pure integer stopping criterion: whenever `1 ≤ k` and `485 * s < 306 * k`, we have
`3 ^ s < 2 ^ k`. -/
private theorem pow_three_lt_pow_two_of_485_lt_306 {k s : ℕ} (hk : 1 ≤ k)
    (h : 485 * s < 306 * k) : 3 ^ s < 2 ^ k := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hR : (485 : ℝ) * (s : ℝ) < (306 : ℝ) * (k : ℝ) := by exact_mod_cast h
  have h1 : (485 : ℝ) * ((s : ℝ) * Real.log 3) < (k : ℝ) * ((306 : ℝ) * Real.log 3) := by
    have hm := mul_lt_mul_of_pos_right hR hlog3
    linarith only [hm]
  have h2 : (k : ℝ) * ((306 : ℝ) * Real.log 3) < (k : ℝ) * ((485 : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left log3_306_lt_log2_485 hkR
  have h3 : (s : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 := by
    linarith only [h1, h2]
  have hexp := Real.exp_lt_exp.mpr h3
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  exact_mod_cast hexp

/-- Single balance-tracked compressed-Collatz step continuation.
Maintains `bal = 485 * compOddCount k n - 306 * k` (`306 * k ≤ 485 * compOddCount k n`).
An even step subtracts `306` (stopping immediately when `bal < 306`, i.e., `485 * s < 306 * (k + 1)`);
an odd step adds `485 - 306 = 179`. -/
private def stepBalOne (next : ℕ → ℕ → Bool) (bal cur : ℕ) : Bool :=
  match Nat.mod cur 2 with
  | 0 =>
      match Nat.ble 306 bal with
      | false => true
      | true => next (Nat.sub bal 306) (Nat.div cur 2)
  | _ => next (Nat.add bal 179) (Nat.div (Nat.add (Nat.mul 3 cur) 1) 2)

/-- Balance-tracked fast `2`-step unrolled compressed-Collatz coefficient-stopping checker. -/
private def stepBal : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, bal, cur => stepBalOne (stepBalOne (stepBal fuel)) bal cur

private def checkLeafQsBal (p3 bal : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, curQ =>
      match stepBal 115 bal curQ with
      | false => false
      | true => checkLeafQsBal p3 bal rem (Nat.add curQ p3)

private def checkTreeBal (qLo qLen : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, bal, cur, p3 => checkLeafQsBal p3 bal qLen (Nat.add cur (Nat.mul p3 qLo))
  | rem + 1, bal, cur, p3 =>
      let b0 :=
        match Nat.mod cur 2 with
        | 0 =>
            match Nat.ble 306 bal with
            | false => true
            | true => checkTreeBal qLo qLen rem (Nat.sub bal 306) (Nat.div cur 2) p3
        | _ => checkTreeBal qLo qLen rem (Nat.add bal 179)
            (Nat.div (Nat.add (Nat.mul 3 cur) 1) 2) (Nat.mul 3 p3)
      match b0 with
      | false => false
      | true =>
          let cur1 := Nat.add cur p3
          match Nat.mod cur1 2 with
          | 0 =>
              match Nat.ble 306 bal with
              | false => true
              | true => checkTreeBal qLo qLen rem (Nat.sub bal 306) (Nat.div cur1 2) p3
          | _ => checkTreeBal qLo qLen rem (Nat.add bal 179)
              (Nat.div (Nat.add (Nat.mul 3 cur1) 1) 2) (Nat.mul 3 p3)

/-- Balance-invariant predicate for `stepBal` soundness. -/
private def BalInv (n k bal cur : ℕ) : Prop :=
  cur = compIter k n ∧
    306 * k ≤ 485 * compOddCount k n ∧
    bal = 485 * compOddCount k n - 306 * k

private theorem balInv_even_stop {n k bal cur : ℕ} (hinv : BalInv n k bal cur)
    (hev : Nat.mod cur 2 = 0) (hble : Nat.ble 306 bal = false) :
    HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ k + 1 := by
  rcases hinv with ⟨hcur, hle, hbal⟩
  have hlt : bal < 306 := by
    by_contra hge
    have ht := Nat.ble_eq.mpr (show 306 ≤ bal by omega)
    rw [hble] at ht; exact Bool.noConfusion ht
  have hev_it : compIter k n % 2 = 0 := hcur ▸ hev
  have hodd : compOddCount (k + 1) n = compOddCount k n := by
    rw [compOddCount_succ_right_gk, ite_eq_left hev_it, add_zero]
  have hpow : 3 ^ compOddCount (k + 1) n < 2 ^ (k + 1) :=
    pow_three_lt_pow_two_of_485_lt_306 (by omega) (by rw [hodd]; omega)
  exact ⟨⟨k + 1, by omega, hpow⟩, coeffStoppingTime_le (by omega) hpow⟩

private theorem balInv_even_cont {n k bal cur : ℕ} (hinv : BalInv n k bal cur)
    (hev : Nat.mod cur 2 = 0) (hble : Nat.ble 306 bal = true) :
    BalInv n (k + 1) (Nat.sub bal 306) (Nat.div cur 2) := by
  rcases hinv with ⟨hcur, hle, hbal⟩
  have hge : 306 ≤ bal := Nat.ble_eq.mp hble
  have hev_it : compIter k n % 2 = 0 := hcur ▸ hev
  have hodd : compOddCount (k + 1) n = compOddCount k n := by
    rw [compOddCount_succ_right_gk, ite_eq_left hev_it, add_zero]
  refine ⟨?_, by rw [hodd]; omega, ?_⟩
  · rw [compIter_succ', compStep_even hev_it, ← hcur]; rfl
  · change bal - 306 = 485 * compOddCount (k + 1) n - 306 * (k + 1)
    rw [hodd]; omega

private theorem balInv_odd_cont {n k bal cur : ℕ} (hinv : BalInv n k bal cur)
    (hodd_cur : Nat.mod cur 2 ≠ 0) :
    BalInv n (k + 1) (Nat.add bal 179) (Nat.div (Nat.add (Nat.mul 3 cur) 1) 2) := by
  rcases hinv with ⟨hcur, hle, hbal⟩
  have hodd_it : compIter k n % 2 = 1 := by
    have : compIter k n % 2 ≠ 0 := hcur ▸ hodd_cur
    omega
  have hodd : compOddCount (k + 1) n = compOddCount k n + 1 := by
    rw [compOddCount_succ_right_gk, ite_eq_right (by omega : compIter k n % 2 ≠ 0)]
  refine ⟨?_, by rw [hodd]; omega, ?_⟩
  · rw [compIter_succ', compStep_odd hodd_it, ← hcur]; rfl
  · change bal + 179 = 485 * compOddCount (k + 1) n - 306 * (k + 1)
    rw [hodd]; omega

private theorem stepBalOne_sound {next : ℕ → ℕ → Bool} {n k B bal cur : ℕ}
    (hnext : ∀ bal' cur', BalInv n (k + 1) bal' cur' → next bal' cur' = true →
      HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ B)
    (hkB : k + 1 ≤ B) (hinv : BalInv n k bal cur) (h : stepBalOne next bal cur = true) :
    HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ B := by
  unfold stepBalOne at h
  cases hm : Nat.mod cur 2 with
  | zero =>
    simp only [hm] at h
    cases hb : Nat.ble 306 bal with
    | false =>
      have hs := balInv_even_stop hinv hm hb
      exact ⟨hs.1, le_trans hs.2 hkB⟩
    | true =>
      simp only [hb] at h
      exact hnext _ _ (balInv_even_cont hinv hm hb) h
  | succ m =>
    simp only [hm] at h
    exact hnext _ _ (balInv_odd_cont hinv (by rw [hm]; exact Nat.succ_ne_zero m)) h

private theorem stepBal_sound (fuel : ℕ) :
    ∀ {n k bal cur : ℕ}, BalInv n k bal cur → stepBal fuel bal cur = true →
      HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ k + 2 * fuel := by
  induction fuel with
  | zero =>
    intro n k bal cur _ h
    simp only [stepBal] at h
    exact Bool.noConfusion h
  | succ fuel ih =>
    intro n k bal cur hinv h
    have h1 : stepBalOne (stepBalOne (stepBal fuel)) bal cur = true := h
    refine stepBalOne_sound ?_ (by omega) hinv h1
    intro b1 c1 hinv1 h2
    refine stepBalOne_sound ?_ (by omega) hinv1 h2
    intro b2 c2 hinv2 h3
    have hs := ih hinv2 h3
    exact ⟨hs.1, by omega⟩

private theorem checkLeafQsBal_sound (d r bal p3 : ℕ)
    (hp3 : p3 = 3 ^ compOddCount d r)
    (hbal_le : 306 * d ≤ 485 * compOddCount d r)
    (hbal_eq : bal = 485 * compOddCount d r - 306 * d) :
    ∀ (qLen qLo curQ : ℕ),
      curQ = compIter d r + p3 * qLo →
      checkLeafQsBal p3 bal qLen curQ = true →
      ∀ q, qLo ≤ q → q < qLo + qLen →
        HasFiniteCoeffStoppingTime (r + 2 ^ d * q) ∧
          coeffStoppingTime (r + 2 ^ d * q) ≤ d + 230 := by
  intro qLen
  induction qLen with
  | zero =>
    intro qLo curQ _ _ q h1 h2; omega
  | succ qLen ih =>
    intro qLo curQ hcurQ hcheck q h1 h2
    unfold checkLeafQsBal at hcheck
    cases hst : stepBal 115 bal curQ with
    | false => simp [hst] at hcheck
    | true =>
      simp only [hst] at hcheck
      rcases eq_or_lt_of_le h1 with hEq | hgt
      · subst hEq
        have hinv : BalInv (r + 2 ^ d * qLo) d bal curQ := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hcurQ, hp3]
            change compIter d r + 3 ^ compOddCount d r * qLo = (compStep^[d]) (r + 2 ^ d * qLo)
            exact (compIter_add_pow_two d r qLo).symm
          · rwa [compOddCount_add_pow_two]
          · rwa [compOddCount_add_pow_two]
        have hs := stepBal_sound 115 hinv hst
        exact ⟨hs.1, by omega⟩
      · have hcurQ' : Nat.add curQ p3 = compIter d r + p3 * (qLo + 1) := by
          change curQ + p3 = compIter d r + p3 * (qLo + 1)
          rw [hcurQ]; ring
        exact ih (qLo + 1) (Nat.add curQ p3) hcurQ' hcheck q (by omega) (by omega)

private theorem checkTreeBal_sound (qLo qLen remDepth : ℕ) :
    ∀ (d r bal cur p3 : ℕ),
      r < 2 ^ d →
      cur = compIter d r →
      p3 = 3 ^ compOddCount d r →
      306 * d ≤ 485 * compOddCount d r →
      bal = 485 * compOddCount d r - 306 * d →
      checkTreeBal qLo qLen remDepth bal cur p3 = true →
      ∀ n : ℕ, n % 2 ^ d = r → qLo ≤ n / 2 ^ (d + remDepth) →
        n / 2 ^ (d + remDepth) < qLo + qLen →
        HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ d + remDepth + 230 := by
  induction remDepth with
  | zero =>
    intro d r bal cur p3 hr hcur hp3 hle hbal hcheck n hmod hq1 hq2
    unfold checkTreeBal at hcheck
    simp only [Nat.add_zero] at hq1 hq2 ⊢
    have hn_eq : n = r + 2 ^ d * (n / 2 ^ d) := by
      rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
    have hcurQ : Nat.add cur (Nat.mul p3 qLo) = compIter d r + p3 * qLo := by
      rw [hcur]; rfl
    have hs := checkLeafQsBal_sound d r bal p3 hp3 hle hbal qLen qLo
      (Nat.add cur (Nat.mul p3 qLo)) hcurQ hcheck (n / 2 ^ d) hq1 hq2
    rwa [← hn_eq] at hs
  | succ rem ih =>
    intro d r bal cur p3 hr hcur hp3 hle hbal hcheck n hmod hq1 hq2
    unfold checkTreeBal at hcheck
    have hpow_eq : d + (rem + 1) = (d + 1) + rem := by omega
    rw [hpow_eq] at hq1 hq2 ⊢
    -- Extract the two branches from `hcheck`:
    set b0 :=
      match Nat.mod cur 2 with
      | 0 =>
          match Nat.ble 306 bal with
          | false => true
          | true => checkTreeBal qLo qLen rem (Nat.sub bal 306) (Nat.div cur 2) p3
      | _ => checkTreeBal qLo qLen rem (Nat.add bal 179)
          (Nat.div (Nat.add (Nat.mul 3 cur) 1) 2) (Nat.mul 3 p3)
    have hb0_true : b0 = true := by
      cases hb : b0 with
      | false => simp [hb] at hcheck
      | true => rfl
    simp only [hb0_true] at hcheck
    -- Split on bit `d` of `n`:
    by_cases hbit : (n / 2 ^ d) % 2 = 0
    · -- Bit `d` is `0`: `n % 2^(d + 1) = r`.
      have hmod' : n % 2 ^ (d + 1) = r := by
        set q := n / 2 ^ d
        set m := q / 2
        have hdiv : n = r + 2 ^ d * q := by rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
        have hq : q = 2 * m := by have := Nat.div_add_mod q 2; omega
        have hrew : n = r + 2 ^ (d + 1) * m := by rw [hdiv, hq, pow_succ]; ring
        rw [hrew, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (lt_trans hr (by rw [pow_succ]; omega))]
      have hr' : r < 2 ^ (d + 1) := lt_trans hr (by rw [pow_succ]; omega)
      have hinv_r : BalInv r d bal cur := ⟨hcur, hle, hbal⟩
      dsimp only [b0] at hb0_true
      cases hm : Nat.mod cur 2 with
      | zero =>
        simp only [hm] at hb0_true
        cases hble : Nat.ble 306 bal with
        | false =>
          have hs := balInv_even_stop hinv_r hm hble
          have hpow : 3 ^ compOddCount (d + 1) n < 2 ^ (d + 1) := by
            have hodd_eq : compOddCount (d + 1) n = compOddCount (d + 1) r := by
              rw [← compOddCount_mod (d + 1) n, hmod']
            rw [hodd_eq]
            have hev_it : compIter d r % 2 = 0 := hcur ▸ hm
            have hodd_r : compOddCount (d + 1) r = compOddCount d r := by
              rw [compOddCount_succ_right_gk, ite_eq_left hev_it, add_zero]
            have hlt_bal : bal < 306 := by
              by_contra hge
              have ht := Nat.ble_eq.mpr (show 306 ≤ bal by omega)
              rw [hble] at ht; exact Bool.noConfusion ht
            exact pow_three_lt_pow_two_of_485_lt_306 (by omega) (by rw [hodd_r]; omega)
          exact ⟨⟨d + 1, by omega, hpow⟩, le_trans (coeffStoppingTime_le (by omega) hpow) (by omega)⟩
        | true =>
          simp only [hble] at hb0_true
          have hinv' := balInv_even_cont hinv_r hm hble
          have hp3' : p3 = 3 ^ compOddCount (d + 1) r := by
            have hev_it : compIter d r % 2 = 0 := hcur ▸ hm
            rw [compOddCount_succ_right_gk, ite_eq_left hev_it, add_zero, hp3]
          exact ih (d + 1) r (Nat.sub bal 306) (Nat.div cur 2) p3 hr' hinv'.1 hp3'
            hinv'.2.1 hinv'.2.2 hb0_true n hmod' hq1 hq2
      | succ m0 =>
        simp only [hm] at hb0_true
        have hne_cur : Nat.mod cur 2 ≠ 0 := by rw [hm]; exact Nat.succ_ne_zero m0
        have hinv' := balInv_odd_cont hinv_r hne_cur
        have hp3' : Nat.mul 3 p3 = 3 ^ compOddCount (d + 1) r := by
          have hne_it : compIter d r % 2 ≠ 0 := by rw [← hcur]; exact hne_cur
          rw [compOddCount_succ_right_gk, ite_eq_right hne_it, pow_succ', hp3]; rfl
        exact ih (d + 1) r (Nat.add bal 179) (Nat.div (Nat.add (Nat.mul 3 cur) 1) 2)
          (Nat.mul 3 p3) hr' hinv'.1 hp3' hinv'.2.1 hinv'.2.2 hb0_true n hmod' hq1 hq2
    · -- Bit `d` is `1`: `n % 2^(d + 1) = r + 2^d`.
      have hbit1 : (n / 2 ^ d) % 2 = 1 := by omega
      set r1 : ℕ := r + 2 ^ d
      have hr1' : r1 < 2 ^ (d + 1) := by dsimp only [r1]; rw [pow_succ]; omega
      have hmod' : n % 2 ^ (d + 1) = r1 := by
        set q := n / 2 ^ d
        set m := q / 2
        have hdiv : n = r + 2 ^ d * q := by rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
        have hq : q = 2 * m + 1 := by have := Nat.div_add_mod q 2; omega
        have hrew : n = r1 + 2 ^ (d + 1) * m := by dsimp only [r1]; rw [hdiv, hq, pow_succ]; ring
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1']
      have hcur1 : Nat.add cur p3 = compIter d r1 := by
        change cur + p3 = (compStep^[d]) (r + 2 ^ d)
        rw [hcur, hp3]
        have h1 := compIter_add_pow_two d r 1
        simpa [compIter] using h1.symm
      have hodd_r1 : compOddCount d r1 = compOddCount d r := by
        dsimp only [r1]
        simpa using compOddCount_add_pow_two d r 1
      have hp3_r1 : p3 = 3 ^ compOddCount d r1 := by rw [hodd_r1, hp3]
      have hinv_r1 : BalInv r1 d bal (Nat.add cur p3) :=
        ⟨hcur1, by rwa [hodd_r1], by rwa [hodd_r1]⟩
      cases hm : Nat.mod (Nat.add cur p3) 2 with
      | zero =>
        simp only [hm] at hcheck
        cases hble : Nat.ble 306 bal with
        | false =>
          have hpow : 3 ^ compOddCount (d + 1) n < 2 ^ (d + 1) := by
            have hodd_eq : compOddCount (d + 1) n = compOddCount (d + 1) r1 := by
              rw [← compOddCount_mod (d + 1) n, hmod']
            rw [hodd_eq]
            have hev_it : compIter d r1 % 2 = 0 := hcur1 ▸ hm
            have hodd_r1' : compOddCount (d + 1) r1 = compOddCount d r1 := by
              rw [compOddCount_succ_right_gk, ite_eq_left hev_it, add_zero]
            have hlt_bal : bal < 306 := by
              by_contra hge
              have ht := Nat.ble_eq.mpr (show 306 ≤ bal by omega)
              rw [hble] at ht; exact Bool.noConfusion ht
            exact pow_three_lt_pow_two_of_485_lt_306 (by omega)
              (by rw [hodd_r1', hodd_r1]; omega)
          exact ⟨⟨d + 1, by omega, hpow⟩, le_trans (coeffStoppingTime_le (by omega) hpow) (by omega)⟩
        | true =>
          simp only [hble] at hcheck
          have hinv' := balInv_even_cont hinv_r1 hm hble
          have hp3' : p3 = 3 ^ compOddCount (d + 1) r1 := by
            have hev_it : compIter d r1 % 2 = 0 := hcur1 ▸ hm
            rw [compOddCount_succ_right_gk, ite_eq_left hev_it, add_zero, hp3_r1]
          exact ih (d + 1) r1 (Nat.sub bal 306) (Nat.div (Nat.add cur p3) 2) p3 hr1' hinv'.1 hp3'
            hinv'.2.1 hinv'.2.2 hcheck n hmod' hq1 hq2
      | succ m0 =>
        simp only [hm] at hcheck
        have hne_cur1 : Nat.mod (Nat.add cur p3) 2 ≠ 0 := by rw [hm]; exact Nat.succ_ne_zero m0
        have hinv' := balInv_odd_cont hinv_r1 hne_cur1
        have hp3' : Nat.mul 3 p3 = 3 ^ compOddCount (d + 1) r1 := by
          have hne_it : compIter d r1 % 2 ≠ 0 := by rw [← hcur1]; exact hne_cur1
          rw [compOddCount_succ_right_gk, ite_eq_right hne_it, pow_succ', hp3_r1]; rfl
        exact ih (d + 1) r1 (Nat.add bal 179)
          (Nat.div (Nat.add (Nat.mul 3 (Nat.add cur p3)) 1) 2)
          (Nat.mul 3 p3) hr1' hinv'.1 hp3' hinv'.2.1 hinv'.2.2 hcheck n hmod' hq1 hq2

-- Nine pure-kernel `rfl` chunks certifying `coeffStoppingTime n ≤ 246` for EVERY odd
-- `n ∈ [65536, 1179647]` (`q = n / 65536 ∈ [1, 17]`) under default compiler limits!
private theorem check_bal_q1_2 : checkTreeBal 1 2 15 179 2 3 = true := rfl
private theorem check_bal_q3_4 : checkTreeBal 3 2 15 179 2 3 = true := rfl
private theorem check_bal_q5_6 : checkTreeBal 5 2 15 179 2 3 = true := rfl
private theorem check_bal_q7_8 : checkTreeBal 7 2 15 179 2 3 = true := rfl
private theorem check_bal_q9_10 : checkTreeBal 9 2 15 179 2 3 = true := rfl
private theorem check_bal_q11_12 : checkTreeBal 11 2 15 179 2 3 = true := rfl
private theorem check_bal_q13_14 : checkTreeBal 13 2 15 179 2 3 = true := rfl
private theorem check_bal_q15_16 : checkTreeBal 15 2 15 179 2 3 = true := rfl
private theorem check_bal_q17 : checkTreeBal 17 1 15 179 2 3 = true := rfl

private theorem coeffStop_le_246_of_chunk {qLo qLen n : ℕ}
    (hcheck : checkTreeBal qLo qLen 15 179 2 3 = true)
    (hodd : n % 2 = 1) (hq1 : qLo ≤ n / 65536) (hq2 : n / 65536 < qLo + qLen) :
    HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ 246 := by
  have hs := checkTreeBal_sound qLo qLen 15 1 1 179 2 3
    (by decide) (by rfl) (by rfl) (by decide) (by decide) hcheck n
    (by simpa using hodd) (by simpa using hq1) (by simpa using hq2)
  exact ⟨hs.1, by omega⟩

/-- **Pure-Kernel Verification of `σ(n) = σ_c(n)` for ALL `2 ≤ n ≤ 1,179,647`** (`11.8×` jump
past `100,000`, matching Eliahou's `18 * 2^16 = 1,179,648` cutoff via pure-kernel `rfl`!):
for EVERY `n` with `2 ≤ n ≤ 1,179,647`,
`HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_coeffStoppingTime_le_1179647 (n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 1179647) :
    HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
      stoppingTime n = coeffStoppingTime n := by
  by_cases hle100k : n ≤ 100000
  · exact stoppingTime_eq_coeffStoppingTime_le_100000 n hn2 hle100k
  · by_cases heven : n % 2 = 0
    · rcases stoppingTime_eq_one_of_even hn2 heven with ⟨hfin, hc, hst, hcst⟩
      exact ⟨hfin, hc, by rw [hst, hcst]⟩
    · have hodd : n % 2 = 1 := by omega
      have hq_lo : 1 ≤ n / 65536 := by omega
      have hq_hi : n / 65536 < 18 := by omega
      have hcoeff : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ 246 := by
        by_cases h1 : n / 65536 < 3
        · exact coeffStop_le_246_of_chunk check_bal_q1_2 hodd (by omega) (by omega)
        · by_cases h2 : n / 65536 < 5
          · exact coeffStop_le_246_of_chunk check_bal_q3_4 hodd (by omega) (by omega)
          · by_cases h3 : n / 65536 < 7
            · exact coeffStop_le_246_of_chunk check_bal_q5_6 hodd (by omega) (by omega)
            · by_cases h4 : n / 65536 < 9
              · exact coeffStop_le_246_of_chunk check_bal_q7_8 hodd (by omega) (by omega)
              · by_cases h5 : n / 65536 < 11
                · exact coeffStop_le_246_of_chunk check_bal_q9_10 hodd (by omega) (by omega)
                · by_cases h6 : n / 65536 < 13
                  · exact coeffStop_le_246_of_chunk check_bal_q11_12 hodd (by omega) (by omega)
                  · by_cases h7 : n / 65536 < 15
                    · exact coeffStop_le_246_of_chunk check_bal_q13_14 hodd (by omega) (by omega)
                    · by_cases h8 : n / 65536 < 17
                      · exact coeffStop_le_246_of_chunk check_bal_q15_16 hodd (by omega) (by omega)
                      · exact coeffStop_le_246_of_chunk check_bal_q17 hodd (by omega) (by omega)
      have heq := stoppingTime_eq_of_coeffStoppingTime_le_1538 hn2 hcoeff.1 (by omega)
      exact ⟨heq.1, hcoeff.1, heq.2⟩

/-! ### Exact Farey-Neighbor Cutoff Jump to `K_garner = 5,754` (`(4701/2966, 1054/665)`) -/

private theorem log2_1054_lt_log3_665_gk :
    (1054 : ℝ) * Real.log 2 < (665 : ℝ) * Real.log 3 :=
  mul_log2_lt_mul_log3_of_nat (by decide) (Nat.le_of_ble_eq_true rfl)

private theorem log2_5754_lt_log3_3631_gk :
    (5754 : ℝ) * Real.log 2 < (3631 : ℝ) * Real.log 3 :=
  mul_log2_lt_mul_log3_of_nat (by decide) (Nat.le_of_ble_eq_true rfl)

private theorem log2_4701_sub_log3_2966_gt :
    (84762 : ℝ) / 100000000 < (4701 : ℝ) * Real.log 2 - (2966 : ℝ) * Real.log 3 := by
  have h := mul_log2_sub_mul_log3_gt_of_nat
    (p := 4701) (q := 2966) (c := 84762000000000000000000000000000000000000000000)
    (by decide) (Nat.le_of_ble_eq_true rfl)
  have hrew : ((84762000000000000000000000000000000000000000000 : ℕ) : ℝ) / ((10 : ℝ) ^ 50) =
      (84762 : ℝ) / 100000000 := by norm_num
  rwa [hrew] at h

/-- **Exact Farey-Neighbor Gap Bound for ALL `1 ≤ m ≤ 3,630`**:
using the adjacent Farey neighbors `4701 / 2966 > log₂ 3 > 1054 / 665`
(`4701 * 665 - 1054 * 2966 = 1`, mediant `5755 / 3631`), every `(m, k)` with
`1 ≤ m ≤ 3630` and `3^m < 2^k` satisfies
`(84762 / 100000000) * m < 2966 * (k * log 2 - m * log 3)`. -/
theorem farey_gap_le_3630 {m k : ℕ} (hm1 : 1 ≤ m) (hm3630 : m ≤ 3630) (hpow : 3 ^ m < 2 ^ k) :
    ((84762 : ℝ) / 100000000) * (m : ℝ) <
      (2966 : ℝ) * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
  have hlog_pos : 0 < (k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : 1054 * m < 665 * k := by
    have hA : (m : ℝ) * ((1054 : ℝ) * Real.log 2) < (m : ℝ) * ((665 : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left log2_1054_lt_log3_665_gk hm_pos
    have hB : (665 : ℝ) * ((m : ℝ) * Real.log 3) < (665 : ℝ) * ((k : ℝ) * Real.log 2) := by
      linarith only [hlog_pos]
    have h1 : (1054 : ℝ) * (m : ℝ) * Real.log 2 < (665 : ℝ) * (k : ℝ) * Real.log 2 := by
      linarith only [hA, hB]
    have h2 : (1054 : ℝ) * (m : ℝ) < (665 : ℝ) * (k : ℝ) := lt_of_mul_lt_mul_right h1 hlog2_pos.le
    have h3 : ((1054 * m : ℕ) : ℝ) < ((665 * k : ℕ) : ℝ) := by push_cast; exact h2
    exact Nat.cast_lt.mp h3
  have hupper : 4701 * m ≤ 2966 * k := by
    by_contra hlt
    push Not at hlt
    -- Farey determinant identity: `m = 665 * (4701*m - 2966*k) + 2966 * (665*k - 1054*m) ≥ 3631`.
    omega
  have hupperR : (4701 : ℝ) * (m : ℝ) ≤ (2966 : ℝ) * (k : ℝ) := by exact_mod_cast hupper
  have h2966 : (m : ℝ) * ((4701 : ℝ) * Real.log 2 - (2966 : ℝ) * Real.log 3) ≤
      (2966 : ℝ) * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
    nlinarith only [hupperR, hlog2_pos]
  have hgt : (m : ℝ) * ((84762 : ℝ) / 100000000) <
      (m : ℝ) * ((4701 : ℝ) * Real.log 2 - (2966 : ℝ) * Real.log 3) :=
    mul_lt_mul_of_pos_left log2_4701_sub_log3_2966_gt hm_pos
  linarith only [hgt, h2966]

/-- Whenever `k ≤ 5754` and `3^m < 2^k`, we automatically have `m ≤ 3630`. -/
theorem compOddCount_le_3630_of_pow_lt_5754 {m k : ℕ} (hk : k ≤ 5754) (hpow : 3 ^ m < 2 ^ k) :
    m ≤ 3630 := by
  by_contra hge
  push Not at hge
  have hlog : (m : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 := by
    have := real_log_sub_pos_of_pow_lt hpow
    linarith only [this]
  have hm3631 : (3631 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3631 ≤ m)
  have hk5754 : (k : ℝ) ≤ (5754 : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3631 : (3631 : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_right hm3631 hlog3_pos.le
  have h5754 : (k : ℝ) * Real.log 2 ≤ (5754 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hk5754 hlog2_pos.le
  linarith only [hlog, h3631, h5754, log2_5754_lt_log3_3631_gk]

/-- **Unconditional Infinite-Family Garner Theorem (`m ≤ 3,630`)**:
for EVERY `n ≥ 2` (to infinity!) with `hc : HasFiniteCoeffStoppingTime n` and
`compOddCount (coeffStoppingTime n) n ≤ 3630`,
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem garner_stoppingTime_eq_of_compOddCount_le_3630 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hm : compOddCount (coeffStoppingTime n) n ≤ 3630) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  by_cases hle : n ≤ 1179647
  · rcases stoppingTime_eq_coeffStoppingTime_le_1179647 n hn hle with ⟨hfin, _, heq⟩
    exact ⟨hfin, heq⟩
  · have hn_ge : 1179648 ≤ n := by omega
    by_cases heven : n % 2 = 0
    · rcases stoppingTime_eq_one_of_even hn heven with ⟨hfin, _, hst, hcst⟩
      exact ⟨hfin, by rw [hst, hcst]⟩
    · have hodd : n % 2 = 1 := by omega
      rw [stoppingTime_eq_coeffStoppingTime_iff hc]
      set k := coeffStoppingTime n
      set m := compOddCount k n
      have hk1 : 1 ≤ k := coeffStoppingTime_pos hc
      have hm1 : 1 ≤ m := compOddCount_pos_of_odd hk1 hodd
      have hpow : 3 ^ m < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      have hgap := farey_gap_le_3630 hm1 hm hpow
      have hlog_div := real_log_sub_le_div_of_pow_lt hpow
      have hdiff_lb : (3 : ℝ) ^ m * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) ≤
          ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_div h3m_pos.le
        rw [mul_div_cancel₀ _ h3m_pos.ne'] at hmul
        exact hmul
      have hconst_le : (3 : ℝ) * (compConst k n : ℝ) ≤ (m : ℝ) * (3 : ℝ) ^ m := by
        exact_mod_cast three_mul_compConst_le_of_coeffStoppingTime hc
      have hn_R : (1179648 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hgap_pos : 0 < (k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 :=
        real_log_sub_pos_of_pow_lt hpow
      have h1 : (m : ℝ) < 3 * (n : ℝ) * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
        have hnum : (2966 : ℝ) ≤ 3 * (n : ℝ) * ((84762 : ℝ) / 100000000) := by
          linarith only [hn_R]
        nlinarith only [hgap, hnum, hgap_pos]
      have h2 : (m : ℝ) * (3 : ℝ) ^ m <
          3 * (n : ℝ) * ((3 : ℝ) ^ m * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) := by
        have hmul := mul_lt_mul_of_pos_right h1 h3m_pos
        linarith only [hmul]
      have h3 : 3 * (n : ℝ) * ((3 : ℝ) ^ m * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤
          3 * (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff_lb (by positivity)
      have hstrict : (compConst k n : ℝ) < (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
        linarith only [hconst_le, h2, h3]
      have hcast : ((n * (2 ^ k - 3 ^ m) : ℕ) : ℝ) = (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
        push_cast; rfl
      rw [← hcast] at hstrict
      exact Nat.cast_lt.mp hstrict

/-- **Unconditional Infinite-Family Garner Theorem (`K_garner = 5,754`)**:
`3.74×` past `1,538`, hitting the exact sharp threshold before the `5755 / 3631` semi-convergent
(ZERO Barina, ZERO PNT, ZERO Baker): for EVERY integer `n ≥ 2` (to infinity!) with
`coeffStoppingTime n ≤ 5754`,
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem garner_stoppingTime_eq_of_le_5754 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n) (hle : coeffStoppingTime n ≤ 5754) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n :=
  garner_stoppingTime_eq_of_compOddCount_le_3630 hn hc
    (compOddCount_le_3630_of_pow_lt_5754 hle (pow_three_lt_pow_two_coeffStoppingTime hc))

/-- Immediate specialization to `K_garner = 1,538`. -/
theorem garner_stoppingTime_eq_of_le_1538 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n) (hle : coeffStoppingTime n ≤ 1538) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n :=
  garner_stoppingTime_eq_of_le_5754 hn hc (by omega)

/-! ### Exact-Entropy Power-Saving Density `1` for `σ(n) = σ_c(n)` (`ε = 0`) -/

/-- Helper: `(8 * Nat.log 2 X : ℝ) ^ 15 ≤ C * X^(binEntropy2 (Real.log 2 / Real.log 3))`. -/
private theorem log_pow15_le_rpow_binEntropy2 :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((8 * Nat.log 2 X) ^ 15 : ℝ) ≤ C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_gt : (1 / 2 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) := by
    have := delta_one_bracket.2.1
    linarith only [this]
  -- Use `u^15 ≤ 15^15 * exp u` at `u = (1 / 30) * log X`:
  set A : ℝ := (8 / Real.log 2) ^ 15 * (450 : ℝ) ^ 15
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hnatlog_le : (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at h3
  have hstep : (Real.log (X : ℝ) / 450) ≤ Real.exp (Real.log (X : ℝ) / 450) := by
    linarith only [Real.add_one_le_exp (Real.log (X : ℝ) / 450)]
  have hpow : (Real.log (X : ℝ) / 450) ^ 15 ≤ (Real.exp (Real.log (X : ℝ) / 450)) ^ 15 :=
    pow_le_pow_left₀ (by positivity) hstep 15
  have hexp15 : (Real.exp (Real.log (X : ℝ) / 450)) ^ 15 ≤ (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
    rw [← Real.exp_nat_mul]
    have harg : ((15 : ℕ) : ℝ) * (Real.log (X : ℝ) / 450) = (1 / 30 : ℝ) * Real.log (X : ℝ) := by
      ring
    rw [harg, mul_comm (1 / 30 : ℝ), ← Real.rpow_def_of_pos hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hH_gt])
  have hlogX_pow : (Real.log (X : ℝ)) ^ 15 ≤ (450 : ℝ) ^ 15 * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
    rw [div_pow] at hpow
    have h1 : (Real.log (X : ℝ)) ^ 15 ≤ (450 : ℝ) ^ 15 * (Real.exp (Real.log (X : ℝ) / 450)) ^ 15 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (450 : ℝ) ^ 15)).mp hpow
      linarith only [this]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp15 (by positivity))
  calc ((8 * Nat.log 2 X) ^ 15 : ℝ)
      = (8 * (Nat.log 2 X : ℝ)) ^ 15 := rfl
    _ ≤ (8 * (Real.log (X : ℝ) / Real.log 2)) ^ 15 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnatlog_le (by norm_num)) 15
    _ = (8 / Real.log 2) ^ 15 * (Real.log (X : ℝ)) ^ 15 := by ring
    _ ≤ (8 / Real.log 2) ^ 15 * ((450 : ℝ) ^ 15 * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3))) :=
        mul_le_mul_of_nonneg_left hlogX_pow (by positivity)
    _ = A * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by dsimp only [A]; ring

/-- **Sharp Exact-Entropy Power-Saving Density `1` for Stopping-Time Equality (`ε = 0`!)**:
combining `dyadic_terras_coeff_survival_le` with `RhinLog23` (`stoppingTime_eq_of_coeffStoppingTime_poly_le`),
proves that for ALL `X ≥ 2`,
`#{n ∈ Icc 2 X | ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n)} ≤ C * X^(binEntropy2 (Real.log 2 / Real.log 3))`
with ZERO `+ ε` slack! -/
theorem garner_eq_exact_entropy_power_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := dyadic_terras_coeff_survival_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := log_pow15_le_rpow_binEntropy2
  refine ⟨C₁ + C₂, by linarith only [hC₁_pos, hC₂_pos], fun X hX => ?_⟩
  set L : ℕ := Nat.log 2 X
  set B : ℕ := (8 * L) ^ 15
  have hsub :
      (Finset.Icc 2 X).filter
          (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n)) ⊆
      ((Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B)) ∪
      ((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ L))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    rw [Finset.mem_union]
    by_cases hnB : n ≤ B
    · left; exact Finset.mem_filter.mpr ⟨hnI, hnB⟩
    · right
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      rintro ⟨hc, hleL⟩
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hB_lt_n : B < n := Nat.lt_of_not_ge hnB
      have hpoly : (coeffStoppingTime n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143) := by
        have h1 : (coeffStoppingTime n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hleL
        have h8L_pow : ((8 * L : ℝ) ^ (15 : ℕ)) ≤ (n : ℝ) := by
          have : ((8 * L) ^ 15 : ℕ) ≤ n := le_of_lt hB_lt_n
          exact_mod_cast this
        have h8L_le : (8 * (L : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 15) := by
          have hr := Real.rpow_le_rpow (by positivity) h8L_pow (by norm_num : (0 : ℝ) ≤ 1 / 15)
          rw [← Real.rpow_natCast (8 * (L : ℝ)) 15, ← Real.rpow_mul (by positivity),
            show ((15 : ℕ) : ℝ) * (1 / 15 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
          exact hr
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hexp : (n : ℝ) ^ ((1 : ℝ) / 15) ≤ (n : ℝ) ^ ((10 : ℝ) / 143) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        linarith only [h1, h8L_le, hexp]
      exact hbad (stoppingTime_eq_of_coeffStoppingTime_poly_le hn2 hc hpoly)
  have hcard_union :
      ((Finset.Icc 2 X).filter
          (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n))).card ≤
      ((Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B)).card +
      ((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ L))).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hB_card : ((Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B)).card ≤ B := by
    have hsubB : (Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B) ⊆ Finset.Icc 1 B := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnB⟩
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hnI).1; omega, hnB⟩
    have hle1 := Finset.card_le_card hsubB
    rw [Nat.card_Icc] at hle1
    omega
  have hB_R : (((Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B)).card : ℝ) ≤
      C₂ * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
    have h1 : (((Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B)).card : ℝ) ≤ ((8 * L) ^ 15 : ℝ) := by
      exact_mod_cast hB_card
    exact le_trans h1 (hC₂ X hX)
  have hcast :
      (((Finset.Icc 2 X).filter
          (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
      (((Finset.Icc 2 X).filter (fun n : ℕ => n ≤ B)).card : ℝ) +
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ L))).card : ℝ) := by
    exact_mod_cast hcard_union
  have hsurv := hC₁ X hX
  linarith only [hcast, hB_R, hsurv]

/-- **Power-Saving Density `1` for `σ(n) = σ_c(n)` at EVERY Exponent `δ ≤ 1 - H_2(log 2 / log 3)`**:
for EVERY `δ ≤ 1 - binEntropy2 (Real.log 2 / Real.log 3)`, there exists `C > 0` such that
for ALL `X ≥ 2`, `#{n ∈ [2, X] | stoppingTime n ≠ coeffStoppingTime n} ≤ C * X^(1 - δ)`. -/
theorem garner_eq_power_saving_density_one {δ : ℝ}
    (hδ : δ ≤ 1 - binEntropy2 (Real.log 2 / Real.log 3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n : ℕ => stoppingTime n ≠ coeffStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨C, hC_pos, hC⟩ := garner_eq_exact_entropy_power_saving
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => stoppingTime n ≠ coeffStoppingTime n) ⊆
      (Finset.Icc 2 X).filter
        (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hne⟩
    exact Finset.mem_filter.mpr ⟨hnI, fun h => hne h.2⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hexp : binEntropy2 (Real.log 2 / Real.log 3) ≤ 1 - δ := by linarith only [hδ]
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
    (le_trans (hC X hX)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hexp) hC_pos.le))

/-- Explicit certified rational power-saving density-1 milestones for `σ(n) = σ_c(n)`:
`≤ C * X^(94996 / 100000)` (`δ = 5004 / 100000`, strictly sharper than `19 / 20`) AND
`≤ C * X^(19 / 20)` (`δ = 1 / 20`). -/
theorem garner_eq_power_saving_milestones :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => stoppingTime n ≠ coeffStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((94996 : ℝ) / 100000)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => stoppingTime n ≠ coeffStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20)) := by
  have h1 := garner_eq_power_saving_density_one (δ := (5004 : ℝ) / 100000) delta_one_bracket.1.le
  have h2 := garner_eq_power_saving_density_one (δ := (1 : ℝ) / 20) delta_one_bracket.2.2.le
  refine ⟨?_, ?_⟩
  · simpa only [show (1 : ℝ) - (5004 : ℝ) / 100000 = (94996 : ℝ) / 100000 by norm_num] using h1
  · simpa only [show (1 : ℝ) - (1 : ℝ) / 20 = (19 : ℝ) / 20 by norm_num] using h2

/-- **Exact-Entropy Zero-`ε` Power-Saving Bound for Finite Real Stopping Time (`HasFiniteStoppingTime`)**:
`#{n ∈ [2, X] | ¬ HasFiniteStoppingTime n} ≤ C * X^(binEntropy2 (Real.log 2 / Real.log 3))`. -/
theorem hasFiniteStoppingTime_exact_entropy_power_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ HasFiniteStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3)) := by
  obtain ⟨C, hC_pos, hC⟩ := garner_eq_exact_entropy_power_saving
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ HasFiniteStoppingTime n) ⊆
      (Finset.Icc 2 X).filter
        (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
    exact Finset.mem_filter.mpr ⟨hnI, fun h => hnot h.1⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hC X hX)

end UnconditionalGarnerAndDensityOne

/-!
## §4. Generalized `3x + d` & Contractive Matthews–Watts Korec Threshold + Master Theorem
-/

section MatthewsWattsKorecAndMaster

/-- **Exact Korec Critical Threshold for Any `d`-Branch Matthews–Watts Map `M`**:
`θ_crit(M) = (1 / d) * ∑_{i : Fin d} log(|m_i|) / log(d)`.
Strictly less than `1` if and only if `M` is contractive (`∏ |m_i| < d^d`). -/
noncomputable def mwKorecThreshold (M : MatthewsWattsMap) : ℝ :=
  (1 / (M.d : ℝ)) * ∑ i : Fin M.d, Real.log ((M.m i).natAbs : ℝ) / Real.log (M.d : ℝ)

theorem mwKorecThreshold_eq_log_prod_div (M : MatthewsWattsMap) :
    mwKorecThreshold M =
      Real.log (∏ i : Fin M.d, ((M.m i).natAbs : ℝ)) / ((M.d : ℝ) * Real.log (M.d : ℝ)) := by
  have hd_gt1 : (1 : ℝ) < (M.d : ℝ) := by exact_mod_cast (show 1 < M.d by have := M.hd; omega)
  have hlogd_pos : 0 < Real.log (M.d : ℝ) := Real.log_pos hd_gt1
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin M.d)), ((M.m i).natAbs : ℝ) ≠ 0 := by
    intro i _
    exact ne_of_gt (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i)))
  unfold mwKorecThreshold
  rw [← Finset.sum_div, ← Real.log_prod hne]
  field_simp [hd_pos.ne', hlogd_pos.ne']

theorem mwKorecThreshold_nonneg (M : MatthewsWattsMap) : 0 ≤ mwKorecThreshold M := by
  have hd_gt1 : (1 : ℝ) < (M.d : ℝ) := by exact_mod_cast (show 1 < M.d by have := M.hd; omega)
  have hlogd_pos : 0 < Real.log (M.d : ℝ) := Real.log_pos hd_gt1
  unfold mwKorecThreshold
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine div_nonneg (Real.log_nonneg ?_) hlogd_pos.le
  exact_mod_cast Int.natAbs_pos.mpr (M.hm_ne i)

/-- Exact contraction equivalence: `mwKorecThreshold M < 1 ↔ M.IsContractive`. -/
theorem mwKorecThreshold_lt_one_iff (M : MatthewsWattsMap) :
    mwKorecThreshold M < 1 ↔ M.IsContractive := by
  have hd_gt1 : (1 : ℝ) < (M.d : ℝ) := by exact_mod_cast (show 1 < M.d by have := M.hd; omega)
  have hlogd_pos : 0 < Real.log (M.d : ℝ) := Real.log_pos hd_gt1
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hprod_pos : 0 < ∏ i : Fin M.d, ((M.m i).natAbs : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i))
  rw [mwKorecThreshold_eq_log_prod_div, div_lt_one (mul_pos hd_pos hlogd_pos)]
  have hlog_pow : (M.d : ℝ) * Real.log (M.d : ℝ) = Real.log ((M.d : ℝ) ^ M.d) := by
    rw [Real.log_pow]
  rw [hlog_pow, Real.log_lt_log_iff hprod_pos (pow_pos hd_pos M.d)]
  unfold MatthewsWattsMap.IsContractive
  have hcast : ((∏ i : Fin M.d, (M.m i).natAbs : ℕ) : ℝ) < ((M.d ^ M.d : ℕ) : ℝ) ↔
      ∏ i : Fin M.d, (M.m i).natAbs < M.d ^ M.d := Nat.cast_lt
  simpa only [Nat.cast_prod, Nat.cast_pow] using hcast

/-- Helper: finite integer absolute-value product identity. -/
private theorem natAbs_prod_gk {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∏ a ∈ s, f a).natAbs = ∏ a ∈ s, (f a).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private theorem natAbs_sum_le_gk {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem geom_sum_mul_sub_one_nat (d k : ℕ) (hd : 1 ≤ d) :
    (d - 1) * ∑ j ∈ Finset.range k, d ^ j = d ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have hmul : (d - 1) * d ^ k = d ^ (k + 1) - d ^ k := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [hmul]
    have hle : d ^ k ≤ d ^ (k + 1) := by
      rw [pow_succ']; exact Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **Universal 3-Line Matthews–Watts Additive Constant Bound**:
generalizing `compConst k n < 3^s * 2^k` to EVERY Matthews–Watts map `M`:
`(M.d - 1) * (mwConst M w).natAbs ≤ M.maxAbsR * (mwProd M w).natAbs * (M.d ^ k - 1)`. -/
theorem mwConst_natAbs_mul_le (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) :
    (M.d - 1) * (mwConst M w).natAbs ≤ M.maxAbsR * (mwProd M w).natAbs * (M.d ^ k - 1) := by
  have hd1 : 1 ≤ M.d := by have := M.hd; omega
  have hsum_le : (mwConst M w).natAbs ≤
      M.maxAbsR * (mwProd M w).natAbs * ∑ j ∈ Finset.range k, M.d ^ j := by
    unfold mwConst
    rw [Int.natAbs_neg]
    calc (∑ j : Fin k, M.r (w j) * (M.d : ℤ) ^ j.val *
            ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)).natAbs
        ≤ ∑ j : Fin k, (M.r (w j) * (M.d : ℤ) ^ j.val *
            ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)).natAbs :=
          natAbs_sum_le_gk _ _
      _ ≤ ∑ j : Fin k, M.maxAbsR * (mwProd M w).natAbs * M.d ^ j.val := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, natAbs_prod_gk]
          have hr_le : (M.r (w j)).natAbs ≤ M.maxAbsR := M.natAbs_r_le_maxAbsR (w j)
          have hprod_le :
              (∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), (M.m (w l)).natAbs) ≤
              (mwProd M w).natAbs := by
            rw [mwProd_natAbs]
            exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              fun l _ _ => Int.natAbs_pos.mpr (M.hm_ne (w l))
          calc (M.r (w j)).natAbs * M.d ^ j.val *
                (∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), (M.m (w l)).natAbs)
              ≤ M.maxAbsR * M.d ^ j.val * (mwProd M w).natAbs := by
                have h1 := Nat.mul_le_mul_right (M.d ^ j.val) hr_le
                exact Nat.mul_le_mul h1 hprod_le
            _ = M.maxAbsR * (mwProd M w).natAbs * M.d ^ j.val := by ring
      _ = M.maxAbsR * (mwProd M w).natAbs * ∑ j : Fin k, M.d ^ j.val := by
          rw [← Finset.mul_sum]
      _ = M.maxAbsR * (mwProd M w).natAbs * ∑ j ∈ Finset.range k, M.d ^ j := by
          rw [Fin.sum_univ_eq_sum_range (fun j => M.d ^ j) k]
  calc (M.d - 1) * (mwConst M w).natAbs
      ≤ (M.d - 1) * (M.maxAbsR * (mwProd M w).natAbs * ∑ j ∈ Finset.range k, M.d ^ j) :=
        Nat.mul_le_mul_left _ hsum_le
    _ = M.maxAbsR * (mwProd M w).natAbs * ((M.d - 1) * ∑ j ∈ Finset.range k, M.d ^ j) := by ring
    _ = M.maxAbsR * (mwProd M w).natAbs * (M.d ^ k - 1) := by
        rw [geom_sum_mul_sub_one_nat M.d k hd1]

/-- **Universal Matthews–Watts Iterate Upper Bound**:
for EVERY `M : MatthewsWattsMap`, `k : ℕ`, and `n : ℕ`,
`|(mwIter M k n : ℝ)| ≤ |mwProd M (mwWord M k n)| * (n / d^k + maxAbsR / (d - 1))`. -/
theorem mwIter_natAbs_le_mwProd_mul (M : MatthewsWattsMap) (k n : ℕ) :
    ((mwIter M k (n : ℤ)).natAbs : ℝ) ≤
      ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
        ((n : ℝ) / (M.d : ℝ) ^ k + (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1)) := by
  have hd_ge2 : (2 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
  have hd1_pos : (0 : ℝ) < (M.d : ℝ) - 1 := by linarith only [hd_ge2]
  have hdk_pos : (0 : ℝ) < (M.d : ℝ) ^ k := pow_pos M.d_real_pos k
  have haffR : (M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ) =
      (mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ) +
        (mwConst M (mwWord M k (n : ℤ)) : ℝ) := by
    exact_mod_cast mwIter_affine M k (n : ℤ)
  have htri : (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) ≤
      ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) +
        ((mwConst M (mwWord M k (n : ℤ))).natAbs : ℝ) := by
    have hlhs : |(M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ)| =
        (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) := by
      rw [abs_mul, abs_of_pos hdk_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hp : |(mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ)| =
        ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) := by
      rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg n)]
    have hc : |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| =
        ((mwConst M (mwWord M k (n : ℤ))).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← hlhs, haffR, ← hp, ← hc]
    exact abs_add_le _ _
  have hconst_le : ((mwConst M (mwWord M k (n : ℤ))).natAbs : ℝ) ≤
      ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
        ((M.maxAbsR : ℝ) / ((M.d : ℝ) - 1)) * (M.d : ℝ) ^ k := by
    have hnat := mwConst_natAbs_mul_le M (mwWord M k (n : ℤ))
    have h1 : ((M.d - 1 : ℕ) : ℝ) * ((mwConst M (mwWord M k (n : ℤ))).natAbs : ℝ) ≤
        (M.maxAbsR : ℝ) * ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
          ((M.d ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hd_sub : ((M.d - 1 : ℕ) : ℝ) = (M.d : ℝ) - 1 := by
      have h1d : 1 ≤ M.d := by have := M.hd; omega
      rw [Nat.cast_sub h1d, Nat.cast_one]
    have hdk_sub : ((M.d ^ k - 1 : ℕ) : ℝ) ≤ (M.d : ℝ) ^ k := by
      have : M.d ^ k - 1 ≤ M.d ^ k := Nat.sub_le _ _
      exact_mod_cast this
    rw [hd_sub] at h1
    have h2 : ((M.d : ℝ) - 1) * ((mwConst M (mwWord M k (n : ℤ))).natAbs : ℝ) ≤
        (M.maxAbsR : ℝ) * ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (M.d : ℝ) ^ k :=
      le_trans h1 (mul_le_mul_of_nonneg_left hdk_sub (by positivity))
    have h3 := (le_div_iff₀' hd1_pos).mpr h2
    calc ((mwConst M (mwWord M k (n : ℤ))).natAbs : ℝ)
        ≤ (M.maxAbsR : ℝ) * ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
            (M.d : ℝ) ^ k / ((M.d : ℝ) - 1) := h3
      _ = ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
            ((M.maxAbsR : ℝ) / ((M.d : ℝ) - 1)) * (M.d : ℝ) ^ k := by ring
  have hmul : (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) ≤
      (M.d : ℝ) ^ k * (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
        ((n : ℝ) / (M.d : ℝ) ^ k + (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1))) := by
    have hrhs :
        (M.d : ℝ) ^ k * (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
          ((n : ℝ) / (M.d : ℝ) ^ k + (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1))) =
        ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) +
          ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) *
            ((M.maxAbsR : ℝ) / ((M.d : ℝ) - 1)) * (M.d : ℝ) ^ k := by
      field_simp [hdk_pos.ne']
    linarith only [htri, hconst_le, hrhs]
  exact le_of_mul_le_mul_left hmul hdk_pos

/-- Elementary Chernoff tilt lemma via right derivative at `t = 0`:
if `∑ i : Fin d, a i < 0` (`d > 0`), then `∃ t > 0, (1 / d) * ∑ i, exp (t * a i) < 1`. -/
private theorem exists_pos_avg_exp_lt_one_gk {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ)
    (hneg : ∑ i : Fin d, a i < 0) :
    ∃ t : ℝ, 0 < t ∧ (1 / (d : ℝ)) * ∑ i : Fin d, Real.exp (t * a i) < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let g : ℝ → ℝ := fun t => (1 / (d : ℝ)) * ∑ i : Fin d, Real.exp (t * a i)
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    simp [hd_pos.ne']
  have hderiv : HasDerivAt g ((1 / (d : ℝ)) * ∑ i : Fin d, a i) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun t : ℝ => Real.exp (t * a i)) (a i) 0 := by
      intro i _
      have hlin : HasDerivAt (fun t : ℝ => t * a i) (a i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (a i)
      simpa using hlin.exp
    have hsum := HasDerivAt.fun_sum hterm
    exact hsum.const_mul (1 / (d : ℝ))
  have hslope := hderiv.tendsto_slope_zero_right
  have hd_neg : (1 / (d : ℝ)) * ∑ i : Fin d, a i < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hneg
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (g t - g 0) / t < 0 := by
    have h1 := hslope.eventually (gt_mem_nhds hd_neg)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht _
    have hsmul : t⁻¹ • (g (0 + t) - g 0) = (g t - g 0) / t := by
      rw [zero_add, smul_eq_mul, inv_mul_eq_div]
    rwa [← hsmul]
  have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ (g t - g 0) / t < 0 :=
    Filter.Eventually.and self_mem_nhdsWithin hev
  obtain ⟨t, ht0, hlt⟩ := hev2.exists
  refine ⟨t, ht0, ?_⟩
  have hsub : g t - g 0 < 0 := by
    have := (div_lt_iff₀ ht0).mp hlt
    linarith only [this]
  linarith only [hg0, hsub]

/-- **Universal Coprime Matthews–Watts Korec Power-Saving Descent Theorem**:
for EVERY coprime `d`-branch Matthews–Watts map `M` (`M.IsCoprime`) and EVERY real exponent
`θ > mwKorecThreshold M` (in particular, when `M.IsContractive`, every `θ ∈ (mwKorecThreshold M, 1]`),
there exist `δ > 0` and `C > 0` such that for ALL `X ≥ 2`,
`#{n ∈ [1, X] | ∀ k ≥ 1, n^θ ≤ |(mwIter M k n)|} ≤ C * X^(1 - δ)`. -/
theorem mw_korec_power_saving (M : MatthewsWattsMap) (hcop : M.IsCoprime) {θ : ℝ}
    (hθ : mwKorecThreshold M < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
            (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  have hd_ge2 : 2 ≤ M.d := M.hd
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hd_gt1 : (1 : ℝ) < (M.d : ℝ) := by exact_mod_cast (show 1 < M.d by omega)
  have hlogd_pos : 0 < Real.log (M.d : ℝ) := Real.log_pos hd_gt1
  have hth_nn : 0 ≤ mwKorecThreshold M := mwKorecThreshold_nonneg M
  set β : ℝ := (mwKorecThreshold M + θ) / 2
  have hβ_gt : mwKorecThreshold M < β := by dsimp only [β]; linarith only [hθ]
  have hβ_lt : β < θ := by dsimp only [β]; linarith only [hθ]
  have hβ_pos : 0 < β := lt_of_le_of_lt hth_nn hβ_gt
  set η : ℝ := θ - β
  have hη_pos : 0 < η := sub_pos.mpr hβ_lt
  -- Exponential tilt `a i = log |m_i| - β * log d` has negative sum:
  let a : Fin M.d → ℝ := fun i => Real.log ((M.m i).natAbs : ℝ) - β * Real.log (M.d : ℝ)
  have hsum_neg : ∑ i : Fin M.d, a i < 0 := by
    have hsum_eq : ∑ i : Fin M.d, a i =
        (M.d : ℝ) * Real.log (M.d : ℝ) * (mwKorecThreshold M - β) := by
      dsimp only [a]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlog_sum : ∑ i : Fin M.d, Real.log ((M.m i).natAbs : ℝ) =
          (M.d : ℝ) * Real.log (M.d : ℝ) * mwKorecThreshold M := by
        unfold mwKorecThreshold
        rw [← Finset.sum_div]
        field_simp [hd_pos.ne', hlogd_pos.ne']
      rw [hlog_sum]; ring
    rw [hsum_eq]
    exact mul_neg_of_pos_of_neg (mul_pos hd_pos hlogd_pos) (sub_neg.mpr hβ_gt)
  obtain ⟨t, ht_pos, hρ_lt1⟩ := exists_pos_avg_exp_lt_one_gk M.d_pos a hsum_neg
  set ρ : ℝ := (1 / (M.d : ℝ)) * ∑ i : Fin M.d, Real.exp (t * a i)
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    exact mul_pos (by positivity)
      (Finset.sum_pos (fun i _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, M.d_pos⟩⟩))
  -- Word Markov bound for every `j : ℕ`:
  let Bad : (j : ℕ) → (Fin j → Fin M.d) → Prop :=
    fun j w => ((M.d : ℝ) ^ j) ^ β ≤ ((mwProd M w).natAbs : ℝ)
  have hbad_words : ∀ j : ℕ,
      ((Finset.univ.filter (Bad j)).card : ℝ) ≤ ((M.d : ℝ) * ρ) ^ j := by
    intro j
    have h1 : ((Finset.univ.filter (Bad j)).card : ℝ) ≤
        ∑ w ∈ Finset.univ.filter (Bad j), ∏ l : Fin j, Real.exp (t * a (w l)) := by
      calc ((Finset.univ.filter (Bad j)).card : ℝ)
          = ∑ _w ∈ Finset.univ.filter (Bad j), (1 : ℝ) := by simp
        _ ≤ ∑ w ∈ Finset.univ.filter (Bad j), ∏ l : Fin j, Real.exp (t * a (w l)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hge : ((M.d : ℝ) ^ j) ^ β ≤ ((mwProd M w).natAbs : ℝ) :=
              (Finset.mem_filter.mp hw).2
            have hprod_eq : ∏ l : Fin j, Real.exp (t * a (w l)) =
                Real.exp (t * (Real.log ((mwProd M w).natAbs : ℝ) -
                  β * Real.log ((M.d : ℝ) ^ j))) := by
              rw [← Real.exp_sum, ← Finset.mul_sum]
              congr 1; congr 1
              dsimp only [a]
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Real.log_pow, mwProd_natAbs, Nat.cast_prod,
                Real.log_prod fun l _ => ne_of_gt (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne (w l))))]
              ring
            rw [hprod_eq]
            refine Real.one_le_exp (mul_nonneg ht_pos.le (sub_nonneg.mpr ?_))
            have hlog := Real.log_le_log (by positivity) hge
            rwa [Real.log_rpow (pow_pos hd_pos j)] at hlog
    have h2 : ∑ w ∈ Finset.univ.filter (Bad j), ∏ l : Fin j, Real.exp (t * a (w l)) ≤
        ∑ w : Fin j → Fin M.d, ∏ l : Fin j, Real.exp (t * a (w l)) :=
      Finset.sum_le_univ_sum_of_nonneg fun w => Finset.prod_nonneg fun l _ => (Real.exp_pos _).le
    have h3 : ∑ w : Fin j → Fin M.d, ∏ l : Fin j, Real.exp (t * a (w l)) = ((M.d : ℝ) * ρ) ^ j := by
      have hw := mw_word_sum_prod M j (fun i => Real.exp (t * a i))
      have heq : (∑ i : Fin M.d, Real.exp (t * a i)) = (M.d : ℝ) * ρ := by
        dsimp only [ρ]; field_simp [hd_pos.ne']
      rw [hw, heq]
    linarith only [h1, h2, h3]
  -- Choose exponent `γ = max (1/2) (1 + log ρ / log d) ∈ [1/2, 1)`, so `δ = 1 - γ > 0` and `d * ρ ≤ d^γ`:
  set γ : ℝ := max (1 / 2 : ℝ) (1 + Real.log ρ / Real.log (M.d : ℝ))
  have hγ_ge : (1 / 2 : ℝ) ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ_ge
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  have hγ_lt1 : γ < 1 := by
    apply max_lt (by norm_num)
    have : Real.log ρ / Real.log (M.d : ℝ) < 0 := div_neg_of_neg_of_pos hlogρ_neg hlogd_pos
    linarith only [this]
  set δ : ℝ := 1 - γ
  have hδ_pos : 0 < δ := sub_pos.mpr hγ_lt1
  have hdρ_le : (M.d : ℝ) * ρ ≤ (M.d : ℝ) ^ γ := by
    have h1 : (M.d : ℝ) * ρ = (M.d : ℝ) ^ (1 + Real.log ρ / Real.log (M.d : ℝ)) := by
      rw [Real.rpow_add hd_pos, Real.rpow_one, Real.rpow_def_of_pos hd_pos]
      have harg : Real.log (M.d : ℝ) * (Real.log ρ / Real.log (M.d : ℝ)) = Real.log ρ :=
        mul_div_cancel₀ _ hlogd_pos.ne'
      rw [harg, Real.exp_log hρ_pos]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hd_gt1.le (le_max_right _ _)
  -- Shell cutoff `J₀ ≥ 1` so `(d + maxAbsR / (d - 1)) < (d^j)^η` for all `j ≥ J₀`:
  set K_err : ℝ := (M.d : ℝ) + (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1) + 1
  have hK_err_gt1 : 1 < K_err := by
    dsimp only [K_err]
    have h1 : (0 : ℝ) < (M.d : ℝ) := hd_pos
    have h2 : (0 : ℝ) ≤ (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith only [hd_gt1])
    linarith only [h1, h2]
  set J₀ : ℕ := Nat.ceil (Real.log K_err / (η * Real.log (M.d : ℝ))) + 1
  have hJ₀_pos : 1 ≤ J₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hK_le_pow : ∀ j : ℕ, J₀ ≤ j → K_err ≤ ((M.d : ℝ) ^ j) ^ η := by
    intro j hj
    have hden : 0 < η * Real.log (M.d : ℝ) := mul_pos hη_pos hlogd_pos
    have h1 : Real.log K_err / (η * Real.log (M.d : ℝ)) ≤ (j : ℝ) := by
      have hc := Nat.le_ceil (Real.log K_err / (η * Real.log (M.d : ℝ)))
      have hjR : (Nat.ceil (Real.log K_err / (η * Real.log (M.d : ℝ))) : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast hj
      linarith only [hc, hjR]
    have h2 : Real.log K_err ≤ (j : ℝ) * (η * Real.log (M.d : ℝ)) := (div_le_iff₀ hden).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (lt_trans zero_lt_one hK_err_gt1)] at h3
    calc K_err ≤ Real.exp ((j : ℝ) * (η * Real.log (M.d : ℝ))) := h3
      _ = ((M.d : ℝ) ^ j) ^ η := by
          rw [Real.rpow_def_of_pos (pow_pos hd_pos j), Real.log_pow]
          congr 1; ring
  -- Geometric series constant for base `r_d = d^γ > 1`:
  set rd : ℝ := (M.d : ℝ) ^ γ
  have hrd_gt1 : 1 < rd := Real.one_lt_rpow hd_gt1 hγ_pos
  have hrd_sub : 0 < rd - 1 := sub_pos.mpr hrd_gt1
  set C : ℝ := (M.d : ℝ) ^ J₀ + ((M.d : ℝ) + 1) * (rd / (rd - 1))
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < (M.d : ℝ) ^ J₀ := pow_pos hd_pos J₀
    have h2 : (0 : ℝ) < ((M.d : ℝ) + 1) * (rd / (rd - 1)) :=
      mul_pos (by linarith only [hd_pos]) (div_pos (lt_trans zero_lt_one hrd_gt1) hrd_sub)
    linarith only [h1, h2]
  refine ⟨δ, hδ_pos, C, hC_pos, fun X hX => ?_⟩
  set L : ℕ := Nat.log M.d X
  let E := (Finset.Icc 1 X).filter
    (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))
  have hcov : E ⊆ (Finset.range (L + 1)).biUnion
      (fun j => (Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
        (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnX⟩
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log M.d n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnX)), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hbad⟩
    have h1 : M.d ^ Nat.log M.d n ≤ n := Nat.pow_log_le_self M.d (by omega)
    have h2 : n < M.d ^ (Nat.log M.d n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    omega
  have hcard_sum : (E.card : ℝ) ≤
      ∑ j ∈ Finset.range (L + 1),
        (((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
            (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) := by
    have h1 : E.card ≤ ∑ j ∈ Finset.range (L + 1),
        ((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
            (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    exact_mod_cast h1
  have hterm_le : ∀ j ∈ Finset.range (L + 1),
      (((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
        (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
          (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
      (if j < J₀ then (M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j else 0) +
        ((M.d : ℝ) + 1) * rd ^ j := by
    intro j _
    by_cases hj : j < J₀
    · simp only [hj, ↓reduceIte]
      have hle1 : ((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
            (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card ≤
          (Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).card := Finset.card_filter_le _ _
      have hIcc : (Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).card = M.d ^ (j + 1) - M.d ^ j := by
        rw [Nat.card_Icc]
        have hdj : 1 ≤ M.d ^ j := Nat.one_le_pow j M.d M.d_pos
        have hdj1 : M.d ^ j ≤ M.d ^ (j + 1) := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ M.d_pos
        omega
      have hcast : (((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
            (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
          (M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j := by
        have hdj1 : M.d ^ j ≤ M.d ^ (j + 1) := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ M.d_pos
        have h2 : (((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
              (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
            ((M.d ^ (j + 1) - M.d ^ j : ℕ) : ℝ) := by exact_mod_cast (hIcc ▸ hle1)
        rwa [Nat.cast_sub hdj1, Nat.cast_pow, Nat.cast_pow] at h2
      have hpos_rd : 0 ≤ ((M.d : ℝ) + 1) * rd ^ j :=
        mul_nonneg (by linarith only [hd_pos]) (pow_nonneg (by linarith only [hrd_gt1]) j)
      linarith only [hcast, hpos_rd]
    · simp only [hj, ↓reduceIte, zero_add]
      have hj_ge : J₀ ≤ j := Nat.le_of_not_lt hj
      have hj1 : 1 ≤ j := le_trans hJ₀_pos hj_ge
      have hsub :
          (Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ)) ⊆
          (Finset.Icc 1 (M.d ^ (j + 1))).filter (fun n : ℕ => Bad j (mwWord M j (n : ℤ))) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn_lo, hn_hi⟩
        have hdj_pos : 1 ≤ M.d ^ j := Nat.one_le_pow j M.d M.d_pos
        have hdj1_pos : 1 ≤ M.d ^ (j + 1) := Nat.one_le_pow (j + 1) M.d M.d_pos
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        by_contra hlt_prod
        dsimp only [Bad] at hlt_prod
        push Not at hlt_prod
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hdj_le_n : (M.d : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hn_lo
        have hn_lt : (n : ℝ) < (M.d : ℝ) ^ (j + 1) := by exact_mod_cast (show n < M.d ^ (j + 1) by omega)
        have hn_div_lt : (n : ℝ) / (M.d : ℝ) ^ j < (M.d : ℝ) := by
          rw [div_lt_iff₀ (pow_pos hd_pos j)]
          simpa [pow_succ'] using hn_lt
        have hfac_lt : (n : ℝ) / (M.d : ℝ) ^ j + (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1) < K_err := by
          dsimp only [K_err]; linarith only [hn_div_lt]
        have hiter_le := mwIter_natAbs_le_mwProd_mul M j n
        have hprod_nn : 0 ≤ ((mwProd M (mwWord M j (n : ℤ))).natAbs : ℝ) := Nat.cast_nonneg _
        have hK_le_nη : K_err ≤ (n : ℝ) ^ η :=
          le_trans (hK_le_pow j hj_ge) (Real.rpow_le_rpow (by positivity) hdj_le_n hη_pos.le)
        have hbase_le : ((M.d : ℝ) ^ j) ^ β ≤ (n : ℝ) ^ β :=
          Real.rpow_le_rpow (by positivity) hdj_le_n hβ_pos.le
        have hstrict : ((mwIter M j (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ θ := by
          calc ((mwIter M j (n : ℤ)).natAbs : ℝ)
              ≤ ((mwProd M (mwWord M j (n : ℤ))).natAbs : ℝ) *
                  ((n : ℝ) / (M.d : ℝ) ^ j + (M.maxAbsR : ℝ) / ((M.d : ℝ) - 1)) := hiter_le
            _ < ((M.d : ℝ) ^ j) ^ β * K_err :=
                mul_lt_mul'' hlt_prod hfac_lt hprod_nn
                  (add_nonneg (div_nonneg hn_pos.le (pow_pos hd_pos j).le)
                    (div_nonneg (Nat.cast_nonneg _) (by linarith only [hd_gt1])))
            _ ≤ (n : ℝ) ^ β * (n : ℝ) ^ η :=
                mul_le_mul hbase_le hK_le_nη (lt_trans zero_lt_one hK_err_gt1).le (by positivity)
            _ = (n : ℝ) ^ (β + η) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ θ := by congr 1; dsimp only [η]; ring
        have hge_n := hbad j hj1
        linarith only [hge_n, hstrict]
      have hcard_mw := mw_card_Icc_filter_word M hcop j (M.d ^ (j + 1)) (Bad j)
      have hdiv_eq : M.d ^ (j + 1) / M.d ^ j = M.d := by
        rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos M.d_pos j)]
      rw [hdiv_eq] at hcard_mw
      have hle_mw :
          (((Finset.Icc (M.d ^ j) (M.d ^ (j + 1) - 1)).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
              (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
          ((M.d : ℝ) + 1) * ((Finset.univ.filter (Bad j)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) hcard_mw
      have hpow_le : ((M.d : ℝ) * ρ) ^ j ≤ rd ^ j :=
        pow_le_pow_left₀ (mul_nonneg hd_pos.le hρ_pos.le) hdρ_le j
      calc _ ≤ ((M.d : ℝ) + 1) * ((Finset.univ.filter (Bad j)).card : ℝ) := hle_mw
        _ ≤ ((M.d : ℝ) + 1) * ((M.d : ℝ) * ρ) ^ j :=
            mul_le_mul_of_nonneg_left (hbad_words j) (by linarith only [hd_pos])
        _ ≤ ((M.d : ℝ) + 1) * rd ^ j :=
            mul_le_mul_of_nonneg_left hpow_le (by linarith only [hd_pos])
  -- Sum over `j ∈ range (L + 1)`:
  have hsum_le :
      (E.card : ℝ) ≤
      (∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀), ((M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j)) +
      ((M.d : ℝ) + 1) * ∑ j ∈ Finset.range (L + 1), rd ^ j := by
    calc (E.card : ℝ)
        ≤ ∑ j ∈ Finset.range (L + 1),
            ((if j < J₀ then (M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j else 0) +
              ((M.d : ℝ) + 1) * rd ^ j) := le_trans hcard_sum (Finset.sum_le_sum hterm_le)
      _ = (∑ j ∈ Finset.range (L + 1), (if j < J₀ then (M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j else 0)) +
          (∑ j ∈ Finset.range (L + 1), ((M.d : ℝ) + 1) * rd ^ j) := Finset.sum_add_distrib
      _ = (∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀), ((M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j)) +
          ((M.d : ℝ) + 1) * ∑ j ∈ Finset.range (L + 1), rd ^ j := by
          rw [Finset.sum_filter, ← Finset.mul_sum]
  have hsmall : ∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J₀),
      ((M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j) ≤ (M.d : ℝ) ^ J₀ := by
    have hsub : (Finset.range (L + 1)).filter (fun j => j < J₀) ⊆ Finset.range J₀ :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hnn : ∀ j ∈ Finset.range J₀, 0 ≤ (M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j := by
      intro j _
      have h1 : (M.d : ℝ) ^ j ≤ (M.d : ℝ) ^ (j + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hd_pos.le j) hd_gt1.le
      linarith only [h1]
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
    have htel : ∑ j ∈ Finset.range J₀, ((M.d : ℝ) ^ (j + 1) - (M.d : ℝ) ^ j) = (M.d : ℝ) ^ J₀ - 1 := by
      induction J₀ with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    linarith only [hle1, htel]
  have hgeom : ∑ j ∈ Finset.range (L + 1), rd ^ j ≤ (rd / (rd - 1)) * (X : ℝ) ^ γ := by
    have hid : ∀ N : ℕ, (rd - 1) * ∑ j ∈ Finset.range (N + 1), rd ^ j = rd ^ (N + 1) - 1 := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have h1 : ∑ j ∈ Finset.range (L + 1), rd ^ j ≤ rd ^ (L + 1) / (rd - 1) := by
      rw [le_div_iff₀ hrd_sub, mul_comm, hid L]; linarith only
    have hrdL_eq : rd ^ L = ((M.d : ℝ) ^ L) ^ γ := by
      dsimp only [rd]
      rw [← Real.rpow_natCast ((M.d : ℝ) ^ γ) L, ← Real.rpow_natCast (M.d : ℝ) L,
        ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le, mul_comm]
    have hdL_le_X : (M.d : ℝ) ^ L ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self M.d (by omega : X ≠ 0)
    have hpow_le : rd ^ L ≤ (X : ℝ) ^ γ := by
      rw [hrdL_eq]
      exact Real.rpow_le_rpow (pow_nonneg hd_pos.le L) hdL_le_X hγ_pos.le
    calc ∑ j ∈ Finset.range (L + 1), rd ^ j
        ≤ rd ^ (L + 1) / (rd - 1) := h1
      _ = (rd / (rd - 1)) * rd ^ L := by rw [pow_succ']; ring
      _ ≤ (rd / (rd - 1)) * (X : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left hpow_le (div_nonneg (lt_trans zero_lt_one hrd_gt1).le hrd_sub.le)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have h1_le_Xγ : (1 : ℝ) ≤ (X : ℝ) ^ γ := Real.one_le_rpow hX1 hγ_pos.le
  have hsmall_X : (M.d : ℝ) ^ J₀ ≤ (M.d : ℝ) ^ J₀ * (X : ℝ) ^ γ := by
    calc (M.d : ℝ) ^ J₀ = (M.d : ℝ) ^ J₀ * 1 := (mul_one _).symm
      _ ≤ (M.d : ℝ) ^ J₀ * (X : ℝ) ^ γ := mul_le_mul_of_nonneg_left h1_le_Xγ (pow_nonneg hd_pos.le J₀)
  have hγ_eq : γ = 1 - δ := by dsimp only [δ]; ring
  rw [hγ_eq] at hgeom hsmall_X
  have hC_eq : C * (X : ℝ) ^ (1 - δ) =
      (M.d : ℝ) ^ J₀ * (X : ℝ) ^ (1 - δ) +
        ((M.d : ℝ) + 1) * ((rd / (rd - 1)) * (X : ℝ) ^ (1 - δ)) := by
    dsimp only [C]; ring
  have hmain_le : ((M.d : ℝ) + 1) * ∑ j ∈ Finset.range (L + 1), rd ^ j ≤
      ((M.d : ℝ) + 1) * ((rd / (rd - 1)) * (X : ℝ) ^ (1 - δ)) :=
    mul_le_mul_of_nonneg_left hgeom (by linarith only [hd_pos])
  linarith only [hsum_le, hsmall, hsmall_X, hmain_le, hC_eq]

/-! ### Generalized Odd `3x + d` Maps & Concrete Matthews–Watts Korec Thresholds -/

/-- Compressed generalized `3x + d` step on `ℕ` (for odd `d ≥ 1`). -/
def threeXPlusDStep (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- `k`-th iterate of the compressed `3x + d` map on `ℕ`. -/
def threeXPlusDIter (d k n : ℕ) : ℕ :=
  ((threeXPlusDStep d)^[k]) n

/-- Generalized odd `3x + d` as a `2`-branch Matthews–Watts map (`m = (1, 3)`, `r = (0, -d)`). -/
def threeXPlusDMW (d : ℕ) (hd_odd : d % 2 = 1) : MatthewsWattsMap where
  d := 2
  hd := by decide
  m := fun i => if i.val = 0 then 1 else 3
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => if i.val = 0 then 0 else -(d : ℤ)
  hcong := by
    intro i
    fin_cases i
    · simp
    · dsimp only [Fin.val_one]
      have hd_int : ((d : ℤ) % 2) = 1 := by exact_mod_cast hd_odd
      omega

theorem threeXPlusDMW_isCoprime (d : ℕ) (hd_odd : d % 2 = 1) :
    (threeXPlusDMW d hd_odd).IsCoprime := by
  intro i
  fin_cases i
  · simp [threeXPlusDMW]
  · simp only [threeXPlusDMW, one_ne_zero, ↓reduceIte]
    exact (by decide : Int.gcd 3 2 = 1)

theorem threeXPlusDMW_isContractive (d : ℕ) (hd_odd : d % 2 = 1) :
    (threeXPlusDMW d hd_odd).IsContractive := by
  unfold MatthewsWattsMap.IsContractive
  change ∏ i : Fin 2, (((threeXPlusDMW d hd_odd).m i).natAbs) < 2 ^ 2
  rw [Fin.prod_univ_two]
  simp [threeXPlusDMW]

theorem mwStep_threeXPlusDMW_nat (d : ℕ) (hd_odd : d % 2 = 1) (n : ℕ) :
    mwStep (threeXPlusDMW d hd_odd) (n : ℤ) = (threeXPlusDStep d n : ℤ) := by
  unfold mwStep threeXPlusDStep
  set b := mwBranch (threeXPlusDMW d hd_odd) (n : ℤ)
  have hbr : b.val = n % 2 := by
    have h := mwBranch_val_int (threeXPlusDMW d hd_odd) (n : ℤ)
    change (b.val : ℤ) = (n : ℤ) % 2 at h
    exact_mod_cast h
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h0 : b.val = 0 := by omega
    have hm : (threeXPlusDMW d hd_odd).m b = 1 := by simp [threeXPlusDMW, h0]
    have hr : (threeXPlusDMW d hd_odd).r b = 0 := by simp [threeXPlusDMW, h0]
    have hd2 : ((threeXPlusDMW d hd_odd).d : ℤ) = 2 := rfl
    rw [hm, hr, hd2, one_mul, sub_zero]
    exact_mod_cast (rfl : n / 2 = n / 2)
  · simp only [hev, ↓reduceIte]
    have h1 : b.val ≠ 0 := by omega
    have hm : (threeXPlusDMW d hd_odd).m b = 3 := by simp [threeXPlusDMW, h1]
    have hr : (threeXPlusDMW d hd_odd).r b = -(d : ℤ) := by simp [threeXPlusDMW, h1]
    have hd2 : ((threeXPlusDMW d hd_odd).d : ℤ) = 2 := rfl
    rw [hm, hr, hd2, sub_neg_eq_add]
    exact_mod_cast (rfl : (3 * n + d) / 2 = (3 * n + d) / 2)

theorem mwIter_threeXPlusDMW_nat (d : ℕ) (hd_odd : d % 2 = 1) (k n : ℕ) :
    mwIter (threeXPlusDMW d hd_odd) k (n : ℤ) = (threeXPlusDIter d k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [mwIter_succ, mwStep_threeXPlusDMW_nat, ih]
    exact_mod_cast (Function.iterate_succ_apply (threeXPlusDStep d) k n).symm

/-- Exact Korec threshold of `3x + d` for EVERY odd `d`: identically `Real.log 3 / Real.log 4`! -/
theorem mwKorecThreshold_threeXPlusDMW (d : ℕ) (hd_odd : d % 2 = 1) :
    mwKorecThreshold (threeXPlusDMW d hd_odd) = Real.log 3 / Real.log 4 := by
  rw [mwKorecThreshold_eq_log_prod_div, log_four_eq_two_mul_log_two]
  have hprod : ∏ i : Fin (threeXPlusDMW d hd_odd).d,
      (((threeXPlusDMW d hd_odd).m i).natAbs : ℝ) = 3 := by
    change ∏ i : Fin 2, (((threeXPlusDMW d hd_odd).m i).natAbs : ℝ) = 3
    rw [Fin.prod_univ_two]
    simp [threeXPlusDMW]
  rw [hprod]
  change Real.log 3 / ((2 : ℝ) * Real.log (2 : ℝ)) = Real.log 3 / (2 * Real.log 2)
  rfl

/-- **Korec Power-Saving Descent for EVERY Odd `3x + d` Map (`∀ θ > log 3 / log 4`)**:
for EVERY odd `d ≥ 1` and EVERY `θ > Real.log 3 / Real.log 4`, there exist `δ > 0` and `C > 0`
such that `#{n ∈ [1, X] | ∀ k ≥ 1, n^θ ≤ threeXPlusDIter d k n} ≤ C * X^(1 - δ)`. -/
theorem threeXPlusD_korec_power_saving (d : ℕ) (hd_odd : d % 2 = 1) {θ : ℝ}
    (hθ : Real.log 3 / Real.log 4 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
            (n : ℝ) ^ θ ≤ (threeXPlusDIter d k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  have hθ' : mwKorecThreshold (threeXPlusDMW d hd_odd) < θ := by
    rwa [mwKorecThreshold_threeXPlusDMW]
  obtain ⟨δ, hδ, C, hC, hbound⟩ :=
    mw_korec_power_saving (threeXPlusDMW d hd_odd) (threeXPlusDMW_isCoprime d hd_odd) hθ'
  refine ⟨δ, hδ, C, hC, fun X hX => ?_⟩
  have heq :
      (Finset.Icc 1 X).filter
        (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (threeXPlusDIter d k n : ℝ)) =
      (Finset.Icc 1 X).filter
        (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
          (n : ℝ) ^ θ ≤ ((mwIter (threeXPlusDMW d hd_odd) k (n : ℤ)).natAbs : ℝ)) := by
    ext n
    simp only [Finset.mem_filter, mwIter_threeXPlusDMW_nat, Int.natAbs_natCast]
  rw [heq]
  exact hbound X hX

/-- Concrete `3`-branch contractive Matthews–Watts map with multipliers `m = (1, 2, 4)`
(`r = (0, 2, 2)`, `∏ m_i = 8 < 27`, exact Korec threshold `Real.log 2 / Real.log 3 ≈ 0.6309`). -/
def mwContractive124 : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 4
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 2
  hcong := by intro i; fin_cases i <;> decide

theorem mwContractive124_isCoprime : mwContractive124.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem mwContractive124_isContractive : mwContractive124.IsContractive := by
  unfold MatthewsWattsMap.IsContractive mwContractive124; decide

/-- Concrete `3`-branch contractive Matthews–Watts map with multipliers `m = (1, 2, 5)`
(`r = (0, 2, 1)`, `∏ m_i = 10 < 27`, exact Korec threshold `Real.log 10 / (3 * Real.log 3) ≈ 0.6986`). -/
def mwContractive125 : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 5
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1
  hcong := by intro i; fin_cases i <;> decide

theorem mwContractive125_isCoprime : mwContractive125.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem mwContractive125_isContractive : mwContractive125.IsContractive := by
  unfold MatthewsWattsMap.IsContractive mwContractive125; decide

/-- Exact Korec threshold evaluations across our canonical Matthews–Watts benchmark maps:
- `collatzMW`: `Real.log 3 / Real.log 4 < 1`,
- `mwContractive124` (`m = (1, 2, 4)`): `Real.log 2 / Real.log 3 < 1`,
- `mwContractive125` (`m = (1, 2, 5)`): `Real.log 10 / (3 * Real.log 3) < 1`,
- `matthewsWattsContractive3` (`m = (1, 2, 11)`): `Real.log 22 / (3 * Real.log 3) < 1`,
- `fiveNPlusOneMW`: `Real.log 5 / Real.log 4 > 1` (expansive). -/
theorem mwKorecThreshold_canonical_examples :
    mwKorecThreshold collatzMW = Real.log 3 / Real.log 4 ∧
      mwKorecThreshold mwContractive124 = Real.log 2 / Real.log 3 ∧
      mwKorecThreshold mwContractive125 = Real.log 10 / (3 * Real.log 3) ∧
      mwKorecThreshold matthewsWattsContractive3 = Real.log 22 / (3 * Real.log 3) ∧
      mwKorecThreshold fiveNPlusOneMW = Real.log 5 / Real.log 4 ∧
      (1 : ℝ) < mwKorecThreshold fiveNPlusOneMW := by
  have h1 : mwKorecThreshold collatzMW = Real.log 3 / Real.log 4 := by
    rw [mwKorecThreshold_eq_log_prod_div, log_four_eq_two_mul_log_two]
    have hp : ∏ i : Fin collatzMW.d, ((collatzMW.m i).natAbs : ℝ) = 3 := by
      change ∏ i : Fin 2, ((collatzMW.m i).natAbs : ℝ) = 3
      rw [Fin.prod_univ_two]; simp [collatzMW]
    rw [hp]; rfl
  have h2 : mwKorecThreshold mwContractive124 = Real.log 2 / Real.log 3 := by
    rw [mwKorecThreshold_eq_log_prod_div]
    have hp : ∏ i : Fin mwContractive124.d, ((mwContractive124.m i).natAbs : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by
      change ∏ i : Fin 3, ((mwContractive124.m i).natAbs : ℝ) = (2 : ℝ) ^ (3 : ℕ)
      rw [Fin.prod_univ_three]; simp [mwContractive124]; norm_num
    rw [hp, Real.log_pow]
    change (3 : ℝ) * Real.log 2 / ((3 : ℝ) * Real.log 3) = Real.log 2 / Real.log 3
    exact mul_div_mul_left _ _ (by norm_num)
  have h3 : mwKorecThreshold mwContractive125 = Real.log 10 / (3 * Real.log 3) := by
    rw [mwKorecThreshold_eq_log_prod_div]
    have hp : ∏ i : Fin mwContractive125.d, ((mwContractive125.m i).natAbs : ℝ) = 10 := by
      change ∏ i : Fin 3, ((mwContractive125.m i).natAbs : ℝ) = 10
      rw [Fin.prod_univ_three]; simp [mwContractive125]; norm_num
    rw [hp]; rfl
  have h4 : mwKorecThreshold matthewsWattsContractive3 = Real.log 22 / (3 * Real.log 3) := by
    rw [mwKorecThreshold_eq_log_prod_div]
    have hp : ∏ i : Fin matthewsWattsContractive3.d,
        ((matthewsWattsContractive3.m i).natAbs : ℝ) = 22 := by
      change ∏ i : Fin 3, ((matthewsWattsContractive3.m i).natAbs : ℝ) = 22
      rw [Fin.prod_univ_three]; simp [matthewsWattsContractive3]; norm_num
    rw [hp]; rfl
  have h5 : mwKorecThreshold fiveNPlusOneMW = Real.log 5 / Real.log 4 := by
    rw [mwKorecThreshold_eq_log_prod_div, log_four_eq_two_mul_log_two]
    have hp : ∏ i : Fin fiveNPlusOneMW.d, ((fiveNPlusOneMW.m i).natAbs : ℝ) = 5 := by
      change ∏ i : Fin 2, ((fiveNPlusOneMW.m i).natAbs : ℝ) = 5
      rw [Fin.prod_univ_two]; simp [fiveNPlusOneMW]
    rw [hp]; rfl
  have h5_gt1 : (1 : ℝ) < mwKorecThreshold fiveNPlusOneMW := by
    rw [h5, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4, h5, h5_gt1⟩

/-- **Master Capstone Theorem (`garner_korec_power_saving_master`)**:
unconditionally synthesizes all four pillars of Garner (1981) stopping-time equality and
Korec (1994) sharp dyadic power-saving descent:
1. Exact Garner surviving-Terras criterion (`n > garnerNcrit (coeffStoppingTime n) ⇒ σ(n) = σ_c(n)`),
   with `garnerNcrit 8 = 31` and `max_{k ≤ 26} garnerNcrit k ≤ 31`.
2. Pure-kernel unconditional stopping-time equality up to `K_garner = 5,754` for ALL `n ≥ 2`
   (backed by pure-kernel verification on ALL `2 ≤ n ≤ 1,179,647`), PLUS exact-entropy (`ε = 0`)
   power-saving density `1` `#{n ∈ [2, X] | σ(n) ≠ σ_c(n)} ≤ C * X^(binEntropy2 (log 2 / log 3))`
   with `5004 / 100000 < 1 - binEntropy2 (log 2 / log 3) < 5005 / 100000`.
3. Korec (1994) sharp dyadic power-saving descent for EVERY `θ ∈ (Real.log 3 / Real.log 4, 1]`
   and `ε > 0` with exponent `binEntropy2 (θ * log 2 / log 3) + ε`, certified rational milestones
   (`79248/100000 < log 3 / log 4 < 79249/100000`, `θ = 1` → `X^(94996/100000)` & `X^(19/20)`,
   `θ = 9/10` → `X^(75/76)`, `θ = 4/5` → `X^(1 - 6/100000)`), AND threshold sharpness (`θ < log 3 / log 4`).
4. Generalized odd `3x + d` (`∀ θ > log 3 / log 4`) and universal coprime Matthews–Watts
   power-saving Korec descent (`∀ θ > mwKorecThreshold M`, `< 1 ↔ M.IsContractive`). -/
theorem garner_korec_power_saving_master :
    (∀ n : ℕ, (hc : HasFiniteCoeffStoppingTime n) →
      garnerNcrit (coeffStoppingTime n) < n →
        HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n) ∧
    (∀ n : ℕ, 2 ≤ n → HasFiniteCoeffStoppingTime n → coeffStoppingTime n ≤ 5754 →
      HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3))) ∧
    ((79248 : ℝ) / 100000 < Real.log 3 / Real.log 4 ∧
      Real.log 3 / Real.log 4 < (79249 : ℝ) / 100000 ∧
      (5004 : ℝ) / 100000 < 1 - binEntropy2 (Real.log 2 / Real.log 3) ∧
      1 - binEntropy2 (Real.log 2 / Real.log 3) < (5005 : ℝ) / 100000) ∧
    (∀ θ ε : ℝ, Real.log 3 / Real.log 4 < θ → θ ≤ 1 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
          C * (X : ℝ) ^ (binEntropy2 (θ * Real.log 2 / Real.log 3) + ε)) ∧
    (∀ θ : ℝ, θ < Real.log 3 / Real.log 4 →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (((Finset.Icc 1 X).filter (fun n =>
          (3 : ℝ) ^ compOddCount (Nat.log 2 X) n <
            (2 : ℝ) ^ Nat.log 2 X * (X : ℝ) ^ (θ - 1))).card : ℝ) / (X : ℝ) < (1 / 2 : ℝ)) ∧
    (∀ (M : MatthewsWattsMap), M.IsCoprime → ∀ θ : ℝ, mwKorecThreshold M < θ →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
              (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - δ)) :=
  ⟨fun _ hc hgt => garner_eq_of_gt_garnerNcrit hc hgt,
   fun _ hn hc hle => garner_stoppingTime_eq_of_le_5754 hn hc hle,
   garner_eq_exact_entropy_power_saving,
   ⟨log3_div_log4_bracket.1, log3_div_log4_bracket.2.1, delta_one_bracket.1, delta_one_bracket.2.1⟩,
   fun _ _ hlo hhi hε => korec_sharp_dyadic_power_saving hlo hhi hε,
   fun _ hθ => korec_threshold_sharpness_lt_half hθ,
   fun M hcop _ hθ => mw_korec_power_saving M hcop hθ⟩

end MatthewsWattsKorecAndMaster

end
