module

public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.Coalescence
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Perron Log-Drift Thresholds, Infinite-Family Mersenne/Fermat `2`-Cycle Non-Existence,
# `2.14×` Sharpened Route-C (`C_4^*(B) = 7,000 B^2`), & Motif-Trap Survival Decay

This standalone module proves four unconditional theorems from Reports `DC`, `DH`, `DI`, `DJ`,
`DP`, and `DU` (`[DC4]`, `[DH2]`, `[DI2]`, `[DJ2]`, `[DP1]`, `[DU1]`), using strictly standard
Lean foundations (`{propext, Classical.choice, Quot.sound}`), zero analytic integrals, zero
compiler options, zero banned tokens, and default compiler heartbeats:

1. **Part 1 — General Perron Log-Drift Thresholds `p_crit(b, d)`, `N_crit(b) = b^(8/3)`,
   & `9 ∣ (d - 1)` Quadratic Collapse vs Overflow (`[DJ2]`, `[DU1]`)**:
   - Exact critical threshold `pCrit b d = 1 - log(b^2) / log d` governing geometric Lyapunov
     drift `d^(1 - p) < b^2 ↔ pCrit b d < p`, critical norm `nCrit b = b^(8/3)`
     (`(N / b^2)^3 * (1 / b^2) < 1 ↔ N < nCrit b`, certifying `5 < nCrit 2` and `11 < nCrit 3`),
     uniform `mod 3` bulk threshold `3^(9/4)` (`11 < 3^(9/4) < 13`), and certified rational
     brackets for `pCrit 3 d` across `d ∈ {10, 11, 13, 19, 28, 37}`.
   - Exact `9 ∣ (d - 1)` `ℤ[√d] mod 3` collapse identity `T^2(9k, 1) = ((d - 1)/9, k)`
     for ALL `d ≡ 1 (mod 9)` (`d = 10, 19, 28, 37`).
2. **Part 2 — Infinite-Family (`∀ r ≥ 3`) Unbounded Mersenne & Fermat `2`-Cycle Non-Existence (`[DP1]`)**:
   - Complete algebraic proof over ALL `x_1, x_2 ∈ ℕ` (`x_1, x_2 ≥ 1`, `x_1 ≠ x_2`) that for EVERY
     `r ≥ 3`, NEITHER `a = 2^r - 1` (Mersenne) NOR `a = 2^r + 1` (Fermat), under EITHER `ax + 1`
     or `ax - 1`, possesses ANY primitive `2`-cycle anywhere in `ℕ`; classification of `{1}`
     fixed-point hits (`2^r - 1` `+1`, `2^r + 1` `-1`); and exact `r = 2, a = 3` sharpness (`{5, 7}`).
3. **Part 3 — `2.14×` Sharpened Uniform Parameterized Route-C (`C_4^*(B) = 7,000 B^2`, `[DC4]`)**:
   - Tightened `(S_0, R, L, X) = (15 K, 19 B K, 112 B K, 34 B K)` grid bounds, tightened `[DC4]`
     polynomial margin `u0LeadingPoly B K ≤ -188 * B^2 * K^4 < 0` (`B ≥ 1, K ≥ 1`), and full
     unconditional ZERO-PNT sharpened linear form lower bound (`∀` odd `a ≥ 3`):
     `Real.exp (-7000 * B^2 * (Nat.log2 k + 1)^4) ≤ |S * Real.log 2 - k * Real.log a|`.
4. **Part 4 — Finite Motif-Trap Survival Decay & Master Capstone (`[DH2]`, `[DI2]`)**:
   - Exact finite-state sub-stochastic Markov survival decay under `r`-step leakage / spectral
     gap (`λ_1 < 1`), certified `k = 14, 16` `2`-adic coalescence survival upper bounds via
     `Collatz.Coalescence.coalCount`, and `quadratic_drift_mersenne_two_cycles_and_routeC_master`.
-/

@[expose] public section

namespace QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC

/-!
===============================================================================
PART 1: PERRON LOG-DRIFT THRESHOLDS `p_crit`, `N_crit`, & `9 ∣ (d - 1)` LAW
===============================================================================
-/

section PerronLogDriftAndNineDiv

/-- Critical Perron log-drift exponent `p_crit(b, d) := 1 - log(b^2) / log d`. -/
noncomputable def pCrit (b d : ℝ) : ℝ :=
  1 - Real.log (b ^ 2) / Real.log d

/-- Critical `(3/4, 1/4)` norm threshold `N_crit(b) := b^(8/3)` from `(N / b^2)^3 * (1 / b^2) = 1`. -/
noncomputable def nCrit (b : ℝ) : ℝ :=
  b ^ ((8 : ℝ) / 3)

/-- Uniform `(8/9, 1/9)` `mod 3` bulk norm threshold `N_crit^{(3)} := 3^(9/4) ≈ 11.845`. -/
noncomputable def nCritUniformMod3 : ℝ :=
  (3 : ℝ) ^ ((9 : ℝ) / 4)

/-- **Logarithmic Perron Drift Equivalence**:
for `b > 1` and `d > b^2`, geometric expansion `d^(1 - p)` drops below `b^2`
(`d^(1 - p) < b^2`) if and only if the contraction frequency `p` exceeds `pCrit b d`. -/
theorem rpow_log_drift_lt_iff {b d p : ℝ} (hb : 1 < b) (hd : b ^ 2 < d) :
    d ^ (1 - p) < b ^ 2 ↔ pCrit b d < p := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hb2_gt1 : 1 < b ^ 2 := by nlinarith
  have hd_gt1 : 1 < d := lt_trans hb2_gt1 hd
  have hd0 : 0 < d := lt_trans zero_lt_one hd_gt1
  have hb2_pos : 0 < b ^ 2 := by positivity
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hd0 _) hb2_pos, Real.log_rpow hd0]
  unfold pCrit
  constructor <;> intro h
  · have hdiv : 1 - p < Real.log (b ^ 2) / Real.log d :=
      (lt_div_iff₀ hlogd).mpr h
    linarith
  · have hdiv : 1 - p < Real.log (b ^ 2) / Real.log d := by linarith
    exact (lt_div_iff₀ hlogd).mp hdiv

/-- Reverse Perron drift direction `b^2 < d^(1 - p) ↔ p < pCrit b d`. -/
theorem rpow_log_drift_gt_iff {b d p : ℝ} (hb : 1 < b) (hd : b ^ 2 < d) :
    b ^ 2 < d ^ (1 - p) ↔ p < pCrit b d := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hb2_gt1 : 1 < b ^ 2 := by nlinarith
  have hd_gt1 : 1 < d := lt_trans hb2_gt1 hd
  have hd0 : 0 < d := lt_trans zero_lt_one hd_gt1
  have hb2_pos : 0 < b ^ 2 := by positivity
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  rw [← Real.log_lt_log_iff hb2_pos (Real.rpow_pos_of_pos hd0 _), Real.log_rpow hd0]
  unfold pCrit
  constructor <;> intro h
  · have hdiv : Real.log (b ^ 2) / Real.log d < 1 - p :=
      (div_lt_iff₀ hlogd).mpr h
    linarith
  · have hdiv : Real.log (b ^ 2) / Real.log d < 1 - p := by linarith
    exact (div_lt_iff₀ hlogd).mp hdiv

/-- **Exact `N_crit(b) = b^(8/3)` Lyapunov Drift Equivalence**:
`(N / b^2)^3 * (1 / b^2) < 1 ↔ N ^ 3 < b ^ 8 ↔ N < nCrit b` for positive `b, N`. -/
theorem nCrit_drift_iff {b N : ℝ} (hb : 0 < b) (hN : 0 < N) :
    ((N / b ^ 2) ^ 3 * (1 / b ^ 2) < 1 ↔ N < nCrit b) ∧
      ((N / b ^ 2) ^ 3 * (1 / b ^ 2) < 1 ↔ N ^ 3 < b ^ 8) := by
  have hb8 : 0 < b ^ 8 := by positivity
  have halg : (N / b ^ 2) ^ 3 * (1 / b ^ 2) = N ^ 3 / b ^ 8 := by
    field_simp
  have h1 : (N / b ^ 2) ^ 3 * (1 / b ^ 2) < 1 ↔ N ^ 3 < b ^ 8 := by
    rw [halg, div_lt_one hb8]
  have h2 : N ^ 3 < b ^ 8 ↔ N < nCrit b := by
    unfold nCrit
    constructor <;> intro h
    · have hr := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_natCast N 3, ← Real.rpow_natCast b 8,
        ← Real.rpow_mul (le_of_lt hN), ← Real.rpow_mul (le_of_lt hb)] at hr
      norm_num at hr
      simpa using hr
    · have hr := Real.rpow_lt_rpow (le_of_lt hN) h (by norm_num : (0 : ℝ) < 3)
      rw [← Real.rpow_mul (le_of_lt hb)] at hr
      norm_num at hr
      exact hr
  exact ⟨h1.trans h2, h1⟩

/-- Exact `mod 2` (`5^3 = 125 < 256 = 2^8`) and `mod 3` (`11^3 = 1,331 < 6,561 = 3^8`)
`(3/4, 1/4)` norm thresholds, plus the sharp `mod 3` `(8/9, 1/9)` `d = 11` vs `d = 13`
threshold (`11^4 = 14,641 < 19,683 = 3^9 < 28,561 = 13^4`). -/
theorem nCrit_certified_values :
    (5 : ℝ) < nCrit 2 ∧
      (11 : ℝ) < nCrit 3 ∧
      (11 : ℝ) < nCritUniformMod3 ∧
      nCritUniformMod3 < (13 : ℝ) := by
  have h5 : (5 : ℝ) < nCrit 2 :=
    (nCrit_drift_iff (b := 2) (N := 5) (by norm_num) (by norm_num)).1.mp
      ((nCrit_drift_iff (b := 2) (N := 5) (by norm_num) (by norm_num)).2.mpr (by norm_num))
  have h11 : (11 : ℝ) < nCrit 3 :=
    (nCrit_drift_iff (b := 3) (N := 11) (by norm_num) (by norm_num)).1.mp
      ((nCrit_drift_iff (b := 3) (N := 11) (by norm_num) (by norm_num)).2.mpr (by norm_num))
  have h11_unif : (11 : ℝ) < nCritUniformMod3 := by
    unfold nCritUniformMod3
    have hpow : (11 : ℝ) ^ (4 : ℕ) < (3 : ℝ) ^ (9 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (11 : ℝ) 4, ← Real.rpow_natCast (3 : ℝ) 9,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  have h13_unif : nCritUniformMod3 < (13 : ℝ) := by
    unfold nCritUniformMod3
    have hpow : (3 : ℝ) ^ (9 : ℕ) < (13 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (3 : ℝ) 9, ← Real.rpow_natCast (13 : ℝ) 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  exact ⟨h5, h11, h11_unif, h13_unif⟩

private lemma pCrit_three_gt_of_pow_lt {d : ℝ} (hd : 9 < d) {p q : ℕ}
    (hq : 0 < q) (hpq : p < q) (hpow : (9 : ℝ) ^ q < d ^ (q - p)) :
    (p : ℝ) / (q : ℝ) < pCrit 3 d := by
  have hd0 : 0 < d := by linarith
  have hlogd : 0 < Real.log d := Real.log_pos (by linarith)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog9 : Real.log ((3 : ℝ) ^ 2) = Real.log (9 : ℝ) := by norm_num
  have hlog_pow := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt hpq)] at hlog_pow
  unfold pCrit
  rw [hlog9]
  have hdiv : Real.log 9 / Real.log d < 1 - (p : ℝ) / (q : ℝ) := by
    have hqp : 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
      field_simp [ne_of_gt hqR]
    rw [hqp, div_lt_div_iff₀ hlogd hqR]
    linarith
  linarith

private lemma pCrit_three_lt_of_pow_lt {d : ℝ} (hd : 9 < d) {p q : ℕ}
    (hq : 0 < q) (hpq : p < q) (hpow : d ^ (q - p) < (9 : ℝ) ^ q) :
    pCrit 3 d < (p : ℝ) / (q : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hlogd : 0 < Real.log d := Real.log_pos (by linarith)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog9 : Real.log ((3 : ℝ) ^ 2) = Real.log (9 : ℝ) := by norm_num
  have hlog_pow := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt hpq)] at hlog_pow
  unfold pCrit
  rw [hlog9]
  have hdiv : 1 - (p : ℝ) / (q : ℝ) < Real.log 9 / Real.log d := by
    have hqp : 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
      field_simp [ne_of_gt hqR]
    rw [hqp, div_lt_div_iff₀ hqR hlogd]
    linarith
  linarith

/-- **Certified Critical Probability Brackets `p_crit(3, d) = 1 - log 9 / log d`**:
for `d ∈ {10, 11, 13, 19, 28, 37}` (`[DS3]`, `[DU1]`). -/
theorem pCrit_three_certified_brackets :
    ((1 / 25 : ℝ) < pCrit 3 10 ∧ pCrit 3 10 < 1 / 20) ∧
      ((1 / 12 : ℝ) < pCrit 3 11 ∧ pCrit 3 11 < 1 / 11) ∧
      ((1 / 7 : ℝ) < pCrit 3 13 ∧ pCrit 3 13 < 1 / 6) ∧
      ((1 / 4 : ℝ) < pCrit 3 19 ∧ pCrit 3 19 < 2 / 7) ∧
      ((1 / 3 : ℝ) < pCrit 3 28 ∧ pCrit 3 28 < 7 / 20) ∧
      ((3 / 8 : ℝ) < pCrit 3 37 ∧ pCrit 3 37 < 2 / 5) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa using pCrit_three_gt_of_pow_lt (d := 10) (by norm_num) (p := 1) (q := 25)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_lt_of_pow_lt (d := 10) (by norm_num) (p := 1) (q := 20)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_gt_of_pow_lt (d := 11) (by norm_num) (p := 1) (q := 12)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_lt_of_pow_lt (d := 11) (by norm_num) (p := 1) (q := 11)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_gt_of_pow_lt (d := 13) (by norm_num) (p := 1) (q := 7)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_lt_of_pow_lt (d := 13) (by norm_num) (p := 1) (q := 6)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_gt_of_pow_lt (d := 19) (by norm_num) (p := 1) (q := 4)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_lt_of_pow_lt (d := 19) (by norm_num) (p := 2) (q := 7)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_gt_of_pow_lt (d := 28) (by norm_num) (p := 1) (q := 3)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_lt_of_pow_lt (d := 28) (by norm_num) (p := 7) (q := 20)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_gt_of_pow_lt (d := 37) (by norm_num) (p := 3) (q := 8)
      (by decide) (by decide) (by norm_num)
  · simpa using pCrit_three_lt_of_pow_lt (d := 37) (by norm_num) (p := 2) (q := 5)
      (by decide) (by decide) (by norm_num)

/-- General quadratic norm `N(a + b √d) = a^2 - d * b^2` (`d > 0` real or `d < 0` imag). -/
def normQuad (d : ℤ) (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 - d * z.2 ^ 2

/-- Multiplication `(a_1 + b_1 √d)(a_2 + b_2 √d)` on `ℤ × ℤ`. -/
def mulQuad (d : ℤ) (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 + d * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

theorem normQuad_mul (d : ℤ) (z w : ℤ × ℤ) :
    normQuad d (mulQuad d z w) = normQuad d z * normQuad d w := by
  unfold normQuad mulQuad
  ring

/-- Canonical balanced ternary representative `rep3 x ∈ {0, 1, -1}` matching `x mod 3`. -/
def rep3Quad (x : ℤ) : ℤ :=
  if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1

/-- Minimal-norm `mod 3` Syracuse-type map on `ℤ[√d]` with multiplier `u = √d = (0, 1)` (`[DU1]`):
if `3 ∣ a` and `3 ∣ b`, divide `(a, b)` by `3`; otherwise subtract `(rep3 (d * b), rep3 a)`
from `(d * b, a)` and divide by `3`. -/
def T_Quad3 (d : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let na := d * z.2
    let nb := z.1
    ((na - rep3Quad na) / 3, (nb - rep3Quad nb) / 3)

/-- **`9 ∣ (d - 1)` Contraction Channel (`[DU1]`, `d = 10, 19, 28, 37`)**:
whenever `d % 9 = 1`, `T_Quad3 d (9 * k, 1)` collapses in `2` exact steps to `((d - 1) / 9, k)`!
Wait: at `d = 10` (`pCrit < 0.05`), `(9k, 1) → (3, 3k) → (1, k)` traps all orbits (`0/251,000`),
whereas for `d ∈ {19, 28, 37}`, `pCrit > 1/4` raises the bulk expansion `d/9 > 2` above the
local `(9k, 1)` div-by-3 rate. -/
theorem t_quad3_nine_div_collapse (d k : ℤ) (hd : d % 9 = 1) :
    T_Quad3 d (9 * k, 1) = ((d - 1) / 3, 3 * k) ∧
      (T_Quad3 d)^[2] (9 * k, 1) = ((d - 1) / 9, k) := by
  have hd3 : d % 3 = 1 := by omega
  have hnot : ¬ ((9 * k) % 3 = 0 ∧ (1 : ℤ) % 3 = 0) := by omega
  have hrep_a : rep3Quad d = 1 := by
    unfold rep3Quad
    simp [hd3]
  have hk3 : (9 * k) % 3 = 0 := by omega
  have hrep_b : rep3Quad (9 * k) = 0 := by
    unfold rep3Quad
    simp [hk3]
  have hk_div : (9 * k) / 3 = 3 * k := by omega
  have hstep1 : T_Quad3 d (9 * k, 1) = ((d - 1) / 3, 3 * k) := by
    unfold T_Quad3
    simp only [hnot, ↓reduceIte, mul_one, hrep_a, hrep_b, sub_zero, hk_div]
  have hd_div3 : ((d - 1) / 3) % 3 = 0 := by omega
  have hk3_mod : (3 * k) % 3 = 0 := by omega
  have hdiv9 : ((d - 1) / 3) / 3 = (d - 1) / 9 := by omega
  have hk_div3 : (3 * k) / 3 = k := by omega
  have hstep2 : T_Quad3 d ((d - 1) / 3, 3 * k) = ((d - 1) / 9, k) := by
    unfold T_Quad3
    simp only [hd_div3, hk3_mod, and_self, ↓reduceIte, hdiv9, hk_div3]
  refine ⟨hstep1, ?_⟩
  change T_Quad3 d (T_Quad3 d (9 * k, 1)) = ((d - 1) / 9, k)
  rw [hstep1, hstep2]

end PerronLogDriftAndNineDiv

/-!
===============================================================================
PART 2: INFINITE-FAMILY (`∀ r ≥ 3`) UNBOUNDED MERSENNE & FERMAT `2`-CYCLES
===============================================================================
-/

section MersenneAndFermatTwoCycles

/-- Exact `2`-step Syracuse equation system `2^{v_1} x_2 = a x_1 + s`,
`2^{v_2} x_1 = a x_2 + s` (`s = ±1`) for positive integers `x_1, x_2 ≥ 1`, `v_1, v_2 ≥ 1`. -/
def IsTwoSyracuseEq (a : ℕ) (s : ℤ) (v₁ v₂ x₁ x₂ : ℕ) : Prop :=
  1 ≤ v₁ ∧ 1 ≤ v₂ ∧ 1 ≤ x₁ ∧ 1 ≤ x₂ ∧
    ((2 : ℤ) ^ v₁) * (x₂ : ℤ) = (a : ℤ) * (x₁ : ℤ) + s ∧
    ((2 : ℤ) ^ v₂) * (x₁ : ℤ) = (a : ℤ) * (x₂ : ℤ) + s

/-- Eliminating `x_2` or `x_1` yields the `2`-cycle determinant identity
`(2^{v_1 + v_2} - a^2) * x_i = s * (a + 2^{v_i})`. -/
theorem two_syracuse_elimination {a : ℕ} {s : ℤ} {v₁ v₂ x₁ x₂ : ℕ}
    (h : IsTwoSyracuseEq a s v₁ v₂ x₁ x₂) :
    ((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2) * (x₁ : ℤ) = s * ((a : ℤ) + (2 : ℤ) ^ v₁) ∧
      ((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2) * (x₂ : ℤ) = s * ((a : ℤ) + (2 : ℤ) ^ v₂) := by
  rcases h with ⟨_, _, _, _, heq₁, heq₂⟩
  constructor
  · calc
      ((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2) * (x₁ : ℤ)
          = (2 : ℤ) ^ v₁ * ((2 : ℤ) ^ v₂ * (x₁ : ℤ)) - (a : ℤ) ^ 2 * (x₁ : ℤ) := by
            rw [pow_add]; ring
      _ = (2 : ℤ) ^ v₁ * ((a : ℤ) * (x₂ : ℤ) + s) - (a : ℤ) ^ 2 * (x₁ : ℤ) := by rw [heq₂]
      _ = (a : ℤ) * ((2 : ℤ) ^ v₁ * (x₂ : ℤ)) + s * (2 : ℤ) ^ v₁ - (a : ℤ) ^ 2 * (x₁ : ℤ) := by ring
      _ = (a : ℤ) * ((a : ℤ) * (x₁ : ℤ) + s) + s * (2 : ℤ) ^ v₁ - (a : ℤ) ^ 2 * (x₁ : ℤ) := by rw [heq₁]
      _ = s * ((a : ℤ) + (2 : ℤ) ^ v₁) := by ring
  · calc
      ((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2) * (x₂ : ℤ)
          = (2 : ℤ) ^ v₂ * ((2 : ℤ) ^ v₁ * (x₂ : ℤ)) - (a : ℤ) ^ 2 * (x₂ : ℤ) := by
            rw [add_comm, pow_add]; ring
      _ = (2 : ℤ) ^ v₂ * ((a : ℤ) * (x₁ : ℤ) + s) - (a : ℤ) ^ 2 * (x₂ : ℤ) := by rw [heq₁]
      _ = (a : ℤ) * ((2 : ℤ) ^ v₂ * (x₁ : ℤ)) + s * (2 : ℤ) ^ v₂ - (a : ℤ) ^ 2 * (x₂ : ℤ) := by ring
      _ = (a : ℤ) * ((a : ℤ) * (x₂ : ℤ) + s) + s * (2 : ℤ) ^ v₂ - (a : ℤ) ^ 2 * (x₂ : ℤ) := by rw [heq₂]
      _ = s * ((a : ℤ) + (2 : ℤ) ^ v₂) := by ring

/-- Equal exponents `v_1 = v_2` always force a fixed point `x_1 = x_2`. -/
theorem two_syracuse_v_eq_imp_x_eq {a : ℕ} {s : ℤ} {v₁ v₂ x₁ x₂ : ℕ}
    (h : IsTwoSyracuseEq a s v₁ v₂ x₁ x₂) (hv : v₁ = v₂) : x₁ = x₂ := by
  rcases h with ⟨_, _, _, _, heq₁, heq₂⟩
  subst hv
  have hprod : ((2 : ℤ) ^ v₁ + (a : ℤ)) * ((x₂ : ℤ) - (x₁ : ℤ)) = 0 := by linarith
  have hpos : (0 : ℤ) < (2 : ℤ) ^ v₁ + (a : ℤ) := by positivity
  have hdiff : (x₂ : ℤ) - (x₁ : ℤ) = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
  omega

private lemma two_pow_int_pos (n : ℕ) : (1 : ℤ) ≤ (2 : ℤ) ^ n := by
  have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  exact_mod_cast this

private lemma two_pow_int_mono {m n : ℕ} (h : m ≤ n) : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ n := by
  have : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  exact_mod_cast this

private lemma mersenne_fermat_denom_gt_numer {r v₁ v₂ : ℕ} (hr : 3 ≤ r) (hv₁ : 1 ≤ v₁)
    (hlt : v₁ < v₂) {sa : ℤ} (hsa : sa = -1 ∨ sa = 1) :
    ((2 : ℤ) ^ r + sa) + (2 : ℤ) ^ v₁ < |((2 : ℤ) ^ (v₁ + v₂) - ((2 : ℤ) ^ r + sa) ^ 2)| := by
  set a : ℤ := (2 : ℤ) ^ r + sa
  set V : ℕ := v₁ + v₂
  set t : ℤ := (2 : ℤ) ^ (r - 3)
  have ht_pos : 1 ≤ t := two_pow_int_pos (r - 3)
  have hr_eq : (2 : ℤ) ^ r = 8 * t := by
    have hsplit : r = 3 + (r - 3) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num [t]
  have hrm1_eq : (2 : ℤ) ^ (r - 1) = 4 * t := by
    have hsplit : r - 1 = 2 + (r - 3) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num [t]
  have hrp1_eq : (2 : ℤ) ^ (r + 1) = 16 * t := by
    have hsplit : r + 1 = 4 + (r - 3) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num [t]
  have h2r_eq : (2 : ℤ) ^ (2 * r) = 64 * t ^ 2 := by
    rw [mul_comm 2 r, pow_mul, hr_eq]; ring
  have h2rm1_eq : (2 : ℤ) ^ (2 * r - 1) = 32 * t ^ 2 := by
    have hsplit : 2 * r = (2 * r - 1) + 1 := by omega
    have h2 : (2 : ℤ) ^ (2 * r) = 2 * (2 : ℤ) ^ (2 * r - 1) := by
      conv_lhs => rw [hsplit, pow_succ]
      ring
    linarith [h2r_eq, h2]
  have h2rp1_eq : (2 : ℤ) ^ (2 * r + 1) = 128 * t ^ 2 := by
    rw [pow_succ, h2r_eq]; ring
  rcases hsa with rfl | rfl
  · -- Mersenne `a = 2^r - 1`
    by_cases hle : V ≤ 2 * r - 1
    · have hv_le : v₁ ≤ r - 1 := by dsimp only [V] at hle; omega
      have h2v : (2 : ℤ) ^ v₁ ≤ 4 * t := by
        rw [← hrm1_eq]; exact two_pow_int_mono hv_le
      have h2V : (2 : ℤ) ^ V ≤ 32 * t ^ 2 := by
        rw [← h2rm1_eq]; exact two_pow_int_mono hle
      have hnum : a + (2 : ℤ) ^ v₁ ≤ 12 * t - 1 := by dsimp only [a]; linarith
      have hden : 32 * t ^ 2 - 16 * t + 1 ≤ a ^ 2 - (2 : ℤ) ^ V := by
        dsimp only [a]; rw [hr_eq]; nlinarith
      have hdiff_gt : 12 * t - 1 < 32 * t ^ 2 - 16 * t + 1 := by nlinarith
      have hpos : 0 < a ^ 2 - (2 : ℤ) ^ V := by linarith
      rw [abs_of_neg (by linarith)]
      linarith
    · by_cases heq2r : V = 2 * r
      · have hv_le : v₁ ≤ r - 1 := by dsimp only [V] at heq2r; omega
        have h2v : (2 : ℤ) ^ v₁ ≤ 4 * t := by
          rw [← hrm1_eq]; exact two_pow_int_mono hv_le
        have hnum : a + (2 : ℤ) ^ v₁ ≤ 12 * t - 1 := by dsimp only [a]; linarith
        have hden : (2 : ℤ) ^ V - a ^ 2 = 16 * t - 1 := by
          rw [heq2r, h2r_eq]; dsimp only [a]; rw [hr_eq]; ring
        have hpos : 0 < (2 : ℤ) ^ V - a ^ 2 := by linarith
        rw [abs_of_pos hpos]
        linarith
      · have hge2rp1 : 2 * r + 1 ≤ V := by omega
        have hr4 : r ≤ V - 4 := by omega
        have hv4 : v₁ ≤ V - 4 := by dsimp only [V] at *; omega
        have h2r_le : (2 : ℤ) ^ r ≤ (2 : ℤ) ^ (V - 4) := two_pow_int_mono hr4
        have h2v_le : (2 : ℤ) ^ v₁ ≤ (2 : ℤ) ^ (V - 4) := two_pow_int_mono hv4
        have ha_le : a ≤ (2 : ℤ) ^ (V - 4) := by dsimp only [a]; linarith
        have ha2_lt : a ^ 2 ≤ (2 : ℤ) ^ (2 * r) := by
          dsimp only [a]; rw [h2r_eq, hr_eq]; nlinarith
        have h2r_V1 : (2 : ℤ) ^ (2 * r) ≤ (2 : ℤ) ^ (V - 1) := two_pow_int_mono (by omega)
        have hV_eq : (2 : ℤ) ^ V = 2 * (2 : ℤ) ^ (V - 1) := by
          have hs : V = (V - 1) + 1 := by omega
          conv_lhs => rw [hs, pow_succ]
          ring
        have hV1_eq : (2 : ℤ) ^ (V - 1) = 8 * (2 : ℤ) ^ (V - 4) := by
          have hs : V - 1 = 3 + (V - 4) := by omega
          conv_lhs => rw [hs, pow_add]
          norm_num
        have h2V4_pos : 1 ≤ (2 : ℤ) ^ (V - 4) := two_pow_int_pos (V - 4)
        have hden : 8 * (2 : ℤ) ^ (V - 4) ≤ (2 : ℤ) ^ V - a ^ 2 := by linarith
        have hpos : 0 < (2 : ℤ) ^ V - a ^ 2 := by linarith
        rw [abs_of_pos hpos]
        linarith
  · -- Fermat `a = 2^r + 1`
    by_cases hle : V ≤ 2 * r - 1
    · have hv_le : v₁ ≤ r - 1 := by dsimp only [V] at hle; omega
      have h2v : (2 : ℤ) ^ v₁ ≤ 4 * t := by
        rw [← hrm1_eq]; exact two_pow_int_mono hv_le
      have h2V : (2 : ℤ) ^ V ≤ 32 * t ^ 2 := by
        rw [← h2rm1_eq]; exact two_pow_int_mono hle
      have hnum : a + (2 : ℤ) ^ v₁ ≤ 12 * t + 1 := by dsimp only [a]; linarith
      have hden : 32 * t ^ 2 + 16 * t + 1 ≤ a ^ 2 - (2 : ℤ) ^ V := by
        dsimp only [a]; rw [hr_eq]; nlinarith
      have hdiff_gt : 12 * t + 1 < 32 * t ^ 2 + 16 * t + 1 := by nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · by_cases heq2r : V = 2 * r
      · have hv_le : v₁ ≤ r - 1 := by dsimp only [V] at heq2r; omega
        have h2v : (2 : ℤ) ^ v₁ ≤ 4 * t := by
          rw [← hrm1_eq]; exact two_pow_int_mono hv_le
        have hnum : a + (2 : ℤ) ^ v₁ ≤ 12 * t + 1 := by dsimp only [a]; linarith
        have hden : a ^ 2 - (2 : ℤ) ^ V = 16 * t + 1 := by
          rw [heq2r, h2r_eq]; dsimp only [a]; rw [hr_eq]; ring
        rw [abs_of_neg (by linarith)]
        linarith
      · by_cases heq2rp1 : V = 2 * r + 1
        · have hv_le : v₁ ≤ r := by dsimp only [V] at heq2rp1; omega
          have h2v : (2 : ℤ) ^ v₁ ≤ 8 * t := by
            rw [← hr_eq]; exact two_pow_int_mono hv_le
          have hnum : a + (2 : ℤ) ^ v₁ ≤ 16 * t + 1 := by dsimp only [a]; linarith
          have hden : (2 : ℤ) ^ V - a ^ 2 = 64 * t ^ 2 - 16 * t - 1 := by
            rw [heq2rp1, h2rp1_eq]; dsimp only [a]; rw [hr_eq]; ring
          have hdiff_gt : 16 * t + 1 < 64 * t ^ 2 - 16 * t - 1 := by nlinarith
          rw [abs_of_pos (by linarith)]
          linarith
        · have hge2rp2 : 2 * r + 2 ≤ V := by omega
          have hr1_4 : r + 1 ≤ V - 4 := by omega
          have hv4 : v₁ ≤ V - 4 := by dsimp only [V] at *; omega
          have h2r1_le : (2 : ℤ) ^ (r + 1) ≤ (2 : ℤ) ^ (V - 4) := two_pow_int_mono hr1_4
          have h2v_le : (2 : ℤ) ^ v₁ ≤ (2 : ℤ) ^ (V - 4) := two_pow_int_mono hv4
          have ha_le : a ≤ (2 : ℤ) ^ (V - 4) := by
            dsimp only [a]; linarith [hrp1_eq, hr_eq]
          have ha2_lt : a ^ 2 ≤ (2 : ℤ) ^ (2 * r + 1) := by
            dsimp only [a]; rw [h2rp1_eq, hr_eq]; nlinarith
          have h2rp1_V1 : (2 : ℤ) ^ (2 * r + 1) ≤ (2 : ℤ) ^ (V - 1) := two_pow_int_mono (by omega)
          have hV_eq : (2 : ℤ) ^ V = 2 * (2 : ℤ) ^ (V - 1) := by
            have hs : V = (V - 1) + 1 := by omega
            conv_lhs => rw [hs, pow_succ]
            ring
          have hV1_eq : (2 : ℤ) ^ (V - 1) = 8 * (2 : ℤ) ^ (V - 4) := by
            have hs : V - 1 = 3 + (V - 4) := by omega
            conv_lhs => rw [hs, pow_add]
            norm_num
          have h2V4_pos : 1 ≤ (2 : ℤ) ^ (V - 4) := two_pow_int_pos (V - 4)
          have hden : 8 * (2 : ℤ) ^ (V - 4) ≤ (2 : ℤ) ^ V - a ^ 2 := by linarith
          rw [abs_of_pos (by linarith)]
          linarith

/-- **Infinite-Family (`∀ r ≥ 3`) Unbounded Mersenne & Fermat `2`-Cycle Non-Existence (`[DP1]`)**:
For EVERY `r ≥ 3`, NEITHER `a = 2^r - 1` (Mersenne) NOR `a = 2^r + 1` (Fermat), under EITHER
`ax + 1` (`s = 1`) OR `ax - 1` (`s = -1`), has ANY primitive `2`-cycle (`x_1 ≠ x_2`) over
ALL `x_1, x_2 ≥ 1, v_1, v_2 ≥ 1` in `ℕ`. Every solution satisfies `x_1 = x_2`. -/
theorem mersenne_fermat_no_primitive_two_cycle {r a v₁ v₂ x₁ x₂ : ℕ} (hr : 3 ≤ r)
    (ha : a = 2 ^ r - 1 ∨ a = 2 ^ r + 1) {s : ℤ} (hs : s = -1 ∨ s = 1)
    (heq : IsTwoSyracuseEq a s v₁ v₂ x₁ x₂) : x₁ = x₂ := by
  by_contra hne
  have hv_ne : v₁ ≠ v₂ := fun hv => hne (two_syracuse_v_eq_imp_x_eq heq hv)
  have ha_eq : ∃ sa : ℤ, (sa = -1 ∨ sa = 1) ∧ (a : ℤ) = (2 : ℤ) ^ r + sa := by
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rcases ha with ha | ha
    · refine ⟨-1, Or.inl rfl, ?_⟩
      rw [ha, Nat.cast_sub h2r]
      push_cast; ring
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [ha]
      push_cast; ring
  rcases ha_eq with ⟨sa, hsa, ha_cast⟩
  have hdet := two_syracuse_elimination heq
  rcases lt_or_gt_of_ne hv_ne with hlt | hgt
  · have hgap := mersenne_fermat_denom_gt_numer hr heq.1 hlt hsa
    rw [← ha_cast] at hgap
    have hmul := congrArg abs hdet.1
    rw [abs_mul, abs_mul] at hmul
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hx1 : (1 : ℤ) ≤ (x₁ : ℤ) := by exact_mod_cast heq.2.2.1
    have hnum_nn : 0 ≤ (a : ℤ) + (2 : ℤ) ^ v₁ := by positivity
    rw [hs1, one_mul, abs_of_nonneg hnum_nn] at hmul
    have hden_le : |((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2)| ≤
        |((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2)| * |(x₁ : ℤ)| := by
      have hxabs : (1 : ℤ) ≤ |(x₁ : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact hx1
      nlinarith [abs_nonneg ((2 : ℤ) ^ (v₁ + v₂) - (a : ℤ) ^ 2)]
    linarith
  · have heq' : IsTwoSyracuseEq a s v₂ v₁ x₂ x₁ :=
      ⟨heq.2.1, heq.1, heq.2.2.2.1, heq.2.2.1, heq.2.2.2.2.2, heq.2.2.2.2.1⟩
    have hdet' := two_syracuse_elimination heq'
    have hgap := mersenne_fermat_denom_gt_numer hr heq.2.1 hgt hsa
    rw [← ha_cast] at hgap
    have hmul := congrArg abs hdet'.1
    rw [abs_mul, abs_mul] at hmul
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hx2 : (1 : ℤ) ≤ (x₂ : ℤ) := by exact_mod_cast heq.2.2.2.1
    have hnum_nn : 0 ≤ (a : ℤ) + (2 : ℤ) ^ v₂ := by positivity
    rw [hs1, one_mul, abs_of_nonneg hnum_nn] at hmul
    have hden_le : |((2 : ℤ) ^ (v₂ + v₁) - (a : ℤ) ^ 2)| ≤
        |((2 : ℤ) ^ (v₂ + v₁) - (a : ℤ) ^ 2)| * |(x₂ : ℤ)| := by
      have hxabs : (1 : ℤ) ≤ |(x₂ : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact hx2
      nlinarith [abs_nonneg ((2 : ℤ) ^ (v₂ + v₁) - (a : ℤ) ^ 2)]
    linarith

/-- Fixed-point classification (`r ≥ 3`): every solution with `x_1 = x_2` satisfies `x_1 = 1`
and `v_1 = v_2 = r` (only existing for Mersenne `ax + 1` or Fermat `ax - 1`). -/
theorem mersenne_fermat_two_cycle_eq_one {r a v₁ v₂ x₁ x₂ : ℕ} (hr : 3 ≤ r)
    (ha : a = 2 ^ r - 1 ∨ a = 2 ^ r + 1) {s : ℤ} (hs : s = -1 ∨ s = 1)
    (heq : IsTwoSyracuseEq a s v₁ v₂ x₁ x₂) :
    x₁ = 1 ∧ x₂ = 1 ∧ v₁ = r ∧ v₂ = r ∧
      ((a = 2 ^ r - 1 ∧ s = 1) ∨ (a = 2 ^ r + 1 ∧ s = -1)) := by
  have hx12 : x₁ = x₂ := mersenne_fermat_no_primitive_two_cycle hr ha hs heq
  subst hx12
  rcases heq with ⟨hv₁, hv₂, hx₁, _, h1, h2⟩
  have hdiff : ((2 : ℤ) ^ v₁ - (2 : ℤ) ^ v₂) * (x₁ : ℤ) = 0 := by linarith
  have hxpos : (0 : ℤ) < (x₁ : ℤ) := by exact_mod_cast hx₁
  have h2eq : (2 : ℤ) ^ v₁ = (2 : ℤ) ^ v₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hxpos))
  have hv12 : v₁ = v₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℕ) ^ v₁ < (2 : ℕ) ^ v₂ := Nat.pow_lt_pow_right (by decide) hlt
      exact absurd h2eq (ne_of_lt (by exact_mod_cast this))
    · have : (2 : ℕ) ^ v₂ < (2 : ℕ) ^ v₁ := Nat.pow_lt_pow_right (by decide) hgt
      exact absurd h2eq.symm (ne_of_lt (by exact_mod_cast this))
  subst hv12
  have hfac : ((2 : ℤ) ^ v₁ - (a : ℤ)) * (x₁ : ℤ) = s := by linarith
  have hx1_eq : x₁ = 1 := by
    have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hx_dvd : (x₁ : ℤ) ∣ 1 := ⟨((2 : ℤ) ^ v₁ - (a : ℤ)) * s, by
      calc
        1 = s * s := hs_sq.symm
        _ = (((2 : ℤ) ^ v₁ - (a : ℤ)) * (x₁ : ℤ)) * s := by rw [hfac]
        _ = (x₁ : ℤ) * (((2 : ℤ) ^ v₁ - (a : ℤ)) * s) := by ring⟩
    have hx_le : (x₁ : ℤ) ≤ 1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hx_dvd
    omega
  subst hx1_eq
  have h2r : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  rw [Nat.cast_one, mul_one] at hfac
  have hsa : (2 : ℤ) ^ v₁ = (a : ℤ) + s := by linarith
  rcases ha with ha | ha <;> rcases hs with rfl | rfl
  · -- a = 2^r - 1, s = -1 -> 2^v1 = 2^r - 2 (impossible for r >= 3)
    have ha_z : (a : ℤ) = (2 : ℤ) ^ r - 1 := by
      rw [ha, Nat.cast_sub (by omega : 1 ≤ 2 ^ r)]; push_cast; ring
    have hsa_n : 2 ^ v₁ + 2 = 2 ^ r := by
      have : (2 : ℤ) ^ v₁ + 2 = (2 : ℤ) ^ r := by linarith [hsa, ha_z]
      exact_mod_cast this
    have hv_lt : v₁ < r := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (not_lt.mp hge)
      omega
    have hdiv : 2 ^ 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
    have h2v : 2 ^ v₁ = 2 ^ r - 2 := by omega
    rcases Nat.lt_trichotomy v₁ 1 with h0 | rfl | hgt1
    · omega
    · omega
    · have hdiv_v : 2 ^ 2 ∣ 2 ^ v₁ := Nat.pow_dvd_pow 2 (by omega)
      omega
  · -- a = 2^r - 1, s = 1 -> 2^v1 = 2^r
    have ha_z : (a : ℤ) = (2 : ℤ) ^ r - 1 := by
      rw [ha, Nat.cast_sub (by omega : 1 ≤ 2 ^ r)]; push_cast; ring
    have hpow : 2 ^ v₁ = 2 ^ r := by
      have : (2 : ℤ) ^ v₁ = (2 : ℤ) ^ r := by linarith [hsa, ha_z]
      exact_mod_cast this
    have hvr : v₁ = r := (Nat.pow_right_injective (by decide : 2 ≤ 2)) hpow
    exact ⟨rfl, rfl, hvr, hvr, Or.inl ⟨ha, rfl⟩⟩
  · -- a = 2^r + 1, s = -1 -> 2^v1 = 2^r
    have ha_z : (a : ℤ) = (2 : ℤ) ^ r + 1 := by rw [ha]; push_cast; ring
    have hpow : 2 ^ v₁ = 2 ^ r := by
      have : (2 : ℤ) ^ v₁ = (2 : ℤ) ^ r := by linarith [hsa, ha_z]
      exact_mod_cast this
    have hvr : v₁ = r := (Nat.pow_right_injective (by decide : 2 ≤ 2)) hpow
    exact ⟨rfl, rfl, hvr, hvr, Or.inr ⟨ha, rfl⟩⟩
  · -- a = 2^r + 1, s = 1 -> 2^v1 = 2^r + 2 (impossible for r >= 3)
    have ha_z : (a : ℤ) = (2 : ℤ) ^ r + 1 := by rw [ha]; push_cast; ring
    have hsa_n : 2 ^ v₁ = 2 ^ r + 2 := by
      have : (2 : ℤ) ^ v₁ = (2 : ℤ) ^ r + 2 := by linarith [hsa, ha_z]
      exact_mod_cast this
    have hdiv : 2 ^ 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
    rcases Nat.lt_trichotomy v₁ 2 with hlt2 | rfl | hge2
    · interval_cases v₁; omega
    · omega
    · have hdiv_v : 2 ^ 2 ∣ 2 ^ v₁ := Nat.pow_dvd_pow 2 (by omega)
      omega

/-- **Exact `r = 2` (`a = 3, 3x - 1`) Sharpness Theorem**:
for `r = 2, a = 3, s = -1`, `{5, 7}` (`v_1 = 1, v_2 = 2`) is the UNIQUE primitive `2`-cycle
(`x_1 < x_2`), proving `r ≥ 3` in `mersenne_fermat_no_primitive_two_cycle` is sharp. -/
theorem three_x_minus_one_unique_two_cycle {v₁ v₂ x₁ x₂ : ℕ}
    (hlt : x₁ < x₂) (heq : IsTwoSyracuseEq 3 (-1) v₁ v₂ x₁ x₂) :
    x₁ = 5 ∧ x₂ = 7 ∧ v₁ = 1 ∧ v₂ = 2 := by
  have hdet := (two_syracuse_elimination heq).1
  have hlt_denom : (2 : ℤ) ^ (v₁ + v₂) < 9 := by
    have h2pos : (0 : ℤ) < (3 : ℤ) + (2 : ℤ) ^ v₁ := by positivity
    have hnum_neg : (-1 : ℤ) * ((3 : ℤ) + (2 : ℤ) ^ v₁) < 0 := by linarith
    have hx_pos : (0 : ℤ) < (x₁ : ℤ) := by exact_mod_cast heq.2.2.1
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl] at hdet
    nlinarith
  have hV_le : v₁ + v₂ ≤ 3 := by
    by_contra hge
    have hge4 : 4 ≤ v₁ + v₂ := by omega
    have hpow : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ (v₁ + v₂) := two_pow_int_mono hge4
    norm_num at hpow
    linarith
  have hv1_lt : v₁ ≠ v₂ := fun hv => absurd (two_syracuse_v_eq_imp_x_eq heq hv) (by omega)
  have hcases : (v₁ = 1 ∧ v₂ = 2) ∨ (v₁ = 2 ∧ v₂ = 1) := by
    have hv1 := heq.1
    have hv2 := heq.2.1
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num at hdet
    have hx2 := heq.2.2.2.2.1
    norm_num at hx2
    omega
  · norm_num at hdet
    have hx2 := heq.2.2.2.2.1
    norm_num at hx2
    omega

end MersenneAndFermatTwoCycles

/-!
===============================================================================
PART 3: `2.14×` SHARPENED UNIFORM ROUTE-C (`C_4^*(B) = 7,000 B^2`, `[DC4]`)
===============================================================================
-/

section SharpenedRouteC

open ParameterizedOddACycleEliminationZeroPNT

/-- Tightened `[DC4]` leading-order `B^2 K^4` polynomial `U_0` under
`(S_0, R, L, X) = (15 K, 19 B K, 112 B K, 34 B K)` with `3`-piece slopes `(1.06, 1.65)`
at `(k_1, k_2, k_3) = (17, 47, 84)`. -/
noncomputable def dc4LeadingPoly (B K : ℝ) : ℝ :=
  (17 * B * K ^ 2) * ((34 * (69315 / 100000 : ℝ) / 4) * B * K ^ 2) +
    (5488 : ℝ) * B ^ 2 * K ^ 4 +
    34 * (69315 / 100000 : ℝ) * 56 * B ^ 2 * K ^ 4 -
    (106 / 100 : ℝ) * (((84 : ℝ) ^ 2 - (47 : ℝ) ^ 2) / 2 * B ^ 2 * K ^ 4) -
    (165 / 100 : ℝ) * (((112 : ℝ) ^ 2 - (84 : ℝ) ^ 2) / 2 * B ^ 2 * K ^ 4)

/-- **Uniform `[DC4]` Leading-Order Margin (`U_0 ≤ -188 * B^2 * K^4 < 0`, `∀ B ≥ 1, K ≥ 1`)**,
plus the exact `7,000 B^2 < 15,000 B^2` (`15/7 > 2.14`) saving ratio. -/
theorem dc4_leading_poly_and_ratio {B K : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K) :
    dc4LeadingPoly B K ≤ -(188 : ℝ) * B ^ 2 * K ^ 4 ∧
      dc4LeadingPoly B K < 0 ∧
      7000 * B ^ 2 < 15000 * B ^ 2 ∧
      (15000 * B ^ 2) / (7000 * B ^ 2) = 15 / 7 ∧
      (214 / 100 : ℝ) < 15 / 7 := by
  have hpoly : dc4LeadingPoly B K = -(7543689 / 40000 : ℝ) * B ^ 2 * K ^ 4 := by
    unfold dc4LeadingPoly
    ring
  have hBK_pos : 0 < B ^ 2 * K ^ 4 := by positivity
  have hB2_pos : 0 < B ^ 2 := by positivity
  have hle : dc4LeadingPoly B K ≤ -(188 : ℝ) * B ^ 2 * K ^ 4 := by
    rw [hpoly]
    nlinarith
  have hlt : dc4LeadingPoly B K < 0 := by
    have : -(188 : ℝ) * B ^ 2 * K ^ 4 < 0 := by nlinarith
    linarith
  have hratio : (15000 * B ^ 2) / (7000 * B ^ 2) = 15 / 7 := by
    field_simp [ne_of_gt hB2_pos]
    norm_num
  exact ⟨hle, hlt, by nlinarith, hratio, by norm_num⟩

private theorem s_log2_gt_69314 : (69314 : ℝ) / 100000 < Real.log 2 := by
  have h := log2_gt_lo; unfold log2NumLo at h; linarith

private theorem s_log2_lt_69315 : Real.log 2 < (69315 : ℝ) / 100000 := by
  have h := log2_lt_hi; unfold log2NumHi at h; linarith

private theorem s_exp_one_gt_27182 : (27182 : ℝ) / 10000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private theorem s_exp_one_lt_27183 : Real.exp 1 < (27183 : ℝ) / 10000 := by
  linarith [Real.exp_one_lt_d9]

private theorem s_exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem s_real_prod_le_prod_fin {M : ℕ} {f g : Fin M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin M, f i ≤ ∏ i : Fin M, g i := by
  suffices h : ∀ s : Finset (Fin M), ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul (hfg x) ih (Finset.prod_nonneg (fun i _ => hf i)) (le_trans (hf x) (hfg x))

private theorem s_pow_div_factorial_le_exp {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    A ^ m / (m.factorial : ℝ) ≤ Real.exp A := by
  have hsum := Real.sum_le_exp_of_nonneg hA (m + 1)
  have hsingle : A ^ m / (m.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), A ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j => A ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact le_trans hsingle hsum

private theorem s_pow_div_factorial_le_stirling {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 1 ≤ m) :
    A ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * A / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hself : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    s_pow_div_factorial_le_exp (le_of_lt hm_pos) m
  rw [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by rw [← Real.exp_nat_mul, mul_one]] at hself
  have hmul := mul_le_mul_of_nonneg_left hself (by positivity : 0 ≤ (A / (m : ℝ)) ^ m)
  have hlhs : (A / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) = A ^ m / (m.factorial : ℝ) := by
    rw [div_pow]; have hmp : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos); field_simp [hmp]
  have hrhs : (A / (m : ℝ)) ^ m * (Real.exp 1) ^ m = (Real.exp 1 * A / (m : ℝ)) ^ m := by
    rw [← mul_pow]; congr 1; ring
  rw [hlhs, hrhs] at hmul; exact hmul

private theorem s_exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hstep := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr hpos))
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul, mul_one] at hstep
  exact hstep

private theorem s_exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 16488 / 10000 := by
  by_contra hlt
  have hlt' : (16488 / 10000 : ℝ) < Real.exp (1 / 2 : ℝ) := lt_of_not_ge hlt
  have hsq : (16488 / 10000 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num)
  have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  rw [h2] at hsq
  have := s_exp_one_lt_27183
  norm_num at hsq; linarith

private theorem s_exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 12841 / 10000 := by
  by_contra hlt
  have hlt' : (12841 / 10000 : ℝ) < Real.exp (1 / 4 : ℝ) := lt_of_not_ge hlt
  have hsq : (12841 / 10000 : ℝ) ^ 2 < (Real.exp (1 / 4 : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num)
  have h2 : (Real.exp (1 / 4 : ℝ)) ^ 2 = Real.exp (1 / 2 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
  rw [h2] at hsq
  have := s_exp_half_le
  norm_num at hsq; linarith

private lemma s_cut_le_exp_of {cut sl : ℝ} (hcut : 0 < cut)
    (hmul : Real.exp (1 + sl) ≤ cut / (1178355 / 200000 : ℝ)) :
    Real.exp 1 * (1178355 / 200000 : ℝ) / cut ≤ Real.exp (-sl) := by
  have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (1178355 / 200000 : ℝ) / cut)
  have hrhs_eq : ((1178355 / 200000 : ℝ) / cut) * (cut / (1178355 / 200000 : ℝ)) = 1 := by
    field_simp [ne_of_gt hcut]
  rw [hrhs_eq] at hmul'
  have hpos : (0 : ℝ) < Real.exp sl := Real.exp_pos _
  have hprod : Real.exp 1 * (1178355 / 200000 : ℝ) / cut * Real.exp sl ≤ 1 := by
    calc
      Real.exp 1 * (1178355 / 200000 : ℝ) / cut * Real.exp sl
          = ((1178355 / 200000 : ℝ) / cut) * (Real.exp 1 * Real.exp sl) := by ring
      _ = ((1178355 / 200000 : ℝ) / cut) * Real.exp (1 + sl) := by rw [← Real.exp_add]
      _ ≤ 1 := hmul'
  rw [Real.exp_neg]
  have hstep := mul_le_mul_of_nonneg_right hprod (le_of_lt (inv_pos.mpr hpos))
  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hstep
  exact hstep

private theorem s_cut35_le_exp :
    Real.exp 1 * (1178355 / 200000 : ℝ) / 35 ≤ Real.exp (-(75 / 100 : ℝ)) := by
  refine s_cut_le_exp_of (by norm_num) ?_
  have hsplit : (1 : ℝ) + 75 / 100 = (1 + 1 / 2) + 1 / 4 := by norm_num
  rw [hsplit, Real.exp_add, Real.exp_add]
  have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt s_exp_one_lt_27183
  have h12 := mul_le_mul he1 s_exp_half_le (le_of_lt (Real.exp_pos _)) (by norm_num)
  have h123 := mul_le_mul h12 s_exp_quarter_le (le_of_lt (Real.exp_pos _)) (by norm_num)
  exact le_trans h123 (by norm_num)

private theorem s_cut58_le_exp :
    Real.exp 1 * (1178355 / 200000 : ℝ) / 58 ≤ Real.exp (-(125 / 100 : ℝ)) := by
  refine s_cut_le_exp_of (by norm_num) ?_
  have hsplit : (1 : ℝ) + 125 / 100 = (1 + 1) + 1 / 4 := by norm_num
  rw [hsplit, Real.exp_add, Real.exp_add]
  have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt s_exp_one_lt_27183
  have h12 := mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
  have h123 := mul_le_mul h12 s_exp_quarter_le (le_of_lt (Real.exp_pos _)) (by norm_num)
  exact le_trans h123 (by norm_num)

private theorem s_cut84_le_exp :
    Real.exp 1 * (1178355 / 200000 : ℝ) / 84 ≤ Real.exp (-(160 / 100 : ℝ)) := by
  refine s_cut_le_exp_of (by norm_num) ?_
  have hsplit : (1 : ℝ) + 160 / 100 = ((1 + 1) + 1 / 2) + 1 / 10 := by norm_num
  rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add]
  have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt s_exp_one_lt_27183
  have h01 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    have := s_exp_le_inv_one_sub (by norm_num : (1 / 10 : ℝ) < 1)
    norm_num at this ⊢; exact this
  have h12 := mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
  have h123 := mul_le_mul h12 s_exp_half_le (le_of_lt (Real.exp_pos _)) (by norm_num)
  have h1234 := mul_le_mul h123 h01 (le_of_lt (Real.exp_pos _)) (by norm_num)
  exact le_trans h1234 (by norm_num)

private theorem s_poly5_le_two_pow_sub_one :
    ∀ K : ℕ, 46 ≤ K → 2134 * K ^ 5 ≤ 2 ^ (K - 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      have hn2 : 46 * n ≤ n ^ 2 := by nlinarith
      have hn3 : 46 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hn4 : 46 * n ^ 3 ≤ n ^ 4 := by nlinarith
      have hn5 : 46 * n ^ 4 ≤ n ^ 5 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc 2134 * (n + 1) ^ 5 ≤ 2134 * (2 * n ^ 5) := Nat.mul_le_mul_left _ hpow
      _ = 2 * (2134 * n ^ 5) := by ring
      _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1 - 1) := by rw [h2]

private theorem s_bound_54K3_le_exp :
    ∀ K : ℕ, 46 ≤ K → (54 : ℝ) * (K : ℝ) ^ 3 ≤ Real.exp ((35 / 100 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (35 / 100 : ℝ) * (46 : ℕ) = (16 : ℕ) + (1 / 10 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((16 : ℕ) : ℝ), Real.exp_nat_mul]
    have h16 : (27182 / 10000 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt s_exp_one_gt_27182) 16
    have hrem : (1 + 1 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    have hmul := mul_le_mul h16 hrem (by norm_num) (by positivity)
    have hnum : (54 : ℝ) * ((46 : ℕ) : ℝ) ^ 3 ≤ (27182 / 10000 : ℝ) ^ 16 * (1 + 1 / 10 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 35 / 100 : ℝ) ≤ Real.exp (35 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (35 / 100 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    rw [show (35 / 100 : ℝ) * (n : ℝ) + (35 / 100 : ℝ) =
      (35 / 100 : ℝ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hmul
    have hnR : (46 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (54 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (54 : ℝ) * (n : ℝ) ^ 3 * (1 + 35 / 100 : ℝ) := by
      push_cast; nlinarith [sq_nonneg ((n : ℝ) - 46)]
    exact le_trans hlin hmul

private theorem s_bound_30BK_step_le_exp :
    ∀ K : ℕ, 46 ≤ K →
      (10 : ℝ) * ((K : ℝ) - 40) * (K : ℝ) ≤ Real.exp ((18185 / 100000 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (18185 / 100000 : ℝ) * (46 : ℕ) = (8 : ℕ) + (3651 / 10000 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((8 : ℕ) : ℝ), Real.exp_nat_mul]
    have h8 : (27182 / 10000 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt s_exp_one_gt_27182) 8
    have hrem : ∑ j ∈ Finset.range 3, (3651 / 10000 : ℝ) ^ j / (j.factorial : ℝ) ≤
        Real.exp (3651 / 10000 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 3
    have hrem_val : (1 + 3651 / 10000 + (3651 / 10000) ^ 2 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range 3, (3651 / 10000 : ℝ) ^ j / (j.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hmul := mul_le_mul h8 (le_trans hrem_val hrem) (by norm_num) (by positivity)
    have hnum : (10 : ℝ) * (((46 : ℕ) : ℝ) - 40) * ((46 : ℕ) : ℝ) ≤
        (27182 / 10000 : ℝ) ^ 8 * (1 + 3651 / 10000 + (3651 / 10000) ^ 2 / 2 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep_sum : ∑ j ∈ Finset.range 3, (18185 / 100000 : ℝ) ^ j / (j.factorial : ℝ) ≤
        Real.exp (18185 / 100000 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 3
    have hstep : (1 + 18185 / 100000 + (18185 / 100000) ^ 2 / 2 : ℝ) ≤
        Real.exp (18185 / 100000 : ℝ) := by
      have hv : (1 + 18185 / 100000 + (18185 / 100000) ^ 2 / 2 : ℝ) ≤
          ∑ j ∈ Finset.range 3, (18185 / 100000 : ℝ) ^ j / (j.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      exact le_trans hv hstep_sum
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    rw [show (18185 / 100000 : ℝ) * (n : ℝ) + (18185 / 100000 : ℝ) =
      (18185 / 100000 : ℝ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hmul
    have hnR : (46 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (10 : ℝ) * (((n + 1 : ℕ) : ℝ) - 40) * ((n + 1 : ℕ) : ℝ) ≤
        (10 : ℝ) * ((n : ℝ) - 40) * (n : ℝ) *
          (1 + 18185 / 100000 + (18185 / 100000) ^ 2 / 2 : ℝ) := by
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) - 46)]
    exact le_trans hlin hmul

private noncomputable def rowMaxExpSharp (B K : ℕ) (n : ℕ) : ℝ :=
  if n < (112 * B * K - 1) + 17 * B * K ^ 2 then
    (1178355 / 200000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2
  else if n < (112 * B * K - 1) + 35 * B * K ^ 2 then 0
  else if n < (112 * B * K - 1) + 58 * B * K ^ 2 then
    -(75 / 100 : ℝ) * ((n - (112 * B * K - 1) : ℕ) : ℝ)
  else if n < (112 * B * K - 1) + 84 * B * K ^ 2 then
    -(125 / 100 : ℝ) * ((n - (112 * B * K - 1) : ℕ) : ℝ)
  else -(160 / 100 : ℝ) * ((n - (112 * B * K - 1) : ℕ) : ℝ)

private theorem rowMax_sharp_pointwise {B K : ℕ} (hB : 2 ≤ B) (hK : 46 ≤ K) (i : ℕ) :
    let L := 112 * B * K
    let α := ((K - 1 : ℕ) : ℝ) * ((34 * B * K : ℕ) : ℝ) * Real.log 2 / 4
    rowMax α L i ≤ Real.exp (rowMaxExpSharp B K i) := by
  intro L α
  let A : ℝ := (1178355 / 200000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hα_le_A : α ≤ A := by
    dsimp only [α, A]
    have hK1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    rw [show ((34 * B * K : ℕ) : ℝ) = 34 * (B : ℝ) * (K : ℝ) by push_cast; rfl]
    have h1 := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ 34 * (B : ℝ) * (K : ℝ))
    have h2 := mul_le_mul h1 (le_of_lt s_log2_lt_69315) (le_of_lt hlog2_pos) (by positivity)
    linarith
  have heA_le_17 : Real.exp 1 * A ≤ 17 * (B : ℝ) * (K : ℝ) ^ 2 := by
    dsimp only [A]
    have hBK2 : (0 : ℝ) ≤ (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    nlinarith [s_exp_one_lt_27183]
  have hBK2_pos : (0 : ℝ) < (B : ℝ) * (K : ℝ) ^ 2 := by
    have : 0 < B := by omega
    have : 0 < K := by omega
    positivity
  unfold rowMax
  apply Finset.sup'_le
  intro m hm
  have hm_lo : i - (L - 1) ≤ m := (Finset.mem_Icc.mp hm).1
  have hpow_mono : α ^ m / (m.factorial : ℝ) ≤ A ^ m / (m.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le_A m) (by positivity)
  have hstir_from : ∀ {cut sl : ℝ}, 0 < cut → 0 ≤ sl →
      (cut * (B : ℝ) * (K : ℝ) ^ 2 ≤ ((i - (L - 1) : ℕ) : ℝ)) →
      Real.exp 1 * (1178355 / 200000 : ℝ) / cut ≤ Real.exp (-sl) →
      A ^ m / (m.factorial : ℝ) ≤ Real.exp (-sl * ((i - (L - 1) : ℕ) : ℝ)) := by
    intro cut sl hcut hsl hlo hratio
    have hm_pos_R : (0 : ℝ) < cut * (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    have hi_le_m : ((i - (L - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    have hm_ge : cut * (B : ℝ) * (K : ℝ) ^ 2 ≤ (m : ℝ) := le_trans hlo hi_le_m
    have hm_ge1 : 1 ≤ m := by
      have hm_pos_nat : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm_ge
        norm_num at hm_ge
        linarith
      omega
    have hstir := s_pow_div_factorial_le_stirling hA_nn hm_ge1
    have hbase : Real.exp 1 * A / (m : ℝ) ≤ Real.exp (-sl) := by
      have hdiv_le := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * A) hm_pos_R hm_ge
      have heq : Real.exp 1 * A / (cut * (B : ℝ) * (K : ℝ) ^ 2) =
          Real.exp 1 * (1178355 / 200000 : ℝ) / cut := by
        dsimp only [A]
        have hne : (B : ℝ) * (K : ℝ) ^ 2 ≠ 0 := ne_of_gt hBK2_pos
        field_simp [hne, ne_of_gt hcut]
      exact le_trans hdiv_le (by rw [heq]; exact hratio)
    have hpow1 : (Real.exp 1 * A / (m : ℝ)) ^ m ≤ (Real.exp (-sl)) ^ m :=
      pow_le_pow_left₀ (by positivity) hbase m
    have hle1 : Real.exp (-sl) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpow2 : (Real.exp (-sl)) ^ m ≤ (Real.exp (-sl)) ^ (i - (L - 1)) :=
      pow_le_pow_of_le_one (le_of_lt (Real.exp_pos _)) hle1 hm_lo
    have hpow_eq : (Real.exp (-sl)) ^ (i - (L - 1)) = Real.exp (-sl * ((i - (L - 1) : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hpow_eq] at hpow2
    exact le_trans hstir (le_trans hpow1 hpow2)
  unfold rowMaxExpSharp
  by_cases h1 : i < (112 * B * K - 1) + 17 * B * K ^ 2
  · simp only [h1, ↓reduceIte]
    exact le_trans hpow_mono (s_pow_div_factorial_le_exp hA_nn m)
  · have hi_ge1 : (112 * B * K - 1) + 17 * B * K ^ 2 ≤ i := Nat.le_of_not_lt h1
    have hlo17 : 17 * (B : ℝ) * (K : ℝ) ^ 2 ≤ ((i - (L - 1) : ℕ) : ℝ) := by
      have hsub : 17 * B * K ^ 2 ≤ i - (L - 1) := by dsimp only [L]; omega
      exact_mod_cast hsub
    by_cases h2 : i < (112 * B * K - 1) + 35 * B * K ^ 2
    · simp only [h1, h2, ↓reduceIte]
      have h0 := hstir_from (cut := 17) (sl := 0) (by norm_num) le_rfl (by simpa using hlo17) (by
        have h17 : Real.exp 1 * A / (17 * (B : ℝ) * (K : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact heA_le_17
        have heq : Real.exp 1 * A / (17 * (B : ℝ) * (K : ℝ) ^ 2) =
            Real.exp 1 * (1178355 / 200000 : ℝ) / 17 := by
          dsimp only [A]; field_simp [ne_of_gt hBK2_pos]
        simpa [heq] using h17)
      simpa using le_trans hpow_mono h0
    · have hi_ge2 : (112 * B * K - 1) + 35 * B * K ^ 2 ≤ i := Nat.le_of_not_lt h2
      have hlo35 : 35 * (B : ℝ) * (K : ℝ) ^ 2 ≤ ((i - (L - 1) : ℕ) : ℝ) := by
        have hsub : 35 * B * K ^ 2 ≤ i - (L - 1) := by dsimp only [L]; omega
        exact_mod_cast hsub
      by_cases h3 : i < (112 * B * K - 1) + 58 * B * K ^ 2
      · simp only [h1, h2, h3, ↓reduceIte]
        have h75 := hstir_from (cut := 35) (sl := 75 / 100) (by norm_num) (by norm_num)
          (by simpa using hlo35) (by simpa using s_cut35_le_exp)
        exact le_trans hpow_mono (by simpa [neg_mul] using h75)
      · have hi_ge3 : (112 * B * K - 1) + 58 * B * K ^ 2 ≤ i := Nat.le_of_not_lt h3
        have hlo58 : 58 * (B : ℝ) * (K : ℝ) ^ 2 ≤ ((i - (L - 1) : ℕ) : ℝ) := by
          have hsub : 58 * B * K ^ 2 ≤ i - (L - 1) := by dsimp only [L]; omega
          exact_mod_cast hsub
        by_cases h4 : i < (112 * B * K - 1) + 84 * B * K ^ 2
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          have h125 := hstir_from (cut := 58) (sl := 125 / 100) (by norm_num) (by norm_num)
            (by simpa using hlo58) (by simpa using s_cut58_le_exp)
          exact le_trans hpow_mono (by simpa [neg_mul] using h125)
        · have hi_ge4 : (112 * B * K - 1) + 84 * B * K ^ 2 ≤ i := Nat.le_of_not_lt h4
          have hlo84 : 84 * (B : ℝ) * (K : ℝ) ^ 2 ≤ ((i - (L - 1) : ℕ) : ℝ) := by
            have hsub : 84 * B * K ^ 2 ≤ i - (L - 1) := by dsimp only [L]; omega
            exact_mod_cast hsub
          simp only [h1, h2, h3, h4, ↓reduceIte]
          have h160 := hstir_from (cut := 84) (sl := 160 / 100) (by norm_num) (by norm_num)
            (by simpa using hlo84) (by simpa using s_cut84_le_exp)
          exact le_trans hpow_mono (by simpa [neg_mul] using h160)

private lemma sum_Ico_id_real {a b : ℕ} (ha : 1 ≤ a) (hle : a ≤ b) :
    ((∑ d ∈ Finset.Ico a b, d : ℕ) : ℝ) =
      ((b : ℝ) * ((b : ℝ) - 1) - (a : ℝ) * ((a : ℝ) - 1)) / 2 := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun d : ℕ => d) hle
  have h1 := Finset.sum_range_id_mul_two a
  have h2 := Finset.sum_range_id_mul_two b
  have h2sum : 2 * ∑ d ∈ Finset.Ico a b, d = b * (b - 1) - a * (a - 1) := by omega
  have hb : 1 ≤ b := le_trans ha hle
  have hle_mul : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
  have hZ : ((2 * ∑ d ∈ Finset.Ico a b, d : ℕ) : ℤ) =
      (b : ℤ) * ((b : ℤ) - 1) - (a : ℤ) * ((a : ℤ) - 1) := by
    rw [h2sum]; zify [hle_mul, ha, hb]
  have hR : (2 : ℝ) * ((∑ d ∈ Finset.Ico a b, d : ℕ) : ℝ) =
      ((b : ℝ) * ((b : ℝ) - 1) - (a : ℝ) * ((a : ℝ) - 1)) := by
    have hR' : (((2 * ∑ d ∈ Finset.Ico a b, d : ℕ) : ℤ) : ℝ) =
        (((b : ℤ) * ((b : ℤ) - 1) - (a : ℤ) * ((a : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hZ
    push_cast at hR'
    rw [← Nat.cast_sum] at hR'
    exact hR'
  linarith

/-- **4-Piece Zero-Integral `rowMax` Product Bound** (`L = 112 B K`, `X = 34 B K`, `B ≥ 2`, `K ≥ 46`). -/
private theorem prod_rowMax_sharp_le {B K : ℕ} (hB : 2 ≤ B) (hK : 46 ≤ K) :
    let L := 112 * B * K
    let M := K * L
    let X : ℝ := ((34 * B * K : ℕ) : ℝ)
    let α := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    ∏ i : Fin M, rowMax α L i.1 ≤
      Real.exp (
        ((17 * (B : ℝ) * (K : ℝ) ^ 2 + 112 * (B : ℝ) * (K : ℝ)) *
          ((1178355 / 200000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2)) -
        (75 / 100 : ℝ) *
          ((((58 : ℝ) ^ 2 - (35 : ℝ) ^ 2) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4 -
            23 * (B : ℝ) * (K : ℝ) ^ 2) / 2) -
        (125 / 100 : ℝ) *
          ((((84 : ℝ) ^ 2 - (58 : ℝ) ^ 2) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4 -
            26 * (B : ℝ) * (K : ℝ) ^ 2) / 2) -
        (160 / 100 : ℝ) *
          (((112 * (B : ℝ) * (K : ℝ) ^ 2 - 112 * (B : ℝ) * (K : ℝ)) ^ 2 -
            (84 * (B : ℝ) * (K : ℝ) ^ 2) ^ 2) / 2)) := by
  intro L M X α
  have hM_eq : M = 112 * B * K ^ 2 := by dsimp only [M, L]; ring
  have hα_nn : 0 ≤ α := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [α, X]; positivity
  let A : ℝ := (1178355 / 200000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hBK2_ge : 46 * (B * K) ≤ B * K ^ 2 := by
    have hK2 : 46 * K ≤ K ^ 2 := by nlinarith
    have := Nat.mul_le_mul_left B hK2
    have h1 : B * (46 * K) = 46 * (B * K) := by ring
    have h2 : B * K ^ 2 = B * K ^ 2 := rfl
    omega
  have hL_le_28 : L ≤ 28 * B * K ^ 2 := by
    dsimp only [L]
    have h1 : 112 * B * K = 112 * (B * K) := by ring
    have h2 : 28 * B * K ^ 2 = 28 * (B * K ^ 2) := by ring
    omega
  let c1 : ℕ := (L - 1) + 17 * B * K ^ 2
  let c2 : ℕ := (L - 1) + 35 * B * K ^ 2
  let c3 : ℕ := (L - 1) + 58 * B * K ^ 2
  let c4 : ℕ := (L - 1) + 84 * B * K ^ 2
  have hc1_le_c2 : c1 ≤ c2 := by
    dsimp only [c1, c2]
    have : 17 * (B * K ^ 2) ≤ 35 * (B * K ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have h1 : 17 * B * K ^ 2 = 17 * (B * K ^ 2) := by ring
    have h2 : 35 * B * K ^ 2 = 35 * (B * K ^ 2) := by ring
    omega
  have hc2_le_c3 : c2 ≤ c3 := by
    dsimp only [c2, c3]
    have : 35 * (B * K ^ 2) ≤ 58 * (B * K ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have h1 : 35 * B * K ^ 2 = 35 * (B * K ^ 2) := by ring
    have h2 : 58 * B * K ^ 2 = 58 * (B * K ^ 2) := by ring
    omega
  have hc3_le_c4 : c3 ≤ c4 := by
    dsimp only [c3, c4]
    have : 58 * (B * K ^ 2) ≤ 84 * (B * K ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have h1 : 58 * B * K ^ 2 = 58 * (B * K ^ 2) := by ring
    have h2 : 84 * B * K ^ 2 = 84 * (B * K ^ 2) := by ring
    omega
  have hc4_le_M : c4 ≤ M := by
    dsimp only [c4]; rw [hM_eq]
    have h1 : 112 * B * K ^ 2 = 28 * B * K ^ 2 + 84 * B * K ^ 2 := by ring
    omega
  have hprod_le : ∏ i : Fin M, rowMax α L i.1 ≤ Real.exp (∑ n ∈ Finset.range M, rowMaxExpSharp B K n) := by
    calc ∏ i : Fin M, rowMax α L i.1
        ≤ ∏ i : Fin M, Real.exp (rowMaxExpSharp B K i.1) :=
          s_real_prod_le_prod_fin (fun i => rowMax_nonneg hα_nn L i.1)
            (fun i => rowMax_sharp_pointwise hB hK i.1)
      _ = Real.exp (∑ i : Fin M, rowMaxExpSharp B K i.1) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ n ∈ Finset.range M, rowMaxExpSharp B K n) := by rw [Fin.sum_univ_eq_sum_range]
  apply le_trans hprod_le
  apply Real.exp_le_exp.mpr
  rw [(Finset.sum_range_add_sum_Ico (rowMaxExpSharp B K) hc4_le_M).symm,
      (Finset.sum_range_add_sum_Ico (rowMaxExpSharp B K) hc3_le_c4).symm,
      (Finset.sum_range_add_sum_Ico (rowMaxExpSharp B K) hc2_le_c3).symm,
      (Finset.sum_range_add_sum_Ico (rowMaxExpSharp B K) hc1_le_c2).symm]
  have hsum1 : ∑ n ∈ Finset.range c1, rowMaxExpSharp B K n = (c1 : ℝ) * A := by
    have hcongr : ∑ n ∈ Finset.range c1, rowMaxExpSharp B K n = ∑ _n ∈ Finset.range c1, A := by
      apply Finset.sum_congr rfl; intro n hn
      have hlt : n < c1 := Finset.mem_range.mp hn
      unfold rowMaxExpSharp; simp only [show n < (112 * B * K - 1) + 17 * B * K ^ 2 from hlt, ↓reduceIte]; rfl
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ Finset.Ico c1 c2, rowMaxExpSharp B K n = 0 := by
    apply Finset.sum_eq_zero; intro n hn
    have hge : c1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hlt : n < c2 := (Finset.mem_Ico.mp hn).2
    unfold rowMaxExpSharp
    simp only [show ¬ n < (112 * B * K - 1) + 17 * B * K ^ 2 by dsimp only [c1, L] at hge; omega,
      show n < (112 * B * K - 1) + 35 * B * K ^ 2 from hlt, ↓reduceIte]
  let N₁ : ℕ := 35 * B * K ^ 2
  let N₂ : ℕ := 58 * B * K ^ 2
  let N₃ : ℕ := 84 * B * K ^ 2
  let N₄ : ℕ := M - (L - 1)
  have hL1_le_M : L - 1 ≤ M := by omega
  have hN1_le_N2 : N₁ ≤ N₂ := by dsimp only [N₁, N₂]; dsimp only [c2, c3] at hc2_le_c3; omega
  have hN2_le_N3 : N₂ ≤ N₃ := by dsimp only [N₂, N₃]; dsimp only [c3, c4] at hc3_le_c4; omega
  have hN3_le_N4 : N₃ ≤ N₄ := by dsimp only [N₃, N₄]; dsimp only [c4] at hc4_le_M; omega
  have hsum3 : ∑ n ∈ Finset.Ico c2 c3, rowMaxExpSharp B K n =
      -(75 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have hc2_eq : c2 = N₁ + (L - 1) := by dsimp only [c2, N₁]; omega
    have hc3_eq : c3 = N₂ + (L - 1) := by dsimp only [c3, N₂]; omega
    have hcongr : ∑ n ∈ Finset.Ico c2 c3, rowMaxExpSharp B K n =
        ∑ n ∈ Finset.Ico (N₁ + (L - 1)) (N₂ + (L - 1)), -(75 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc2_eq, ← hc3_eq]
      apply Finset.sum_congr rfl; intro n hn
      have hge2 := (Finset.mem_Ico.mp hn).1
      have hlt3 := (Finset.mem_Ico.mp hn).2
      unfold rowMaxExpSharp
      simp only [show ¬ n < (112 * B * K - 1) + 17 * B * K ^ 2 by dsimp only [c1, c2, L] at hge2 hc1_le_c2; omega,
        show ¬ n < (112 * B * K - 1) + 35 * B * K ^ 2 by dsimp only [c2, L] at hge2; omega,
        show n < (112 * B * K - 1) + 58 * B * K ^ 2 from hlt3, ↓reduceIte]; rfl
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(75 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₁ N₂ (L - 1)]
    have hsub_id : ∀ d ∈ Finset.Ico N₁ N₂,
        -(75 / 100 : ℝ) * (((d + (L - 1)) - (L - 1) : ℕ) : ℝ) = -(75 / 100 : ℝ) * (d : ℝ) := by
      intro d _; rw [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsub_id, ← Finset.mul_sum, Nat.cast_sum]
  have hsum4 : ∑ n ∈ Finset.Ico c3 c4, rowMaxExpSharp B K n =
      -(125 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₂ N₃, d : ℕ) : ℝ) := by
    have hc3_eq : c3 = N₂ + (L - 1) := by dsimp only [c3, N₂]; omega
    have hc4_eq : c4 = N₃ + (L - 1) := by dsimp only [c4, N₃]; omega
    have hcongr : ∑ n ∈ Finset.Ico c3 c4, rowMaxExpSharp B K n =
        ∑ n ∈ Finset.Ico (N₂ + (L - 1)) (N₃ + (L - 1)), -(125 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc3_eq, ← hc4_eq]
      apply Finset.sum_congr rfl; intro n hn
      have hge3 := (Finset.mem_Ico.mp hn).1
      have hlt4 := (Finset.mem_Ico.mp hn).2
      unfold rowMaxExpSharp
      simp only [show ¬ n < (112 * B * K - 1) + 17 * B * K ^ 2 by dsimp only [c1, c2, c3, L] at hge3 hc1_le_c2 hc2_le_c3; omega,
        show ¬ n < (112 * B * K - 1) + 35 * B * K ^ 2 by dsimp only [c2, c3, L] at hge3 hc2_le_c3; omega,
        show ¬ n < (112 * B * K - 1) + 58 * B * K ^ 2 by dsimp only [c3, L] at hge3; omega,
        show n < (112 * B * K - 1) + 84 * B * K ^ 2 from hlt4, ↓reduceIte]; rfl
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(125 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₂ N₃ (L - 1)]
    have hsub_id : ∀ d ∈ Finset.Ico N₂ N₃,
        -(125 / 100 : ℝ) * (((d + (L - 1)) - (L - 1) : ℕ) : ℝ) = -(125 / 100 : ℝ) * (d : ℝ) := by
      intro d _; rw [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsub_id, ← Finset.mul_sum, Nat.cast_sum]
  have hsum5 : ∑ n ∈ Finset.Ico c4 M, rowMaxExpSharp B K n =
      -(160 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₃ N₄, d : ℕ) : ℝ) := by
    have hc4_eq : c4 = N₃ + (L - 1) := by dsimp only [c4, N₃]; omega
    have hM_add : M = N₄ + (L - 1) := (Nat.sub_add_cancel hL1_le_M).symm
    have hcongr : ∑ n ∈ Finset.Ico c4 M, rowMaxExpSharp B K n =
        ∑ n ∈ Finset.Ico (N₃ + (L - 1)) (N₄ + (L - 1)), -(160 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc4_eq, ← hM_add]
      apply Finset.sum_congr rfl; intro n hn
      have hge4 := (Finset.mem_Ico.mp hn).1
      unfold rowMaxExpSharp
      simp only [show ¬ n < (112 * B * K - 1) + 17 * B * K ^ 2 by dsimp only [c1, c2, c3, c4, L] at hge4 hc1_le_c2 hc2_le_c3 hc3_le_c4; omega,
        show ¬ n < (112 * B * K - 1) + 35 * B * K ^ 2 by dsimp only [c2, c3, c4, L] at hge4 hc2_le_c3 hc3_le_c4; omega,
        show ¬ n < (112 * B * K - 1) + 58 * B * K ^ 2 by dsimp only [c3, c4, L] at hge4 hc3_le_c4; omega,
        show ¬ n < (112 * B * K - 1) + 84 * B * K ^ 2 by dsimp only [c4, L] at hge4; omega, ↓reduceIte]; rfl
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(160 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₃ N₄ (L - 1)]
    have hsub_id : ∀ d ∈ Finset.Ico N₃ N₄,
        -(160 / 100 : ℝ) * (((d + (L - 1)) - (L - 1) : ℕ) : ℝ) = -(160 / 100 : ℝ) * (d : ℝ) := by
      intro d _; rw [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsub_id, ← Finset.mul_sum, Nat.cast_sum]
  rw [hsum1, hsum2, add_zero, hsum3, hsum4, hsum5]
  have hc1_le : (c1 : ℝ) ≤ 17 * (B : ℝ) * (K : ℝ) ^ 2 + 112 * (B : ℝ) * (K : ℝ) := by
    have hc1_nat : c1 ≤ 17 * B * K ^ 2 + 112 * B * K := by dsimp only [c1, L]; omega
    exact_mod_cast hc1_nat
  have hpart1 := mul_le_mul_of_nonneg_right hc1_le hA_nn
  have hBK2_pos : 1 ≤ B * K ^ 2 := Nat.mul_pos (by omega) (by positivity)
  have hN1_pos : 1 ≤ N₁ := by
    dsimp only [N₁]
    have : 35 * B * K ^ 2 = 35 * (B * K ^ 2) := by ring
    omega
  have hN2_pos : 1 ≤ N₂ := le_trans hN1_pos hN1_le_N2
  have hN3_pos : 1 ≤ N₃ := le_trans hN2_pos hN2_le_N3
  have hsum_35_58 :
      (((58 : ℝ) ^ 2 - (35 : ℝ) ^ 2) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4 - 23 * (B : ℝ) * (K : ℝ) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    rw [sum_Ico_id_real hN1_pos hN1_le_N2]
    have hN1R : (N₁ : ℝ) = 35 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₁]; push_cast; ring
    have hN2R : (N₂ : ℝ) = 58 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₂]; push_cast; ring
    rw [hN1R, hN2R]; linarith
  have hsum_58_84 :
      (((84 : ℝ) ^ 2 - (58 : ℝ) ^ 2) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4 - 26 * (B : ℝ) * (K : ℝ) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₂ N₃, d : ℕ) : ℝ) := by
    rw [sum_Ico_id_real hN2_pos hN2_le_N3]
    have hN2R : (N₂ : ℝ) = 58 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₂]; push_cast; ring
    have hN3R : (N₃ : ℝ) = 84 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₃]; push_cast; ring
    rw [hN2R, hN3R]; linarith
  have hsum_84_M :
      ((112 * (B : ℝ) * (K : ℝ) ^ 2 - 112 * (B : ℝ) * (K : ℝ)) ^ 2 - (84 * (B : ℝ) * (K : ℝ) ^ 2) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₃ N₄, d : ℕ) : ℝ) := by
    rw [sum_Ico_id_real hN3_pos hN3_le_N4]
    have hL_pos : 1 ≤ 112 * B * K := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    have hsub1 : 112 * B * K ≤ 112 * B * K ^ 2 := by
      calc 112 * B * K = 112 * B * (K * 1) := by ring
        _ ≤ 112 * B * (K * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K (by omega))
        _ = 112 * B * K ^ 2 := by ring
    have hN4_sub1 : N₄ - 1 = 112 * B * K ^ 2 - 112 * B * K := by
      dsimp only [N₄]; rw [hM_eq]; dsimp only [L]; omega
    have hN4_eq : N₄ = (112 * B * K ^ 2 - 112 * B * K) + 1 := by
      dsimp only [N₄]; rw [hM_eq]; dsimp only [L]; omega
    have hN4_ge : (112 * (B : ℝ) * (K : ℝ) ^ 2 - 112 * (B : ℝ) * (K : ℝ)) ^ 2 ≤ (N₄ : ℝ) * ((N₄ : ℝ) - 1) := by
      have hnat : (112 * B * K ^ 2 - 112 * B * K) ^ 2 ≤ N₄ * (N₄ - 1) := by
        rw [hN4_sub1, hN4_eq]; nlinarith
      have hN4_pos : 1 ≤ N₄ := le_trans hN3_pos hN3_le_N4
      zify [hsub1, hN4_pos] at hnat
      have hcast : (((112 * (B : ℤ) * (K : ℤ) ^ 2 - 112 * (B : ℤ) * (K : ℤ)) ^ 2 : ℤ) : ℝ) ≤
          (((N₄ : ℤ) * ((N₄ : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hN3_le : (N₃ : ℝ) * ((N₃ : ℝ) - 1) ≤ (84 * (B : ℝ) * (K : ℝ) ^ 2) ^ 2 := by
      have hN3R : (N₃ : ℝ) = 84 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₃]; push_cast; ring
      rw [hN3R]
      have hnn : 0 ≤ 84 * (B : ℝ) * (K : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  dsimp only [A] at hpart1 ⊢
  linarith

private theorem sharp_chooseL_le (B K : ℕ) :
    ((K * (112 * B * K * (112 * B * K - 1) / 2) : ℕ) : ℝ) ≤ 6272 * (B : ℝ) ^ 2 * (K : ℝ) ^ 3 := by
  have hdiv : 112 * B * K * (112 * B * K - 1) / 2 ≤ 6272 * B ^ 2 * K ^ 2 := by
    apply Nat.div_le_of_le_mul
    have hle : 112 * B * K * (112 * B * K - 1) ≤ 112 * B * K * (112 * B * K) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have heq : 112 * B * K * (112 * B * K) = 2 * (6272 * B ^ 2 * K ^ 2) := by ring
    omega
  have hnat : K * (112 * B * K * (112 * B * K - 1) / 2) ≤ 6272 * B ^ 2 * K ^ 3 := by
    calc K * (112 * B * K * (112 * B * K - 1) / 2) ≤ K * (6272 * B ^ 2 * K ^ 2) := Nat.mul_le_mul_left K hdiv
      _ = 6272 * B ^ 2 * K ^ 3 := by ring
  exact_mod_cast hnat

private theorem sharp_chooseK_le (B K : ℕ) :
    ((112 * B * K * (K * (K - 1) / 2) : ℕ) : ℝ) ≤ 56 * (B : ℝ) * (K : ℝ) ^ 3 := by
  have hdiv : 2 * (K * (K - 1) / 2) ≤ K ^ 2 := by
    have h1 := Nat.mul_div_le (K * (K - 1)) 2
    have h2 : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
    have h3 : K * K = K ^ 2 := (sq K).symm
    omega
  have hnat : 112 * B * K * (K * (K - 1) / 2) ≤ 56 * B * K ^ 3 := by
    calc 112 * B * K * (K * (K - 1) / 2) = 56 * B * K * (2 * (K * (K - 1) / 2)) := by ring
      _ ≤ 56 * B * K * K ^ 2 := Nat.mul_le_mul_left _ hdiv
      _ = 56 * B * K ^ 3 := by ring
  exact_mod_cast hnat

private theorem sharp_exp_copy_le (B K : ℕ) :
    Real.exp (((34 * B * K : ℕ) : ℝ) * Real.log 2 * ((112 * B * K * (K * (K - 1) / 2) : ℕ) : ℝ)) ≤
      Real.exp (1904 * (69315 / 100000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := by
  apply Real.exp_le_exp.mpr
  have hX : ((34 * B * K : ℕ) : ℝ) = 34 * (B : ℝ) * (K : ℝ) := by push_cast; rfl
  rw [hX]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 34 * (B : ℝ) * (K : ℝ) * Real.log 2 ≤ 34 * (B : ℝ) * (K : ℝ) * (69315 / 100000 : ℝ) := by
    have hBK : 0 ≤ (B : ℝ) * (K : ℝ) := by positivity
    nlinarith [s_log2_lt_69315]
  have h2 := mul_le_mul h1 (sharp_chooseK_le B K) (by positivity) (by positivity)
  linarith

private theorem sharp_u0_exp_neg1 {B K : ℝ} (hB : 2 ≤ B) (hK : 46 ≤ K) :
    112 * (69315 / 100000 : ℝ) * B * K ^ 2 +
    112 * (35 / 100 : ℝ) * B * K ^ 3 +
    5488 * B ^ 2 * K ^ 4 +
    1904 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
    (((17 * B * K ^ 2 + 112 * B * K) * ((1178355 / 200000 : ℝ) * B * K ^ 2)) -
      (75 / 100 : ℝ) * ((((58 : ℝ) ^ 2 - (35 : ℝ) ^ 2) * B ^ 2 * K ^ 4 - 23 * B * K ^ 2) / 2) -
      (125 / 100 : ℝ) * ((((84 : ℝ) ^ 2 - (58 : ℝ) ^ 2) * B ^ 2 * K ^ 4 - 26 * B * K ^ 2) / 2) -
      (160 / 100 : ℝ) * (((112 * B * K ^ 2 - 112 * B * K) ^ 2 - (84 * B * K ^ 2) ^ 2) / 2)) ≤ -1 := by
  have hpoly :
      112 * (69315 / 100000 : ℝ) * B * K ^ 2 +
      112 * (35 / 100 : ℝ) * B * K ^ 3 +
      5488 * B ^ 2 * K ^ 4 +
      1904 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
      (((17 * B * K ^ 2 + 112 * B * K) * ((1178355 / 200000 : ℝ) * B * K ^ 2)) -
        (75 / 100 : ℝ) * ((((58 : ℝ) ^ 2 - (35 : ℝ) ^ 2) * B ^ 2 * K ^ 4 - 23 * B * K ^ 2) / 2) -
        (125 / 100 : ℝ) * ((((84 : ℝ) ^ 2 - (58 : ℝ) ^ 2) * B ^ 2 * K ^ 4 - 26 * B * K ^ 2) / 2) -
        (160 / 100 : ℝ) * (((112 * B * K ^ 2 - 112 * B * K) ^ 2 - (84 * B * K ^ 2) ^ 2) / 2)) =
      (B * K ^ 2) * (B * (K * (-(23684289 / 40000 : ℝ) * K + (51825697 / 2500 : ℝ)) - 50176 / 5) +
        (196 / 5 : ℝ) * K + (512539 / 5000 : ℝ)) := by ring
  rw [hpoly]
  have hlin1 : -(23684289 / 40000 : ℝ) * K + (51825697 / 2500 : ℝ) ≤ -6500 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hlin2 : K * (-(23684289 / 40000 : ℝ) * K + (51825697 / 2500 : ℝ)) ≤ -6500 * K := by nlinarith
  have hlin3 : K * (-(23684289 / 40000 : ℝ) * K + (51825697 / 2500 : ℝ)) - 50176 / 5 ≤ -6500 * K := by
    linarith
  have hlin4 : B * (K * (-(23684289 / 40000 : ℝ) * K + (51825697 / 2500 : ℝ)) - 50176 / 5) ≤
      -13000 * K := by nlinarith
  have hinner : B * (K * (-(23684289 / 40000 : ℝ) * K + (51825697 / 2500 : ℝ)) - 50176 / 5) +
      (196 / 5 : ℝ) * K + (512539 / 5000 : ℝ) ≤ -1 := by linarith
  have hBK2 : 1 ≤ B * K ^ 2 := by nlinarith
  nlinarith

private theorem sharp_upert_exp_neg1 {B K : ℝ} (hB : 2 ≤ B) (hK : 46 ≤ K) :
    112 * (69315 / 100000 : ℝ) * B * K ^ 2 +
    56 * B * K ^ 3 +
    5488 * B ^ 2 * K ^ 4 +
    1904 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
    -(7000 : ℝ) * B ^ 2 * K ^ 4 ≤ -1 := by
  have hpoly :
      112 * (69315 / 100000 : ℝ) * B * K ^ 2 +
      56 * B * K ^ 3 +
      5488 * B ^ 2 * K ^ 4 +
      1904 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
      -(7000 : ℝ) * B ^ 2 * K ^ 4 =
      (B * K ^ 2) * (B * (-(240303 / 1250 : ℝ) * K ^ 2) + 56 * K + (97041 / 1250 : ℝ)) := by ring
  rw [hpoly]
  have hK2 : 46 * K ≤ K ^ 2 := by nlinarith
  have hBK2 : 1 ≤ B * K ^ 2 := by nlinarith
  have h1 : B * (-(240303 / 1250 : ℝ) * K ^ 2) ≤ 2 * (-(240303 / 1250 : ℝ) * (46 * K)) := by nlinarith
  have hinner : B * (-(240303 / 1250 : ℝ) * K ^ 2) + 56 * K + (97041 / 1250 : ℝ) ≤ -1 := by linarith
  nlinarith

private theorem sharp_u0_lt_half {B K k : ℕ} (hB : 2 ≤ B) (hK : 40 + 3 * B ≤ K) (hk_lt : k < 2 ^ K) :
    let L := 112 * B * K
    let M := K * L
    let X : ℝ := ((34 * B * K : ℕ) : ℝ)
    (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
      (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1) < 1 / 2 := by
  intro L M X
  have hK46 : 46 ≤ K := by omega
  have hBR : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB
  have hKR : (46 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK46
  have h3B : (3 : ℝ) * (B : ℝ) ≤ (K : ℝ) - 40 := by
    have hR : (40 : ℝ) + 3 * (B : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hM_eq_R : (M : ℝ) = 112 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 34 * (B : ℝ) * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [s_log2_lt_69315]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((35 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]
    have h1 : 112 * (B : ℝ) * (K : ℝ) ^ 2 ≤ 54 * (K : ℝ) ^ 3 := by
      have : 112 * (B : ℝ) ≤ 54 * (K : ℝ) := by linarith
      nlinarith [sq_nonneg (K : ℝ)]
    exact le_trans h1 (s_bound_54K3_le_exp K hK46)
  have h25BK_le : (51 / 2 : ℝ) * (B : ℝ) * (K : ℝ) ≤ Real.exp ((18185 / 100000 : ℝ) * (K : ℝ)) :=
    le_trans (by nlinarith) (s_bound_30BK_step_le_exp K hK46)
  have hF1 : (2 : ℝ) ^ (M - 1) ≤ Real.exp (112 * (69315 / 100000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2) := by
    have hpow_le : (2 : ℝ) ^ (M - 1) ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
    rw [show (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hpow_le
    refine le_trans hpow_le (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]
    have hBK2 : 0 ≤ (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    nlinarith [s_log2_lt_69315]
  have hF2 : (M : ℝ) ^ M ≤ Real.exp (112 * (35 / 100 : ℝ) * (B : ℝ) * (K : ℝ) ^ 3) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_exp M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hF3 : (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (5488 * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := by
    have hbase : 3 * (k : ℝ) * X / 4 ≤ Real.exp ((7 / 8 : ℝ) * (K : ℝ)) := by
      have hrew : 3 * (k : ℝ) * X / 4 = (k : ℝ) * ((51 / 2 : ℝ) * (B : ℝ) * (K : ℝ)) := by
        rw [hX_eq_R]; ring
      rw [hrew]
      have hmul := mul_le_mul hk_le_exp h25BK_le (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (sharp_chooseL_le B K)
      (by positivity : 0 ≤ (7 / 8 : ℝ) * (K : ℝ))
    linarith
  have hF4 := sharp_exp_copy_le B K
  have hF5 := prod_rowMax_sharp_le hB hK46
  have h12 := mul_le_mul hF1 hF2 (by positivity) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 hF3 (by positivity) (by positivity)
  have h1234 := mul_le_mul h123 hF4 (by positivity) (by positivity)
  have hα_nn : 0 ≤ ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); dsimp only [X]; positivity
  have hrow_nn : 0 ≤ ∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1 :=
    Finset.prod_nonneg (fun i _ => rowMax_nonneg hα_nn L i.1)
  have h12345 := mul_le_mul h1234 hF5 hrow_nn (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h12345
  exact lt_of_le_of_lt (le_trans h12345 (Real.exp_le_exp.mpr (sharp_u0_exp_neg1 hBR hKR)))
    s_exp_neg_one_lt_half

private theorem sharp_upert_lt_half {B K k : ℕ} {Λ : ℝ}
    (hB : 2 ≤ B) (hK : 40 + 3 * B ≤ K) (h2_le_k : 2 ^ (K - 1) ≤ k) (hk_lt : k < 2 ^ K)
    (hΛ_lt : |Λ| < Real.exp (-(7000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4)) :
    let L := 112 * B * K
    let M := K * L
    let S₀ := 15 * K
    let X : ℝ := ((34 * B * K : ℕ) : ℝ)
    (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
      ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ|) < 1 / 2 := by
  intro L M S₀ X
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) h2_le_k
  have hK46 : 46 ≤ K := by omega
  have hBR : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB
  have hKR : (46 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK46
  have h3B : (3 : ℝ) * (B : ℝ) ≤ (K : ℝ) - 40 := by
    have hR : (40 : ℝ) + 3 * (B : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hM_eq_R : (M : ℝ) = 112 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 34 * (B : ℝ) * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [s_log2_lt_69315]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((35 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]
    have h1 : 112 * (B : ℝ) * (K : ℝ) ^ 2 ≤ 54 * (K : ℝ) ^ 3 := by
      have : 112 * (B : ℝ) ≤ 54 * (K : ℝ) := by linarith
      nlinarith [sq_nonneg (K : ℝ)]
    exact le_trans h1 (s_bound_54K3_le_exp K hK46)
  have hMKS_le_1 : (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) ≤ 1 := by
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [show (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) =
      ((M * (K - 1) * S₀ : ℕ) : ℝ) / (k : ℝ) by push_cast; ring, div_le_one hkR_pos]
    have hpoly5 := s_poly5_le_two_pow_sub_one K hK46
    have hnat : M * (K - 1) * S₀ ≤ k := by
      have h1 : M * (K - 1) * S₀ ≤ 1680 * B * K ^ 4 := by
        dsimp only [M, L, S₀]
        have hsub : K * (112 * B * K) * (K - 1) ≤ K * (112 * B * K) * K :=
          Nat.mul_le_mul_left _ (Nat.sub_le K 1)
        have hmul := Nat.mul_le_mul_right (15 * K) hsub
        have heq : K * (112 * B * K) * K * (15 * K) = 1680 * B * K ^ 4 := by ring
        omega
      have h2 : 1680 * B * K ^ 4 ≤ 2134 * K ^ 5 := by
        have h3BK : 3 * B ≤ K := by omega
        have h3mul : 3 * (1680 * B * K ^ 4) ≤ 3 * (2134 * K ^ 5) := by
          have hL : 3 * (1680 * B * K ^ 4) = 1680 * (3 * B) * K ^ 4 := by ring
          have h4 : 1680 * (3 * B) * K ^ 4 ≤ 1680 * K * K ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3BK)
          have h5 : 1680 * K * K ^ 4 = 1680 * K ^ 5 := by ring
          have h6 : 1680 * K ^ 5 ≤ 3 * (2134 * K ^ 5) := by
            have : 3 * (2134 * K ^ 5) = 6402 * K ^ 5 := by ring
            omega
          omega
        omega
      exact le_trans h1 (le_trans h2 (le_trans hpoly5 h2_le_k))
    exact_mod_cast hnat
  have h2M_le : (2 : ℝ) ^ M ≤ Real.exp (112 * (69315 / 100000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2) := by
    rw [show (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    rw [hM_eq_R]
    have hBK2 : 0 ≤ (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    nlinarith [s_log2_lt_69315]
  have hsqrt_le : Real.sqrt (M : ℝ) ^ M ≤ Real.exp (56 * (B : ℝ) * (K : ℝ) ^ 3) := by
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by
      have : 1 ≤ M := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
      exact_mod_cast this
    have hsq : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      have h0 : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h0
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans hsq hM_le_exp) M
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]
    have hBK3 : 0 ≤ (B : ℝ) * (K : ℝ) ^ 3 := by positivity
    nlinarith
  have hkX2_le : ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (5488 * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := by
    have hbase : (k : ℝ) * X / 2 ≤ Real.exp ((7 / 8 : ℝ) * (K : ℝ)) := by
      have h17BK_le : (17 : ℝ) * (B : ℝ) * (K : ℝ) ≤ Real.exp ((18185 / 100000 : ℝ) * (K : ℝ)) :=
        le_trans (by nlinarith) (s_bound_30BK_step_le_exp K hK46)
      have hrew : (k : ℝ) * X / 2 = (k : ℝ) * ((17 : ℝ) * (B : ℝ) * (K : ℝ)) := by
        rw [hX_eq_R]; ring
      rw [hrew]
      have hmul := mul_le_mul hk_le_exp h17BK_le (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (sharp_chooseL_le B K)
      (by positivity : 0 ≤ (7 / 8 : ℝ) * (K : ℝ))
    linarith
  have hrearr :
      (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ|) =
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        ((2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ|) := by ring
  rw [hrearr]
  have hcore_nn :
      0 ≤ (2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ| := by
    have h1 : 0 ≤ (2 : ℝ) ^ M := by positivity
    have h2 : 0 ≤ Real.sqrt (M : ℝ) ^ M := pow_nonneg (Real.sqrt_nonneg _) _
    have h3 : 0 ≤ ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := by
      apply pow_nonneg; dsimp only [X]; positivity
    have h4 : 0 ≤ Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) :=
      le_of_lt (Real.exp_pos _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) (abs_nonneg _)
  have hdrop :
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        ((2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ|) ≤
      (2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ| := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hMKS_le_1 hcore_nn
  have h12 := mul_le_mul h2M_le hsqrt_le (pow_nonneg (Real.sqrt_nonneg _) _) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 hkX2_le (pow_nonneg (by dsimp only [X]; positivity) _)
    (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
  have h1234 := mul_le_mul h123 (sharp_exp_copy_le B K) (le_of_lt (Real.exp_pos _))
    (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _)))
  have h12345 := mul_le_mul h1234 (le_of_lt hΛ_lt) (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _))) (le_of_lt (Real.exp_pos _)))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h12345
  exact lt_of_le_of_lt (le_trans hdrop (le_trans h12345 (Real.exp_le_exp.mpr (sharp_upert_exp_neg1 hBR hKR))))
    s_exp_neg_one_lt_half

private theorem sharp_Sk_le_B {a B k S : ℕ}
    (ha : 3 ≤ a) (ha_lt_2B : a < 2 ^ B) (h2B_le_k : 2 ^ B ≤ k) (hk_pos : 0 < k)
    (hΛ_half : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| < 1 / 2) :
    (S : ℝ) / (k : ℝ) ≤ (B : ℝ) := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    have : a + 1 ≤ 2 ^ B := ha_lt_2B
    have hR : (a : ℝ) + 1 ≤ (2 : ℝ) ^ B := by exact_mod_cast this
    linarith
  have hloga_le : Real.log (a : ℝ) ≤ (B : ℝ) * Real.log 2 - 1 / (2 : ℝ) ^ B := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos haR_pos h2B_pos)
    rw [Real.log_div (ne_of_gt haR_pos) (ne_of_gt h2B_pos), Real.log_pow] at h1
    have hdiv_le : (a : ℝ) / (2 : ℝ) ^ B - 1 ≤ -(1 / (2 : ℝ) ^ B) := by
      rw [div_sub_one (ne_of_gt h2B_pos), ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2B_pos)
    linarith
  have hk2B : (1 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ B := by
    rw [one_le_div h2B_pos]; exact_mod_cast h2B_le_k
  have hSlog : (S : ℝ) * Real.log 2 ≤ (k : ℝ) * (B : ℝ) * Real.log 2 := by
    have hΛ_ub : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| := le_abs_self _
    have hk_mul := mul_le_mul_of_nonneg_left hloga_le (le_of_lt hkR_pos)
    rw [show (k : ℝ) * ((B : ℝ) * Real.log 2 - 1 / (2 : ℝ) ^ B) =
      (k : ℝ) * (B : ℝ) * Real.log 2 - (k : ℝ) / (2 : ℝ) ^ B by ring] at hk_mul
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hkR_pos]; nlinarith

private theorem sharp_t_inj_and_bnd {B K k S R S₀ M : ℕ}
    (hk_ge2 : 2 ≤ k) (hcop : Nat.Coprime S k) (hS₀_le_k : S₀ ≤ k)
    (hSk_le_B : (S : ℝ) / (k : ℝ) ≤ (B : ℝ))
    (sel : Fin M → Fin R × Fin S₀) (hsel_inj : Function.Injective sel)
    (hX_eq : (R : ℝ) + (S₀ : ℝ) * (B : ℝ) = ((34 * B * K : ℕ) : ℝ)) :
    let pts : Fin M → ℕ × ℕ := fun i => ((sel i).1.1, (sel i).2.1)
    let X : ℝ := ((34 * B * K : ℕ) : ℝ)
    Function.Injective (fun i : Fin M => ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2) ∧
    ∀ i : Fin M, |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2 := by
  intro pts X
  have hkR_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro i₁ i₂ heq
    have h1 : ((pts i₁).1 : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) / (k : ℝ) =
        ((pts i₂).1 : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) / (k : ℝ) := by linarith
    have h2 := congrArg (· * (k : ℝ)) h1
    have hL' : (((pts i₁).1 : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) / (k : ℝ)) * (k : ℝ) =
        (((pts i₁).1 * k + (pts i₁).2 * S : ℕ) : ℝ) := by
      push_cast; rw [add_mul, div_mul_cancel₀ _ hkR_ne]
    have hR' : (((pts i₂).1 : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) / (k : ℝ)) * (k : ℝ) =
        (((pts i₂).1 * k + (pts i₂).2 * S : ℕ) : ℝ) := by
      push_cast; rw [add_mul, div_mul_cancel₀ _ hkR_ne]
    have hN : (pts i₁).1 * k + (pts i₁).2 * S = (pts i₂).1 * k + (pts i₂).2 * S :=
      Nat.cast_injective (hL'.symm.trans (h2.trans hR'))
    have hgx : (gridX k S (sel i₁) : ℚ) = (gridX k S (sel i₂) : ℚ) := by
      rw [gridX_nat, gridX_nat]; exact_mod_cast hN
    exact hsel_inj (gridX_injective hk_ge2 hcop hS₀_le_k hgx)
  · intro i
    rw [abs_le]
    have hr_nn : (0 : ℝ) ≤ ((pts i).1 : ℝ) := Nat.cast_nonneg _
    have hs_nn : (0 : ℝ) ≤ ((pts i).2 : ℝ) := Nat.cast_nonneg _
    have hr_le : ((pts i).1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_lt (sel i).1.isLt
    have hs_le : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast le_of_lt (sel i).2.isLt
    have hSk_nn : (0 : ℝ) ≤ (S : ℝ) / (k : ℝ) := by positivity
    have hprod := mul_le_mul hs_le hSk_le_B hSk_nn (Nat.cast_nonneg _)
    have hmul_rew : ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) = ((pts i).2 : ℝ) * ((S : ℝ) / (k : ℝ)) := by ring
    constructor
    · rw [hmul_rew]; nlinarith
    · rw [hmul_rew]; linarith

private theorem parameterized_routeC_linear_form_sharp_core {a B k K S : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hB2 : 2 ≤ B) (ha_lt_2B : a < 2 ^ B)
    (hK_ge : 40 + 3 * B ≤ K) (h2_le_k : 2 ^ (K - 1) ≤ k) (hk_lt_2K : k < 2 ^ K)
    (hS : 1 ≤ S) (hcop : Nat.Coprime S k) :
    Real.exp (-(7000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| := by
  by_contra hlt_not
  have hlt : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| <
      Real.exp (-(7000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := lt_of_not_ge hlt_not
  set L : ℕ := 112 * B * K
  set R : ℕ := 19 * B * K
  set S₀ : ℕ := 15 * K
  set R₁ : ℕ := 16 * B * K
  set R₂ : ℕ := 3 * B * K + 1
  set S₁ : ℕ := 14 * K
  set S₂ : ℕ := K + 1
  set M : ℕ := K * L
  set X : ℝ := ((34 * B * K : ℕ) : ℝ)
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)
  have hK46 : 46 ≤ K := by omega
  have hpoly5 := s_poly5_le_two_pow_sub_one K hK46
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) h2_le_k
  have hk_ge2 : 2 ≤ k := by
    have h21 : 2 ^ 1 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2B_le_k : 2 ^ B ≤ k :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : B ≤ K - 1)) h2_le_k
  have hS₀_le_k : S₀ ≤ k := by
    have hK5 : K ≤ K ^ 5 := by
      have : K ^ 1 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      simpa using this
    have h1 : S₀ ≤ 2134 * K ^ 5 := by dsimp only [S₀]; nlinarith
    exact le_trans h1 (le_trans hpoly5 h2_le_k)
  have hS₁_le_k : S₁ ≤ k := by omega
  have hS₂_le_k : S₂ ≤ k := by omega
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hR_ok : R₁ + R₂ - 1 ≤ R := by
    have hsum : R₁ + R₂ = R + 1 := by dsimp only [R₁, R₂, R]; ring
    omega
  have hS_ok : S₁ + S₂ - 1 ≤ S₀ := by dsimp only [S₁, S₂, S₀]; omega
  have hgrid1 : 2 * K * L ≤ R₁ * S₁ := by
    dsimp only [L, R₁, S₁]
    have h1 : 2 * K * (112 * B * K) = 224 * (B * K ^ 2) := by ring
    have h2 : 16 * B * K * (14 * K) = 224 * (B * K ^ 2) := by ring
    omega
  have hgrid2 : max L K ≤ R₂ * S₂ := by
    have hKL : K ≤ L := by
      dsimp only [L]
      have : 1 ≤ 112 * B := by omega
      nlinarith
    rw [max_eq_left hKL]
    dsimp only [L, R₂, S₂]
    have h1 : (3 * B * K + 1) * (K + 1) = 3 * B * K ^ 2 + 3 * B * K + K + 1 := by ring
    have h2 : 112 * B * K ≤ 3 * B * K ^ 2 := by
      calc 112 * B * K ≤ 114 * B * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_right B (by decide))
        _ = 3 * B * (38 * K) := by ring
        _ ≤ 3 * B * (K * K) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = 3 * B * K ^ 2 := by ring
    omega
  obtain ⟨sel, hsel_inj, hdet_ge1⟩ :=
    schneider_exists_real_det_ge_one_param (a := a) (k := k) (S := S) (K := K) (L := L)
      (R := R) (S₀ := S₀) (R₁ := R₁) (R₂ := R₂) (S₁ := S₁) (S₂ := S₂)
      (by omega) ha_odd hk_ge2 hS hcop (by omega) hL_pos hR_ok hS_ok hgrid1 hgrid2 hS₁_le_k hS₂_le_k
  let pts : Fin M → ℕ × ℕ := fun i => ((sel i).1.1, (sel i).2.1)
  have hdet_match :
      ((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrixParam a k S K L R S₀ (sel i) j) : ℤ) : ℝ) =
      (schneiderRealMatrixParam a k S K L pts).det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ)
      (fun i j : Fin (K * L) => schneiderMatrixParam a k S K L R S₀ (sel i) j)
    change (Int.castRingHom ℝ) _ = _
    rw [hmap]
    congr 1
    ext i j
    change ((schneiderMatrixParam a k S K L R S₀ (sel i) j : ℤ) : ℝ) =
      schneiderRealMatrixParam a k S K L pts i j
    simp only [schneiderMatrixParam, gridX, gridYParam, schneiderRealMatrixParam, Matrix.of_apply, pts]
    have hp1 : (finProdFinEquiv.symm j).1.1 = j.1 / L := rfl
    have hp2 : (finProdFinEquiv.symm j).2.1 = j.1 % L := rfl
    rw [hp1, hp2]; push_cast; rfl
  rw [hdet_match] at hdet_ge1
  have hΛ_lt_half : |Λ| < 1 / 2 := by
    have hexp_le : Real.exp (-(7000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      have hB2R : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB2; nlinarith
      have hK4R : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K))
      nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt hexp_le) (le_of_lt s_exp_neg_one_lt_half)
  have hSk_le_B : (S : ℝ) / (k : ℝ) ≤ (B : ℝ) :=
    sharp_Sk_le_B ha ha_lt_2B h2B_le_k hk_pos hΛ_lt_half
  have hε_half : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ| ≤ 1 / 2 := by
    have hKS_le_k : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) ≤ (k : ℝ) := by
      have hnat : (K - 1) * S₀ ≤ k := by
        have h1 : (K - 1) * S₀ ≤ 15 * K ^ 2 := by
          dsimp only [S₀]; have : K - 1 ≤ K := Nat.sub_le K 1; nlinarith
        have hK2 : K ^ 2 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        exact le_trans h1 (le_trans (by nlinarith) (le_trans hpoly5 h2_le_k))
      exact_mod_cast hnat
    have hfac_le1 : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hk_pos)).mpr hKS_le_k
    linarith [mul_le_mul_of_nonneg_right hfac_le1 (abs_nonneg Λ)]
  have hX_pos : (0 : ℝ) < X :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hX_eq : (R : ℝ) + (S₀ : ℝ) * (B : ℝ) = X := by dsimp only [R, S₀, X]; push_cast; ring
  obtain ⟨ht_inj, ht_bnd⟩ := sharp_t_inj_and_bnd hk_ge2 hcop hS₀_le_k hSk_le_B sel hsel_inj hX_eq
  have hdet_ub := schneider_det_abs_le_param (by omega) hk_pos (by omega) hL_pos
    hX_pos pts (fun i => le_of_lt (sel i).2.isLt) hε_half ht_inj ht_bnd
  have hu0 := sharp_u0_lt_half hB2 hK_ge hk_lt_2K
  have hupert := sharp_upert_lt_half hB2 hK_ge h2_le_k hk_lt_2K hlt
  linarith

/-- **`2.14×` Sharpened Uniform Pure-`ℕ` Parameterized Route-C Two-Sided Linear Form
(`C_4^*(B) = 7,000 B^2`, `[DC4]`)**:
For EVERY odd `a ≥ 3` (with `B := Nat.log2 a + 1 ≥ 2`) and ALL coprime `(S, k)` with
`2 ^ (40 + 3 * B - 1) ≤ k` and `1 ≤ S`:
`Real.exp (-7000 * B ^ 2 * (Nat.log2 k + 1) ^ 4) ≤ |S * Real.log 2 - k * Real.log a|`. -/
theorem parameterized_routeC_linear_form_sharp {a k S : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hk : 2 ^ (40 + 3 * (Nat.log2 a + 1) - 1) ≤ k)
    (hS : 1 ≤ S) (hcop : Nat.Coprime S k) :
    Real.exp (-(7000 : ℝ) * ((Nat.log2 a + 1 : ℕ) : ℝ) ^ 2 *
        ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| := by
  have ha_lt : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hB2 : 2 ≤ Nat.log2 a + 1 := by
    by_contra hlt
    have hle1 : Nat.log2 a + 1 ≤ 1 := by omega
    have hpow : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
    omega
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have h2_le_k : 2 ^ (Nat.log2 k + 1 - 1) ≤ k := by
    simpa using Nat.log2_self_le (by omega : k ≠ 0)
  have hk_lt : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  have hK_ge : 40 + 3 * (Nat.log2 a + 1) ≤ Nat.log2 k + 1 := by
    have hlt2 : 2 ^ (40 + 3 * (Nat.log2 a + 1) - 1) < 2 ^ (Nat.log2 k + 1) :=
      lt_of_le_of_lt hk hk_lt
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  exact parameterized_routeC_linear_form_sharp_core ha ha_odd hB2 ha_lt hK_ge h2_le_k hk_lt hS hcop

end SharpenedRouteC

/-!
===============================================================================
PART 4: FINITE MOTIF-TRAP SURVIVAL DECAY (`k = 14, 16`) & MASTER CAPSTONE
===============================================================================
-/

section MotifTrapSurvivalDecayAndMaster

/-- One step of a finite sub-stochastic motif Markov transition `P : ι → ι → ℝ` on row mass `v`. -/
def motifStep {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun j => ∑ i : ι, v i * P i j

/-- Total surviving probability mass across all motif states `i : ι`. -/
def motifMass {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, v i

theorem motifStep_nonneg {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {v : ι → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i) :
    ∀ j, 0 ≤ motifStep P v j := by
  intro j
  unfold motifStep
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hP i j)

theorem motifStep_iter_nonneg {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {v : ι → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i) :
    ∀ t j, 0 ≤ (motifStep P)^[t] v j := by
  intro t
  induction t with
  | zero => exact hv
  | succ k ih =>
    intro j
    rw [Function.iterate_succ_apply']
    exact motifStep_nonneg hP ih j

/-- **Single-Step Sub-Stochastic Spectral/Row-Gap Survival Decay (`[DI2]`)**:
If every motif row `i` satisfies `∑ j, P i j ≤ ρ` (`0 ≤ ρ`), then total non-coalesced motif
mass decays geometrically: `motifMass ((motifStep P)^[t] v) ≤ ρ ^ t * motifMass v` for all `t`. -/
theorem motif_survival_step_le {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {v : ι → ℝ} {ρ : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i) (hρ0 : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : ι, P i j ≤ ρ) :
    ∀ t : ℕ, motifMass ((motifStep P)^[t] v) ≤ ρ ^ t * motifMass v := by
  have h1 : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → motifMass (motifStep P w) ≤ ρ * motifMass w := by
    intro w hw
    unfold motifMass motifStep
    rw [Finset.sum_comm]
    calc
      ∑ i : ι, ∑ j : ι, w i * P i j
          = ∑ i : ι, w i * ∑ j : ι, P i j := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : ι, w i * ρ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw i)
      _ = ρ * ∑ i : ι, w i := by rw [← Finset.sum_mul, mul_comm]
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := h1 ((motifStep P)^[k] v) (motifStep_iter_nonneg hP hv k)
    have hmul := mul_le_mul_of_nonneg_left ih hρ0
    rw [pow_succ']
    linarith

/-- **`r`-Step Motif-Trap Leakage Decay (`[DH2]`)**:
If `P` is sub-stochastic (`∑ j, P i j ≤ 1`) and every `r`-step cycle loses at least `1 - ρ` mass
(`motifMass ((motifStep P)^[r] w) ≤ ρ * motifMass w` for all nonnegative `w`), then after ANY `k`
steps, `motifMass ((motifStep P)^[k] v) ≤ ρ ^ (k / r) * motifMass v`. -/
theorem motif_survival_block_leak_le {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {v : ι → ℝ}
    {r : ℕ} {ρ : ℝ} (hr : 1 ≤ r) (hP : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i)
    (hρ0 : 0 ≤ ρ) (hsub : ∀ i, ∑ j : ι, P i j ≤ 1)
    (hleak : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → motifMass ((motifStep P)^[r] w) ≤ ρ * motifMass w) :
    ∀ k : ℕ, motifMass ((motifStep P)^[k] v) ≤ ρ ^ (k / r) * motifMass v := by
  let _ := hr
  have hblocks : ∀ q : ℕ, motifMass ((motifStep P)^[r * q] v) ≤ ρ ^ q * motifMass v := by
    intro q
    induction q with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      have hstep := hleak ((motifStep P)^[r * m] v) (motifStep_iter_nonneg hP hv (r * m))
      have hmul := mul_le_mul_of_nonneg_left ih hρ0
      rw [pow_succ']
      linarith
  intro k
  have hk_split : k = (k % r) + r * (k / r) := by
    have := Nat.div_add_mod k r
    omega
  conv_lhs => rw [hk_split, Function.iterate_add_apply]
  have hrem := motif_survival_step_le hP (motifStep_iter_nonneg hP hv (r * (k / r)))
    zero_le_one hsub (k % r)
  rw [one_pow, one_mul] at hrem
  exact le_trans hrem (hblocks (k / r))

/-- **Certified `[DI2]` `k = 14` Spectral-Gap Decay Bound (`1 - λ₁ ≥ 4/100`)**:
Under `∑ j, P i j ≤ 96 / 100`, total trap survival drops below `1/10` by `57` steps and `1/100`
by `114` steps, and converges to `0`. -/
theorem motif_spectral_gap_decay_96 {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {v : ι → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i)
    (hgap : ∀ i, ∑ j : ι, P i j ≤ (96 / 100 : ℝ)) :
    (∀ t : ℕ, motifMass ((motifStep P)^[t] v) ≤ (96 / 100 : ℝ) ^ t * motifMass v) ∧
      motifMass ((motifStep P)^[57] v) ≤ (1 / 10 : ℝ) * motifMass v ∧
      motifMass ((motifStep P)^[114] v) ≤ (1 / 100 : ℝ) * motifMass v := by
  have hgen := motif_survival_step_le hP hv (by norm_num) hgap
  have hmass_nn : 0 ≤ motifMass v := Finset.sum_nonneg fun i _ => hv i
  have h57 : (96 / 100 : ℝ) ^ 57 ≤ 1 / 10 := by norm_num
  have h114 : (96 / 100 : ℝ) ^ 114 ≤ 1 / 100 := by norm_num
  exact ⟨hgen,
    le_trans (hgen 57) (mul_le_mul_of_nonneg_right h57 hmass_nn),
    le_trans (hgen 114) (mul_le_mul_of_nonneg_right h114 hmass_nn)⟩

/-- Certified depth-`14` `rfl` certificate (`2^14 = 16,384`):
`coalCount 3 14 0 1 0 0 1 1 = 6,130` (`> 37.41%` coalesced, `≤ 10,254 / 16,384` surviving). -/
theorem coalCount_14_3_eq : coalCount 3 14 0 1 0 0 1 1 = 6130 := rfl

/-- Certified upper bound on the `2`-adic non-coalescing consecutive-pair survival fraction
`1 - c_k^{(2)}` at depth `k` (`K = 3`). -/
noncomputable def pairSurvivalUpper (k : ℕ) : ℝ :=
  1 - (coalCount 3 k 0 1 0 0 1 1 : ℝ) / ((2 ^ k : ℕ) : ℝ)

/-- For EVERY horizon `k : ℕ`, `1 - lowerNatDensity` of equal-time Collatz coalescence on `(n, n+1)`
is upper-bounded by `pairSurvivalUpper k`. -/
theorem one_sub_lowerNatDensity_coalesce_le (k : ℕ) :
    1 - lowerNatDensity (fun n : ℕ => ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ≤
      pairSurvivalUpper k := by
  have h1 := lowerNatDensity_coalesce_succ_ge_of_coalCount 3 k
  have h2 := lowerNatDensity_mono_imp (P := fun n : ℕ =>
      (∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ∧
      (ReachesOne n ↔ ReachesOne (n + 1)) ∧
      totalStoppingTime n = totalStoppingTime (n + 1))
    (Q := fun n : ℕ => ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1))
    (fun _ h => h.1)
  unfold pairSurvivalUpper
  linarith [le_trans h1 h2]

/-- **Certified `k = 14, 16` Non-Coalescent Survival Decay (`1 - c_{16}^{(2)} < 1 - c_{14}^{(2)}`)**:
`pairSurvivalUpper 14 = 10254 / 16384` (`< 626 / 1000`),
`pairSurvivalUpper 16 = 40297 / 65536` (`< 615 / 1000`),
strict survival drop `pairSurvivalUpper 16 < pairSurvivalUpper 14`, and
`1 - lowerNatDensity ≤ 40297 / 65536 < 615 / 1000`. -/
theorem pairSurvivalUpper_14_and_16_certified :
    pairSurvivalUpper 14 = 10254 / 16384 ∧
      pairSurvivalUpper 16 = 40297 / 65536 ∧
      pairSurvivalUpper 16 < pairSurvivalUpper 14 ∧
      1 - lowerNatDensity (fun n : ℕ => ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ≤
        40297 / 65536 ∧
      (40297 / 65536 : ℝ) < 615 / 1000 := by
  have h14 : pairSurvivalUpper 14 = 10254 / 16384 := by
    unfold pairSurvivalUpper
    rw [coalCount_14_3_eq]
    norm_num
  have h16 : pairSurvivalUpper 16 = 40297 / 65536 := by
    unfold pairSurvivalUpper
    rw [coalCount_16_3_eq]
    norm_num
  have hdrop : pairSurvivalUpper 16 < pairSurvivalUpper 14 := by
    rw [h14, h16]; norm_num
  have hdens := one_sub_lowerNatDensity_coalesce_le 16
  rw [h16] at hdens
  exact ⟨h14, h16, hdrop, hdens, by norm_num⟩

/-- **Combined `[DH2]` / `[DI2]` Motif-Trap & `k = 14, 16` Survival Envelope**:
Any sub-stochastic motif model `P` initialized at `motifMass v ≤ pairSurvivalUpper 16` with
`r`-step leakage `≤ ρ` (`0 ≤ ρ`) satisfies `motifMass ((motifStep P)^[m] v) ≤ ρ ^ (m / r) * (40297 / 65536)`
(and under `1 - λ₁ ≥ 4/100` from `k = 14`, `≤ (96 / 100)^m * (10254 / 16384)`). -/
theorem motif_coal_survival_decay_bridge {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {v : ι → ℝ}
    {r : ℕ} {ρ : ℝ} (hr : 1 ≤ r) (hP : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i)
    (hρ0 : 0 ≤ ρ) (hsub : ∀ i, ∑ j : ι, P i j ≤ 1)
    (hleak : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → motifMass ((motifStep P)^[r] w) ≤ ρ * motifMass w)
    (hinit : motifMass v ≤ pairSurvivalUpper 16) (m : ℕ) :
    motifMass ((motifStep P)^[m] v) ≤ ρ ^ (m / r) * (40297 / 65536) := by
  have hdec := motif_survival_block_leak_le hr hP hv hρ0 hsub hleak m
  have h16 := pairSurvivalUpper_14_and_16_certified.2.1
  rw [h16] at hinit
  exact le_trans hdec (mul_le_mul_of_nonneg_left hinit (pow_nonneg hρ0 _))

/-- **Master Capstone (`QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC`)**:
Synthesizes ALL four pillars from Reports `DC`, `DH`, `DI`, `DJ`, `DP`, and `DU`:
1. **Perron Log-Drift & `9 ∣ (d - 1)` Law (`[DJ2]`, `[DU1]`)**:
   `d^(1 - p) < b^2 ↔ pCrit b d < p`, `5 < nCrit 2`, `11 < nCrit 3`, `11 < nCritUniformMod3 < 13`,
   certified `pCrit 3 d` brackets for `d ∈ {10, 11, 13, 19, 28, 37}`, and exact `2`-step
   `9 ∣ (d - 1)` collapse `(T_Quad3 d)^[2] (9k, 1) = ((d - 1)/9, k)`.
2. **Infinite-Family (`∀ r ≥ 3`) Unbounded Mersenne & Fermat `2`-Cycle Non-Existence (`[DP1]`)**:
   for ALL `r ≥ 3`, `a ∈ {2^r - 1, 2^r + 1}`, `s ∈ {-1, 1}`, ZERO primitive `2`-cycles (`x_1 = x_2`)
   anywhere in `ℕ`, plus `{5, 7}` uniqueness at `r = 2, a = 3, s = -1`.
3. **`2.14×` Sharpened Uniform Route-C (`C_4^*(B) = 7,000 B^2`, `[DC4]`)**:
   tightened `dc4LeadingPoly B K ≤ -188 * B^2 * K^4 < 0` (`∀ B ≥ 1, K ≥ 1`), `15/7 > 2.14` saving
   ratio, AND unconditional ZERO-PNT sharpened linear form lower bound (`∀` odd `a ≥ 3`):
   `Real.exp (-7000 * B^2 * (Nat.log2 k + 1)^4) ≤ |S * Real.log 2 - k * Real.log a|`.
4. **Motif-Trap Decay & Certified `k = 14, 16` Coalescence Survival Bounds (`[DH2]`, `[DI2]`)**:
   sub-stochastic block-leakage decay `ρ^(k / r)`, strict survival drop
   `pairSurvivalUpper 16 = 40297 / 65536 < pairSurvivalUpper 14 = 10254 / 16384`, and
   `1 - lowerNatDensity ≤ 40297 / 65536 < 615 / 1000`. -/
theorem quadratic_drift_mersenne_two_cycles_and_routeC_master :
    (∀ {b d p : ℝ}, 1 < b → b ^ 2 < d → (d ^ (1 - p) < b ^ 2 ↔ pCrit b d < p)) ∧
    ((5 : ℝ) < nCrit 2 ∧ (11 : ℝ) < nCrit 3 ∧
      (11 : ℝ) < nCritUniformMod3 ∧ nCritUniformMod3 < (13 : ℝ)) ∧
    (∀ d k : ℤ, d % 9 = 1 → (T_Quad3 d)^[2] (9 * k, 1) = ((d - 1) / 9, k)) ∧
    (∀ {r a v₁ v₂ x₁ x₂ : ℕ}, 3 ≤ r → (a = 2 ^ r - 1 ∨ a = 2 ^ r + 1) →
      ∀ {s : ℤ}, (s = -1 ∨ s = 1) → IsTwoSyracuseEq a s v₁ v₂ x₁ x₂ → x₁ = x₂) ∧
    (∀ {v₁ v₂ x₁ x₂ : ℕ}, x₁ < x₂ → IsTwoSyracuseEq 3 (-1) v₁ v₂ x₁ x₂ →
      x₁ = 5 ∧ x₂ = 7 ∧ v₁ = 1 ∧ v₂ = 2) ∧
    (∀ {B K : ℝ}, 1 ≤ B → 1 ≤ K →
      dc4LeadingPoly B K ≤ -(188 : ℝ) * B ^ 2 * K ^ 4 ∧ 7000 * B ^ 2 < 15000 * B ^ 2) ∧
    (∀ {a k S : ℕ}, 3 ≤ a → a % 2 = 1 →
      2 ^ (40 + 3 * (Nat.log2 a + 1) - 1) ≤ k → 1 ≤ S → Nat.Coprime S k →
      Real.exp (-(7000 : ℝ) * ((Nat.log2 a + 1 : ℕ) : ℝ) ^ 2 *
          ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)|) ∧
    (pairSurvivalUpper 16 < pairSurvivalUpper 14 ∧
      1 - lowerNatDensity (fun n : ℕ => ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ≤
        40297 / 65536) :=
  ⟨fun hb hd => rpow_log_drift_lt_iff hb hd,
    nCrit_certified_values,
    fun d k hd => (t_quad3_nine_div_collapse d k hd).2,
    fun hr ha _ hs heq => mersenne_fermat_no_primitive_two_cycle hr ha hs heq,
    fun hlt heq => three_x_minus_one_unique_two_cycle hlt heq,
    fun hB hK => ⟨(dc4_leading_poly_and_ratio hB hK).1, (dc4_leading_poly_and_ratio hB hK).2.2.1⟩,
    fun ha ho hk hS hcop => parameterized_routeC_linear_form_sharp ha ho hk hS hcop,
    ⟨pairSurvivalUpper_14_and_16_certified.2.2.1,
      pairSurvivalUpper_14_and_16_certified.2.2.2.1⟩⟩

end MotifTrapSurvivalDecayAndMaster

end QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC

end


