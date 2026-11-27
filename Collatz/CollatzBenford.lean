module

public import Collatz.TaoBirkhoffErgodic
public import Collatz.LagariasWeissLaw
public import Collatz.TaoFLLN
public import Collatz.TaoNaturalDensityCore
public import Collatz.TaoSection2
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Individual-Orbit Strong Benford's Law & All-Base Mantissa Equidistribution

This module proves **unconditional individual-orbit Strong Benford's Law and all-base mantissa
equidistribution** (`∀ b : ℕ, 2 ≤ b`, including decimal `b = 10`, binary `b = 2`, ternary `b = 3`)
along **both** Syracuse trajectories (`syracuseIter j (stripTwos n)`) and full Collatz trajectories
(`collatzIter t n`), all the way down to:
1. every power cutoff `n^ε` (`0 < ε < 1`) with **superpolynomial** `O_A(X / (Real.log X)^A)`
   natural-density exceptional-set savings, AND
2. every diverging cutoff `f(n) → ∞` (`f(n) = o(n^ε)`) in **`HasNatDensityOne`** (and along every
   arithmetic progression `a * n + r`, `a ≥ 1`).

Prior literature (Kontorovich–Miller 2005; Lagarias–Soundararajan 2006) proves *ensemble* Benford
distribution across initial values at bounded depth `2^m ≪ X`. Combining our individual-orbit
`Geom(1/2)` cylinder law and exact `1/3`–`2/3` Collatz parity law (`Collatz.TaoBirkhoffErgodic`)
with an all-base irrationality dichotomy, unified finite-alphabet `L`-block second-moment
cancellation, initial-phase cancellation along trajectories, and a 100% elementary discrete-Fejér
trigonometric-polynomial envelope (pure finite sums, zero integration), we obtain individual-orbit
Weyl equidistribution and Strong Benford's Law all the way to the bottom of typical trajectories.
-/

@[expose] public section

open scoped BigOperators
open Complex

/-!
## 1. Base-`b` Logarithm, Mantissa, Leading Digits, & Unit-Circle Character `eUnit`
-/

section BenfordBasics

/-- Unit-circle additive character `e(x) = exp(2π i x)`. -/
noncomputable def eUnit (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Base-`b` real logarithm `log_b(x) = Real.log x / Real.log b`. -/
noncomputable def logBase (b : ℕ) (x : ℝ) : ℝ :=
  Real.log x / Real.log (b : ℝ)

/-- Base-`b` fractional mantissa `Int.fract (log_b n) ∈ [0, 1)`. -/
noncomputable def mantissa (b n : ℕ) : ℝ :=
  Int.fract (logBase b (n : ℝ))

/-- Exact base-`b` leading digit of `n ≥ 1` (`1 ≤ leadingDigit b n < b` for `b ≥ 2`). -/
def leadingDigit (b n : ℕ) : ℕ :=
  n / b ^ Nat.log b n

/-- Exact base-`b` `k`-digit leading prefix of `n` (for `n ≥ b^(k-1)`). -/
def leadingPrefix (b k n : ℕ) : ℕ :=
  n / b ^ (Nat.log b n + 1 - k)

theorem leadingPrefix_one (b n : ℕ) : leadingPrefix b 1 n = leadingDigit b n := by
  simp [leadingPrefix, leadingDigit]

theorem eUnit_norm (x : ℝ) : ‖eUnit x‖ = 1 := by
  unfold eUnit
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem eUnit_zero : eUnit 0 = 1 := by
  simp [eUnit]

theorem eUnit_add (x y : ℝ) : eUnit (x + y) = eUnit x * eUnit y := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eUnit_neg (x : ℝ) : eUnit (-x) = (eUnit x)⁻¹ := by
  unfold eUnit
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem eUnit_sub (x y : ℝ) : eUnit (x - y) = eUnit x * (eUnit y)⁻¹ := by
  rw [sub_eq_add_neg, eUnit_add, eUnit_neg]

theorem eUnit_int (m : ℤ) : eUnit (m : ℝ) = 1 := by
  unfold eUnit
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem eUnit_add_int (x : ℝ) (m : ℤ) : eUnit (x + (m : ℝ)) = eUnit x := by
  rw [eUnit_add, eUnit_int, mul_one]

theorem eUnit_fract (x : ℝ) : eUnit (Int.fract x) = eUnit x := by
  have h : x = Int.fract x + ((⌊x⌋ : ℤ) : ℝ) := by
    unfold Int.fract; ring
  conv_rhs => rw [h]
  exact (eUnit_add_int (Int.fract x) ⌊x⌋).symm

theorem eUnit_nat_mul (n : ℕ) (x : ℝ) : eUnit ((n : ℝ) * x) = (eUnit x) ^ n := by
  induction n with
  | zero => simp [eUnit_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, eUnit_add, ih, pow_succ]

theorem eUnit_int_mul (m : ℤ) (x : ℝ) : eUnit ((m : ℝ) * x) = (eUnit x) ^ m := by
  unfold eUnit
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem star_eUnit (x : ℝ) : star (eUnit x) = eUnit (-x) := by
  unfold eUnit
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem eUnit_eq_one_iff (x : ℝ) : eUnit x = 1 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  unfold eUnit
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have h1 : (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc
        (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
    have h2 : (x : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI h1
    exact_mod_cast h2
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; ring

theorem eUnit_re (x : ℝ) : (eUnit x).re = Real.cos (2 * Real.pi * x) := by
  unfold eUnit
  simpa using Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)

theorem eUnit_im (x : ℝ) : (eUnit x).im = Real.sin (2 * Real.pi * x) := by
  unfold eUnit
  simpa using Complex.exp_ofReal_mul_I_im (2 * Real.pi * x)

theorem norm_eUnit_sub_one_eq (x : ℝ) :
    ‖eUnit x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hsq : ‖eUnit x - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      eUnit_re, eUnit_im]
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      have h1 := Real.cos_two_mul (Real.pi * x)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * x)
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, h1]
      linarith
    have hsin2 : Real.sin (2 * Real.pi * x) ^ 2 + Real.cos (2 * Real.pi * x) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have habs : |Real.sin (Real.pi * x)| ^ 2 = Real.sin (Real.pi * x) ^ 2 := sq_abs _
    nlinarith
  have h1 : 0 ≤ ‖eUnit x - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * x)| := by positivity
  nlinarith

theorem norm_eUnit_sub_eUnit_le (x y : ℝ) :
    ‖eUnit x - eUnit y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfact : eUnit x - eUnit y = eUnit y * (eUnit (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eUnit_add, add_sub_cancel]
  rw [hfact, norm_mul, eUnit_norm, one_mul, norm_eUnit_sub_one_eq]
  have hsin := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

theorem norm_geom_sum_le {r : ℂ} (hr1 : ‖r‖ ≤ 1) (hrne : r ≠ 1) (m : ℕ) :
    ‖∑ d ∈ Finset.range m, r ^ d‖ ≤ 2 / ‖1 - r‖ := by
  have hden : 0 < ‖1 - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrne.symm)
  have hmul : (1 - r) * (∑ d ∈ Finset.range m, r ^ d) = 1 - r ^ m := by
    have h := geom_sum_mul r m
    have h' : (r - 1) * (∑ d ∈ Finset.range m, r ^ d) = r ^ m - 1 := by
      rw [mul_comm]; exact h
    linear_combination -h'
  have hnorm : ‖1 - r‖ * ‖∑ d ∈ Finset.range m, r ^ d‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    calc
      ‖1 - r ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖r ^ m‖ := norm_sub_le 1 (r ^ m)
      _ = 1 + ‖r‖ ^ m := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 ^ m := by gcongr
      _ = 2 := by norm_num
  exact (le_div_iff₀' hden).mpr hnorm

theorem log_base_pos {b : ℕ} (hb : 2 ≤ b) : 0 < Real.log (b : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < b by omega))

theorem floor_logBase_eq_natLog {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ⌊logBase b (n : ℝ)⌋ = (Nat.log b n : ℤ) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hloN : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b (by omega)
  have hhiN : n < b ^ (Nat.log b n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hloR : (b : ℝ) ^ Nat.log b n ≤ (n : ℝ) := by exact_mod_cast hloN
  have hhiR : (n : ℝ) < (b : ℝ) ^ (Nat.log b n + 1) := by exact_mod_cast hhiN
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlo : (Nat.log b n : ℝ) ≤ logBase b (n : ℝ) := by
    unfold logBase
    rw [le_div_iff₀ hlogb]
    have h1 := Real.log_le_log (pow_pos hb_pos _) hloR
    rwa [Real.log_pow] at h1
  have hhi : logBase b (n : ℝ) < (Nat.log b n : ℝ) + 1 := by
    unfold logBase
    rw [div_lt_iff₀ hlogb]
    have h1 := Real.log_lt_log hn_pos hhiR
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Exact equivalence between `k`-digit base-`b` leading prefix and half-open mantissa interval
(zero boundary error even at exact powers of `b`!). -/
theorem leadingPrefix_eq_iff_mantissa_mem {b k D n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hDlo : b ^ (k - 1) ≤ D) (hn : b ^ (k - 1) ≤ n) :
    leadingPrefix b k n = D ↔
      logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ) ≤ mantissa b n ∧
      mantissa b n < logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hDpos : 1 ≤ D := le_trans (Nat.one_le_pow _ _ (by omega)) hDlo
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  have hlogn_ge : k - 1 ≤ Nat.log b n := by
    have := Nat.le_log_of_pow_le (by omega : 1 < b) hn
    exact this
  set e : ℕ := Nat.log b n + 1 - k
  have he_add : e + (k - 1) = Nat.log b n := by omega
  have hfl : ⌊logBase b (n : ℝ)⌋ = (Nat.log b n : ℤ) := floor_logBase_eq_natLog hb hn1
  have hmant : mantissa b n = logBase b (n : ℝ) - (Nat.log b n : ℝ) := by
    unfold mantissa Int.fract
    rw [hfl]
    simp
  have hstep1 : leadingPrefix b k n = D ↔ D * b ^ e ≤ n ∧ n < (D + 1) * b ^ e := by
    unfold leadingPrefix
    have hbe_pos : 0 < b ^ e := pow_pos (by omega) e
    constructor
    · intro h
      have h1 : D * b ^ e ≤ n := by
        rw [← h]
        exact Nat.div_mul_le_self n (b ^ e)
      have h2 : n < (D + 1) * b ^ e := by
        rw [← h, add_mul, one_mul]
        have := Nat.div_add_mod n (b ^ e)
        have hmod := Nat.mod_lt n hbe_pos
        nlinarith
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hdiv_ge : D ≤ n / b ^ e := (Nat.le_div_iff_mul_le hbe_pos).mpr h1
      have hdiv_lt : n / b ^ e < D + 1 := (Nat.div_lt_iff_lt_mul hbe_pos).mpr h2
      dsimp only [e] at hdiv_ge hdiv_lt
      omega
  rw [hstep1, hmant]
  have hlo_iff : D * b ^ e ≤ n ↔
      logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ) ≤ logBase b (n : ℝ) - (Nat.log b n : ℝ) := by
    have hlogD : logBase b ((D * b ^ e : ℕ) : ℝ) = logBase b (D : ℝ) + (e : ℝ) := by
      unfold logBase
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div,
        mul_div_cancel_right₀ _ (ne_of_gt hlogb)]
    have heR : (e : ℝ) + ((k - 1 : ℕ) : ℝ) = (Nat.log b n : ℝ) := by exact_mod_cast he_add
    constructor
    · intro hle
      have hleR : ((D * b ^ e : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      have h1 : logBase b ((D * b ^ e : ℕ) : ℝ) ≤ logBase b (n : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hleR) (le_of_lt hlogb)
      rw [hlogD] at h1
      linarith
    · intro hle
      have h1 : Real.log ((D * b ^ e : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        have h2 : logBase b ((D * b ^ e : ℕ) : ℝ) ≤ logBase b (n : ℝ) := by
          rw [hlogD]; linarith
        unfold logBase at h2
        exact (div_le_div_iff_of_pos_right hlogb).mp h2
      have hleR : ((D * b ^ e : ℕ) : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
      exact_mod_cast hleR
  have hhi_iff : n < (D + 1) * b ^ e ↔
      logBase b (n : ℝ) - (Nat.log b n : ℝ) < logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    have hlogD1 : logBase b (((D + 1) * b ^ e : ℕ) : ℝ) =
        logBase b ((D + 1 : ℕ) : ℝ) + (e : ℝ) := by
      unfold logBase
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div,
        mul_div_cancel_right₀ _ (ne_of_gt hlogb)]
    have heR : (e : ℝ) + ((k - 1 : ℕ) : ℝ) = (Nat.log b n : ℝ) := by exact_mod_cast he_add
    constructor
    · intro hlt
      have hltR : (n : ℝ) < (((D + 1) * b ^ e : ℕ) : ℝ) := by exact_mod_cast hlt
      have h1 : logBase b (n : ℝ) < logBase b (((D + 1) * b ^ e : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hltR) hlogb
      rw [hlogD1] at h1
      linarith
    · intro hlt
      have h1 : Real.log (n : ℝ) < Real.log (((D + 1) * b ^ e : ℕ) : ℝ) := by
        have h2 : logBase b (n : ℝ) < logBase b (((D + 1) * b ^ e : ℕ) : ℝ) := by
          rw [hlogD1]; linarith
        unfold logBase at h2
        exact (div_lt_div_iff_of_pos_right hlogb).mp h2
      have hltR : (n : ℝ) < (((D + 1) * b ^ e : ℕ) : ℝ) :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
      exact_mod_cast hltR
  exact and_congr hlo_iff hhi_iff

/-- Exact equivalence between single leading digit `1 ≤ d < b` and `[log_b d, log_b (d + 1))`. -/
theorem leadingDigit_eq_iff_mantissa_mem {b d n : ℕ} (hb : 2 ≤ b) (hd1 : 1 ≤ d)
    (hn : 1 ≤ n) :
    leadingDigit b n = d ↔
      logBase b (d : ℝ) ≤ mantissa b n ∧ mantissa b n < logBase b ((d + 1 : ℕ) : ℝ) := by
  have h := leadingPrefix_eq_iff_mantissa_mem (b := b) (k := 1) (D := d) (n := n)
    hb (by omega) (by simpa using hd1) (by simpa using hn)
  simpa [leadingPrefix_one] using h

end BenfordBasics

/-!
## 2. All-Base Irrationality Dichotomy & Unified `L`-Block Second-Moment Cancellation
-/

section SecondMomentCancellation

/-- **All-Base Irrationality Dichotomy**: for every base `b ≥ 2` and every nonzero harmonic
`h : ℤ`, it is impossible for both `h * log_b 2` and `h * log_b 3` to be integers (since
`2^p ≠ 3^q` for `p, q ≥ 1`). -/
theorem all_base_irrationality_dichotomy {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0) :
    eUnit (-(h : ℝ) * logBase b 2) ≠ 1 ∨ eUnit ((h : ℝ) * logBase b 3) ≠ 1 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h2, h3⟩
  rw [eUnit_eq_one_iff] at h2 h3
  rcases h2 with ⟨m₂, hm₂⟩
  rcases h3 with ⟨m₃, hm₃⟩
  have hlogb : Real.log (b : ℝ) ≠ 0 := ne_of_gt (log_base_pos hb)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have heq2 : -(h : ℝ) * Real.log 2 = (m₂ : ℝ) * Real.log (b : ℝ) := by
    unfold logBase at hm₂
    have := congrArg (· * Real.log (b : ℝ)) hm₂
    simpa [mul_div_assoc', div_mul_cancel₀ _ hlogb] using this
  have heq3 : (h : ℝ) * Real.log 3 = (m₃ : ℝ) * Real.log (b : ℝ) := by
    unfold logBase at hm₃
    have := congrArg (· * Real.log (b : ℝ)) hm₃
    simpa [mul_div_assoc', div_mul_cancel₀ _ hlogb] using this
  have hm₂_ne : m₂ ≠ 0 := by
    intro h0
    rw [h0] at heq2
    simp only [Int.cast_zero, zero_mul] at heq2
    have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have : -(h : ℝ) * Real.log 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hhR) (ne_of_gt hlog2)
    exact this heq2
  have hm₃_ne : m₃ ≠ 0 := by
    intro h0
    rw [h0] at heq3
    simp only [Int.cast_zero, zero_mul] at heq3
    have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have : (h : ℝ) * Real.log 3 ≠ 0 := mul_ne_zero hhR (ne_of_gt hlog3)
    exact this heq3
  have hcross : (h : ℝ) * (-(m₃ : ℝ) * Real.log 2 - (m₂ : ℝ) * Real.log 3) = 0 := by
    calc
      (h : ℝ) * (-(m₃ : ℝ) * Real.log 2 - (m₂ : ℝ) * Real.log 3)
          = (m₃ : ℝ) * (-(h : ℝ) * Real.log 2) - (m₂ : ℝ) * ((h : ℝ) * Real.log 3) := by ring
      _ = (m₃ : ℝ) * ((m₂ : ℝ) * Real.log (b : ℝ)) - (m₂ : ℝ) * ((m₃ : ℝ) * Real.log (b : ℝ)) := by
        rw [heq2, heq3]
      _ = 0 := by ring
  have hlin : -(m₃ : ℝ) * Real.log 2 = (m₂ : ℝ) * Real.log 3 := by
    have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have h0 := (mul_eq_zero.mp hcross).resolve_left hhR
    linarith
  have habs : (|m₃| : ℝ) * Real.log 2 = (|m₂| : ℝ) * Real.log 3 := by
    have h1 := congrArg abs hlin
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hlog2, abs_of_pos hlog3] at h1
    exact h1
  set p : ℕ := m₃.natAbs
  set q : ℕ := m₂.natAbs
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm₃_ne)
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm₂_ne)
  have habsN : (p : ℝ) * Real.log 2 = (q : ℝ) * Real.log 3 := by
    have h3 : (p : ℝ) = |(m₃ : ℝ)| := by
      dsimp only [p]
      rw [show (m₃.natAbs : ℝ) = ((m₃.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs, Int.cast_abs]
    have h2 : (q : ℝ) = |(m₂ : ℝ)| := by
      dsimp only [q]
      rw [show (m₂.natAbs : ℝ) = ((m₂.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs, Int.cast_abs]
    rw [h3, h2]
    exact_mod_cast habs
  have hexp : Real.exp ((p : ℝ) * Real.log 2) = Real.exp ((q : ℝ) * Real.log 3) :=
    congrArg Real.exp habsN
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hpowN : 2 ^ p = 3 ^ q := by exact_mod_cast hexp
  have hev : (2 ^ p) % 2 = 0 := by
    have hp' : p = (p - 1) + 1 := by omega
    rw [hp', pow_succ]
    omega
  have hodd : (3 ^ q) % 2 = 1 := by
    induction q with
    | zero => norm_num
    | succ q ih => rw [pow_succ]; omega
  omega

/-- Infinite `Geom(1/2)` one-step circle multiplier
`μ_∞(b, h) = e(h log_b 3) * e(-h log_b 2) / (2 - e(-h log_b 2))`. -/
noncomputable def geomCharInf (b : ℕ) (h : ℤ) : ℂ :=
  eUnit ((h : ℝ) * logBase b 3) *
    (eUnit (-(h : ℝ) * logBase b 2) / (2 - eUnit (-(h : ℝ) * logBase b 2)))

theorem norm_two_sub_eUnit_ge_one (x : ℝ) : 1 ≤ ‖(2 : ℂ) - eUnit x‖ := by
  have h := norm_sub_norm_le (2 : ℂ) (eUnit x)
  rw [eUnit_norm] at h
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith

theorem norm_two_sub_eUnit_gt_one {x : ℝ} (hne : eUnit x ≠ 1) :
    1 < ‖(2 : ℂ) - eUnit x‖ := by
  have hsq : 1 < ‖(2 : ℂ) - eUnit x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, zero_sub,
      eUnit_re, eUnit_im]
    have htrig : Real.cos (2 * Real.pi * x) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hcos_lt : Real.cos (2 * Real.pi * x) < 1 := by
      have hle : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hsin0 : Real.sin (2 * Real.pi * x) = 0 := by nlinarith
        apply hne
        apply Complex.ext
        · simp [eUnit_re, heq]
        · simp [eUnit_im, hsin0]
    nlinarith
  have hnn : 0 ≤ ‖(2 : ℂ) - eUnit x‖ := norm_nonneg _
  nlinarith

theorem norm_geomCharInf_le_one (b : ℕ) (h : ℤ) : ‖geomCharInf b h‖ ≤ 1 := by
  unfold geomCharInf
  rw [norm_mul, norm_div, eUnit_norm, eUnit_norm, one_mul]
  exact div_le_one_of_le₀ (norm_two_sub_eUnit_ge_one _) (norm_nonneg _)

/-- **Unified Non-Resonance Theorem**: for ALL bases `b ≥ 2` and ALL nonzero harmonics `h ≠ 0`
(both `b = 2^r` and `b ≠ 2^r` simultaneously!), `geomCharInf b h ≠ 1`. -/
theorem geomCharInf_ne_one {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0) :
    geomCharInf b h ≠ 1 := by
  rcases all_base_irrationality_dichotomy hb hh with h2 | h3
  · intro heq
    have hnorm : ‖geomCharInf b h‖ < 1 := by
      unfold geomCharInf
      rw [norm_mul, norm_div, eUnit_norm, eUnit_norm, one_mul]
      exact (div_lt_one (lt_trans zero_lt_one (norm_two_sub_eUnit_gt_one h2))).mpr
        (norm_two_sub_eUnit_gt_one h2)
    rw [heq, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  · by_cases h2 : eUnit (-(h : ℝ) * logBase b 2) = 1
    · unfold geomCharInf
      rw [h2]
      have hsimp : (1 : ℂ) / (2 - 1) = 1 := by norm_num
      rw [hsimp, mul_one]
      exact h3
    · intro heq
      have hnorm : ‖geomCharInf b h‖ < 1 := by
        unfold geomCharInf
        rw [norm_mul, norm_div, eUnit_norm, eUnit_norm, one_mul]
        exact (div_lt_one (lt_trans zero_lt_one (norm_two_sub_eUnit_gt_one h2))).mpr
          (norm_two_sub_eUnit_gt_one h2)
      rw [heq, norm_one] at hnorm
      exact lt_irrefl 1 hnorm

/-- Truncated geometric normalization `q_K = ∑_{v=1}^K 2^{-v} = 1 - 2^{-K}`. -/
noncomputable def qTrunc (K : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) ^ K

/-- Exact finite geometric sum `∑_{v < K} (1/2)^(v + 1) = 1 - (1/2)^K`. -/
theorem sum_half_pow_succ (K : ℕ) :
    ∑ v ∈ Finset.range K, (1 / 2 : ℝ) ^ (v + 1) = qTrunc K := by
  unfold qTrunc
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Exact finite linear geometric sum `∑_{v < K} (v + 2) * (1/2)^(v + 1) = 3 - (K + 3) * (1/2)^K`. -/
theorem sum_linear_half_pow_succ (K : ℕ) :
    ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (v + 1) =
      3 - ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- Exact finite quadratic geometric sum
`∑_{v < K} (v + 2)^2 * (1/2)^(v + 1) = 11 - (K^2 + 6 K + 11) * (1/2)^K`. -/
theorem sum_sq_half_pow_succ (K : ℕ) :
    ∑ v ∈ Finset.range K, (((v + 2 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (v + 1) =
      11 - ((K : ℝ) ^ 2 + 6 * (K : ℝ) + 11) * (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- One-step phase multiplier for Syracuse valuation `v ≥ 1`. -/
noncomputable def syrStepChar (b : ℕ) (h : ℤ) (v : ℕ) : ℂ :=
  eUnit ((h : ℝ) * (logBase b 3 - (v : ℝ) * logBase b 2))

theorem syrStepChar_norm (b : ℕ) (h : ℤ) (v : ℕ) : ‖syrStepChar b h v‖ = 1 :=
  eUnit_norm _

theorem syrStepChar_eq (b : ℕ) (h : ℤ) (v : ℕ) :
    syrStepChar b h v = eUnit ((h : ℝ) * logBase b 3) * (eUnit (-(h : ℝ) * logBase b 2)) ^ v := by
  unfold syrStepChar
  rw [← eUnit_nat_mul, ← eUnit_add]
  congr 1
  ring

/-- Truncated one-step `Geom(1/2)` characteristic value `μ_K(b, h)`. -/
noncomputable def muTrunc (b : ℕ) (h : ℤ) (K : ℕ) : ℂ :=
  ∑ v ∈ Finset.range K, (((1 / 2 : ℝ) ^ (v + 1) : ℝ) : ℂ) * syrStepChar b h (v + 1)

/-- Normalized truncated multiplier `r_K(b, h) = μ_K(b, h) / q_K`. -/
noncomputable def rTrunc (b : ℕ) (h : ℤ) (K : ℕ) : ℂ :=
  muTrunc b h K / (qTrunc K : ℂ)

theorem qTrunc_ge_half {K : ℕ} (hK : 1 ≤ K) : (1 / 2 : ℝ) ≤ qTrunc K := by
  unfold qTrunc
  have h : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  norm_num at h
  linarith

theorem qTrunc_pos {K : ℕ} (hK : 1 ≤ K) : 0 < qTrunc K :=
  lt_of_lt_of_le (by norm_num) (qTrunc_ge_half hK)

theorem qTrunc_le_one (K : ℕ) : qTrunc K ≤ 1 := by
  unfold qTrunc
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

theorem norm_muTrunc_le_qTrunc (b : ℕ) (h : ℤ) (K : ℕ) :
    ‖muTrunc b h K‖ ≤ qTrunc K := by
  unfold muTrunc
  calc
    ‖∑ v ∈ Finset.range K, (((1 / 2 : ℝ) ^ (v + 1) : ℝ) : ℂ) * syrStepChar b h (v + 1)‖
        ≤ ∑ v ∈ Finset.range K, ‖(((1 / 2 : ℝ) ^ (v + 1) : ℝ) : ℂ) * syrStepChar b h (v + 1)‖ :=
      norm_sum_le _ _
    _ = ∑ v ∈ Finset.range K, (1 / 2 : ℝ) ^ (v + 1) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [norm_mul, syrStepChar_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    _ = qTrunc K := sum_half_pow_succ K

theorem norm_rTrunc_le_one (b : ℕ) (h : ℤ) {K : ℕ} (hK : 1 ≤ K) :
    ‖rTrunc b h K‖ ≤ 1 := by
  unfold rTrunc
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (qTrunc_pos hK))]
  exact div_le_one_of_le₀ (norm_muTrunc_le_qTrunc b h K) (le_of_lt (qTrunc_pos hK))

theorem muTrunc_eq_geomCharInf_mul (b : ℕ) (h : ℤ) (K : ℕ) :
    muTrunc b h K =
      geomCharInf b h * (1 - (eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K) := by
  set z₂ : ℂ := eUnit (-(h : ℝ) * logBase b 2)
  set z₃ : ℂ := eUnit ((h : ℝ) * logBase b 3)
  have h2sub : (2 : ℂ) - z₂ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (norm_two_sub_eUnit_ge_one _))
  have h1sub : (1 : ℂ) - z₂ / 2 ≠ 0 := by
    intro h0
    apply h2sub
    linear_combination 2 * h0
  have hsum : muTrunc b h K = z₃ * (z₂ / 2) * ∑ v ∈ Finset.range K, (z₂ / 2) ^ v := by
    unfold muTrunc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [syrStepChar_eq]
    have hpow : (((1 / 2 : ℝ) ^ (v + 1) : ℝ) : ℂ) = ((1 / 2 : ℂ)) ^ (v + 1) := by push_cast; rfl
    have hz₂ : eUnit (-(h : ℝ) * logBase b 2) = z₂ := rfl
    have hz₃ : eUnit ((h : ℝ) * logBase b 3) = z₃ := rfl
    rw [hpow, hz₂, hz₃, pow_succ, pow_succ]
    simp only [div_eq_mul_inv, mul_pow]
    ring
  have hgeom : (1 - z₂ / 2) * ∑ v ∈ Finset.range K, (z₂ / 2) ^ v = 1 - (z₂ / 2) ^ K := by
    have h := geom_sum_mul (z₂ / 2) K
    linear_combination -h
  have hsum' : ∑ v ∈ Finset.range K, (z₂ / 2) ^ v = (1 - (z₂ / 2) ^ K) / (1 - z₂ / 2) :=
    eq_div_of_mul_eq h1sub (by rw [mul_comm]; exact hgeom)
  rw [hsum, hsum']
  unfold geomCharInf
  dsimp only [z₂, z₃] at h2sub h1sub ⊢
  field_simp [h2sub, h1sub]

theorem norm_rTrunc_sub_geomCharInf_le (b : ℕ) (h : ℤ) {K : ℕ} (hK : 1 ≤ K) :
    ‖rTrunc b h K - geomCharInf b h‖ ≤ 4 * (1 / 2 : ℝ) ^ K := by
  have hqpos : 0 < qTrunc K := qTrunc_pos hK
  have hqne : (qTrunc K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hqpos)
  have hdiff : rTrunc b h K - geomCharInf b h =
      (muTrunc b h K - (qTrunc K : ℂ) * geomCharInf b h) / (qTrunc K : ℂ) := by
    unfold rTrunc
    field_simp [hqne]
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hqpos)]
  have hnum : ‖muTrunc b h K - (qTrunc K : ℂ) * geomCharInf b h‖ ≤ 2 * (1 / 2 : ℝ) ^ K := by
    rw [muTrunc_eq_geomCharInf_mul]
    have hqC : (qTrunc K : ℂ) = 1 - (((1 / 2 : ℝ) ^ K : ℝ) : ℂ) := by
      unfold qTrunc; push_cast; rfl
    rw [hqC]
    have hfact :
        geomCharInf b h * (1 - (eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K) -
          (1 - (((1 / 2 : ℝ) ^ K : ℝ) : ℂ)) * geomCharInf b h =
        geomCharInf b h * ((((1 / 2 : ℝ) ^ K : ℝ) : ℂ) -
          (eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K) := by ring
    rw [hfact, norm_mul]
    have h1 : ‖geomCharInf b h‖ ≤ 1 := norm_geomCharInf_le_one b h
    have h2 : ‖(((1 / 2 : ℝ) ^ K : ℝ) : ℂ) - (eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K‖ ≤
        2 * (1 / 2 : ℝ) ^ K := by
      calc
        ‖(((1 / 2 : ℝ) ^ K : ℝ) : ℂ) - (eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K‖
            ≤ ‖(((1 / 2 : ℝ) ^ K : ℝ) : ℂ)‖ + ‖(eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K‖ :=
          norm_sub_le _ _
        _ = (1 / 2 : ℝ) ^ K + (1 / 2 : ℝ) ^ K := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
            norm_pow, norm_div, eUnit_norm]
          norm_num
        _ = 2 * (1 / 2 : ℝ) ^ K := by ring
    calc
      ‖geomCharInf b h‖ * ‖(((1 / 2 : ℝ) ^ K : ℝ) : ℂ) -
          (eUnit (-(h : ℝ) * logBase b 2) / 2) ^ K‖
          ≤ 1 * (2 * (1 / 2 : ℝ) ^ K) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * (1 / 2 : ℝ) ^ K := one_mul _
  have hqhalf : (1 / 2 : ℝ) ≤ qTrunc K := qTrunc_ge_half hK
  calc
    ‖muTrunc b h K - (qTrunc K : ℂ) * geomCharInf b h‖ / qTrunc K
        ≤ (2 * (1 / 2 : ℝ) ^ K) / (1 / 2 : ℝ) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hqhalf
    _ = 4 * (1 / 2 : ℝ) ^ K := by ring

/-- Convert a finite-alphabet word `a : Fin L → Fin K` into a positive valuation list in `{1..K}^L`. -/
def wordToList {L K : ℕ} (a : Fin L → Fin K) : List ℕ :=
  List.ofFn (fun t : Fin L => (a t).val + 1)

theorem wordToList_length {L K : ℕ} (a : Fin L → Fin K) :
    (wordToList a).length = L := by
  simp [wordToList]

theorem wordToList_pos {L K : ℕ} (a : Fin L → Fin K) :
    ∀ v ∈ wordToList a, 1 ≤ v := by
  intro v hv
  simp only [wordToList, List.mem_ofFn] at hv
  rcases hv with ⟨t, rfl⟩
  omega

theorem wordToList_injective {L K : ℕ} : Function.Injective (@wordToList L K) := by
  intro a₁ a₂ h
  funext t
  have h1 := congrArg (fun l => l[t.val]?) h
  simp only [wordToList, List.getElem?_ofFn, t.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at h1
  exact Fin.ext (by omega)

/-- Product `Geom(1/2)` weight of a finite-alphabet word `a : Fin L → Fin K`. -/
noncomputable def wordWeight {L K : ℕ} (a : Fin L → Fin K) : ℝ :=
  ∏ t : Fin L, (1 / 2 : ℝ) ^ ((a t).val + 1)

theorem wordWeight_eq_cylWeight {L K : ℕ} (a : Fin L → Fin K) :
    wordWeight a = cylWeight (wordToList a) := by
  unfold wordWeight cylWeight wordToList
  rw [List.sum_ofFn, Finset.prod_pow_eq_pow_sum]

theorem wordWeight_nonneg {L K : ℕ} (a : Fin L → Fin K) : 0 ≤ wordWeight a := by
  unfold wordWeight
  exact Finset.prod_nonneg fun _ _ => by positivity

theorem sum_wordWeight_eq (L K : ℕ) :
    ∑ a : Fin L → Fin K, wordWeight a = (qTrunc K) ^ L := by
  unfold wordWeight
  rw [← Fintype.prod_sum (fun (_ : Fin L) (v : Fin K) => (1 / 2 : ℝ) ^ (v.val + 1))]
  have h1 : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) = qTrunc K := by
    rw [Fin.sum_univ_eq_sum_range (fun v => (1 / 2 : ℝ) ^ (v + 1))]
    exact sum_half_pow_succ K
  rw [Finset.prod_congr rfl (fun _ _ => h1), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- General `L`-block average with per-step factor `f : Fin K → ℂ`:
`Z_L(a) = (1/L) ∑_{t < L} (∏_{i < t} syrStepChar b h (a i + 1)) * f (a t)`. -/
noncomputable def genBlockAvg (b : ℕ) (h : ℤ) (L K : ℕ) (f : Fin K → ℂ)
    (a : Fin L → Fin K) : ℂ :=
  ((1 / (L : ℝ) : ℝ) : ℂ) *
    ∑ t : Fin L,
      (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t), syrStepChar b h ((a i).val + 1)) *
        f (a t)

/-- One-step Collatz phase factor `f_step(v) = 1 + ∑_{r < v} e(h (log_b 3 - r log_b 2))`. -/
noncomputable def colStepFactor (b : ℕ) (h : ℤ) (v : ℕ) : ℂ :=
  1 + ∑ r ∈ Finset.range v, eUnit ((h : ℝ) * (logBase b 3 - (r : ℝ) * logBase b 2))

theorem norm_colStepFactor_le (b : ℕ) (h : ℤ) (v : ℕ) :
    ‖colStepFactor b h v‖ ≤ (v + 1 : ℝ) := by
  unfold colStepFactor
  calc
    ‖1 + ∑ r ∈ Finset.range v, eUnit ((h : ℝ) * (logBase b 3 - (r : ℝ) * logBase b 2))‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ r ∈ Finset.range v,
            eUnit ((h : ℝ) * (logBase b 3 - (r : ℝ) * logBase b 2))‖ := norm_add_le _ _
    _ ≤ 1 + ∑ r ∈ Finset.range v,
          ‖eUnit ((h : ℝ) * (logBase b 3 - (r : ℝ) * logBase b 2))‖ := by
        rw [norm_one]; gcongr; exact norm_sum_le _ _
    _ = 1 + (v : ℝ) := by simp [eUnit_norm]
    _ = (v + 1 : ℝ) := by ring

/-- Syracuse `L`-block average (`f ≡ 1`). -/
noncomputable def syrBlockAvg (b : ℕ) (h : ℤ) (L K : ℕ) (a : Fin L → Fin K) : ℂ :=
  genBlockAvg b h L K (fun _ => 1) a

/-- Full-Collatz `L`-block average (`f v = colStepFactor b h (v + 1)`). -/
noncomputable def colBlockAvg (b : ℕ) (h : ℤ) (L K : ℕ) (a : Fin L → Fin K) : ℂ :=
  genBlockAvg b h L K (fun v => colStepFactor b h (v.val + 1)) a

/-- **Unified Factored Second-Moment Theorem**: for ANY `b ≥ 2`, `h : ℤ`, `L ≥ 1`, `K ≥ 1` with
`rTrunc b h K ≠ 1`, and ANY per-step factor `f : Fin K → ℂ` with weighted `L¹`/`L²` moments
`M₁, M₂ ≥ 0`, the weighted second moment of `genBlockAvg` satisfies
`∑_a wordWeight a * ‖genBlockAvg a‖^2 ≤ (M₂ + 4 * M₁^2 / ‖1 - rTrunc b h K‖) / L`. -/
theorem sum_wordWeight_sq_norm_genBlockAvg_le
    {b : ℕ} {h : ℤ} {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hrne : rTrunc b h K ≠ 1) (f : Fin K → ℂ) {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁)
    (hM₁ : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖f v‖ ≤ M₁)
    (hM₂ : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖f v‖ ^ 2 ≤ M₂) :
    ∑ a : Fin L → Fin K, wordWeight a * ‖genBlockAvg b h L K f a‖ ^ 2 ≤
      (M₂ + 4 * M₁ ^ 2 / ‖1 - rTrunc b h K‖) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hqpos : 0 < qTrunc K := qTrunc_pos hK
  have hqle1 : qTrunc K ≤ 1 := qTrunc_le_one K
  have hqne : (qTrunc K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hqpos)
  set r : ℂ := rTrunc b h K
  have hr1 : ‖r‖ ≤ 1 := norm_rTrunc_le_one b h hK
  have h1mr_pos : 0 < ‖1 - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrne.symm)
  -- Define per-coordinate unnormalized term u t a
  let u : Fin L → (Fin L → Fin K) → ℂ := fun t a =>
    (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t), syrStepChar b h ((a i).val + 1)) * f (a t)
  have hZ : ∀ a, ‖genBlockAvg b h L K f a‖ ^ 2 =
      (1 / (L : ℝ) ^ 2) * ((∑ t : Fin L, u t a) * star (∑ s : Fin L, u s a)).re := by
    intro a
    unfold genBlockAvg
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      one_div_pow]
    congr 1
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.sq_norm (∑ t : Fin L, u t a)
  -- Rewrite weighted second moment as real part of complex double sum
  have hexpand :
      ∑ a : Fin L → Fin K, wordWeight a * ‖genBlockAvg b h L K f a‖ ^ 2 =
        (1 / (L : ℝ) ^ 2) *
          (∑ t : Fin L, ∑ s : Fin L,
            ∑ a : Fin L → Fin K, (wordWeight a : ℂ) * (u s a * star (u t a))).re := by
    trans (1 / (L : ℝ) ^ 2) *
        ∑ a : Fin L → Fin K, wordWeight a *
          ((∑ s : Fin L, u s a) * star (∑ t : Fin L, u t a)).re
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hZ a]; ring
    · congr 1
      have hre1 : ∀ a : Fin L → Fin K,
          wordWeight a * ((∑ s : Fin L, u s a) * star (∑ t : Fin L, u t a)).re =
            ((wordWeight a : ℂ) * ((∑ s : Fin L, u s a) * star (∑ t : Fin L, u t a))).re := by
        intro a; simp [Complex.mul_re]
      simp_rw [hre1, ← Complex.re_sum]
      congr 1
      trans ∑ a : Fin L → Fin K, ∑ t : Fin L, ∑ s : Fin L,
          (wordWeight a : ℂ) * (u s a * star (u t a))
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
  rw [hexpand]
  -- Evaluate the factored complex sum C(t, s) := ∑_a wordWeight a * (u s a * star (u t a))
  let Cterm : Fin L → Fin L → ℂ := fun t s =>
    ∑ a : Fin L → Fin K, (wordWeight a : ℂ) * (u s a * star (u t a))
  -- Split double sum into diagonal (s = t), upper (t < s), and lower (s < t = star upper)
  have hCconj : ∀ t s : Fin L, Cterm s t = star (Cterm t s) := by
    intro t s
    dsimp only [Cterm]
    rw [star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hsplit :
      (∑ t : Fin L, ∑ s : Fin L, Cterm t s).re =
        (∑ t : Fin L, (Cterm t t).re) +
          2 * (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s).re := by
    have hpair :
        ∑ t : Fin L, ∑ s : Fin L, Cterm t s =
          (∑ t : Fin L, Cterm t t) +
            (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s) +
            (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => s < t), Cterm t s) := by
      have hinner : ∀ t : Fin L,
          ∑ s : Fin L, Cterm t s =
            Cterm t t +
              (∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s) +
              (∑ s ∈ Finset.univ.filter (fun s : Fin L => s < t), Cterm t s) := by
        intro t
        have h1 : Finset.univ =
            insert t (Finset.univ.filter (fun s : Fin L => t < s) ∪
              Finset.univ.filter (fun s : Fin L => s < t)) := by
          ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, true_iff]
          rcases lt_trichotomy s t with hlt | heq | hgt
          · exact Or.inr (Or.inr hlt)
          · exact Or.inl heq
          · exact Or.inr (Or.inl hgt)
        have hdisj1 : t ∉ Finset.univ.filter (fun s : Fin L => t < s) ∪
            Finset.univ.filter (fun s : Fin L => s < t) := by
          simp
        have hdisj2 : Disjoint (Finset.univ.filter (fun s : Fin L => t < s))
            (Finset.univ.filter (fun s : Fin L => s < t)) := by
          rw [Finset.disjoint_filter]
          intro s _ h1' h2'; exact lt_asymm h1' h2'
        conv_lhs => rw [h1]
        rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
        ring
      simp_rw [hinner, Finset.sum_add_distrib]
    have hlow :
        (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => s < t), Cterm t s).re =
        (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s).re := by
      have hswap :
          ∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => s < t), Cterm t s =
          ∑ s : Fin L, ∑ t ∈ Finset.univ.filter (fun t : Fin L => s < t), Cterm t s := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hst :
          ∑ s : Fin L, ∑ t ∈ Finset.univ.filter (fun t : Fin L => s < t), Cterm t s =
          star (∑ s : Fin L, ∑ t ∈ Finset.univ.filter (fun t : Fin L => s < t), Cterm s t) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [star_sum]
        refine Finset.sum_congr rfl fun t _ => hCconj s t
      rw [hst, Complex.star_def, Complex.conj_re]
    rw [hpair]
    simp only [Complex.add_re, Complex.re_sum] at hlow ⊢
    linarith
  -- Diagonal bound: (Cterm t t).re ≤ M₂
  have hdiag : ∀ t : Fin L, (Cterm t t).re ≤ M₂ := by
    intro t
    have hpt : ∀ a : Fin L → Fin K,
        (u t a * star (u t a)).re = ‖f (a t)‖ ^ 2 := by
      intro a
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
      dsimp only [u]
      rw [norm_mul, norm_prod]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
          ‖syrStepChar b h ((a i).val + 1)‖ = 1 :=
        Finset.prod_eq_one fun i _ => syrStepChar_norm b h _
      rw [hp1, one_mul]
    have hre : (Cterm t t).re = ∑ a : Fin L → Fin K, wordWeight a * ‖f (a t)‖ ^ 2 := by
      dsimp only [Cterm]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hpt a]
    rw [hre]
    -- Factor across coordinates using Fintype.prod_sum
    let g : Fin L → Fin K → ℝ := fun j v =>
      if j = t then (1 / 2 : ℝ) ^ (v.val + 1) * ‖f v‖ ^ 2 else (1 / 2 : ℝ) ^ (v.val + 1)
    have hfac : ∀ a : Fin L → Fin K, wordWeight a * ‖f (a t)‖ ^ 2 = ∏ j : Fin L, g j (a j) := by
      intro a
      unfold wordWeight
      rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (a j)) (Finset.mem_univ t)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (1 / 2 : ℝ) ^ ((a j).val + 1))
        (Finset.mem_univ t)]
      have hrest :
          ∏ j ∈ Finset.univ.erase t, g j (a j) =
            ∏ j ∈ Finset.univ.erase t, (1 / 2 : ℝ) ^ ((a j).val + 1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [g, Finset.ne_of_mem_erase hj, ↓reduceIte]
      rw [hrest]
      simp only [g, ↓reduceIte]
      ring
    simp_rw [hfac]
    rw [← Fintype.prod_sum g]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ v : Fin K, g j v) (Finset.mem_univ t)]
    have ht_sum : ∑ v : Fin K, g t v ≤ M₂ := by
      simpa [g] using hM₂
    have hrest_le : ∏ j ∈ Finset.univ.erase t, ∑ v : Fin K, g j v ≤ 1 := by
      have hconst : ∏ j ∈ Finset.univ.erase t, ∑ v : Fin K, g j v =
          (qTrunc K) ^ (Finset.univ.erase t).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ t := Finset.ne_of_mem_erase hj
        simp only [g, hne, ↓reduceIte]
        rw [Fin.sum_univ_eq_sum_range (fun v => (1 / 2 : ℝ) ^ (v + 1))]
        exact sum_half_pow_succ K
      rw [hconst]
      exact pow_le_one₀ (le_of_lt hqpos) hqle1
    have ht_nn : 0 ≤ ∑ v : Fin K, g t v := Finset.sum_nonneg fun v _ => by
      simp only [g, ↓reduceIte]; positivity
    calc
      (∑ v : Fin K, g t v) * ∏ j ∈ Finset.univ.erase t, ∑ v : Fin K, g j v
          ≤ (∑ v : Fin K, g t v) * 1 := mul_le_mul_of_nonneg_left hrest_le ht_nn
      _ = ∑ v : Fin K, g t v := mul_one _
      _ ≤ M₂ := ht_sum
  -- Off-diagonal exact factorization: for t < s, Cterm t s = (qTrunc K)^(L - 2) * A * B * r^(s - t - 1)
  let A : ℂ := ∑ v : Fin K,
    (((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) * (syrStepChar b h (v.val + 1) * star (f v))
  let B : ℂ := ∑ v : Fin K, (((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) * f v
  have hAnorm : ‖A‖ ≤ M₁ := by
    dsimp only [A]
    calc
      ‖∑ v : Fin K, (((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) *
          (syrStepChar b h (v.val + 1) * star (f v))‖
          ≤ ∑ v : Fin K, ‖(((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) *
              (syrStepChar b h (v.val + 1) * star (f v))‖ := norm_sum_le _ _
      _ = ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖f v‖ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_mul, norm_mul, syrStepChar_norm, one_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      _ ≤ M₁ := hM₁
  have hBnorm : ‖B‖ ≤ M₁ := by
    dsimp only [B]
    calc
      ‖∑ v : Fin K, (((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) * f v‖
          ≤ ∑ v : Fin K, ‖(((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) * f v‖ := norm_sum_le _ _
      _ = ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖f v‖ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ M₁ := hM₁
  have hoff_exact : ∀ t s : Fin L, t < s →
      Cterm t s = ((qTrunc K : ℂ) ^ (L - 2)) * A * B * r ^ (s.val - t.val - 1) := by
    intro t s hts
    have hL2 : 2 ≤ L := by omega
    -- Product cancellation: for t < s, u s a * star (u t a) separates all L coordinates!
    let g : Fin L → Fin K → ℂ := fun j v =>
      (((1 / 2 : ℝ) ^ (v.val + 1) : ℝ) : ℂ) *
        (if j = t then syrStepChar b h (v.val + 1) * star (f v)
         else if j = s then f v
         else if t < j ∧ j < s then syrStepChar b h (v.val + 1)
         else 1)
    have hpt : ∀ a : Fin L → Fin K,
        (wordWeight a : ℂ) * (u s a * star (u t a)) = ∏ j : Fin L, g j (a j) := by
      intro a
      -- First show u s a * star (u t a) = (∏_{t < j < s} step) * (step t * star (f t)) * f s
      have hprod_cancel :
          (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < s), syrStepChar b h ((a i).val + 1)) *
            star (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
              syrStepChar b h ((a i).val + 1)) =
          syrStepChar b h ((a t).val + 1) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin L => t < i ∧ i < s),
              syrStepChar b h ((a i).val + 1) := by
        have hset : Finset.univ.filter (fun i : Fin L => i < s) =
            Finset.univ.filter (fun i : Fin L => i < t) ∪
              insert t (Finset.univ.filter (fun i : Fin L => t < i ∧ i < s)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert]
          constructor
          · intro his
            rcases lt_trichotomy i t with hlt | rfl | hgt
            · exact Or.inl hlt
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hgt, his⟩)
          · rintro (hit | rfl | ⟨_, his⟩)
            · exact lt_trans hit hts
            · exact hts
            · exact his
        have hd1 : Disjoint (Finset.univ.filter (fun i : Fin L => i < t))
            (insert t (Finset.univ.filter (fun i : Fin L => t < i ∧ i < s))) := by
          rw [Finset.disjoint_left]
          intro i hi hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi hmem
          rcases hmem with rfl | ⟨hgt, _⟩
          · exact lt_irrefl _ hi
          · exact lt_asymm hi hgt
        have ht_nmem : t ∉ Finset.univ.filter (fun i : Fin L => t < i ∧ i < s) := by simp
        rw [hset, Finset.prod_union hd1, Finset.prod_insert ht_nmem, mul_assoc,
          mul_comm (syrStepChar b h ((a t).val + 1) * _), ← mul_assoc]
        have hunit :
            (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
              syrStepChar b h ((a i).val + 1)) *
            star (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
              syrStepChar b h ((a i).val + 1)) = 1 := by
          rw [star_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ => ?_
          unfold syrStepChar
          rw [star_eUnit, ← eUnit_add, add_neg_cancel, eUnit_zero]
        rw [hunit, one_mul]
      have hu : u s a * star (u t a) =
          (syrStepChar b h ((a t).val + 1) * star (f (a t))) * f (a s) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin L => t < i ∧ i < s),
              syrStepChar b h ((a i).val + 1) := by
        dsimp only [u]
        rw [star_mul]
        calc
          (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < s), syrStepChar b h ((a i).val + 1)) *
              f (a s) *
              (star (f (a t)) *
                star (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
                  syrStepChar b h ((a i).val + 1)))
              = ((∏ i ∈ Finset.univ.filter (fun i : Fin L => i < s),
                    syrStepChar b h ((a i).val + 1)) *
                  star (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
                    syrStepChar b h ((a i).val + 1))) *
                  star (f (a t)) * f (a s) := by ring
          _ = (syrStepChar b h ((a t).val + 1) *
                ∏ i ∈ Finset.univ.filter (fun i : Fin L => t < i ∧ i < s),
                  syrStepChar b h ((a i).val + 1)) *
                star (f (a t)) * f (a s) := by rw [hprod_cancel]
          _ = (syrStepChar b h ((a t).val + 1) * star (f (a t))) * f (a s) *
                ∏ i ∈ Finset.univ.filter (fun i : Fin L => t < i ∧ i < s),
                  syrStepChar b h ((a i).val + 1) := by ring
      have hgprod : ∏ j : Fin L, g j (a j) =
          (wordWeight a : ℂ) *
            ∏ j : Fin L,
              (if j = t then syrStepChar b h ((a j).val + 1) * star (f (a j))
               else if j = s then f (a j)
               else if t < j ∧ j < s then syrStepChar b h ((a j).val + 1)
               else 1) := by
        dsimp only [g]
        rw [Finset.prod_mul_distrib]
        congr 1
        unfold wordWeight
        push_cast
        rfl
      rw [hgprod, hu]
      congr 1
      -- Split ∏_{j : Fin L} over {t}, {s}, (t, s), and the rest
      have hts_ne : s ≠ t := ne_of_gt hts
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase (Finset.univ.erase t) _
        (Finset.mem_erase.mpr ⟨hts_ne, Finset.mem_univ s⟩)]
      simp only [hts_ne, ↓reduceIte, ← mul_assoc]
      congr 1
      have hmid_sub : Finset.univ.filter (fun i : Fin L => t < i ∧ i < s) ⊆
          (Finset.univ.erase t).erase s := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨ne_of_lt hi.2, Finset.mem_erase.mpr ⟨ne_of_gt hi.1, Finset.mem_univ i⟩⟩
      rw [← Finset.prod_subset hmid_sub]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [ne_of_gt hi.1, ne_of_lt hi.2, hi.1, hi.2, and_self, ↓reduceIte]
      · intro i hi hnot
        have hi1 : i ≠ s := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi3 : ¬ (t < i ∧ i < s) := by
          simpa using hnot
        simp only [hi2, hi1, hi3, ↓reduceIte]
    dsimp only [Cterm]
    simp_rw [hpt]
    rw [← Fintype.prod_sum g]
    -- Evaluate each coordinate sum ∑_v g j v
    have hsum_j : ∀ j : Fin L, ∑ v : Fin K, g j v =
        if j = t then A
        else if j = s then B
        else if t < j ∧ j < s then muTrunc b h K
        else (qTrunc K : ℂ) := by
      intro j
      dsimp only [g]
      by_cases hjt : j = t
      · simp only [hjt, ↓reduceIte, A]
      · by_cases hjs : j = s
        · have hst : s ≠ t := ne_of_gt hts
          subst hjs
          simp only [hst, ↓reduceIte, B]
        · by_cases hmid : t < j ∧ j < s
          · simp only [hjt, hjs, hmid, ↓reduceIte]
            unfold muTrunc
            exact Fin.sum_univ_eq_sum_range (fun v =>
              (((1 / 2 : ℝ) ^ (v + 1) : ℝ) : ℂ) * syrStepChar b h (v + 1)) K
          · simp only [hjt, hjs, hmid, ↓reduceIte, mul_one]
            rw [← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range (fun v => (1 / 2 : ℝ) ^ (v + 1)),
              sum_half_pow_succ]
    simp_rw [hsum_j]
    have hts_ne : s ≠ t := ne_of_gt hts
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase (Finset.univ.erase t) _
      (Finset.mem_erase.mpr ⟨hts_ne, Finset.mem_univ s⟩)]
    simp only [hts_ne, ↓reduceIte]
    set S_mid := Finset.univ.filter (fun i : Fin L => t < i ∧ i < s)
    set S_rest := ((Finset.univ.erase t).erase s) \ S_mid
    have hmid_sub : S_mid ⊆ (Finset.univ.erase t).erase s := by
      intro i hi
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨ne_of_lt hi.2, Finset.mem_erase.mpr ⟨ne_of_gt hi.1, Finset.mem_univ i⟩⟩
    have hpart : (Finset.univ.erase t).erase s = S_mid ∪ S_rest :=
      (Finset.union_sdiff_of_subset hmid_sub).symm
    have hdisj : Disjoint S_mid S_rest := Finset.disjoint_sdiff
    rw [hpart, Finset.prod_union hdisj]
    have hprod_mid :
        ∏ x ∈ S_mid, (if x = t then A else if x = s then B
            else if t < x ∧ x < s then muTrunc b h K else (qTrunc K : ℂ)) =
          (muTrunc b h K) ^ S_mid.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx => ?_
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [ne_of_gt hx.1, ne_of_lt hx.2, hx.1, hx.2, and_self, ↓reduceIte]
    have hprod_rest :
        ∏ x ∈ S_rest, (if x = t then A else if x = s then B
            else if t < x ∧ x < s then muTrunc b h K else (qTrunc K : ℂ)) =
          (qTrunc K : ℂ) ^ S_rest.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx1 : x ∈ (Finset.univ.erase t).erase s := (Finset.mem_sdiff.mp hx).1
      have hx2 : x ∉ S_mid := (Finset.mem_sdiff.mp hx).2
      have hxs : x ≠ s := (Finset.mem_erase.mp hx1).1
      have hxt : x ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hx1).2).1
      have hx3 : ¬ (t < x ∧ x < s) := by simpa [S_mid] using hx2
      simp only [hxt, hxs, hx3, ↓reduceIte]
    rw [hprod_mid, hprod_rest]
    -- Compute card S_mid = s.val - t.val - 1 and S_mid.card + S_rest.card = L - 2
    have hcard_mid : S_mid.card = s.val - t.val - 1 := by
      have hbij : S_mid.card = (Finset.Ioo t.val s.val).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx
          simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_Ioo.mpr ⟨hx.1, hx.2⟩
        · intro x₁ _ x₂ _ h; exact Fin.ext h
        · intro m hm
          rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
          refine ⟨⟨m, lt_trans h2 s.isLt⟩, ?_, rfl⟩
          simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h1, h2⟩
      rw [hbij, Nat.card_Ioo]
    have hcard_tot : S_mid.card + S_rest.card = L - 2 := by
      have h1 : S_mid.card + S_rest.card = ((Finset.univ.erase t).erase s).card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hts_ne, Finset.mem_univ s⟩),
        Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_fin]
      omega
    have hmu_eq : muTrunc b h K = (qTrunc K : ℂ) * r := by
      dsimp only [r]; unfold rTrunc; field_simp [hqne]
    rw [hmu_eq, mul_pow, hcard_mid]
    calc
      A * (B * (((qTrunc K : ℂ) ^ (s.val - t.val - 1) * r ^ (s.val - t.val - 1)) *
          (qTrunc K : ℂ) ^ S_rest.card))
          = ((qTrunc K : ℂ) ^ (s.val - t.val - 1) * (qTrunc K : ℂ) ^ S_rest.card) *
              A * B * r ^ (s.val - t.val - 1) := by ring
      _ = (qTrunc K : ℂ) ^ ((s.val - t.val - 1) + S_rest.card) *
              A * B * r ^ (s.val - t.val - 1) := by rw [← pow_add]
      _ = (qTrunc K : ℂ) ^ (L - 2) * A * B * r ^ (s.val - t.val - 1) := by
          rw [← hcard_mid, hcard_tot]
  -- Bound the upper triangle ∑_{t} ∑_{s > t} Cterm t s using geometric series in r
  have hupper :
      (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s).re ≤
        (L : ℝ) * (2 * M₁ ^ 2 / ‖1 - r‖) := by
    calc
      (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s).re
          ≤ ‖∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s‖ :=
        Complex.re_le_norm _
      _ ≤ ∑ t : Fin L, ‖∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t : Fin L, (2 * M₁ ^ 2 / ‖1 - r‖) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hsum_eq :
            ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s =
              ((qTrunc K : ℂ) ^ (L - 2) * A * B) *
                ∑ d ∈ Finset.range (L - 1 - t.val), r ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun s _ => s.val - t.val - 1) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact Finset.mem_range.mpr (by omega)
          · intro s₁ hs₁ s₂ hs₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega)
          · intro d hd
            have hd' := Finset.mem_range.mp hd
            refine ⟨⟨t.val + 1 + d, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact show t.val < t.val + 1 + d by omega
            · exact show (t.val + 1 + d) - t.val - 1 = d by omega
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact hoff_exact t s hs
        rw [hsum_eq, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hqpos)]
        have hqpow : (qTrunc K) ^ (L - 2) ≤ 1 := pow_le_one₀ (le_of_lt hqpos) hqle1
        have hAB : (qTrunc K) ^ (L - 2) * ‖A‖ * ‖B‖ ≤ M₁ ^ 2 := by
          have h1 : (qTrunc K) ^ (L - 2) * ‖A‖ ≤ 1 * M₁ :=
            mul_le_mul hqpow hAnorm (norm_nonneg _) zero_le_one
          rw [one_mul] at h1
          have h2 : ((qTrunc K) ^ (L - 2) * ‖A‖) * ‖B‖ ≤ M₁ * M₁ :=
            mul_le_mul h1 hBnorm (norm_nonneg _) hM₁0
          linarith [sq M₁]
        have hg : ‖∑ d ∈ Finset.range (L - 1 - t.val), r ^ d‖ ≤ 2 / ‖1 - r‖ :=
          norm_geom_sum_le hr1 hrne _
        calc
          (qTrunc K) ^ (L - 2) * ‖A‖ * ‖B‖ * ‖∑ d ∈ Finset.range (L - 1 - t.val), r ^ d‖
              ≤ M₁ ^ 2 * (2 / ‖1 - r‖) :=
            mul_le_mul hAB hg (norm_nonneg _) (by positivity)
          _ = 2 * M₁ ^ 2 / ‖1 - r‖ := by ring
      _ = (L : ℝ) * (2 * M₁ ^ 2 / ‖1 - r‖) := by simp
  -- Combine diagonal + 2 * upper triangle
  have hdiag_sum : ∑ t : Fin L, (Cterm t t).re ≤ (L : ℝ) * M₂ := by
    calc
      ∑ t : Fin L, (Cterm t t).re ≤ ∑ _t : Fin L, M₂ := Finset.sum_le_sum fun t _ => hdiag t
      _ = (L : ℝ) * M₂ := by simp
  rw [hsplit]
  have htot :
      (∑ t : Fin L, (Cterm t t).re) +
        2 * (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s).re ≤
      (L : ℝ) * (M₂ + 4 * M₁ ^ 2 / ‖1 - r‖) := by
    have hring : (L : ℝ) * (M₂ + 4 * M₁ ^ 2 / ‖1 - r‖) =
        (L : ℝ) * M₂ + 2 * ((L : ℝ) * (2 * M₁ ^ 2 / ‖1 - r‖)) := by ring
    linarith
  calc
    1 / (L : ℝ) ^ 2 *
        ((∑ t : Fin L, (Cterm t t).re) +
          2 * (∑ t : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L => t < s), Cterm t s).re)
        ≤ 1 / (L : ℝ) ^ 2 * ((L : ℝ) * (M₂ + 4 * M₁ ^ 2 / ‖1 - r‖)) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (M₂ + 4 * M₁ ^ 2 / ‖1 - r‖) / (L : ℝ) := by
      field_simp [ne_of_gt hLpos]

/-- Cauchy–Schwarz lift from weighted second moment to weighted `L¹` norm over `Fin L → Fin K`. -/
theorem sum_wordWeight_norm_le_sqrt {L K : ℕ} (Z : (Fin L → Fin K) → ℂ) {B : ℝ}
    (h2 : ∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖ ^ 2 ≤ B) :
    ∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖ ≤ Real.sqrt B := by
  have hcs :
      (∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖) ^ 2 ≤
        (∑ a : Fin L → Fin K, wordWeight a) *
          (∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L → Fin K))
      (fun a => Real.sqrt (wordWeight a))
      (fun a => Real.sqrt (wordWeight a) * ‖Z a‖)
    have h1 : ∀ a : Fin L → Fin K,
        Real.sqrt (wordWeight a) * (Real.sqrt (wordWeight a) * ‖Z a‖) =
          wordWeight a * ‖Z a‖ := by
      intro a
      rw [← mul_assoc, Real.mul_self_sqrt (wordWeight_nonneg a)]
    have h2' : ∀ a : Fin L → Fin K, Real.sqrt (wordWeight a) ^ 2 = wordWeight a := fun a =>
      Real.sq_sqrt (wordWeight_nonneg a)
    have h3' : ∀ a : Fin L → Fin K,
        (Real.sqrt (wordWeight a) * ‖Z a‖) ^ 2 = wordWeight a * ‖Z a‖ ^ 2 := by
      intro a
      rw [mul_pow, Real.sq_sqrt (wordWeight_nonneg a)]
    simpa only [h1, h2', h3'] using h
  have hsum_le1 : ∑ a : Fin L → Fin K, wordWeight a ≤ 1 := by
    rw [sum_wordWeight_eq]
    have hq0 : 0 ≤ qTrunc K := by
      unfold qTrunc
      have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    exact pow_le_one₀ hq0 (qTrunc_le_one K)
  have hsq : (∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖) ^ 2 ≤ B := by
    calc
      (∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖) ^ 2
          ≤ (∑ a : Fin L → Fin K, wordWeight a) *
              (∑ a : Fin L → Fin K, wordWeight a * ‖Z a‖ ^ 2) := hcs
      _ ≤ 1 * B :=
        mul_le_mul hsum_le1 h2
          (Finset.sum_nonneg fun a _ => mul_nonneg (wordWeight_nonneg a) (sq_nonneg _))
          zero_le_one
      _ = B := one_mul B
  exact Real.le_sqrt_of_sq_le hsq

/-- **Syracuse `L`-block `L¹` cancellation**: for all `b ≥ 2, h ≠ 0`, whenever `K ≥ 1` satisfies
`4 * (1/2)^K ≤ ‖1 - geomCharInf b h‖ / 2`, we have
`∑_a wordWeight a * ‖syrBlockAvg b h L K a‖ ≤ √((1 + 8 / ‖1 - geomCharInf b h‖) / L)`. -/
theorem sum_wordWeight_norm_syrBlockAvg_le {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hK_gap : 4 * (1 / 2 : ℝ) ^ K ≤ ‖1 - geomCharInf b h‖ / 2) :
    ∑ a : Fin L → Fin K, wordWeight a * ‖syrBlockAvg b h L K a‖ ≤
      Real.sqrt ((1 + 8 / ‖1 - geomCharInf b h‖) / (L : ℝ)) := by
  have hgap_pos : 0 < ‖1 - geomCharInf b h‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (geomCharInf_ne_one hb hh).symm)
  have h1mr_ge : ‖1 - geomCharInf b h‖ / 2 ≤ ‖1 - rTrunc b h K‖ := by
    have htri := norm_sub_norm_le (1 - geomCharInf b h) (rTrunc b h K - geomCharInf b h)
    have hsub : (1 - geomCharInf b h) - (rTrunc b h K - geomCharInf b h) = 1 - rTrunc b h K := by
      ring
    rw [hsub] at htri
    have hclose := norm_rTrunc_sub_geomCharInf_le b h hK
    linarith
  have hrne : rTrunc b h K ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at h1mr_ge
    linarith
  have hM₁ : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖(1 : ℂ)‖ ≤ 1 := by
    simp only [norm_one, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun v => (1 / 2 : ℝ) ^ (v + 1)), sum_half_pow_succ]
    exact qTrunc_le_one K
  have hM₂ : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖(1 : ℂ)‖ ^ 2 ≤ 1 := by
    simpa [norm_one] using hM₁
  have h2 := sum_wordWeight_sq_norm_genBlockAvg_le (b := b) (h := h) hL hK hrne
    (fun _ => (1 : ℂ)) zero_le_one hM₁ hM₂
  have hmono : (1 + 4 * 1 ^ 2 / ‖1 - rTrunc b h K‖) / (L : ℝ) ≤
      (1 + 8 / ‖1 - geomCharInf b h‖) / (L : ℝ) := by
    have hdiv : 4 / ‖1 - rTrunc b h K‖ ≤ 8 / ‖1 - geomCharInf b h‖ := by
      calc
        4 / ‖1 - rTrunc b h K‖ ≤ 4 / (‖1 - geomCharInf b h‖ / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mr_ge
        _ = 8 / ‖1 - geomCharInf b h‖ := by ring
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hLpos)
  exact sum_wordWeight_norm_le_sqrt _ (le_trans h2 hmono)

/-- **Full-Collatz `L`-block `L¹` cancellation**: for all `b ≥ 2, h ≠ 0`, whenever `K ≥ 1` satisfies
`4 * (1/2)^K ≤ ‖1 - geomCharInf b h‖ / 2`, we have
`∑_a wordWeight a * ‖colBlockAvg b h L K a‖ ≤ √((11 + 72 / ‖1 - geomCharInf b h‖) / L)`. -/
theorem sum_wordWeight_norm_colBlockAvg_le {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hK_gap : 4 * (1 / 2 : ℝ) ^ K ≤ ‖1 - geomCharInf b h‖ / 2) :
    ∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖ ≤
      Real.sqrt ((11 + 72 / ‖1 - geomCharInf b h‖) / (L : ℝ)) := by
  have hgap_pos : 0 < ‖1 - geomCharInf b h‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (geomCharInf_ne_one hb hh).symm)
  have h1mr_ge : ‖1 - geomCharInf b h‖ / 2 ≤ ‖1 - rTrunc b h K‖ := by
    have htri := norm_sub_norm_le (1 - geomCharInf b h) (rTrunc b h K - geomCharInf b h)
    have hsub : (1 - geomCharInf b h) - (rTrunc b h K - geomCharInf b h) = 1 - rTrunc b h K := by
      ring
    rw [hsub] at htri
    have hclose := norm_rTrunc_sub_geomCharInf_le b h hK
    linarith
  have hrne : rTrunc b h K ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at h1mr_ge
    linarith
  have hM₁ : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖colStepFactor b h (v.val + 1)‖ ≤ 3 := by
    calc
      ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖colStepFactor b h (v.val + 1)‖
          ≤ ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ((v.val + 2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := norm_colStepFactor_le b h (v.val + 1)
        push_cast at h1 ⊢
        linarith
      _ = ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (v + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun v => (1 / 2 : ℝ) ^ (v + 1) * ((v + 2 : ℕ) : ℝ))]
        refine Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = 3 - ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := sum_linear_half_pow_succ K
      _ ≤ 3 := by
        have : (0 : ℝ) ≤ ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := by positivity
        linarith
  have hM₂ : ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖colStepFactor b h (v.val + 1)‖ ^ 2 ≤ 11 := by
    calc
      ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * ‖colStepFactor b h (v.val + 1)‖ ^ 2
          ≤ ∑ v : Fin K, (1 / 2 : ℝ) ^ (v.val + 1) * (((v.val + 2 : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := norm_colStepFactor_le b h (v.val + 1)
        have h2 : ‖colStepFactor b h (v.val + 1)‖ ≤ ((v.val + 2 : ℕ) : ℝ) := by
          push_cast at h1 ⊢; linarith
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ∑ v ∈ Finset.range K, (((v + 2 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (v + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun v => (1 / 2 : ℝ) ^ (v + 1) * (((v + 2 : ℕ) : ℝ) ^ 2))]
        refine Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = 11 - ((K : ℝ) ^ 2 + 6 * (K : ℝ) + 11) * (1 / 2 : ℝ) ^ K := sum_sq_half_pow_succ K
      _ ≤ 11 := by
        have : (0 : ℝ) ≤ ((K : ℝ) ^ 2 + 6 * (K : ℝ) + 11) * (1 / 2 : ℝ) ^ K := by positivity
        linarith
  have h2 := sum_wordWeight_sq_norm_genBlockAvg_le (b := b) (h := h) hL hK hrne
    (fun v => colStepFactor b h (v.val + 1)) (by norm_num) hM₁ hM₂
  have hmono : (11 + 4 * 3 ^ 2 / ‖1 - rTrunc b h K‖) / (L : ℝ) ≤
      (11 + 72 / ‖1 - geomCharInf b h‖) / (L : ℝ) := by
    have hdiv : 36 / ‖1 - rTrunc b h K‖ ≤ 72 / ‖1 - geomCharInf b h‖ := by
      calc
        36 / ‖1 - rTrunc b h K‖ ≤ 36 / (‖1 - geomCharInf b h‖ / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mr_ge
        _ = 72 / ‖1 - geomCharInf b h‖ := by ring
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hLpos)
  exact sum_wordWeight_norm_le_sqrt _ (le_trans h2 hmono)

end SecondMomentCancellation

/-!
## 3. Deterministic Orbit Log-Perturbation & Sliding-Window Initial-Phase Cancellation
-/

section OrbitSlidingWindow

private theorem syracuseIter_odd_benford {N : ℕ} (hN : N % 2 = 1) (j : ℕ) :
    syracuseIter j N % 2 = 1 := by
  induction j with
  | zero => simpa [syracuseIter_zero] using hN
  | succ j _ =>
    rw [syracuseIter_succ']
    exact syracuseStep_mod_two _

private theorem collatzIter_pow_two_mul_benford (a m : ℕ) :
    ∀ k ≤ a, collatzIter k (2 ^ a * m) = 2 ^ (a - k) * m := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzIter_succ', ih (by omega)]
    have hsub : a - k = (a - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (a - (k + 1)) * m)) % 2 = 0 := Nat.mul_mod_right 2 _
    rw [collatzStep_even hev]
    exact Nat.mul_div_cancel_left _ (by omega)

private theorem collatzIter_within_syracuse_step_benford {x : ℕ} (hodd : x % 2 = 1) :
    ∀ r ≤ syracuseVal x,
      collatzIter (r + 1) x = 2 ^ (syracuseVal x - r) * syracuseStep x := by
  intro r hr
  have h1 : collatzIter 1 x = 2 ^ syracuseVal x * syracuseStep x := by
    rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd]
    exact (syracuseVal_mul_syracuseStep x).symm
  rw [collatzIter_add, h1]
  exact collatzIter_pow_two_mul_benford (syracuseVal x) (syracuseStep x) r hr

private theorem syracuseVals_getElem_eq (L j N : ℕ) (t : Fin L) :
    (syracuseVals L (syracuseIter j N))[t.val]'(by rw [syracuseVals_length]; exact t.isLt) =
      syracuseVal (syracuseIter (j + t.val) N) := by
  induction L generalizing j with
  | zero => exact Fin.elim0 t
  | succ L ih =>
    cases t using Fin.cases with
    | zero =>
      simp [syracuseVals]
    | succ t =>
      simp only [syracuseVals, List.getElem_cons_succ, Fin.val_succ]
      have h1 := ih (j + 1) t
      rw [syracuseIter_succ' j N] at h1
      simpa [Nat.add_assoc, Nat.add_comm 1 t.val] using h1

/-- One-step Syracuse base-`b` log perturbation:
`|log_b(syracuseStep x) - (log_b x + log_b 3 - syracuseVal x * log_b 2)| ≤ 1 / (3 M log b)`. -/
theorem syracuseStep_logBase_error {b x : ℕ} (hb : 2 ≤ b) (hx : 1 ≤ x) {M : ℝ} (hM : 0 < M)
    (hxM : M ≤ (x : ℝ)) :
    |logBase b (syracuseStep x : ℝ) -
      (logBase b (x : ℝ) + logBase b 3 - (syracuseVal x : ℝ) * logBase b 2)| ≤
      1 / (3 * M * Real.log (b : ℝ)) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hsyr_pos : (0 : ℝ) < (syracuseStep x : ℝ) := by
    have h1 := syracuseVal_mul_syracuseStep x
    have h2 : 0 < syracuseStep x := by
      by_contra h0
      have h0' : syracuseStep x = 0 := by omega
      rw [h0', mul_zero] at h1
      omega
    exact Nat.cast_pos.mpr h2
  have hspec : (2 : ℝ) ^ syracuseVal x * (syracuseStep x : ℝ) = 3 * (x : ℝ) + 1 := by
    exact_mod_cast syracuseVal_mul_syracuseStep x
  have hfac : (3 * (x : ℝ) + 1) = (3 * (x : ℝ)) * (1 + 1 / (3 * (x : ℝ))) := by
    field_simp [ne_of_gt hx_pos]
  have hlog_eq :
      Real.log (syracuseStep x : ℝ) -
        (Real.log (x : ℝ) + Real.log 3 - (syracuseVal x : ℝ) * Real.log 2) =
      Real.log (1 + 1 / (3 * (x : ℝ))) := by
    have h1 := congrArg Real.log hspec
    rw [Real.log_mul (by positivity) (ne_of_gt hsyr_pos), Real.log_pow, hfac,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at h1
    linarith
  have hdiff :
      logBase b (syracuseStep x : ℝ) -
        (logBase b (x : ℝ) + logBase b 3 - (syracuseVal x : ℝ) * logBase b 2) =
      Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log (b : ℝ) := by
    unfold logBase
    rw [← hlog_eq]
    ring
  rw [hdiff, abs_div, abs_of_pos hlogb]
  have hnn : 0 ≤ Real.log (1 + 1 / (3 * (x : ℝ))) := by
    apply Real.log_nonneg
    have h0 : (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) := by positivity
    linarith
  rw [abs_of_nonneg hnn]
  have hle1 : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) by positivity)
    linarith
  have hle2 : 1 / (3 * (x : ℝ)) ≤ 1 / (3 * M) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc
    Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log (b : ℝ)
        ≤ (1 / (3 * M)) / Real.log (b : ℝ) :=
      div_le_div_of_nonneg_right (le_trans hle1 hle2) (le_of_lt hlogb)
    _ = 1 / (3 * M * Real.log (b : ℝ)) := by rw [div_div]

/-- Multi-step Syracuse phase approximation along a segment staying `≥ M`. -/
theorem syracuseIter_eUnit_approx {b N : ℕ} (hb : 2 ≤ b) (h : ℤ) {M : ℝ} (hM : 0 < M) :
    ∀ t : ℕ, (∀ i < t, M ≤ (syracuseIter i N : ℝ) ∧ 1 ≤ syracuseIter i N) →
      ‖eUnit ((h : ℝ) * logBase b (syracuseIter t N : ℝ)) -
        eUnit ((h : ℝ) * logBase b (N : ℝ)) *
          ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter i N))‖ ≤
        (t : ℝ) * (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [syracuseIter_zero]
  | succ t ih =>
    intro hbound
    have hprev := ih (fun i hi => hbound i (Nat.lt_succ_of_lt hi))
    have ht_b := hbound t (Nat.lt_succ_self t)
    set x := syracuseIter t N
    set P := ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter i N))
    have hstep_err :
        ‖eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
          eUnit ((h : ℝ) * logBase b (x : ℝ)) * syrStepChar b h (syracuseVal x)‖ ≤
          2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ)) := by
      have hprod :
          eUnit ((h : ℝ) * logBase b (x : ℝ)) * syrStepChar b h (syracuseVal x) =
            eUnit ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 -
              (syracuseVal x : ℝ) * logBase b 2)) := by
        unfold syrStepChar
        rw [← eUnit_add]
        congr 1; ring
      rw [hprod]
      have h1 := norm_eUnit_sub_eUnit_le
        ((h : ℝ) * logBase b (syracuseStep x : ℝ))
        ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 - (syracuseVal x : ℝ) * logBase b 2))
      rw [← mul_sub, abs_mul] at h1
      have h2 := syracuseStep_logBase_error hb ht_b.2 hM ht_b.1
      calc
        ‖eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
            eUnit ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 -
              (syracuseVal x : ℝ) * logBase b 2))‖
            ≤ 2 * Real.pi * (|(h : ℝ)| *
                |logBase b (syracuseStep x : ℝ) -
                  (logBase b (x : ℝ) + logBase b 3 - (syracuseVal x : ℝ) * logBase b 2)|) := h1
        _ ≤ 2 * Real.pi * (|(h : ℝ)| * (1 / (3 * M * Real.log (b : ℝ)))) := by
          gcongr
        _ = 2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ)) := by ring
    rw [syracuseIter_succ', Finset.prod_range_succ]
    have hsplit :
        eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
          eUnit ((h : ℝ) * logBase b (N : ℝ)) * (P * syrStepChar b h (syracuseVal x)) =
        (eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
          eUnit ((h : ℝ) * logBase b (x : ℝ)) * syrStepChar b h (syracuseVal x)) +
        (eUnit ((h : ℝ) * logBase b (x : ℝ)) - eUnit ((h : ℝ) * logBase b (N : ℝ)) * P) *
          syrStepChar b h (syracuseVal x) := by ring
    rw [hsplit]
    calc
      ‖(eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
            eUnit ((h : ℝ) * logBase b (x : ℝ)) * syrStepChar b h (syracuseVal x)) +
          (eUnit ((h : ℝ) * logBase b (x : ℝ)) - eUnit ((h : ℝ) * logBase b (N : ℝ)) * P) *
            syrStepChar b h (syracuseVal x)‖
          ≤ ‖eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
              eUnit ((h : ℝ) * logBase b (x : ℝ)) * syrStepChar b h (syracuseVal x)‖ +
            ‖(eUnit ((h : ℝ) * logBase b (x : ℝ)) - eUnit ((h : ℝ) * logBase b (N : ℝ)) * P) *
              syrStepChar b h (syracuseVal x)‖ := norm_add_le _ _
      _ = ‖eUnit ((h : ℝ) * logBase b (syracuseStep x : ℝ)) -
            eUnit ((h : ℝ) * logBase b (x : ℝ)) * syrStepChar b h (syracuseVal x)‖ +
          ‖eUnit ((h : ℝ) * logBase b (x : ℝ)) - eUnit ((h : ℝ) * logBase b (N : ℝ)) * P‖ := by
        rw [norm_mul, syrStepChar_norm, mul_one]
      _ ≤ 2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ)) +
            (t : ℝ) * (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) :=
        add_le_add hstep_err hprev
      _ = ((t + 1 : ℕ) : ℝ) * (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) := by
        push_cast; ring

/-- Sum of `e(h log_b (collatzIter k x))` over the `1 + syracuseVal x` Collatz steps inside one
Syracuse step from an odd integer `x`. -/
noncomputable def colSyrBlockSum (b : ℕ) (h : ℤ) (x : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (1 + syracuseVal x), eUnit ((h : ℝ) * logBase b (collatzIter k x : ℝ))

theorem norm_colSyrBlockSum_le (b : ℕ) (h : ℤ) (x : ℕ) :
    ‖colSyrBlockSum b h x‖ ≤ ((1 + syracuseVal x : ℕ) : ℝ) := by
  unfold colSyrBlockSum
  calc
    ‖∑ k ∈ Finset.range (1 + syracuseVal x),
        eUnit ((h : ℝ) * logBase b (collatzIter k x : ℝ))‖
        ≤ ∑ k ∈ Finset.range (1 + syracuseVal x),
            ‖eUnit ((h : ℝ) * logBase b (collatzIter k x : ℝ))‖ := norm_sum_le _ _
    _ = ((1 + syracuseVal x : ℕ) : ℝ) := by simp [eUnit_norm]

/-- Exact perturbation bound for the `1 + syracuseVal x` Collatz steps inside one Syracuse step. -/
theorem colSyrBlockSum_approx {b x : ℕ} (hb : 2 ≤ b) (h : ℤ) (hodd : x % 2 = 1)
    {M : ℝ} (hM : 0 < M) (hxM : M ≤ (x : ℝ)) :
    ‖colSyrBlockSum b h x -
      eUnit ((h : ℝ) * logBase b (x : ℝ)) * colStepFactor b h (syracuseVal x)‖ ≤
      (syracuseVal x : ℝ) * (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) := by
  have hx1 : 1 ≤ x := by omega
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hsplit : colSyrBlockSum b h x =
      eUnit ((h : ℝ) * logBase b (x : ℝ)) +
        ∑ r ∈ Finset.range (syracuseVal x),
          eUnit ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ)) := by
    unfold colSyrBlockSum
    rw [add_comm 1 (syracuseVal x), Finset.sum_range_succ']
    simp [collatzIter_zero, add_comm]
  rw [hsplit]
  unfold colStepFactor
  rw [mul_add, mul_one, Finset.mul_sum]
  have hsub :
      (eUnit ((h : ℝ) * logBase b (x : ℝ)) +
        ∑ r ∈ Finset.range (syracuseVal x),
          eUnit ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ))) -
      (eUnit ((h : ℝ) * logBase b (x : ℝ)) +
        ∑ r ∈ Finset.range (syracuseVal x),
          eUnit ((h : ℝ) * logBase b (x : ℝ)) *
            eUnit ((h : ℝ) * (logBase b 3 - (r : ℝ) * logBase b 2))) =
      ∑ r ∈ Finset.range (syracuseVal x),
        (eUnit ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ)) -
          eUnit ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 - (r : ℝ) * logBase b 2))) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← eUnit_add]
    congr 2; ring
  rw [hsub]
  calc
    ‖∑ r ∈ Finset.range (syracuseVal x),
        (eUnit ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ)) -
          eUnit ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 - (r : ℝ) * logBase b 2)))‖
        ≤ ∑ r ∈ Finset.range (syracuseVal x),
            ‖eUnit ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ)) -
              eUnit ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 - (r : ℝ) * logBase b 2))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (syracuseVal x),
          (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_lt : r < syracuseVal x := Finset.mem_range.mp hr
      have hcol := collatzIter_within_syracuse_step_benford hodd r (le_of_lt hr_lt)
      have hmulN : 2 ^ r * collatzIter (r + 1) x = 3 * x + 1 := by
        rw [hcol, ← mul_assoc, ← pow_add, show r + (syracuseVal x - r) = syracuseVal x by omega]
        exact syracuseVal_mul_syracuseStep x
      have hcol_pos : (0 : ℝ) < (collatzIter (r + 1) x : ℝ) := by
        have hposN : 0 < collatzIter (r + 1) x := by
          by_contra h0
          have h0' : collatzIter (r + 1) x = 0 := by omega
          rw [h0', mul_zero] at hmulN
          omega
        exact Nat.cast_pos.mpr hposN
      have hmulR : (2 : ℝ) ^ r * (collatzIter (r + 1) x : ℝ) = 3 * (x : ℝ) + 1 := by
        exact_mod_cast hmulN
      have hfac : (3 * (x : ℝ) + 1) = (3 * (x : ℝ)) * (1 + 1 / (3 * (x : ℝ))) := by
        field_simp [ne_of_gt hx_pos]
      have hlog_eq :
          Real.log (collatzIter (r + 1) x : ℝ) -
            (Real.log (x : ℝ) + Real.log 3 - (r : ℝ) * Real.log 2) =
          Real.log (1 + 1 / (3 * (x : ℝ))) := by
        have h1 := congrArg Real.log hmulR
        rw [Real.log_mul (by positivity) (ne_of_gt hcol_pos), Real.log_pow, hfac,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at h1
        linarith
      have hdiff :
          logBase b (collatzIter (r + 1) x : ℝ) -
            (logBase b (x : ℝ) + logBase b 3 - (r : ℝ) * logBase b 2) =
          Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log (b : ℝ) := by
        unfold logBase; rw [← hlog_eq]; ring
      have h1 := norm_eUnit_sub_eUnit_le
        ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ))
        ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 - (r : ℝ) * logBase b 2))
      rw [← mul_sub, abs_mul, hdiff, abs_div, abs_of_pos hlogb] at h1
      have hnn : 0 ≤ Real.log (1 + 1 / (3 * (x : ℝ))) := by
        apply Real.log_nonneg
        have h0 : (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) := by positivity
        linarith
      rw [abs_of_nonneg hnn] at h1
      have hle1 : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) by positivity)
        linarith
      have hle2 : 1 / (3 * (x : ℝ)) ≤ 1 / (3 * M) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      calc
        ‖eUnit ((h : ℝ) * logBase b (collatzIter (r + 1) x : ℝ)) -
            eUnit ((h : ℝ) * (logBase b (x : ℝ) + logBase b 3 - (r : ℝ) * logBase b 2))‖
            ≤ 2 * Real.pi * (|(h : ℝ)| *
                (Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log (b : ℝ))) := h1
        _ ≤ 2 * Real.pi * (|(h : ℝ)| * ((1 / (3 * M)) / Real.log (b : ℝ))) := by
          gcongr; exact le_trans hle1 hle2
        _ = 2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ)) := by ring
    _ = (syracuseVal x : ℝ) * (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) := by simp

/-- Exact partition of the full-Collatz character sum over `[twoVal n, twoVal n + syracuseCollatzSteps τ (stripTwos n))`
into `τ` Syracuse blocks `colSyrBlockSum`. -/
theorem sum_colSyrBlockSum_eq (b : ℕ) (h : ℤ) {n : ℕ} (hn : 1 ≤ n) (τ : ℕ) :
    ∑ j ∈ Finset.range τ, colSyrBlockSum b h (syracuseIter j (stripTwos n)) =
      ∑ t ∈ Finset.range (syracuseCollatzSteps τ (stripTwos n)),
        eUnit ((h : ℝ) * logBase b (collatzIter (twoVal n + t) n : ℝ)) := by
  induction τ with
  | zero => simp [syracuseCollatzSteps]
  | succ τ ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : syracuseCollatzSteps (τ + 1) (stripTwos n) =
        syracuseCollatzSteps τ (stripTwos n) + (1 + syracuseVal (syracuseIter τ (stripTwos n))) := by
      rw [syracuseCollatzSteps_add τ 1 (stripTwos n)]
      simp [syracuseCollatzSteps]
      omega
    rw [hstep, Finset.sum_range_add]
    congr 1
    unfold colSyrBlockSum
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiter :
        collatzIter (twoVal n + (syracuseCollatzSteps τ (stripTwos n) + k)) n =
          collatzIter k (syracuseIter τ (stripTwos n)) := by
      have heq : twoVal n + (syracuseCollatzSteps τ (stripTwos n) + k) =
          k + (syracuseCollatzSteps τ (stripTwos n) + twoVal n) := by omega
      rw [heq, collatzIter_add, collatzIter_add, collatzIter_twoVal,
        collatzIter_syracuseCollatzSteps (stripTwos_mod_two hn)]
    rw [hiter]

/-- Universal deterministic sliding-window averaging inequality:
for any `c : ℕ → ℂ` bounded by `B ≥ 0` on `Finset.range τ` and `1 ≤ L ≤ τ`,
`‖∑_{m < τ} c m - ∑_{j < τ - L + 1} ((1/L) ∑_{t < L} c (j + t))‖ ≤ 2 L B`. -/
theorem sliding_window_sum_diff_le (c : ℕ → ℂ) {L τ : ℕ} (hL : 1 ≤ L) (hLτ : L ≤ τ)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ m < τ, ‖c m‖ ≤ B) :
    ‖(∑ m ∈ Finset.range τ, c m) -
      ∑ j ∈ Finset.range (τ - L + 1),
        (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L, c (j + t))‖ ≤
      2 * (L : ℝ) * B := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  -- Rewrite the double sum as ∑_{m < τ} (w m / L) * c m
  let w : ℕ → ℕ := fun m =>
    ((Finset.range L).filter (fun t => t ≤ m ∧ m - t < τ - L + 1)).card
  have hdouble :
      ∑ j ∈ Finset.range (τ - L + 1), ∑ t ∈ Finset.range L, c (j + t) =
        ∑ m ∈ Finset.range τ, ((w m : ℝ) : ℂ) * c m := by
    have hlhs :
        ∑ j ∈ Finset.range (τ - L + 1), ∑ t ∈ Finset.range L, c (j + t) =
          ∑ j ∈ Finset.range (τ - L + 1), ∑ t ∈ Finset.range L,
            ∑ m ∈ Finset.range τ, if j + t = m then c m else 0 := by
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun t ht => ?_
      have hj' := Finset.mem_range.mp hj
      have ht' := Finset.mem_range.mp ht
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, show j + t < τ by omega]
    rw [hlhs]
    trans ∑ m ∈ Finset.range τ, ∑ t ∈ Finset.range L,
        ∑ j ∈ Finset.range (τ - L + 1), if j + t = m then c m else 0
    · rw [Finset.sum_comm]
      trans ∑ t ∈ Finset.range L, ∑ m ∈ Finset.range τ,
          ∑ j ∈ Finset.range (τ - L + 1), if j + t = m then c m else 0
      · refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hinner : ∀ t ∈ Finset.range L,
          (∑ j ∈ Finset.range (τ - L + 1), if j + t = m then c m else 0) =
            if t ≤ m ∧ m - t < τ - L + 1 then c m else 0 := by
        intro t _
        by_cases hcond : t ≤ m ∧ m - t < τ - L + 1
        · simp only [hcond]
          have heq : (∑ j ∈ Finset.range (τ - L + 1), if j + t = m then c m else 0) =
              ∑ j ∈ Finset.range (τ - L + 1), if m - t = j then c m else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjm : j + t = m
            · have h1 : m - t = j := by omega
              simp only [hjm, h1, ↓reduceIte]
            · have h1 : m - t ≠ j := by omega
              simp only [hjm, h1, ↓reduceIte]
          rw [heq, Finset.sum_ite_eq]
          simp [Finset.mem_range, hcond.2]
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have hne : j + t ≠ m := by omega
          simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp only [w]
      norm_cast
  have hsub :
      (∑ m ∈ Finset.range τ, c m) -
        ∑ j ∈ Finset.range (τ - L + 1),
          (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L, c (j + t)) =
      ∑ m ∈ Finset.range τ, (((1 - (w m : ℝ) / (L : ℝ) : ℝ) : ℂ) * c m) := by
    rw [← Finset.mul_sum, hdouble, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [hsub]
  have hw_le : ∀ m, w m ≤ L := fun m => by
    dsimp only [w]
    calc
      ((Finset.range L).filter (fun t => t ≤ m ∧ m - t < τ - L + 1)).card ≤ (Finset.range L).card :=
        Finset.card_filter_le _ _
      _ = L := Finset.card_range L
  have hw_interior : ∀ m, L - 1 ≤ m → m + L ≤ τ → w m = L := by
    intro m hm1 hm2
    dsimp only [w]
    have hfilt : (Finset.range L).filter (fun t => t ≤ m ∧ m - t < τ - L + 1) = Finset.range L := by
      rw [Finset.filter_eq_self]
      intro t ht
      have ht' := Finset.mem_range.mp ht
      omega
    rw [hfilt, Finset.card_range]
  set Bad := (Finset.range τ).filter (fun m => ¬ (L - 1 ≤ m ∧ m + L ≤ τ))
  have hsum_bad :
      ∑ m ∈ Finset.range τ, (((1 - (w m : ℝ) / (L : ℝ) : ℝ) : ℂ) * c m) =
        ∑ m ∈ Bad, (((1 - (w m : ℝ) / (L : ℝ) : ℝ) : ℂ) * c m) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun m => ¬ (L - 1 ≤ m ∧ m + L ≤ τ)) (Finset.range τ))]
    intro m hm hnot
    have hcond : L - 1 ≤ m ∧ m + L ≤ τ := by
      simpa [Bad, hm] using hnot
    rw [hw_interior m hcond.1 hcond.2, div_self (ne_of_gt hLpos), sub_self]
    simp
  rw [hsum_bad]
  have hcard_bad : Bad.card ≤ 2 * L := by
    have hsub_bad : Bad ⊆ Finset.range L ∪ Finset.Ico (τ - L) τ := by
      intro m hm
      simp only [Bad, Finset.mem_filter, Finset.mem_range] at hm
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    calc
      Bad.card ≤ (Finset.range L ∪ Finset.Ico (τ - L) τ).card := Finset.card_le_card hsub_bad
      _ ≤ (Finset.range L).card + (Finset.Ico (τ - L) τ).card := Finset.card_union_le _ _
      _ = L + (τ - (τ - L)) := by rw [Finset.card_range, Nat.card_Ico]
      _ = 2 * L := by omega
  calc
    ‖∑ m ∈ Bad, (((1 - (w m : ℝ) / (L : ℝ) : ℝ) : ℂ) * c m)‖
        ≤ ∑ m ∈ Bad, ‖(((1 - (w m : ℝ) / (L : ℝ) : ℝ) : ℂ) * c m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Bad, B := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_lt : m < τ := Finset.mem_range.mp (Finset.mem_of_mem_filter m hm)
      rw [norm_mul, Complex.norm_real]
      have hwR : (w m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw_le m
      have hcoeff_nn : 0 ≤ 1 - (w m : ℝ) / (L : ℝ) := by
        have : (w m : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLpos).mpr hwR
        linarith
      have hcoeff_le1 : 1 - (w m : ℝ) / (L : ℝ) ≤ 1 := by
        have : 0 ≤ (w m : ℝ) / (L : ℝ) := by positivity
        linarith
      rw [Real.norm_of_nonneg hcoeff_nn]
      calc
        (1 - (w m : ℝ) / (L : ℝ)) * ‖c m‖ ≤ 1 * B :=
          mul_le_mul hcoeff_le1 (hc m hm_lt) (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    _ = (Bad.card : ℝ) * B := by simp
    _ ≤ (2 * (L : ℝ)) * B := by
      have hcardR : (Bad.card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hcard_bad
      exact mul_le_mul_of_nonneg_right hcardR hB
    _ = 2 * (L : ℝ) * B := by ring

/-- Elementary Bernoulli bound `1 - (1 - x)^L ≤ L * x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (L : ℕ) :
    1 - (1 - x) ^ L ≤ (L : ℝ) * x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    push_cast
    have hnn : 0 ≤ (1 - x) ^ L := pow_nonneg (by linarith) L
    have hle1 : (1 - x) ^ L ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- Elementary growth bound `(K + 3) * K ≤ 16 * 2 ^ K` for all `K : ℕ`. -/
theorem linear_mul_le_sixteen_two_pow (K : ℕ) : (K + 3) * K ≤ 16 * 2 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    cases K with
    | zero => norm_num
    | succ K =>
      cases K with
      | zero => norm_num
      | succ K =>
        rw [pow_succ]
        nlinarith

theorem syrBlockAvg_norm_le_one (b : ℕ) (h : ℤ) {L K : ℕ} (hL : 1 ≤ L) (a : Fin L → Fin K) :
    ‖syrBlockAvg b h L K a‖ ≤ 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  unfold syrBlockAvg genBlockAvg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    1 / (L : ℝ) * ‖∑ t : Fin L,
        (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t), syrStepChar b h ((a i).val + 1)) *
          (1 : ℂ)‖
        ≤ 1 / (L : ℝ) * ∑ t : Fin L,
            ‖(∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
                syrStepChar b h ((a i).val + 1)) * (1 : ℂ)‖ := by
      gcongr; exact norm_sum_le _ _
    _ = 1 / (L : ℝ) * (L : ℝ) := by
      congr 1
      trans ∑ _t : Fin L, (1 : ℝ)
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_one, norm_prod]
        exact Finset.prod_eq_one fun i _ => syrStepChar_norm b h _
      · simp
    _ = 1 := one_div_mul_cancel (ne_of_gt hLpos)

theorem colBlockAvg_norm_le (b : ℕ) (h : ℤ) {L K : ℕ} (hL : 1 ≤ L) (a : Fin L → Fin K) :
    ‖colBlockAvg b h L K a‖ ≤ ((K + 1 : ℕ) : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  unfold colBlockAvg genBlockAvg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    1 / (L : ℝ) * ‖∑ t : Fin L,
        (∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t), syrStepChar b h ((a i).val + 1)) *
          colStepFactor b h ((a t).val + 1)‖
        ≤ 1 / (L : ℝ) * ∑ t : Fin L,
            ‖(∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
                syrStepChar b h ((a i).val + 1)) * colStepFactor b h ((a t).val + 1)‖ := by
      gcongr; exact norm_sum_le _ _
    _ ≤ 1 / (L : ℝ) * ∑ _t : Fin L, ((K + 1 : ℕ) : ℝ) := by
      gcongr with t _
      rw [norm_mul, norm_prod]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
          ‖syrStepChar b h ((a i).val + 1)‖ = 1 :=
        Finset.prod_eq_one fun i _ => syrStepChar_norm b h _
      rw [hp1, one_mul]
      have h1 := norm_colStepFactor_le b h ((a t).val + 1)
      have h2 : (a t).val + 1 ≤ K := (a t).isLt
      have h2R : ((a t).val + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2
      push_cast at h1 ⊢
      linarith
    _ = ((K + 1 : ℕ) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hLpos]

/-- **Deterministic Syracuse Weyl Master Inequality**: bounds `‖(1/τ) ∑_{j<τ} e(h log_b(S^j N))‖`
purely in terms of `L, K, M, τ`, the `L`-block `L¹` expectation, and empirical cylinder deviations. -/
theorem syracuse_weyl_det_bound {b N L K τ : ℕ} (hb : 2 ≤ b) (h : ℤ)
    (hL : 1 ≤ L) (hLτ : L ≤ τ) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ j < τ, M ≤ (syracuseIter j N : ℝ) ∧ 1 ≤ syracuseIter j N) :
    ‖(((1 / (τ : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range τ, eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)))‖ ≤
      2 * (L : ℝ) / (τ : ℝ) +
      2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) +
      (L : ℝ) * (1 / 2 : ℝ) ^ K +
      (∑ a : Fin L → Fin K, wordWeight a * ‖syrBlockAvg b h L K a‖) +
      2 * ∑ a : Fin L → Fin K,
        |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  let c : ℕ → ℂ := fun m => eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))
  let avg : ℕ → ℂ := fun j => (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L, c (j + t))
  have hsw := sliding_window_sum_diff_le c hL hLτ zero_le_one
    (fun m _ => le_of_eq (eUnit_norm _))
  -- Split j ∈ Finset.range (τ - L + 1) into good alphabet blocks (∃ a, syracuseVals L (S^j N) = wordToList a) vs rest
  let Good : Finset ℕ := (Finset.range (τ - L + 1)).filter
    (fun j => ∃ a : Fin L → Fin K, syracuseVals L (syracuseIter j N) = wordToList a)
  let Rest : Finset ℕ := (Finset.range (τ - L + 1)).filter
    (fun j => ¬ ∃ a : Fin L → Fin K, syracuseVals L (syracuseIter j N) = wordToList a)
  -- For any j ∈ Finset.range (τ - L + 1) matching a : Fin L → Fin K, initial phase cancels!
  have hblock_match : ∀ j < τ - L + 1, ∀ a : Fin L → Fin K,
      syracuseVals L (syracuseIter j N) = wordToList a →
        ‖avg j‖ ≤ ‖syrBlockAvg b h L K a‖ +
          2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) := by
    intro j hj a ha
    have hdiff :
        ‖avg j - eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * syrBlockAvg b h L K a‖ ≤
          2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) := by
      dsimp only [avg, c]
      unfold syrBlockAvg genBlockAvg
      rw [← mul_left_comm, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Finset.mul_sum]
      have hsum_eq :
          ∑ t : Fin L,
            eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
                  syrStepChar b h ((a i).val + 1)) * (1 : ℂ)) =
          ∑ t ∈ Finset.range L,
            eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
              ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N)) := by
        refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_range.mpr t.isLt
        · intro t₁ _ t₂ _ heq; exact Fin.ext heq
        · intro m hm; exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
        · intro t _
          rw [mul_one]
          congr 1
          refine Finset.prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i₁ _ i₂ _ heq; exact Fin.ext heq
          · intro m hm
            have hm_lt : m < t.val := Finset.mem_range.mp hm
            refine ⟨⟨m, lt_trans hm_lt t.isLt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hm_lt
          · intro i _
            congr 1
            have hget := congrArg (fun l => l[i.val]?) ha
            have hi_len : i.val < (syracuseVals L (syracuseIter j N)).length := by
              rw [syracuseVals_length]; exact i.isLt
            rw [List.getElem?_eq_getElem hi_len, syracuseVals_getElem_eq L j N i] at hget
            simp only [wordToList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta,
              Option.some.injEq] at hget
            exact hget.symm
      rw [hsum_eq, ← Finset.sum_sub_distrib]
      calc
        1 / (L : ℝ) * ‖∑ t ∈ Finset.range L,
            (eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) -
              eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
                ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N)))‖
            ≤ 1 / (L : ℝ) * ∑ t ∈ Finset.range L,
                ‖eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) -
                  eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
                    ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N))‖ := by
          gcongr; exact norm_sum_le _ _
        _ ≤ 1 / (L : ℝ) * ∑ _t ∈ Finset.range L,
              (L : ℝ) * (2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))) := by
          gcongr with t ht
          have htL : t < L := Finset.mem_range.mp ht
          have happ := syracuseIter_eUnit_approx (N := syracuseIter j N) hb h hM t (fun i hi => by
            rw [← syracuseIter_add, add_comm i j]
            exact hbound (j + i) (by omega))
          have hiter_eq : syracuseIter t (syracuseIter j N) = syracuseIter (j + t) N := by
            rw [← syracuseIter_add, add_comm]
          have hprod_eq :
              ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter i (syracuseIter j N))) =
              ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← syracuseIter_add, add_comm]
          rw [hiter_eq, hprod_eq] at happ
          have htR : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt htL
          exact le_trans happ (mul_le_mul_of_nonneg_right htR (by positivity))
        _ = 2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [ne_of_gt hLpos]
    have htri := norm_le_norm_add_norm_sub' (avg j)
      (eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * syrBlockAvg b h L K a)
    have hne_norm : ‖eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * syrBlockAvg b h L K a‖ =
        ‖syrBlockAvg b h L K a‖ := by rw [norm_mul, eUnit_norm, one_mul]
    linarith
  have havg_le1 : ∀ j, ‖avg j‖ ≤ 1 := fun j => by
    dsimp only [avg, c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      1 / (L : ℝ) * ‖∑ t ∈ Finset.range L, eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ))‖
          ≤ 1 / (L : ℝ) * ∑ t ∈ Finset.range L,
              ‖eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ))‖ := by
        gcongr; exact norm_sum_le _ _
      _ = 1 := by simp [eUnit_norm, ne_of_gt hLpos]
  -- Partition Finset.range (τ - L + 1) into Good and Rest, and group Good by word a
  have hsum_window :
      ‖∑ j ∈ Finset.range (τ - L + 1), avg j‖ ≤
        (∑ a : Fin L → Fin K,
          (cylCount (wordToList a) τ N : ℝ) * ‖syrBlockAvg b h L K a‖) +
        (τ : ℝ) * (2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) +
        ((τ : ℝ) - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ)) := by
    have hpart : Finset.range (τ - L + 1) = Good ∪ Rest := by
      ext j; simp only [Good, Rest, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Good Rest := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
    rw [hpart, Finset.sum_union hdisj]
    have hgood_bound :
        ‖∑ j ∈ Good, avg j‖ ≤
          (∑ a : Fin L → Fin K,
            (cylCount (wordToList a) τ N : ℝ) * ‖syrBlockAvg b h L K a‖) +
          (Good.card : ℝ) * (2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) := by
      -- Partition Good by fiber a : Fin L → Fin K
      let fiber : (Fin L → Fin K) → Finset ℕ := fun a =>
        (Finset.range (τ - L + 1)).filter (fun j => syracuseVals L (syracuseIter j N) = wordToList a)
      have hfib_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L → Fin K))) fiber := by
        intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun, fiber]
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact hne (wordToList_injective (h1.symm.trans h2))
      have hgood_eq : Good = Finset.biUnion Finset.univ fiber := by
        ext j
        simp only [Good, fiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        tauto
      rw [hgood_eq, Finset.sum_biUnion hfib_disj, Finset.card_biUnion hfib_disj, Nat.cast_sum,
        Finset.sum_mul]
      calc
        ‖∑ a : Fin L → Fin K, ∑ j ∈ fiber a, avg j‖
            ≤ ∑ a : Fin L → Fin K, ‖∑ j ∈ fiber a, avg j‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin L → Fin K, ∑ j ∈ fiber a, ‖avg j‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
        _ ≤ ∑ a : Fin L → Fin K, ∑ _j ∈ fiber a,
              (‖syrBlockAvg b h L K a‖ +
                2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j hj => ?_
          simp only [fiber, Finset.mem_filter, Finset.mem_range] at hj
          exact hblock_match j hj.1 a hj.2
        _ = (∑ a : Fin L → Fin K, ((fiber a).card : ℝ) * ‖syrBlockAvg b h L K a‖) +
            ∑ a : Fin L → Fin K,
              ((fiber a).card : ℝ) * (2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (∑ a : Fin L → Fin K,
              (cylCount (wordToList a) τ N : ℝ) * ‖syrBlockAvg b h L K a‖) +
            ∑ a : Fin L → Fin K,
              ((fiber a).card : ℝ) * (2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) := by
          gcongr with a _
          unfold cylCount
          rw [wordToList_length]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.range_mono (by omega)))
    have hrest_bound : ‖∑ j ∈ Rest, avg j‖ ≤ (Rest.card : ℝ) := by
      calc
        ‖∑ j ∈ Rest, avg j‖ ≤ ∑ j ∈ Rest, ‖avg j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Rest, (1 : ℝ) := Finset.sum_le_sum fun j _ => havg_le1 j
        _ = (Rest.card : ℝ) := by simp
    -- Bound Rest.card ≤ τ - ∑_a cylCount(wordToList a, τ, N)
    have hrest_le : (Rest.card : ℝ) ≤ (τ : ℝ) - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) := by
      let fibFull : (Fin L → Fin K) → Finset ℕ := fun a =>
        (Finset.range τ).filter (fun j => syracuseVals L (syracuseIter j N) = wordToList a)
      have hdisj_full : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L → Fin K))) fibFull := by
        intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun, fibFull]
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact hne (wordToList_injective (h1.symm.trans h2))
      have hdisj_rest : Disjoint Rest (Finset.biUnion Finset.univ fibFull) := by
        rw [Finset.disjoint_left]
        intro j hjR hjU
        simp only [Rest, Finset.mem_filter] at hjR
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fibFull, Finset.mem_filter] at hjU
        rcases hjU with ⟨a, _, ha⟩
        exact hjR.2 ⟨a, ha⟩
      have hsub_tot : Rest ∪ Finset.biUnion Finset.univ fibFull ⊆ Finset.range τ := by
        intro j hj
        simp only [Finset.mem_union, Rest, Finset.mem_filter, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_univ, true_and, fibFull] at hj ⊢
        rcases hj with ⟨h1, _⟩ | ⟨_, h2, _⟩
        · omega
        · exact h2
      have hcard_le : Rest.card + ∑ a : Fin L → Fin K, (fibFull a).card ≤ τ := by
        rw [← Finset.card_biUnion hdisj_full, ← Finset.card_union_of_disjoint hdisj_rest]
        calc
          (Rest ∪ Finset.biUnion Finset.univ fibFull).card ≤ (Finset.range τ).card :=
            Finset.card_le_card hsub_tot
          _ = τ := Finset.card_range τ
      have hfib_eq : ∀ a : Fin L → Fin K, (fibFull a).card = cylCount (wordToList a) τ N := fun a => by
        unfold cylCount; rw [wordToList_length]
      simp_rw [hfib_eq] at hcard_le
      have hcardR : (Rest.card : ℝ) + ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) ≤ (τ : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hgood_card_le : (Good.card : ℝ) ≤ (τ : ℝ) := by
      have h1 : Good.card ≤ τ := by
        calc
          Good.card ≤ (Finset.range (τ - L + 1)).card := Finset.card_filter_le _ _
          _ = τ - L + 1 := Finset.card_range _
          _ ≤ τ := by omega
      exact_mod_cast h1
    have htri := norm_add_le (∑ j ∈ Good, avg j) (∑ j ∈ Rest, avg j)
    have herr_nn : 0 ≤ 2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) := by positivity
    have hmul_le := mul_le_mul_of_nonneg_right hgood_card_le herr_nn
    linarith
  -- Combine sliding-window error + window sum and divide by τ
  have hnorm_sum :
      ‖∑ m ∈ Finset.range τ, c m‖ ≤
        2 * (L : ℝ) + ‖∑ j ∈ Finset.range (τ - L + 1), avg j‖ := by
    have htri := norm_le_norm_add_norm_sub' (∑ m ∈ Finset.range τ, c m)
      (∑ j ∈ Finset.range (τ - L + 1), avg j)
    linarith [hsw]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdiv :
      1 / (τ : ℝ) * ‖∑ m ∈ Finset.range τ, c m‖ ≤
        2 * (L : ℝ) / (τ : ℝ) +
        2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) +
        (∑ a : Fin L → Fin K,
          ((cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) * ‖syrBlockAvg b h L K a‖) +
        (1 - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) := by
    have h1 : ‖∑ m ∈ Finset.range τ, c m‖ ≤
        2 * (L : ℝ) +
          ((∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) * ‖syrBlockAvg b h L K a‖) +
            (τ : ℝ) * (2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) +
            ((τ : ℝ) - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ))) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (τ : ℝ) by positivity)
    have hrhs :
        1 / (τ : ℝ) *
          (2 * (L : ℝ) +
            ((∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) * ‖syrBlockAvg b h L K a‖) +
              (τ : ℝ) * (2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ))) +
              ((τ : ℝ) - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ)))) =
        2 * (L : ℝ) / (τ : ℝ) +
        2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) +
        (∑ a : Fin L → Fin K,
          ((cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) * ‖syrBlockAvg b h L K a‖) +
        (1 - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) := by
      have h1a : ∑ a : Fin L → Fin K,
          ((cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) * ‖syrBlockAvg b h L K a‖ =
          1 / (τ : ℝ) * ∑ a : Fin L → Fin K,
            (cylCount (wordToList a) τ N : ℝ) * ‖syrBlockAvg b h L K a‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have h1b : ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) =
          1 / (τ : ℝ) * ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1a, h1b]
      field_simp [ne_of_gt hτpos]
      ring
    linarith
  -- Replace empirical cylinder frequencies by wordWeight a + error
  have hfreq_avg :
      (∑ a : Fin L → Fin K,
        ((cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) * ‖syrBlockAvg b h L K a‖) ≤
      (∑ a : Fin L → Fin K, wordWeight a * ‖syrBlockAvg b h L K a‖) +
      ∑ a : Fin L → Fin K, |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have habs : (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a ≤
        |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := le_abs_self _
    have hnorm1 : ‖syrBlockAvg b h L K a‖ ≤ 1 := syrBlockAvg_norm_le_one b h hL a
    have hnn : 0 ≤ ‖syrBlockAvg b h L K a‖ := norm_nonneg _
    nlinarith [abs_nonneg ((cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a)]
  have htail :
      1 - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) ≤
        (L : ℝ) * (1 / 2 : ℝ) ^ K +
        ∑ a : Fin L → Fin K, |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
    have h1 : 1 - ∑ a : Fin L → Fin K, wordWeight a ≤ (L : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [sum_wordWeight_eq]
      unfold qTrunc
      exact one_sub_one_sub_pow_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) L
    have h2 :
        ∑ a : Fin L → Fin K, wordWeight a -
          ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) ≤
        ∑ a : Fin L → Fin K, |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  linarith

private theorem syracuseVals_sum_eq_range (τ N : ℕ) :
    (syracuseVals τ N).sum = ∑ j ∈ Finset.range τ, syracuseVal (syracuseIter j N) := by
  induction τ with
  | zero => simp [syracuseVals]
  | succ τ ih =>
    rw [syracuseVals_add τ 1 N, List.sum_append, ih, Finset.sum_range_succ]
    simp [syracuseVals]

private theorem collatz_tail_sum_bound {b N K τ : ℕ} (h : ℤ) (hNodd : N % 2 = 1) (hτ : 1 ≤ τ) :
    ‖∑ j ∈ Finset.range τ,
        (if syracuseVal (syracuseIter j N) ≤ K then (0 : ℂ)
         else colSyrBlockSum b h (syracuseIter j N))‖ ≤
      (τ : ℝ) * ((((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) +
        ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
        ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
          |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)|) := by
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_vals :
      ∑ j ∈ Finset.range τ, (1 + syracuseVal (syracuseIter j N)) =
        τ + (syracuseVals τ N).sum := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      syracuseVals_sum_eq_range]
  have hsmall_vals :
      ∑ j ∈ (Finset.range τ).filter (fun j => syracuseVal (syracuseIter j N) ≤ K),
          (1 + syracuseVal (syracuseIter j N)) =
        ∑ v ∈ Finset.range K, (v + 2) * cylCount [v + 1] τ N := by
    let fibV : ℕ → Finset ℕ := fun v =>
      (Finset.range τ).filter (fun j => syracuseVal (syracuseIter j N) = v + 1)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range K)) fibV := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun, fibV]
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; omega
    have hset : (Finset.range τ).filter (fun j => syracuseVal (syracuseIter j N) ≤ K) =
        Finset.biUnion (Finset.range K) fibV := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, fibV]
      constructor
      · rintro ⟨hj, hle⟩
        have hpos : 1 ≤ syracuseVal (syracuseIter j N) :=
          syracuseVal_pos (syracuseIter_odd_benford hNodd j)
        exact ⟨syracuseVal (syracuseIter j N) - 1, by omega, hj, by omega⟩
      · rintro ⟨v, hv, hj, heq⟩
        exact ⟨hj, by omega⟩
    rw [hset, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hconst : ∑ j ∈ fibV v, (1 + syracuseVal (syracuseIter j N)) =
        ∑ _j ∈ fibV v, (v + 2) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      omega
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    unfold cylCount
    simp only [List.length_singleton]
    congr 1
    ext j
    simp only [fibV, Finset.mem_filter, syracuseVals, List.cons.injEq, and_true]
  have htail_nat :
      ∑ j ∈ (Finset.range τ).filter (fun j => ¬ syracuseVal (syracuseIter j N) ≤ K),
          (1 + syracuseVal (syracuseIter j N)) +
        ∑ v ∈ Finset.range K, (v + 2) * cylCount [v + 1] τ N =
      τ + (syracuseVals τ N).sum := by
    rw [← hsmall_vals, add_comm,
      Finset.sum_filter_add_sum_filter_not (Finset.range τ)
        (fun j => syracuseVal (syracuseIter j N) ≤ K), hsum_vals]
  have htail_le1 :
      ‖∑ j ∈ Finset.range τ,
          (if syracuseVal (syracuseIter j N) ≤ K then (0 : ℂ)
           else colSyrBlockSum b h (syracuseIter j N))‖ ≤
        (τ : ℝ) + ((syracuseVals τ N).sum : ℝ) -
          ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) * (cylCount [v + 1] τ N : ℝ) := by
    have h1 :
        ‖∑ j ∈ Finset.range τ,
            (if syracuseVal (syracuseIter j N) ≤ K then (0 : ℂ)
             else colSyrBlockSum b h (syracuseIter j N))‖ ≤
          ∑ j ∈ (Finset.range τ).filter (fun j => ¬ syracuseVal (syracuseIter j N) ≤ K),
            ((1 + syracuseVal (syracuseIter j N) : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ j ∈ Finset.range τ,
              ‖if syracuseVal (syracuseIter j N) ≤ K then (0 : ℂ)
               else colSyrBlockSum b h (syracuseIter j N)‖ := norm_sum_le _ _
        _ = ∑ j ∈ (Finset.range τ).filter (fun j => ¬ syracuseVal (syracuseIter j N) ≤ K),
              ‖colSyrBlockSum b h (syracuseIter j N)‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        _ ≤ ∑ j ∈ (Finset.range τ).filter (fun j => ¬ syracuseVal (syracuseIter j N) ≤ K),
              ((1 + syracuseVal (syracuseIter j N) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ => norm_colSyrBlockSum_le b h _
    have h2 :
        (∑ j ∈ (Finset.range τ).filter (fun j => ¬ syracuseVal (syracuseIter j N) ≤ K),
            ((1 + syracuseVal (syracuseIter j N) : ℕ) : ℝ)) +
          ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) * (cylCount [v + 1] τ N : ℝ) =
        (τ : ℝ) + ((syracuseVals τ N).sum : ℝ) := by
      exact_mod_cast htail_nat
    linarith
  have hlin_sum :
      (τ : ℝ) * (3 - ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K) -
        ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) * (cylCount [v + 1] τ N : ℝ) ≤
      (τ : ℝ) * ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
        |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| := by
    rw [← sum_linear_half_pow_succ K, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have habs : (1 / 2 : ℝ) ^ (v + 1) - (cylCount [v + 1] τ N : ℝ) / (τ : ℝ) ≤
        |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left habs
      (show (0 : ℝ) ≤ (τ : ℝ) * ((v + 2 : ℕ) : ℝ) by positivity)
    have hsimp :
        (τ : ℝ) * ((v + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (v + 1) - (cylCount [v + 1] τ N : ℝ) / (τ : ℝ)) =
          (τ : ℝ) * (((v + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (v + 1)) -
          ((v + 2 : ℕ) : ℝ) * (cylCount [v + 1] τ N : ℝ) := by
      field_simp [ne_of_gt hτpos]
    linarith
  have hrew : (τ : ℝ) * (((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) =
      ((syracuseVals τ N).sum : ℝ) - 2 * (τ : ℝ) := by
    field_simp [ne_of_gt hτpos]
  linarith

private theorem collatz_good_sum_bound {b N L K τ : ℕ} (hb : 2 ≤ b) (h : ℤ)
    (hNodd : N % 2 = 1) (hL : 1 ≤ L) (hK : 1 ≤ K) (hLτ : L ≤ τ)
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ j < τ, M ≤ (syracuseIter j N : ℝ) ∧ 1 ≤ syracuseIter j N) :
    ‖∑ j ∈ Finset.range τ,
        (if syracuseVal (syracuseIter j N) ≤ K then colSyrBlockSum b h (syracuseIter j N)
         else 0)‖ ≤
      (τ : ℝ) * (2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) +
        2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
          (3 * M * Real.log (b : ℝ)) +
        ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K +
        (∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖) +
        (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
          |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|) := by
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  let cGood : ℕ → ℂ := fun j =>
    if syracuseVal (syracuseIter j N) ≤ K then colSyrBlockSum b h (syracuseIter j N) else 0
  have hcGood_bound : ∀ m < τ, ‖cGood m‖ ≤ ((K + 1 : ℕ) : ℝ) := by
    intro m _
    dsimp only [cGood]
    split_ifs with hle
    · have h1 := norm_colSyrBlockSum_le b h (syracuseIter m N)
      have h2 : (1 + syracuseVal (syracuseIter m N) : ℕ) ≤ K + 1 := by omega
      exact le_trans h1 (by exact_mod_cast h2)
    · rw [norm_zero]; positivity
  let avgG : ℕ → ℂ := fun j => (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L, cGood (j + t))
  have hswG := sliding_window_sum_diff_le cGood hL hLτ (by positivity) hcGood_bound
  have havgG_le : ∀ j < τ - L + 1, ‖avgG j‖ ≤ ((K + 1 : ℕ) : ℝ) := by
    intro j hj
    dsimp only [avgG]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      1 / (L : ℝ) * ‖∑ t ∈ Finset.range L, cGood (j + t)‖
          ≤ 1 / (L : ℝ) * ∑ t ∈ Finset.range L, ‖cGood (j + t)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ 1 / (L : ℝ) * ∑ _t ∈ Finset.range L, ((K + 1 : ℕ) : ℝ) := by
        gcongr with t ht
        exact hcGood_bound (j + t) (by have := Finset.mem_range.mp ht; omega)
      _ = ((K + 1 : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [ne_of_gt hLpos]
  set δC : ℝ := 2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
    (3 * M * Real.log (b : ℝ))
  have hδC_nn : 0 ≤ δC := by positivity
  have hblockG_match : ∀ j < τ - L + 1, ∀ a : Fin L → Fin K,
      syracuseVals L (syracuseIter j N) = wordToList a →
        ‖avgG j‖ ≤ ‖colBlockAvg b h L K a‖ + δC := by
    intro j hj a ha
    have hv_match : ∀ t : Fin L, syracuseVal (syracuseIter (j + t.val) N) = (a t).val + 1 := by
      intro t
      have hget := congrArg (fun l => l[t.val]?) ha
      have ht_len : t.val < (syracuseVals L (syracuseIter j N)).length := by
        rw [syracuseVals_length]; exact t.isLt
      rw [List.getElem?_eq_getElem ht_len, syracuseVals_getElem_eq L j N t] at hget
      simp only [wordToList, List.getElem?_ofFn, t.isLt, ↓reduceDIte, Fin.eta,
        Option.some.injEq] at hget
      exact hget
    have hdiff :
        ‖avgG j - eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * colBlockAvg b h L K a‖ ≤ δC := by
      dsimp only [avgG]
      unfold colBlockAvg genBlockAvg
      rw [← mul_left_comm, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Finset.mul_sum]
      have hsum_eq :
          ∑ t : Fin L,
            eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin L => i < t),
                  syrStepChar b h ((a i).val + 1)) * colStepFactor b h ((a t).val + 1)) =
          ∑ t ∈ Finset.range L,
            eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
              ((∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N))) *
                colStepFactor b h (syracuseVal (syracuseIter (j + t) N))) := by
        refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_range.mpr t.isLt
        · intro t₁ _ t₂ _ heq; exact Fin.ext heq
        · intro m hm; exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
        · intro t _
          rw [hv_match t]
          congr 2
          refine Finset.prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i₁ _ i₂ _ heq; exact Fin.ext heq
          · intro m hm
            have hm_lt : m < t.val := Finset.mem_range.mp hm
            refine ⟨⟨m, lt_trans hm_lt t.isLt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm_lt
          · intro i _; rw [hv_match i]
      rw [hsum_eq, ← Finset.sum_sub_distrib]
      calc
        1 / (L : ℝ) * ‖∑ t ∈ Finset.range L,
            (cGood (j + t) -
              eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
                ((∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N))) *
                  colStepFactor b h (syracuseVal (syracuseIter (j + t) N))))‖
            ≤ 1 / (L : ℝ) * ∑ t ∈ Finset.range L,
                ‖cGood (j + t) -
                  eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
                    ((∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N))) *
                      colStepFactor b h (syracuseVal (syracuseIter (j + t) N)))‖ := by
          gcongr; exact norm_sum_le _ _
        _ ≤ 1 / (L : ℝ) * ∑ _t ∈ Finset.range L, δC := by
          gcongr with t ht
          have htL : t < L := Finset.mem_range.mp ht
          have hvt : syracuseVal (syracuseIter (j + t) N) = (a ⟨t, htL⟩).val + 1 :=
            hv_match ⟨t, htL⟩
          have hvt_leK : syracuseVal (syracuseIter (j + t) N) ≤ K := by
            rw [hvt]; exact (a ⟨t, htL⟩).isLt
          have hcG : cGood (j + t) = colSyrBlockSum b h (syracuseIter (j + t) N) := by
            dsimp only [cGood]; simp only [hvt_leK, ↓reduceIte]
          rw [hcG]
          set P : ℂ := ∏ i ∈ Finset.range t, syrStepChar b h (syracuseVal (syracuseIter (j + i) N))
          have hsplit_t :
              colSyrBlockSum b h (syracuseIter (j + t) N) -
                eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) *
                  (P * colStepFactor b h (syracuseVal (syracuseIter (j + t) N))) =
              (colSyrBlockSum b h (syracuseIter (j + t) N) -
                eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) *
                  colStepFactor b h (syracuseVal (syracuseIter (j + t) N))) +
              (eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) -
                eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * P) *
                colStepFactor b h (syracuseVal (syracuseIter (j + t) N)) := by ring
          rw [hsplit_t]
          have hb_jt := hbound (j + t) (by omega)
          have herr1 := colSyrBlockSum_approx hb h (syracuseIter_odd_benford hNodd (j + t)) hM hb_jt.1
          have herr2 := syracuseIter_eUnit_approx (N := syracuseIter j N) hb h hM t (fun i hi => by
            rw [← syracuseIter_add, add_comm i j]
            exact hbound (j + i) (by omega))
          have hiter_eq : syracuseIter t (syracuseIter j N) = syracuseIter (j + t) N := by
            rw [← syracuseIter_add, add_comm]
          have hP_eq : ∏ i ∈ Finset.range t,
              syrStepChar b h (syracuseVal (syracuseIter i (syracuseIter j N))) = P := by
            dsimp only [P]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← syracuseIter_add, add_comm]
          rw [hiter_eq, hP_eq] at herr2
          have hcf : ‖colStepFactor b h (syracuseVal (syracuseIter (j + t) N))‖ ≤
              ((K + 1 : ℕ) : ℝ) := by
            have h1 := norm_colStepFactor_le b h (syracuseVal (syracuseIter (j + t) N))
            have h2 : (syracuseVal (syracuseIter (j + t) N) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvt_leK
            push_cast at h1 ⊢; linarith
          have hvR : (syracuseVal (syracuseIter (j + t) N) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show syracuseVal (syracuseIter (j + t) N) ≤ K + 1 by omega)
          have htR : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt htL
          set δ₀ : ℝ := 2 * Real.pi * |(h : ℝ)| / (3 * M * Real.log (b : ℝ))
          have hδ₀_nn : 0 ≤ δ₀ := by positivity
          calc
            ‖(colSyrBlockSum b h (syracuseIter (j + t) N) -
                eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) *
                  colStepFactor b h (syracuseVal (syracuseIter (j + t) N))) +
              (eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) -
                eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * P) *
                colStepFactor b h (syracuseVal (syracuseIter (j + t) N))‖
                ≤ ‖colSyrBlockSum b h (syracuseIter (j + t) N) -
                    eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) *
                      colStepFactor b h (syracuseVal (syracuseIter (j + t) N))‖ +
                  ‖eUnit ((h : ℝ) * logBase b (syracuseIter (j + t) N : ℝ)) -
                    eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * P‖ *
                    ‖colStepFactor b h (syracuseVal (syracuseIter (j + t) N))‖ := by
              calc
                _ ≤ _ + ‖(_ - _) * _‖ := norm_add_le _ _
                _ = _ := by rw [norm_mul]
            _ ≤ ((K + 1 : ℕ) : ℝ) * δ₀ + ((L : ℝ) * δ₀) * ((K + 1 : ℕ) : ℝ) := by
              apply add_le_add
              · exact le_trans herr1 (mul_le_mul_of_nonneg_right hvR hδ₀_nn)
              · exact mul_le_mul (le_trans herr2 (mul_le_mul_of_nonneg_right htR hδ₀_nn))
                  hcf (norm_nonneg _) (by positivity)
            _ = δC := by dsimp only [δC, δ₀]; push_cast; ring
        _ = δC := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [ne_of_gt hLpos]
    have htri := norm_le_norm_add_norm_sub' (avgG j)
      (eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * colBlockAvg b h L K a)
    have hne_norm : ‖eUnit ((h : ℝ) * logBase b (syracuseIter j N : ℝ)) * colBlockAvg b h L K a‖ =
        ‖colBlockAvg b h L K a‖ := by rw [norm_mul, eUnit_norm, one_mul]
    linarith
  let Good : Finset ℕ := (Finset.range (τ - L + 1)).filter
    (fun j => ∃ a : Fin L → Fin K, syracuseVals L (syracuseIter j N) = wordToList a)
  let Rest : Finset ℕ := (Finset.range (τ - L + 1)).filter
    (fun j => ¬ ∃ a : Fin L → Fin K, syracuseVals L (syracuseIter j N) = wordToList a)
  have hpart : Finset.range (τ - L + 1) = Good ∪ Rest := by
    ext j; simp only [Good, Rest, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Good Rest := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
  have hG_b :
      ‖∑ j ∈ Good, avgG j‖ ≤
        (∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) * ‖colBlockAvg b h L K a‖) +
        (Good.card : ℝ) * δC := by
    let fiber : (Fin L → Fin K) → Finset ℕ := fun a =>
      (Finset.range (τ - L + 1)).filter (fun j => syracuseVals L (syracuseIter j N) = wordToList a)
    have hfib_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L → Fin K))) fiber := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun, fiber]
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact hne (wordToList_injective (h1.symm.trans h2))
    have hgood_eq : Good = Finset.biUnion Finset.univ fiber := by
      ext j; simp only [Good, fiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      tauto
    rw [hgood_eq, Finset.sum_biUnion hfib_disj, Finset.card_biUnion hfib_disj, Nat.cast_sum,
      Finset.sum_mul]
    calc
      ‖∑ a : Fin L → Fin K, ∑ j ∈ fiber a, avgG j‖
          ≤ ∑ a : Fin L → Fin K, ∑ j ∈ fiber a, ‖avgG j‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ a : Fin L → Fin K, ∑ _j ∈ fiber a, (‖colBlockAvg b h L K a‖ + δC) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j hj => ?_
        simp only [fiber, Finset.mem_filter, Finset.mem_range] at hj
        exact hblockG_match j hj.1 a hj.2
      _ = (∑ a : Fin L → Fin K, ((fiber a).card : ℝ) * ‖colBlockAvg b h L K a‖) +
          ∑ a : Fin L → Fin K, ((fiber a).card : ℝ) * δC := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) * ‖colBlockAvg b h L K a‖) +
          ∑ a : Fin L → Fin K, ((fiber a).card : ℝ) * δC := by
        gcongr with a _
        unfold cylCount; rw [wordToList_length]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.range_mono (by omega)))
  have hR_b : ‖∑ j ∈ Rest, avgG j‖ ≤ (Rest.card : ℝ) * ((K + 1 : ℕ) : ℝ) := by
    calc
      ‖∑ j ∈ Rest, avgG j‖ ≤ ∑ j ∈ Rest, ‖avgG j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Rest, ((K + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact havgG_le j (Finset.mem_range.mp (Finset.mem_of_mem_filter j hj))
      _ = (Rest.card : ℝ) * ((K + 1 : ℕ) : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hRest_card : (Rest.card : ℝ) ≤ (τ : ℝ) - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) := by
    let fibFull : (Fin L → Fin K) → Finset ℕ := fun a =>
      (Finset.range τ).filter (fun j => syracuseVals L (syracuseIter j N) = wordToList a)
    have hdisj_full : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L → Fin K))) fibFull := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun, fibFull]
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hne (wordToList_injective (h1.symm.trans h2))
    have hdisj_rest : Disjoint Rest (Finset.biUnion Finset.univ fibFull) := by
      rw [Finset.disjoint_left]
      intro j hjR hjU
      simp only [Rest, Finset.mem_filter] at hjR
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fibFull, Finset.mem_filter] at hjU
      rcases hjU with ⟨a, _, ha⟩; exact hjR.2 ⟨a, ha⟩
    have hsub_tot : Rest ∪ Finset.biUnion Finset.univ fibFull ⊆ Finset.range τ := by
      intro j hj
      simp only [Finset.mem_union, Rest, Finset.mem_filter, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_univ, true_and, fibFull] at hj ⊢
      rcases hj with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · omega
      · exact h2
    have hcard_le : Rest.card + ∑ a : Fin L → Fin K, (fibFull a).card ≤ τ := by
      rw [← Finset.card_biUnion hdisj_full, ← Finset.card_union_of_disjoint hdisj_rest]
      exact le_trans (Finset.card_le_card hsub_tot) (by rw [Finset.card_range])
    have hfib_eq : ∀ a : Fin L → Fin K, (fibFull a).card = cylCount (wordToList a) τ N := fun a => by
      unfold cylCount; rw [wordToList_length]
    simp_rw [hfib_eq] at hcard_le
    have hcardR : (Rest.card : ℝ) + ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) ≤ (τ : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  have hGood_card : (Good.card : ℝ) ≤ (τ : ℝ) := by
    have h1 : Good.card ≤ τ :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]; omega)
    exact_mod_cast h1
  have htriG := norm_le_norm_add_norm_sub' (∑ m ∈ Finset.range τ, cGood m)
    (∑ j ∈ Finset.range (τ - L + 1), avgG j)
  rw [hpart, Finset.sum_union hdisj] at htriG
  have htriW := norm_add_le (∑ j ∈ Good, avgG j) (∑ j ∈ Rest, avgG j)
  set S_err : ℝ := ∑ a : Fin L → Fin K, |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|
  set S_exp : ℝ := ∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖
  have hfreqG :
      (∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) * ‖colBlockAvg b h L K a‖) ≤
        (τ : ℝ) * S_exp + (τ : ℝ) * ((K + 1 : ℕ) : ℝ) * S_err := by
    dsimp only [S_exp, S_err]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have habs : (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a ≤
        |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := le_abs_self _
    have hnormK : ‖colBlockAvg b h L K a‖ ≤ ((K + 1 : ℕ) : ℝ) := colBlockAvg_norm_le b h hL a
    have h1 : (cylCount (wordToList a) τ N : ℝ) - (τ : ℝ) * wordWeight a ≤
        (τ : ℝ) * |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
      have hmul := mul_le_mul_of_nonneg_left habs (le_of_lt hτpos)
      have hlhs : (τ : ℝ) * ((cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a) =
          (cylCount (wordToList a) τ N : ℝ) - (τ : ℝ) * wordWeight a := by
        field_simp [ne_of_gt hτpos]
      linarith
    have h2 : ((cylCount (wordToList a) τ N : ℝ) - (τ : ℝ) * wordWeight a) * ‖colBlockAvg b h L K a‖ ≤
        ((τ : ℝ) * |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|) *
          ‖colBlockAvg b h L K a‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : ((τ : ℝ) * |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|) *
          ‖colBlockAvg b h L K a‖ ≤
        ((τ : ℝ) * |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|) *
          ((K + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hnormK (by positivity)
    linarith only [h2, h3]
  have htailG :
      ((τ : ℝ) - ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ)) ≤
        (τ : ℝ) * ((L : ℝ) * (1 / 2 : ℝ) ^ K + S_err) := by
    have h1 : 1 - ∑ a : Fin L → Fin K, wordWeight a ≤ (L : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [sum_wordWeight_eq]; unfold qTrunc
      exact one_sub_one_sub_pow_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) L
    have h2 :
        (τ : ℝ) * (∑ a : Fin L → Fin K, wordWeight a) -
          ∑ a : Fin L → Fin K, (cylCount (wordToList a) τ N : ℝ) ≤ (τ : ℝ) * S_err := by
      dsimp only [S_err]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have habs : wordWeight a - (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) ≤
          |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hmul := mul_le_mul_of_nonneg_left habs (le_of_lt hτpos)
      have hlhs : (τ : ℝ) * (wordWeight a - (cylCount (wordToList a) τ N : ℝ) / (τ : ℝ)) =
          (τ : ℝ) * wordWeight a - (cylCount (wordToList a) τ N : ℝ) := by
        field_simp [ne_of_gt hτpos]
      linarith
    nlinarith
  have hR_b2 : (Rest.card : ℝ) * ((K + 1 : ℕ) : ℝ) ≤
      (τ : ℝ) * ((L : ℝ) * (1 / 2 : ℝ) ^ K + S_err) * ((K + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_trans hRest_card htailG) (by positivity)
  have hG_mul := mul_le_mul_of_nonneg_right hGood_card hδC_nn
  have hrew : (τ : ℝ) * (2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ)) =
      2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hτpos]
  have hcomb :
      2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) + ((τ : ℝ) * S_exp + (τ : ℝ) * ((K + 1 : ℕ) : ℝ) * S_err) +
        (τ : ℝ) * δC + (τ : ℝ) * ((L : ℝ) * (1 / 2 : ℝ) ^ K + S_err) * ((K + 1 : ℕ) : ℝ) =
      (τ : ℝ) * (2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) + δC +
        ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K + S_exp +
        (2 * ((K + 1 : ℕ) : ℝ)) * S_err) := by
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, hrew]; ring
  have hswG' :
      ‖(∑ m ∈ Finset.range τ, cGood m) -
        ((∑ x ∈ Good, avgG x) + ∑ x ∈ Rest, avgG x)‖ ≤ 2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) := by
    rwa [← Finset.sum_union hdisj, ← hpart]
  have htot : ‖∑ j ∈ Finset.range τ, cGood j‖ ≤
      2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) + ((τ : ℝ) * S_exp + (τ : ℝ) * ((K + 1 : ℕ) : ℝ) * S_err) +
        (τ : ℝ) * δC + (τ : ℝ) * ((L : ℝ) * (1 / 2 : ℝ) ^ K + S_err) * ((K + 1 : ℕ) : ℝ) := by
    linarith only [htriG, htriW, hswG', hG_b, hR_b, hfreqG, hR_b2, hG_mul]
  simpa only [cGood, δC, S_exp, S_err] using htot.trans_eq hcomb

/-- **Deterministic Full-Collatz Weyl Master Inequality**: bounds
`‖(1/τ_C) ∑_{t < τ_C} e(h log_b(collatzIter t n))‖` purely in terms of `L, K, M, τ, τ_C, twoVal n`,
`(syracuseVals τ N).sum`, the `L`-block `L¹` expectation `colBlockAvg`, and empirical cylinder
deviations (words of length `L` and singletons `[v]`). -/
theorem collatz_weyl_det_bound {b n L K τ τC : ℕ} (hb : 2 ≤ b) (h : ℤ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hK : 1 ≤ K) (hLτ : L ≤ τ) (hτC : 1 ≤ τC)
    (htv_le : twoVal n ≤ τC)
    (hτC_le : τC ≤ twoVal n + syracuseCollatzSteps τ (stripTwos n))
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ j < τ, M ≤ (syracuseIter j (stripTwos n) : ℝ) ∧
      1 ≤ syracuseIter j (stripTwos n)) :
    let N := stripTwos n
    ‖(((1 / (τC : ℝ) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ ≤
      2 * (twoVal n : ℝ) / (τC : ℝ) +
      ((τ : ℝ) / (τC : ℝ)) *
        ((1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ)) +
         (((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) +
         ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
         (∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
           |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)|) +
         2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) +
         2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
           (3 * M * Real.log (b : ℝ)) +
         ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K +
         (∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖) +
         (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
           |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|) := by
  intro N
  have hNodd : N % 2 = 1 := stripTwos_mod_two hn
  have hτ1 : 1 ≤ τ := le_trans hL hLτ
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτCpos : (0 : ℝ) < (τC : ℝ) := Nat.cast_pos.mpr (by omega)
  set T_S := syracuseCollatzSteps τ N
  have hT_S_eq : T_S = τ + (syracuseVals τ N).sum := syracuseCollatzSteps_eq_add_sum τ N
  have hcol_diff :
      ‖(∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))) -
        (∑ j ∈ Finset.range τ, colSyrBlockSum b h (syracuseIter j N))‖ ≤
        2 * (twoVal n : ℝ) + (τ : ℝ) + ((syracuseVals τ N).sum : ℝ) - (τC : ℝ) := by
    rw [sum_colSyrBlockSum_eq b h hn τ]
    set a := twoVal n
    have hsplit1 :
        ∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)) =
          (∑ t ∈ Finset.range a, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))) +
          (∑ t ∈ Finset.range (τC - a), eUnit ((h : ℝ) * logBase b (collatzIter (a + t) n : ℝ))) := by
      have h1 : τC = a + (τC - a) := by omega
      conv_lhs => rw [h1]
      exact Finset.sum_range_add _ a (τC - a)
    have hsplit2 :
        ∑ t ∈ Finset.range T_S, eUnit ((h : ℝ) * logBase b (collatzIter (a + t) n : ℝ)) =
          (∑ t ∈ Finset.range (τC - a), eUnit ((h : ℝ) * logBase b (collatzIter (a + t) n : ℝ))) +
          (∑ t ∈ Finset.range (a + T_S - τC),
            eUnit ((h : ℝ) * logBase b (collatzIter (a + ((τC - a) + t)) n : ℝ))) := by
      have h2 : T_S = (τC - a) + (a + T_S - τC) := by omega
      conv_lhs => rw [h2]
      exact Finset.sum_range_add (fun t => eUnit ((h : ℝ) * logBase b (collatzIter (a + t) n : ℝ)))
        (τC - a) (a + T_S - τC)
    rw [hsplit1, hsplit2]
    have hcancel :
        ((∑ t ∈ Finset.range a, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))) +
          (∑ t ∈ Finset.range (τC - a), eUnit ((h : ℝ) * logBase b (collatzIter (a + t) n : ℝ)))) -
        ((∑ t ∈ Finset.range (τC - a), eUnit ((h : ℝ) * logBase b (collatzIter (a + t) n : ℝ))) +
          (∑ t ∈ Finset.range (a + T_S - τC),
            eUnit ((h : ℝ) * logBase b (collatzIter (a + ((τC - a) + t)) n : ℝ)))) =
        (∑ t ∈ Finset.range a, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))) -
        (∑ t ∈ Finset.range (a + T_S - τC),
          eUnit ((h : ℝ) * logBase b (collatzIter (a + ((τC - a) + t)) n : ℝ))) := by ring
    rw [hcancel]
    calc
      ‖(∑ t ∈ Finset.range a, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))) -
          (∑ t ∈ Finset.range (a + T_S - τC),
            eUnit ((h : ℝ) * logBase b (collatzIter (a + ((τC - a) + t)) n : ℝ)))‖
          ≤ ‖∑ t ∈ Finset.range a, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))‖ +
            ‖∑ t ∈ Finset.range (a + T_S - τC),
              eUnit ((h : ℝ) * logBase b (collatzIter (a + ((τC - a) + t)) n : ℝ))‖ :=
        norm_sub_le _ _
      _ ≤ (a : ℝ) + ((a + T_S - τC : ℕ) : ℝ) := by
        apply add_le_add
        · exact le_trans (norm_sum_le _ _) (by simp [eUnit_norm])
        · exact le_trans (norm_sum_le _ _) (by simp [eUnit_norm])
      _ = 2 * (a : ℝ) + (τ : ℝ) + ((syracuseVals τ N).sum : ℝ) - (τC : ℝ) := by
        have hsubR : ((a + T_S - τC : ℕ) : ℝ) = (a : ℝ) + (T_S : ℝ) - (τC : ℝ) := by
          rw [Nat.cast_sub hτC_le, Nat.cast_add]
        have hT_SR : (T_S : ℝ) = (τ : ℝ) + ((syracuseVals τ N).sum : ℝ) := by exact_mod_cast hT_S_eq
        linarith
  have hsum_split :
      ∑ j ∈ Finset.range τ, colSyrBlockSum b h (syracuseIter j N) =
        (∑ j ∈ Finset.range τ,
          if syracuseVal (syracuseIter j N) ≤ K then colSyrBlockSum b h (syracuseIter j N) else 0) +
        (∑ j ∈ Finset.range τ,
          if syracuseVal (syracuseIter j N) ≤ K then (0 : ℂ) else colSyrBlockSum b h (syracuseIter j N)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have htail := collatz_tail_sum_bound (b := b) (N := N) (K := K) (τ := τ) h hNodd hτ1
  have hgood := collatz_good_sum_bound hb h hNodd hL hK hLτ hM hbound
  have htri_tot := norm_le_norm_add_norm_sub'
    (∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))
    (∑ j ∈ Finset.range τ, colSyrBlockSum b h (syracuseIter j N))
  rw [hsum_split] at htri_tot
  have htri_gt := norm_add_le
    (∑ j ∈ Finset.range τ,
      if syracuseVal (syracuseIter j N) ≤ K then colSyrBlockSum b h (syracuseIter j N) else 0)
    (∑ j ∈ Finset.range τ,
      if syracuseVal (syracuseIter j N) ≤ K then (0 : ℂ) else colSyrBlockSum b h (syracuseIter j N))
  have hrew_diff :
      (τ : ℝ) * (1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ)) =
        (τ : ℝ) + ((syracuseVals τ N).sum : ℝ) - (τC : ℝ) := by
    field_simp [ne_of_gt hτpos]
  set E_diff : ℝ := 1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ)
  set E_tail : ℝ := (((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) +
    ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
    ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
      |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)|
  set E_good : ℝ := 2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) +
    2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
      (3 * M * Real.log (b : ℝ)) +
    ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K +
    (∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖) +
    (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
      |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|
  have hsum_le :
      ‖∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))‖ ≤
        2 * (twoVal n : ℝ) + (τ : ℝ) * (E_diff + E_tail + E_good) := by
    rw [hsum_split] at hcol_diff
    have hmul_dist : (τ : ℝ) * (E_diff + E_tail + E_good) =
        (τ : ℝ) * E_diff + (τ : ℝ) * E_tail + (τ : ℝ) * E_good := by ring
    linarith only [htri_tot, htri_gt, hcol_diff, htail, hgood, hrew_diff, hmul_dist]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (τC : ℝ) by positivity)
  have hrhs_eq :
      1 / (τC : ℝ) * (2 * (twoVal n : ℝ) + (τ : ℝ) * (E_diff + E_tail + E_good)) =
        2 * (twoVal n : ℝ) / (τC : ℝ) + ((τ : ℝ) / (τC : ℝ)) * (E_diff + E_tail + E_good) := by
    ring
  have hfinal : 1 / (τC : ℝ) *
      ‖∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ))‖ ≤
      2 * (twoVal n : ℝ) / (τC : ℝ) + ((τ : ℝ) / (τC : ℝ)) * (E_diff + E_tail + E_good) := by
    linarith
  have hE : E_diff + E_tail + E_good =
      (1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ)) +
       (((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) +
       ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
       (∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
         |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)|) +
       2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) +
       2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
         (3 * M * Real.log (b : ℝ)) +
       ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K +
       (∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖) +
       (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
         |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| := by
    dsimp only [E_diff, E_tail, E_good]; ring
  rwa [← hE]

end OrbitSlidingWindow

/-!
## 4. Individual-Orbit Weyl Equidistribution (`∀ b ≥ 2, ∀ h ≠ 0`, Syracuse & Full Collatz)
-/

section IndividualOrbitWeyl

open scoped Classical

private theorem lt_firstPassageTime_imp_gt {B : ℝ} {N j : ℕ} (hr : reachesLe B N)
    (hj : j < firstPassageTime B N) : B < (syracuseIter j N : ℝ) := by
  unfold firstPassageTime at hj
  rw [dite_eq_left hr] at hj
  have hnot := Nat.find_min hr hj
  linarith

private theorem syracuseIter_pos_of_stripTwos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    1 ≤ syracuseIter j (stripTwos n) := by
  have hodd := syracuseIter_odd_benford (stripTwos_mod_two hn) j
  omega

private theorem log_four_thirds_bounds_benford :
    (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) ∧ Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  constructor
  · have h1 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
      have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num [abs_le] at h
      linarith
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith

private theorem filter_card_eq_of_iff {α : Type*} (s : Finset α) (p q : α → Prop)
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    ((@Finset.filter α p dp s).card : ℝ) = ((@Finset.filter α q dq s).card : ℝ) :=
  congrArg (fun t : Finset α => (t.card : ℝ)) (by
    ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x))

private theorem superpoly_card_le_union3 {X : ℕ} {P Q₁ Q₂ Q₃ : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred Q₃]
    (himp : ∀ n ∈ Finset.Icc 2 X, ¬ Q₁ n → ¬ Q₂ n → ¬ Q₃ n → ¬ P n) :
    (((Finset.Icc 2 X).filter P).card : ℝ) ≤
      (((Finset.Icc 2 X).filter Q₁).card : ℝ) +
      (((Finset.Icc 2 X).filter Q₂).card : ℝ) +
      (((Finset.Icc 2 X).filter Q₃).card : ℝ) := by
  have hsub : (Finset.Icc 2 X).filter P ⊆
      ((Finset.Icc 2 X).filter Q₁ ∪ (Finset.Icc 2 X).filter Q₂) ∪ (Finset.Icc 2 X).filter Q₃ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hPn⟩
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_filter, not_or] at hnot
    exact himp n hnI (fun h => hnot.1.1 ⟨hnI, h⟩) (fun h => hnot.1.2 ⟨hnI, h⟩)
      (fun h => hnot.2 ⟨hnI, h⟩) hPn
  have h1 := Finset.card_le_card hsub
  have h2 := le_trans h1 (Finset.card_union_le _ _)
  have h3 := le_trans h2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  exact_mod_cast h3

private theorem superpoly_card_le_union5 {X : ℕ} {P Q₁ Q₂ Q₃ Q₄ Q₅ : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    [DecidablePred Q₃] [DecidablePred Q₄] [DecidablePred Q₅]
    (himp : ∀ n ∈ Finset.Icc 2 X, ¬ Q₁ n → ¬ Q₂ n → ¬ Q₃ n → ¬ Q₄ n → ¬ Q₅ n → ¬ P n) :
    (((Finset.Icc 2 X).filter P).card : ℝ) ≤
      (((Finset.Icc 2 X).filter Q₁).card : ℝ) +
      (((Finset.Icc 2 X).filter Q₂).card : ℝ) +
      (((Finset.Icc 2 X).filter Q₃).card : ℝ) +
      (((Finset.Icc 2 X).filter Q₄).card : ℝ) +
      (((Finset.Icc 2 X).filter Q₅).card : ℝ) := by
  have hsub : (Finset.Icc 2 X).filter P ⊆
      ((((Finset.Icc 2 X).filter Q₁ ∪ (Finset.Icc 2 X).filter Q₂) ∪
        (Finset.Icc 2 X).filter Q₃) ∪ (Finset.Icc 2 X).filter Q₄) ∪
        (Finset.Icc 2 X).filter Q₅ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hPn⟩
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_filter, not_or] at hnot
    exact himp n hnI (fun h => hnot.1.1.1.1 ⟨hnI, h⟩) (fun h => hnot.1.1.1.2 ⟨hnI, h⟩)
      (fun h => hnot.1.1.2 ⟨hnI, h⟩) (fun h => hnot.1.2 ⟨hnI, h⟩)
      (fun h => hnot.2 ⟨hnI, h⟩) hPn
  have h1 := Finset.card_le_card hsub
  have h2 := le_trans h1 (Finset.card_union_le _ _)
  have h3 := le_trans h2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have h4 := le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
  have h5 := le_trans h4 (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _)
  exact_mod_cast h5

/-- Helper: superpolynomial bound for `X ≥ X₀` lifts to all `X ≥ 2`. -/
private theorem superpoly_Icc2_of_eventually_benford {P : ℕ → Prop} [DecidablePred P]
    {A X₀ : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbig : ∀ X : ℕ, max 2 X₀ ≤ X →
      (((Finset.Icc 2 X).filter P).card : ℝ) ≤ C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter P).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set C : ℝ := max C₀ ((Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A + 1)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC, fun X hX => ?_⟩
  by_cases hge : max 2 X₀ ≤ X
  · calc
      (((Finset.Icc 2 X).filter P).card : ℝ) ≤ C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hbig X hge
      _ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have hlog_nn : 0 ≤ Real.log (X : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
          (pow_nonneg hlog_nn A)
  · push Not at hge
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((max 2 X₀ : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hge)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ C :=
      le_trans (pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A)
        (le_trans (by linarith) (le_max_right _ _))
    have hcard_le : (((Finset.Icc 2 X).filter P).card : ℝ) ≤ (X : ℝ) := by
      have h1 : ((Finset.Icc 2 X).filter P).card ≤ X := by
        calc
          ((Finset.Icc 2 X).filter P).card ≤ (Finset.Icc 2 X).card := Finset.card_filter_le _ _
          _ = X + 1 - 2 := Nat.card_Icc 2 X
          _ ≤ X := by omega
      exact_mod_cast h1
    have h1 : (X : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      nlinarith [show (0 : ℝ) ≤ (X : ℝ) by positivity]
    exact le_trans hcard_le h1

/-- Helper: finite union of superpolynomial exceptional sets over a finite index type `ι`. -/
private theorem superpoly_finset_exists_bound {ι : Type*} (s : Finset ι) {A : ℕ}
    (P : ι → ℕ → Prop)
    (hP : ∀ i ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (P i)).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n => ∃ i ∈ s, P i n)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨1, zero_lt_one, fun X hX => ?_⟩
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero]
    positivity
  | @insert a s ha ih =>
    obtain ⟨Ca, hCa, hbound_a⟩ := hP a (Finset.mem_insert_self a s)
    obtain ⟨Cs, hCs, hbound_s⟩ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    refine ⟨Ca + Cs, by positivity, fun X hX => ?_⟩
    have hsub : (Finset.Icc 2 X).filter (fun n => ∃ i ∈ insert a s, P i n) ⊆
        (Finset.Icc 2 X).filter (P a) ∪ (Finset.Icc 2 X).filter (fun n => ∃ i ∈ s, P i n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert] at hn ⊢
      rcases hn with ⟨hnI, i, rfl | his, hiP⟩
      · exact Or.inl ⟨hnI, hiP⟩
      · exact Or.inr ⟨hnI, i, his, hiP⟩
    have hcard : (((Finset.Icc 2 X).filter (fun n => ∃ i ∈ insert a s, P i n)).card : ℝ) ≤
        (((Finset.Icc 2 X).filter (P a)).card : ℝ) +
          (((Finset.Icc 2 X).filter (fun n => ∃ i ∈ s, P i n)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have ha' := hbound_a X hX
    have hs' := hbound_s X hX
    have hsum : Ca * (X : ℝ) / (Real.log (X : ℝ)) ^ A + Cs * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (Ca + Cs) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    linarith

/-- Helper: finite intersection of `HasNatDensityOne` predicates is `HasNatDensityOne`. -/
private theorem hasNatDensityOne_finset_forall {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hP : ∀ i ∈ s, HasNatDensityOne (P i)) :
    HasNatDensityOne (fun n => ∀ i ∈ s, P i n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
    apply le_antisymm _ (upperNatDensity_nonneg _)
    have hfalse : (fun n : ℕ => ¬ ∀ i ∈ (∅ : Finset ι), P i n) = fun _ => False := by
      funext n; simp
    rw [hfalse]
    have h0 : upperNatDensity (fun _ : ℕ => False) = 0 := by
      rw [upperNatDensity_eq_zero_iff]
      unfold HasNatDensityZero
      refine tendsto_const_nhds.congr (fun N => ?_)
      symm
      have hcard0 : ((@Finset.filter ℕ (fun _ => False) (fun _ => instDecidableFalse) (Finset.Icc 1 N)).card : ℝ) = 0 := by
        have : @Finset.filter ℕ (fun _ => False) (fun _ => instDecidableFalse) (Finset.Icc 1 N) = ∅ := by
          ext; simp
        rw [this]; simp
      rw [filter_card_eq_of_iff (Finset.Icc 1 N) _ (fun _ => False) (dq := fun _ => instDecidableFalse)
        (fun _ _ => Iff.rfl), hcard0, zero_div]
    exact le_of_eq h0
  | @insert a s ha ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at h1 h2 ⊢
    apply le_antisymm _ (upperNatDensity_nonneg _)
    have hor := upperNatDensity_or_le (fun n => ¬ P a n) (fun n => ¬ ∀ i ∈ s, P i n)
    have hmono : upperNatDensity (fun n => ¬ ∀ i ∈ insert a s, P i n) ≤
        upperNatDensity (fun n => ¬ P a n ∨ ¬ ∀ i ∈ s, P i n) := by
      refine upperNatDensity_mono fun n _ hn => ?_
      by_contra hok
      push Not at hok
      apply hn
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hok.1
      · exact hok.2 i his
    linarith

/-- Helper: `HasNatDensityOne` is invariant under changing finitely many values `n < N₀`. -/
private theorem hasNatDensityOne_of_eventually_imp {P Q : ℕ → Prop} (hP : HasNatDensityOne P)
    (N₀ : ℕ) (himp : ∀ n ≥ N₀, P n → Q n) : HasNatDensityOne Q := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at hP ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  have hfin : upperNatDensity (fun n : ℕ => n < N₀) = 0 := by
    rw [upperNatDensity_eq_zero_iff]
    unfold HasNatDensityZero
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (⌈(N₀ : ℝ) / ε⌉₊ + 1), fun X hX => ?_⟩
    have hXpos : (0 : ℝ) < (X : ℝ) := by
      have : 1 ≤ X := le_trans (le_max_left _ _) hX
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hXgt : (N₀ : ℝ) / ε < (X : ℝ) := by
      have h1 : ⌈(N₀ : ℝ) / ε⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2 : (N₀ : ℝ) / ε ≤ (⌈(N₀ : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(N₀ : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith
    have hlt_ε : (N₀ : ℝ) / (X : ℝ) < ε :=
      (div_lt_iff₀ hXpos).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hXgt)
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (le_of_lt hXpos)) hlt_ε
    have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => n < N₀) ⊆ Finset.range N₀ := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have hleN : (((Finset.Icc 1 X).filter (fun n : ℕ => n < N₀)).card : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
    exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 1 X) _ _ fun _ _ => Iff.rfl)) hleN
  have hor := upperNatDensity_or_le (fun n => ¬ P n) (fun n => n < N₀)
  have hmono : upperNatDensity (fun n => ¬ Q n) ≤
      upperNatDensity (fun n => ¬ P n ∨ n < N₀) := by
    refine upperNatDensity_mono fun n _ hnq => ?_
    by_cases hlt : n < N₀
    · exact Or.inr hlt
    · exact Or.inl fun hp => hnq (himp n (by omega) hp)
  linarith

/-- Helper: choose `(L, K)` for `(b, h, η)` satisfying both second-moment cancellation and tail bounds. -/
private theorem exists_LK_params {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ L K : ℕ, 1 ≤ L ∧ 1 ≤ K ∧
      4 * (1 / 2 : ℝ) ^ K ≤ ‖1 - geomCharInf b h‖ / 2 ∧
      Real.sqrt ((1 + 8 / ‖1 - geomCharInf b h‖) / (L : ℝ)) < η / 12 ∧
      Real.sqrt ((11 + 72 / ‖1 - geomCharInf b h‖) / (L : ℝ)) < η / 12 ∧
      ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K < η / 12 := by
  set gap : ℝ := ‖1 - geomCharInf b h‖
  have hgap : 0 < gap := norm_pos_iff.mpr (sub_ne_zero.mpr (geomCharInf_ne_one hb hh).symm)
  set L : ℕ := max 1 (⌈(11 + 72 / gap) / (η / 12) ^ 2⌉₊ + 1)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hLbig : (11 + 72 / gap) / (η / 12) ^ 2 < (L : ℝ) := by
    have h1 : ⌈(11 + 72 / gap) / (η / 12) ^ 2⌉₊ + 1 ≤ L := le_max_right _ _
    have h2 : (11 + 72 / gap) / (η / 12) ^ 2 ≤ (⌈(11 + 72 / gap) / (η / 12) ^ 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈(11 + 72 / gap) / (η / 12) ^ 2⌉₊ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  have hcol_sqrt : Real.sqrt ((11 + 72 / gap) / (L : ℝ)) < η / 12 := by
    rw [Real.sqrt_lt' (by positivity)]
    rw [div_lt_iff₀ hLpos]
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hLbig
  have hsyr_sqrt : Real.sqrt ((1 + 8 / gap) / (L : ℝ)) < η / 12 := by
    have hle : (1 + 8 / gap) / (L : ℝ) ≤ (11 + 72 / gap) / (L : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hLpos)
      have : 0 < 1 / gap := by positivity
      have h8 : 8 / gap ≤ 72 / gap := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hgap)
      linarith
    exact lt_of_le_of_lt (Real.sqrt_le_sqrt hle) hcol_sqrt
  set K : ℕ := max 1 (⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_pow : ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K ≤ 16 / (K : ℝ) := by
    have hnat : ((K + 3) * K : ℝ) ≤ 16 * (2 : ℝ) ^ K := by
      exact_mod_cast linear_mul_le_sixteen_two_pow K
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ h2pos hKpos]
    push_cast at hnat ⊢
    linarith
  have hK_big1 : 128 / gap < (K : ℝ) := by
    have h1 : ⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ + 1 ≤ K := le_max_right _ _
    have h2 : max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η) ≤
        (⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast h1
    linarith [le_max_left (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)]
  have hK_big2 : 192 * ((L + 1 : ℕ) : ℝ) / η < (K : ℝ) := by
    have h1 : ⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ + 1 ≤ K := le_max_right _ _
    have h2 : max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η) ≤
        (⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast h1
    linarith [le_max_right (128 / gap) (192 * ((L + 1 : ℕ) : ℝ) / η)]
  have hK_gap : 4 * (1 / 2 : ℝ) ^ K ≤ gap / 2 := by
    have h1 : (1 / 2 : ℝ) ^ K ≤ 16 / (K : ℝ) := by
      have hge1 : (1 : ℝ) ≤ ((K + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + 3 by omega)
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]
    have h2 : 4 * (16 / (K : ℝ)) < gap / 2 := by
      rw [show 4 * (16 / (K : ℝ)) = 64 / (K : ℝ) by ring, div_lt_div_iff₀ hKpos (by norm_num)]
      rw [div_lt_iff₀ hgap] at hK_big1
      linarith
    linarith
  have hK_tail : ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K < η / 12 := by
    calc
      ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K
          = ((L + 1 : ℕ) : ℝ) * (((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K) := by ring
      _ ≤ ((L + 1 : ℕ) : ℝ) * (16 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hK_pow (by positivity)
      _ < η / 12 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hKpos (by norm_num)]
        rw [div_lt_iff₀ hη] at hK_big2
        linarith
  exact ⟨L, K, hL1, hK1, hK_gap, hsyr_sqrt, hcol_sqrt, hK_tail⟩

/-- **Syracuse Individual-Orbit Weyl Equidistribution at `n^ε` (Superpolynomial Savings)**:
for every base `b ≥ 2`, nonzero harmonic `h ≠ 0`, `ε ∈ (0, 1)`, `η > 0`, and `A : ℕ`,
there exists `C > 0` such that for all `X ≥ 2`, the number of `n ∈ [2, X]` failing
`reachesLe (n^ε) (stripTwos n)` or `‖(1/τ) ∑_{j<τ} e(h log_b(S^j(stripTwos n)))‖ < η`
is at most `C * X / (Real.log X)^A`. -/
theorem syracuse_weyl_rpow_superpoly {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        ‖(((1 / (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)),
            eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos n) : ℝ)))‖ < η))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have h43 := log_four_thirds_bounds_benford
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) h43.1
  obtain ⟨L, K, hL1, hK1, hK_gap, hsyr_sqrt, _, hK_tail⟩ := exists_LK_params hb hh hη
  have hL1_card : (0 : ℝ) < ((K ^ L : ℕ) : ℝ) := by positivity
  set δ_cyl : ℝ := η / (12 * ((K ^ L : ℕ) : ℝ))
  have hδ_cyl : 0 < δ_cyl := by positivity
  -- Union bound over all K^L words of length L
  obtain ⟨C_cyl, hCcyl, hcyl⟩ := superpoly_finset_exists_bound
    (Finset.univ : Finset (Fin L → Fin K)) (A := A)
    (fun a n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount (wordToList a) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (wordToList a)| < δ_cyl ∧
      |(cylCount (wordToList a) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl))
    (fun a _ => by
      obtain ⟨C, hC, hb'⟩ := tao_cylinder_freq_rpow_superpoly
        (by rw [wordToList_length]; exact hL1) (wordToList_pos a) hε0 hε1 hδ_cyl A
      refine ⟨C, hC, fun X hX => le_trans (le_of_eq ?_) (hb' X hX)⟩
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  set c_ε : ℝ := (1 - ε) / Real.log (4 / 3 : ℝ)
  have hcε_pos : 0 < c_ε := div_pos (by linarith) h43_pos
  obtain ⟨C_ht, hCht, hht⟩ := tao_hitting_time_rpow_syracuse_superpoly hε0 hε1 (by positivity : 0 < c_ε / 2) A
  obtain ⟨C_ps, hCps, hps⟩ := syracuse_partial_sum_flln_all_superpoly (ε := ε / 2) (η := 1)
    (by linarith) (by linarith) zero_lt_one A
  -- Choose X₀ large enough that for n ≥ √X, τ ≥ max L (24 L / η) and M = n^ε makes log perturbation < η/12
  set M_req : ℝ := max 2 (24 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * η * Real.log (b : ℝ)) + 1)
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set L_req : ℝ := max (4 / c_ε * max (L : ℝ) (24 * (L : ℝ) / η + 1)) (2 * Real.log M_req / ε + 4)
  set X₀ : ℕ := max 100 (⌈Real.exp L_req⌉₊ + 1)
  refine superpoly_Icc2_of_eventually_benford (A := A) (X₀ := X₀) (C₀ := C_cyl + C_ht + C_ps)
    (by positivity) (fun X hX => ?_)
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hXX₀
  have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_req⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hXX₀
    have h2 : Real.exp L_req ≤ (X : ℝ) := by
      have := Nat.le_ceil (Real.exp L_req)
      have h3 : (⌈Real.exp L_req⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos L_req) h2
    rwa [Real.log_exp] at h3
  have hcard := superpoly_card_le_union3 (X := X)
    (P := fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
      ‖(((1 / (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)),
          eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos n) : ℝ)))‖ < η))
    (Q₁ := fun n => ∃ a ∈ (Finset.univ : Finset (Fin L → Fin K)), ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount (wordToList a) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (wordToList a)| < δ_cyl ∧
      |(cylCount (wordToList a) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl))
    (Q₂ := fun n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - ε) / Real.log (4 / 3 : ℝ)| < c_ε / 2))
    (Q₃ := fun n => ¬ (
      Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
      (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
      ∀ m ≤ ⌊(1 - ε / 2) / Real.log (4 / 3 : ℝ) * Real.log (n : ℝ)⌋₊,
        |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ 1 * Real.log (n : ℝ)))
    (fun n hnI hnB1 hnB2 hnB3 => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hn1 : 1 ≤ n := by omega
      push Not at hnB1 hnB2 hnB3 ⊢
      have hcyl_ok : ∀ a : Fin L → Fin K,
          reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
          |(cylCount (wordToList a) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - wordWeight a| < δ_cyl := by
        intro a
        have ha := hnB1 a (Finset.mem_univ a)
        rw [wordWeight_eq_cylWeight]
        exact ⟨ha.1, ha.2.2⟩
      have hht_ok : reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
          |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) - c_ε| < c_ε / 2 :=
        hnB2
      have hsqrt_ok : Real.sqrt (X : ℝ) ≤ (n : ℝ) := hnB3.1
      set τ := firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)
      set M := (n : ℝ) ^ ε
      have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_ok
        rwa [Real.log_sqrt (by positivity)] at h1
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hτ_gt : (c_ε / 2) * Real.log (n : ℝ) < (τ : ℝ) := by
        have habs := (abs_lt.mp hht_ok.2).1
        have h1 : c_ε / 2 < (τ : ℝ) / Real.log (n : ℝ) := by linarith only [habs]
        exact (lt_div_iff₀ hlogn_pos).mp h1
      have hLreq1 : (4 / c_ε) * max (L : ℝ) (24 * (L : ℝ) / η + 1) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) hlogX_ge
      have hτ_big : max (L : ℝ) (24 * (L : ℝ) / η + 1) < (τ : ℝ) := by
        have h1 : max (L : ℝ) (24 * (L : ℝ) / η + 1) ≤ (c_ε / 2) * Real.log (n : ℝ) := by
          have h2 : (4 / c_ε) * max (L : ℝ) (24 * (L : ℝ) / η + 1) ≤ 2 * Real.log (n : ℝ) := by
            linarith only [hLreq1, hlogn_ge]
          have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ c_ε / 4 by positivity)
          have h4 : (c_ε / 4) * ((4 / c_ε) * max (L : ℝ) (24 * (L : ℝ) / η + 1)) =
              max (L : ℝ) (24 * (L : ℝ) / η + 1) := by field_simp [ne_of_gt hcε_pos]
          linarith only [h3, h4]
        linarith only [h1, hτ_gt]
      have hLτ : L ≤ τ := by
        have h1 : (L : ℝ) < (τ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hτ_big
        exact_mod_cast le_of_lt h1
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hτ1 : 1 ≤ τ := le_trans hL1 hLτ
      have hM_ge : M_req ≤ M := by
        have hLreq2 : 2 * Real.log M_req / ε + 4 ≤ Real.log (X : ℝ) :=
          le_trans (le_max_right _ _) hlogX_ge
        have hlogM : Real.log M_req ≤ ε * Real.log (n : ℝ) := by
          rw [mul_comm]
          have hrew : 2 * Real.log M_req / ε = 2 * (Real.log M_req / ε) := mul_div_assoc _ _ _
          exact (div_le_iff₀ hε0).mp (by linarith only [hLreq2, hlogn_ge, hrew])
        have hexp := Real.exp_le_exp.mpr hlogM
        rw [Real.exp_log hM_req_pos] at hexp
        have hM_eq : M = Real.exp (ε * Real.log (n : ℝ)) := by
          dsimp only [M]; rw [Real.rpow_def_of_pos (by positivity), mul_comm]
        rwa [hM_eq]
      have hMpos : 0 < M := lt_of_lt_of_le hM_req_pos hM_ge
      have hdet := syracuse_weyl_det_bound (N := stripTwos n) (L := L) (K := K) (τ := τ)
        hb h hL1 hLτ hMpos (fun j hj =>
          ⟨le_of_lt (lt_firstPassageTime_imp_gt hht_ok.1 hj), syracuseIter_pos_of_stripTwos hn1 j⟩)
      have ht1 : 2 * (L : ℝ) / (τ : ℝ) < η / 12 := by
        have h1 : 24 * (L : ℝ) / η < (τ : ℝ) := by
          have := lt_of_le_of_lt (le_max_right _ _) hτ_big; linarith only [this]
        rw [div_lt_iff₀ hη] at h1
        rw [div_lt_div_iff₀ hτpos (by norm_num)]
        linarith only [h1]
      have ht2 : 2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * M * Real.log (b : ℝ)) < η / 12 := by
        have h1 : 24 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * η * Real.log (b : ℝ)) < M := by
          have := le_trans (le_max_right _ _) hM_ge; linarith only [this]
        rw [div_lt_iff₀ (by positivity)] at h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith only [h1]
      have ht3 : (L : ℝ) * (1 / 2 : ℝ) ^ K < η / 12 := by
        have h1N : L ≤ (K + 3) * (L + 1) := by
          have : (K + 3) * (L + 1) = L + K * L + 2 * L + K + 3 := by ring
          omega
        have h1 : (L : ℝ) ≤ ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) := by exact_mod_cast h1N
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by positivity)) hK_tail
      have ht4 : ∑ a : Fin L → Fin K, wordWeight a * ‖syrBlockAvg b h L K a‖ < η / 12 :=
        lt_of_le_of_lt (sum_wordWeight_norm_syrBlockAvg_le hb hh hL1 hK1 hK_gap) hsyr_sqrt
      have ht5 : 2 * ∑ a : Fin L → Fin K,
          |(cylCount (wordToList a) τ (stripTwos n) : ℝ) / (τ : ℝ) - wordWeight a| ≤ η / 6 := by
        have hsum : ∑ a : Fin L → Fin K,
            |(cylCount (wordToList a) τ (stripTwos n) : ℝ) / (τ : ℝ) - wordWeight a| ≤
            ((K ^ L : ℕ) : ℝ) * δ_cyl := by
          calc
            _ ≤ ∑ _a : Fin L → Fin K, δ_cyl := Finset.sum_le_sum fun a _ => le_of_lt (hcyl_ok a).2
            _ = ((K ^ L : ℕ) : ℝ) * δ_cyl := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
        have hsimp : 2 * (((K ^ L : ℕ) : ℝ) * δ_cyl) = η / 6 := by
          dsimp only [δ_cyl]; field_simp [ne_of_gt hL1_card]; ring
        linarith only [hsum, hsimp]
      exact ⟨hht_ok.1, hτ1, by linarith only [hdet, ht1, ht2, ht3, ht4, ht5, hη]⟩)
  refine le_trans hcard ?_
  calc
    _ ≤ C_cyl * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_ps * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hcyl X hX2)
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hht X hX2)
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hps X hX2)
    _ = (C_cyl + C_ht + C_ps) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- **Full-Collatz Individual-Orbit Weyl Equidistribution at `n^ε` (Superpolynomial Savings)**:
for every base `b ≥ 2`, nonzero harmonic `h ≠ 0`, `ε ∈ (0, 1)`, `η > 0`, and `A : ℕ`,
there exists `C > 0` such that for all `X ≥ 2`, the number of `n ∈ [2, X]` failing
`collatzReachesLe (n^ε) n` or `‖(1/τ_C) ∑_{t<τ_C} e(h log_b(collatzIter t n))‖ < η`
is at most `C * X / (Real.log X)^A`. -/
theorem collatz_weyl_rpow_superpoly {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        ‖(((1 / (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n),
            eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ < η))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have h43 := log_four_thirds_bounds_benford
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) h43.1
  obtain ⟨L, K, hL1, hK1, hK_gap, _, hcol_sqrt, hK_tail⟩ := exists_LK_params hb hh hη
  have hKL_pos : (0 : ℝ) < ((K ^ L : ℕ) : ℝ) := by positivity
  set δ_cyl : ℝ := η / (24 * ((K + 1 : ℕ) : ℝ) * ((K ^ L : ℕ) : ℝ))
  have hδ_cyl : 0 < δ_cyl := by positivity
  set δ_sing : ℝ := η / (12 * ((K + 2 : ℕ) : ℝ) * (K : ℝ))
  have hδ_sing : 0 < δ_sing := by positivity
  set δ_par : ℝ := min (1 / 2) (η / 24)
  have hδ_par : 0 < δ_par := lt_min (by norm_num) (by positivity)
  -- Union bound over K^L length-L words
  obtain ⟨C_cyl, hCcyl, hcyl⟩ := superpoly_finset_exists_bound
    (Finset.univ : Finset (Fin L → Fin K)) (A := A)
    (fun a n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount (wordToList a) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (wordToList a)| < δ_cyl ∧
      |(cylCount (wordToList a) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl))
    (fun a _ => by
      obtain ⟨C, hC, hb'⟩ := tao_cylinder_freq_rpow_superpoly
        (by rw [wordToList_length]; exact hL1) (wordToList_pos a) hε0 hε1 hδ_cyl A
      refine ⟨C, hC, fun X hX => le_trans (le_of_eq ?_) (hb' X hX)⟩
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  -- Union bound over K singletons [v + 1]
  obtain ⟨C_sing, hCsing, hsing⟩ := superpoly_finset_exists_bound
    (Finset.range K) (A := A)
    (fun v n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount [v + 1] ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight [v + 1]| < δ_sing ∧
      |(cylCount [v + 1] (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight [v + 1]| < δ_sing))
    (fun v _ => by
      obtain ⟨C, hC, hb'⟩ := tao_cylinder_freq_rpow_superpoly
        (by simp : 1 ≤ ([v + 1] : List ℕ).length)
        (fun u hu => by simp at hu; omega) hε0 hε1 hδ_sing A
      refine ⟨C, hC, fun X hX => le_trans (le_of_eq ?_) (hb' X hX)⟩
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  -- Parity law + hitting time + prefix sum (for √X ≤ n and twoVal n = O(log log X))
  obtain ⟨C_par, hCpar, hpar⟩ := tao_collatz_parity_law_rpow_superpoly hε0 hε1 hδ_par A
  set c_ε : ℝ := (1 - ε) / Real.log (4 / 3 : ℝ)
  have hcε_pos : 0 < c_ε := div_pos (by linarith) h43_pos
  obtain ⟨C_ht, hCht, hht⟩ := tao_hitting_time_rpow_superpoly hε0 hε1 (by positivity : 0 < c_ε / 2) A
  obtain ⟨C_ps, hCps, hps⟩ := syracuse_partial_sum_flln_all_superpoly (ε := ε / 2) (η := 1)
    (by linarith) (by linarith) zero_lt_one A
  -- Choose X₀ large enough for τ, τC, M, and twoVal / τC
  set M_req : ℝ := max 2
    (24 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
      (3 * η * Real.log (b : ℝ)) + 1)
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set tv_coef : ℝ := ((A + 1 : ℕ) : ℝ) / Real.log 2
  set L_req1 : ℝ := (4 / c_ε) * max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1)
  set L_req2 : ℝ := 2 * Real.log M_req / ε + 4
  -- Since log(log X) ≤ 2 √(log X), for log X ≥ (256 (tv_coef + 1) / (min 1 η * c_ε))^2, 2 twoVal / τC < min 1 η / 12
  set tv_thr : ℝ := max 16 ((256 * (tv_coef + 1) / (min 1 η * c_ε)) ^ 2 + 16)
  set L_req : ℝ := max (max L_req1 L_req2) tv_thr
  set X₀ : ℕ := max 100 (⌈Real.exp L_req⌉₊ + 1)
  refine superpoly_Icc2_of_eventually_benford (A := A) (X₀ := X₀)
    (C₀ := C_cyl + C_sing + C_par + C_ht + C_ps) (by positivity) (fun X hX => ?_)
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_req⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hXX₀
    have h2 : Real.exp L_req ≤ (X : ℝ) := by
      have := Nat.le_ceil (Real.exp L_req)
      have h3 : (⌈Real.exp L_req⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos L_req) h2
    rwa [Real.log_exp] at h3
  have hcard := superpoly_card_le_union5 (X := X)
    (P := fun n : ℕ => ¬ (
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
      ‖(((1 / (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n),
          eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ < η))
    (Q₁ := fun n => ∃ a ∈ (Finset.univ : Finset (Fin L → Fin K)), ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount (wordToList a) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (wordToList a)| < δ_cyl ∧
      |(cylCount (wordToList a) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl))
    (Q₂ := fun n => ∃ v ∈ Finset.range K, ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount [v + 1] ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight [v + 1]| < δ_sing ∧
      |(cylCount [v + 1] (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight [v + 1]| < δ_sing))
    (Q₃ := fun n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
      1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
      |(collatzOddSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
          (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 1 / 3| < δ_par ∧
      |(collatzEvenSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
          (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 2 / 3| < δ_par ∧
      |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 3| < δ_par ∧
      |((syracuseVals (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n)).sum : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 2| < δ_par))
    (Q₄ := fun n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - ε) / Real.log (4 / 3 : ℝ)| < c_ε / 2 ∧
      |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < c_ε / 2))
    (Q₅ := fun n => ¬ (
      Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
      (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
      ∀ m ≤ ⌊(1 - ε / 2) / Real.log (4 / 3 : ℝ) * Real.log (n : ℝ)⌋₊,
        |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ 1 * Real.log (n : ℝ)))
    (fun n hnI hnB1 hnB2 hnB3 hnB4 hnB5 => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hn1 : 1 ≤ n := by omega
      push Not at hnB1 hnB2 hnB3 hnB4 hnB5 ⊢
      have hcyl_ok : ∀ a : Fin L → Fin K,
          |(cylCount (wordToList a) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - wordWeight a| < δ_cyl := by
        intro a
        rw [wordWeight_eq_cylWeight]
        exact (hnB1 a (Finset.mem_univ a)).2.2
      have hsing_ok : ∀ v ∈ Finset.range K,
          |(cylCount [v + 1] (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| < δ_sing := by
        intro v hv
        have hcw : cylWeight [v + 1] = (1 / 2 : ℝ) ^ (v + 1) := by simp [cylWeight]
        rw [← hcw]; exact (hnB2 v hv).2.2
      have hpar_ok := hnB3
      have hht_ok :
          |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) - c_ε| < c_ε / 2 ∧
          |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) - 3 * c_ε| < c_ε / 2 :=
        ⟨hnB4.2.2.1, by
          have h3 : 3 * (1 - ε) / Real.log (4 / 3 : ℝ) = 3 * c_ε := by dsimp only [c_ε]; ring
          rw [← h3]; exact hnB4.2.2.2⟩
      have hps_ok : Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
          (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 :=
        ⟨hnB5.1, hnB5.2.1⟩
      set τ := firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)
      set τC := collatzFirstPassageTime ((n : ℝ) ^ ε) n
      set N := stripTwos n
      set M := (n : ℝ) ^ ε
      have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hps_ok.1
        rwa [Real.log_sqrt (by positivity)] at h1
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hτ_gt : (c_ε / 2) * Real.log (n : ℝ) < (τ : ℝ) :=
        (lt_div_iff₀ hlogn_pos).mp (by linarith only [(abs_lt.mp hht_ok.1).1])
      have hτC_gt : (c_ε / 2) * Real.log (n : ℝ) < (τC : ℝ) :=
        (lt_div_iff₀ hlogn_pos).mp (by linarith only [(abs_lt.mp hht_ok.2).1, hcε_pos])
      have hτ_big : max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) < (τ : ℝ) := by
        have h1 : L_req1 ≤ Real.log (X : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_ge
        have h2 : (4 / c_ε) * max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) ≤
            2 * Real.log (n : ℝ) := by dsimp only [L_req1] at h1; linarith only [h1, hlogn_ge]
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ c_ε / 4 by positivity)
        have h4 : (c_ε / 4) * ((4 / c_ε) * max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1)) =
            max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) := by field_simp [ne_of_gt hcε_pos]
        linarith only [h3, h4, hτ_gt]
      have hLτ : L ≤ τ := by
        have h1 : (L : ℝ) < (τ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hτ_big
        exact_mod_cast le_of_lt h1
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hτCpos : (0 : ℝ) < (τC : ℝ) := Nat.cast_pos.mpr (by have := hpar_ok.2.2.2.1; omega)
      have hM_ge : M_req ≤ M := by
        have hLreq2 : L_req2 ≤ Real.log (X : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_ge
        have hlogM : Real.log M_req ≤ ε * Real.log (n : ℝ) := by
          rw [mul_comm]
          have hrew : 2 * Real.log M_req / ε = 2 * (Real.log M_req / ε) := mul_div_assoc _ _ _
          exact (div_le_iff₀ hε0).mp (by dsimp only [L_req2] at hLreq2; linarith only [hLreq2, hlogn_ge, hrew])
        have hexp := Real.exp_le_exp.mpr hlogM
        rw [Real.exp_log hM_req_pos] at hexp
        have hM_eq : M = Real.exp (ε * Real.log (n : ℝ)) := by
          dsimp only [M]; rw [Real.rpow_def_of_pos (by positivity), mul_comm]
        rwa [hM_eq]
      have hMpos : 0 < M := lt_of_lt_of_le hM_req_pos hM_ge
      have htv_small : 2 * (twoVal n : ℝ) / (τC : ℝ) < min 1 η / 12 := by
        have hlogX_ge_tv : tv_thr ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
        have hlogX_16 : 16 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_tv
        have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_16]
        have hloglog : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
          have h1 : Real.log (Real.sqrt (Real.log (X : ℝ))) ≤ Real.sqrt (Real.log (X : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
          rw [Real.log_sqrt (le_of_lt hlogX_pos)] at h1
          linarith only [h1]
        have htv_nn : 0 ≤ tv_coef := by dsimp only [tv_coef]; positivity
        have htv_le_sqrt : (twoVal n : ℝ) ≤ (2 * tv_coef + 1) * Real.sqrt (Real.log (X : ℝ)) := by
          have hsqrt1 : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
            rw [Real.le_sqrt (by norm_num) (le_of_lt hlogX_pos)]; linarith only [hlogX_16]
          have h1 : (twoVal n : ℝ) ≤ tv_coef * Real.log (Real.log (X : ℝ)) + 1 := by
            have hrew : ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) =
                tv_coef * Real.log (Real.log (X : ℝ)) := by dsimp only [tv_coef]; ring
            linarith only [hps_ok.2, hrew]
          have h2 : tv_coef * Real.log (Real.log (X : ℝ)) ≤
              tv_coef * (2 * Real.sqrt (Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hloglog htv_nn
          linarith only [h1, h2, hsqrt1]
        have hmin_pos : 0 < min 1 η := lt_min zero_lt_one hη
        have hsqrt_big : 256 * (tv_coef + 1) / (min 1 η * c_ε) < Real.sqrt (Real.log (X : ℝ)) := by
          have h1 : (256 * (tv_coef + 1) / (min 1 η * c_ε)) ^ 2 < Real.log (X : ℝ) := by
            have := le_trans (le_max_right _ _) hlogX_ge_tv; linarith only [this]
          exact (Real.lt_sqrt (by positivity)).mpr h1
        have hτC_ge_logX : (c_ε / 4) * Real.log (X : ℝ) < (τC : ℝ) := by
          have h1 : (c_ε / 4) * Real.log (X : ℝ) ≤ (c_ε / 2) * Real.log (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlogn_ge (show (0 : ℝ) ≤ c_ε / 2 by positivity)
            linarith only [this]
          linarith only [h1, hτC_gt]
        have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hlogX_pos)
        rw [div_lt_div_iff₀ hτCpos (by norm_num)]
        have h2 : 256 * (tv_coef + 1) < (min 1 η * c_ε) * Real.sqrt (Real.log (X : ℝ)) := by
          rw [mul_comm (min 1 η * c_ε)]
          exact (div_lt_iff₀ (by positivity)).mp hsqrt_big
        have hsqrt_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlogX_pos
        have h4 : 24 * (2 * tv_coef + 1) < (1 / 4 : ℝ) * (256 * (tv_coef + 1)) := by linarith only [htv_nn]
        have h5 : 24 * (2 * tv_coef + 1) * Real.sqrt (Real.log (X : ℝ)) <
            (1 / 4 : ℝ) * (256 * (tv_coef + 1)) * Real.sqrt (Real.log (X : ℝ)) :=
          mul_lt_mul_of_pos_right h4 hsqrt_pos
        have h6 : (1 / 4 : ℝ) * (256 * (tv_coef + 1)) * Real.sqrt (Real.log (X : ℝ)) <
            (1 / 4 : ℝ) * ((min 1 η * c_ε) * Real.sqrt (Real.log (X : ℝ))) *
              Real.sqrt (Real.log (X : ℝ)) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 (by norm_num)) hsqrt_pos
        have h7 : (1 / 4 : ℝ) * ((min 1 η * c_ε) * Real.sqrt (Real.log (X : ℝ))) *
            Real.sqrt (Real.log (X : ℝ)) = min 1 η * ((c_ε / 4) * Real.log (X : ℝ)) := by
          calc
            _ = min 1 η * ((c_ε / 4) * (Real.sqrt (Real.log (X : ℝ)) *
                  Real.sqrt (Real.log (X : ℝ)))) := by ring
            _ = min 1 η * ((c_ε / 4) * Real.log (X : ℝ)) := by rw [hsq]
        have h8 : min 1 η * ((c_ε / 4) * Real.log (X : ℝ)) < min 1 η * (τC : ℝ) :=
          mul_lt_mul_of_pos_left hτC_ge_logX hmin_pos
        linarith only [htv_le_sqrt, h5, h6, h7, h8]
      have htv_le : twoVal n ≤ τC := by
        have h1 : 2 * (twoVal n : ℝ) / (τC : ℝ) < 1 :=
          lt_of_lt_of_le htv_small (by have := min_le_left (1 : ℝ) η; linarith only [this])
        have h2 : 2 * (twoVal n : ℝ) < 1 * (τC : ℝ) := (div_lt_iff₀ hτCpos).mp h1
        have h3 : (twoVal n : ℝ) ≤ (τC : ℝ) := by linarith only [h2, Nat.cast_nonneg (α := ℝ) (twoVal n)]
        exact_mod_cast h3
      have hτC_le := collatzFirstPassageTime_le_add_syracuseCollatzSteps hn1 hpar_ok.1
      have hdet := collatz_weyl_det_bound (n := n) (L := L) (K := K) (τ := τ) (τC := τC)
        hb h hn1 hL1 hK1 hLτ hpar_ok.2.2.2.1 htv_le hτC_le hMpos
        (fun j hj => ⟨le_of_lt (lt_firstPassageTime_imp_gt hpar_ok.1 hj),
          syracuseIter_pos_of_stripTwos hn1 j⟩)
      have hratio_le : (τ : ℝ) / (τC : ℝ) ≤ 1 / 2 := by
        have h1 : 3 - δ_par < (τC : ℝ) / (τ : ℝ) := by
          linarith only [(abs_lt.mp hpar_ok.2.2.2.2.2.2.1).1]
        have h2 : (2 : ℝ) < (τC : ℝ) / (τ : ℝ) := by
          have := min_le_left (1 / 2 : ℝ) (η / 24); linarith only [h1, this]
        have h3 : 2 * (τ : ℝ) < (τC : ℝ) := (lt_div_iff₀ hτpos).mp h2
        rw [div_le_div_iff₀ hτCpos (by norm_num)]
        linarith only [h3]
      have hi1 : 1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ) < 2 * δ_par := by
        linarith only [(abs_lt.mp hpar_ok.2.2.2.2.2.2.1).1, (abs_lt.mp hpar_ok.2.2.2.2.2.2.2).2]
      have hi2 : ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2 < δ_par :=
        (abs_lt.mp hpar_ok.2.2.2.2.2.2.2).2
      have hi3 : ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
          ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K < η / 12 := by
        have h1N : (K + 3) + (K + 1) * L ≤ (K + 3) * (L + 1) := by
          have : (K + 3) * (L + 1) = (K + 3) + (K + 1) * L + 2 * L := by ring
          omega
        have h1 : ((K + 3 : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) * (L : ℝ) ≤
            ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) := by exact_mod_cast h1N
        have hle : ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
            ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K ≤
            ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        exact lt_of_le_of_lt hle hK_tail
      have hi4 : ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
          |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| ≤ η / 12 := by
        calc
          _ ≤ ∑ _v ∈ Finset.range K, ((K + 2 : ℕ) : ℝ) * δ_sing := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvK : v < K := Finset.mem_range.mp hv
            have hv_le : ((v + 2 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (show v + 2 ≤ K + 2 by omega)
            exact mul_le_mul hv_le (le_of_lt (hsing_ok v hv)) (abs_nonneg _) (by positivity)
          _ = (K : ℝ) * (((K + 2 : ℕ) : ℝ) * δ_sing) := by simp
          _ = η / 12 := by
            dsimp only [δ_sing]; field_simp [show (K : ℝ) ≠ 0 by positivity,
              show ((K + 2 : ℕ) : ℝ) ≠ 0 by positivity]
      have hi5 : 2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) < η / 12 := by
        have h1 : 24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η < (τ : ℝ) := by
          have := lt_of_le_of_lt (le_max_right _ _) hτ_big; linarith only [this]
        rw [div_lt_iff₀ hη] at h1
        rw [div_lt_div_iff₀ hτpos (by norm_num)]
        linarith only [h1]
      have hi6 : 2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
          (3 * M * Real.log (b : ℝ)) < η / 12 := by
        have h1 : 24 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
            (3 * η * Real.log (b : ℝ)) < M := by
          have := le_trans (le_max_right _ _) hM_ge; linarith only [this]
        rw [div_lt_iff₀ (by positivity)] at h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith only [h1]
      have hi7 : ∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖ < η / 12 :=
        lt_of_le_of_lt (sum_wordWeight_norm_colBlockAvg_le hb hh hL1 hK1 hK_gap) hcol_sqrt
      have hi8 : (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
          |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| ≤ η / 12 := by
        have hsum : ∑ a : Fin L → Fin K,
            |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| ≤
            ((K ^ L : ℕ) : ℝ) * δ_cyl := by
          calc
            _ ≤ ∑ _a : Fin L → Fin K, δ_cyl := Finset.sum_le_sum fun a _ => le_of_lt (hcyl_ok a)
            _ = ((K ^ L : ℕ) : ℝ) * δ_cyl := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
        have hsimp : (2 * ((K + 1 : ℕ) : ℝ)) * (((K ^ L : ℕ) : ℝ) * δ_cyl) = η / 12 := by
          dsimp only [δ_cyl]
          field_simp [ne_of_gt hKL_pos, show ((K + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          ring
        have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) by positivity)
        linarith only [hmul, hsimp]
      have hpar_le : 3 * δ_par ≤ η / 8 := by
        have := min_le_right (1 / 2 : ℝ) (η / 24); linarith only [this]
      have htv_η : 2 * (twoVal n : ℝ) / (τC : ℝ) < η / 12 :=
        lt_of_lt_of_le htv_small (by have := min_le_right (1 : ℝ) η; linarith only [this])
      set E_inner : ℝ :=
          (1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ)) +
          (((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) +
          ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
          (∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
            |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)|) +
          2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) +
          2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
            (3 * M * Real.log (b : ℝ)) +
          ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K +
          (∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖) +
          (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
            |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|
      have hinner_tot : E_inner < η := by
        dsimp only [E_inner]
        linarith only [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hpar_le, hη]
      have hprod_lt : ((τ : ℝ) / (τC : ℝ)) * E_inner < η / 2 := by
        have hpos_r : 0 ≤ (τ : ℝ) / (τC : ℝ) := by positivity
        by_cases hneg : E_inner ≤ 0
        · have hmul0 := mul_nonpos_of_nonneg_of_nonpos hpos_r hneg
          linarith only [hmul0, hη]
        · push Not at hneg
          have h1 : ((τ : ℝ) / (τC : ℝ)) * E_inner ≤ (1 / 2 : ℝ) * E_inner :=
            mul_le_mul_of_nonneg_right hratio_le (le_of_lt hneg)
          linarith only [h1, hinner_tot]
      have hdet' : ‖(((1 / (τC : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ ≤
          2 * (twoVal n : ℝ) / (τC : ℝ) + ((τ : ℝ) / (τC : ℝ)) * E_inner := hdet
      exact ⟨hpar_ok.2.1, hpar_ok.2.2.2.1, by linarith only [hdet', htv_η, hprod_lt, hη]⟩)
  refine le_trans hcard ?_
  calc
    _ ≤ C_cyl * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_sing * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_par * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_ps * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hcyl X hX2)
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hsing X hX2)
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hpar X hX2)
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hht X hX2)
      · exact le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hps X hX2)
    _ = (C_cyl + C_sing + C_par + C_ht + C_ps) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- **Syracuse Individual-Orbit Weyl Equidistribution Down to Every Diverging Cutoff `f(n) → ∞`**:
in `HasNatDensityOne`, along the Syracuse orbit up to `firstPassageTime (f n) (stripTwos n)`,
every nonzero base-`b` harmonic (`b ≥ 2, h ≠ 0`) averages within `η` of `0`! -/
theorem syracuse_weyl_natDensityOne {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {η : ℝ} (hη : 0 < η) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      ‖(((1 / (firstPassageTime (f n) (stripTwos n) : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (firstPassageTime (f n) (stripTwos n)),
          eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos n) : ℝ)))‖ < η) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have h43 := log_four_thirds_bounds_benford
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) h43.1
  obtain ⟨L, K, hL1, hK1, hK_gap, hsyr_sqrt, _, hK_tail⟩ := exists_LK_params hb hh hη
  have hKL_pos : (0 : ℝ) < ((K ^ L : ℕ) : ℝ) := by positivity
  set δ_cyl : ℝ := η / (12 * ((K ^ L : ℕ) : ℝ))
  have hδ_cyl : 0 < δ_cyl := by positivity
  have hcyl_all : HasNatDensityOne (fun n => ∀ a ∈ (Finset.univ : Finset (Fin L → Fin K)),
      reachesLe (f n) (stripTwos n) ∧
      |(cylCount (wordToList a) (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
        (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl) :=
    hasNatDensityOne_finset_forall Finset.univ _ (fun a _ =>
      tao_cylinder_freq_natDensityOne (by rw [wordToList_length]; exact hL1)
        (wordToList_pos a) hf hf_sub hδ_cyl)
  have hlw := lagarias_weiss_syracuse_natDensityOne hf hf_sub
    (δ := 1 / (2 * Real.log (4 / 3 : ℝ))) (by positivity)
  -- Intersect hcyl_all and hlw
  have hboth : HasNatDensityOne (fun n =>
      (∀ a : Fin L → Fin K,
        reachesLe (f n) (stripTwos n) ∧
        |(cylCount (wordToList a) (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl) ∧
      (reachesLe (f n) (stripTwos n) ∧
        |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          1 / Real.log (4 / 3 : ℝ)| < 1 / (2 * Real.log (4 / 3 : ℝ)))) := by
    have h := hasNatDensityOne_finset_forall ({0, 1} : Finset ℕ)
      (fun i n => if i = 0 then
        (∀ a ∈ (Finset.univ : Finset (Fin L → Fin K)),
          reachesLe (f n) (stripTwos n) ∧
          |(cylCount (wordToList a) (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl)
        else
        (reachesLe (f n) (stripTwos n) ∧
          |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            1 / Real.log (4 / 3 : ℝ)| < 1 / (2 * Real.log (4 / 3 : ℝ))))
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using hcyl_all
        · rw [Finset.mem_singleton.mp hi']; simpa using hlw)
    refine hasNatDensityOne_of_eventually_imp h 0 fun n _ hall => ?_
    exact ⟨fun a => (hall 0 (by simp)) a (Finset.mem_univ a), hall 1 (by simp)⟩
  set M_req : ℝ := max 2 (24 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * η * Real.log (b : ℝ)) + 1)
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N_M, hNM⟩ := Filter.eventually_atTop.mp (hf.eventually (Filter.eventually_ge_atTop M_req))
  set L_req : ℝ := 2 * Real.log (4 / 3 : ℝ) * max (L : ℝ) (24 * (L : ℝ) / η + 1) + 4
  set N₀ : ℕ := max (max 2 N_M) (⌈Real.exp L_req⌉₊ + 1)
  refine hasNatDensityOne_of_eventually_imp hboth N₀ fun n hn ⟨hcyl, hlw_n⟩ => ?_
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hM_ge : M_req ≤ f n := hNM n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hMpos : 0 < f n := lt_of_lt_of_le hM_req_pos hM_ge
  have hlogn_ge : L_req ≤ Real.log (n : ℝ) := by
    have h1 : ⌈Real.exp L_req⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp L_req ≤ (n : ℝ) := by
      have := Nat.le_ceil (Real.exp L_req)
      have h3 : (⌈Real.exp L_req⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos L_req) h2
    rwa [Real.log_exp] at h3
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set τ := firstPassageTime (f n) (stripTwos n)
  have hτ_gt : (1 / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) < (τ : ℝ) := by
    have habs := (abs_lt.mp hlw_n.2).1
    have h1 : 1 / (2 * Real.log (4 / 3 : ℝ)) < (τ : ℝ) / Real.log (n : ℝ) := by
      have h2 : 1 / Real.log (4 / 3 : ℝ) - 1 / (2 * Real.log (4 / 3 : ℝ)) =
          1 / (2 * Real.log (4 / 3 : ℝ)) := by ring
      linarith
    exact (lt_div_iff₀ hlogn_pos).mp h1
  have hτ_big : max (L : ℝ) (24 * (L : ℝ) / η + 1) < (τ : ℝ) := by
    have h1 : (1 / (2 * Real.log (4 / 3 : ℝ))) * L_req ≥ max (L : ℝ) (24 * (L : ℝ) / η + 1) := by
      dsimp only [L_req]
      have h2 : (1 / (2 * Real.log (4 / 3 : ℝ))) *
          (2 * Real.log (4 / 3 : ℝ) * max (L : ℝ) (24 * (L : ℝ) / η + 1)) =
          max (L : ℝ) (24 * (L : ℝ) / η + 1) := by field_simp [ne_of_gt h43_pos]
      have h3 : 0 ≤ (1 / (2 * Real.log (4 / 3 : ℝ))) * 4 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlogn_ge
      (show (0 : ℝ) ≤ 1 / (2 * Real.log (4 / 3 : ℝ)) by positivity)
    linarith
  have hLτ : L ≤ τ := by
    have h1 : (L : ℝ) < (τ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hτ_big
    exact_mod_cast le_of_lt h1
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet := syracuse_weyl_det_bound (N := stripTwos n) (L := L) (K := K) (τ := τ)
    hb h hL1 hLτ hMpos (fun j hj =>
      ⟨le_of_lt (lt_firstPassageTime_imp_gt hlw_n.1 hj), syracuseIter_pos_of_stripTwos hn1 j⟩)
  have ht1 : 2 * (L : ℝ) / (τ : ℝ) < η / 12 := by
    have h1 : 24 * (L : ℝ) / η < (τ : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hτ_big; linarith
    rw [div_lt_iff₀ hη] at h1
    rw [div_lt_div_iff₀ hτpos (by norm_num)]
    linarith
  have ht2 : 2 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * f n * Real.log (b : ℝ)) < η / 12 := by
    have h1 : 24 * Real.pi * |(h : ℝ)| * (L : ℝ) / (3 * η * Real.log (b : ℝ)) < f n := by
      have := le_trans (le_max_right _ _) hM_ge; linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht3 : (L : ℝ) * (1 / 2 : ℝ) ^ K < η / 12 := by
    have hle : (L : ℝ) * (1 / 2 : ℝ) ^ K ≤ ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := by
      have ha : (1 : ℝ) ≤ ((K + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + 3 by omega)
      have hb' : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    exact lt_of_le_of_lt hle hK_tail
  have ht4 : ∑ a : Fin L → Fin K, wordWeight a * ‖syrBlockAvg b h L K a‖ < η / 12 :=
    lt_of_le_of_lt (sum_wordWeight_norm_syrBlockAvg_le hb hh hL1 hK1 hK_gap) hsyr_sqrt
  have ht5 : 2 * ∑ a : Fin L → Fin K,
      |(cylCount (wordToList a) τ (stripTwos n) : ℝ) / (τ : ℝ) - wordWeight a| ≤ η / 6 := by
    have hsum : ∑ a : Fin L → Fin K,
        |(cylCount (wordToList a) τ (stripTwos n) : ℝ) / (τ : ℝ) - wordWeight a| ≤
        ((K ^ L : ℕ) : ℝ) * δ_cyl := by
      calc
        _ ≤ ∑ _a : Fin L → Fin K, δ_cyl := Finset.sum_le_sum fun a _ => by
          rw [wordWeight_eq_cylWeight]; exact le_of_lt (hcyl a).2
        _ = ((K ^ L : ℕ) : ℝ) * δ_cyl := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
    have hsimp : 2 * (((K ^ L : ℕ) : ℝ) * δ_cyl) = η / 6 := by
      dsimp only [δ_cyl]; field_simp [ne_of_gt hKL_pos]; ring
    linarith
  exact ⟨hlw_n.1, le_trans hL1 hLτ, by linarith⟩

/-- **Full-Collatz Individual-Orbit Weyl Equidistribution Down to Every Diverging Cutoff `f(n) → ∞`**:
in `HasNatDensityOne`, along the full Collatz orbit up to `collatzFirstPassageTime (f n) n`,
every nonzero base-`b` harmonic (`b ≥ 2, h ≠ 0`) averages within `η` of `0`! -/
theorem collatz_weyl_natDensityOne {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {η : ℝ} (hη : 0 < η) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      ‖(((1 / (collatzFirstPassageTime (f n) n : ℝ) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (collatzFirstPassageTime (f n) n),
          eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ < η) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have h43 := log_four_thirds_bounds_benford
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) h43.1
  obtain ⟨L, K, hL1, hK1, hK_gap, _, hcol_sqrt, hK_tail⟩ := exists_LK_params hb hh hη
  have hKL_pos : (0 : ℝ) < ((K ^ L : ℕ) : ℝ) := by positivity
  set δ_cyl : ℝ := η / (24 * ((K + 1 : ℕ) : ℝ) * ((K ^ L : ℕ) : ℝ))
  have hδ_cyl : 0 < δ_cyl := by positivity
  set δ_sing : ℝ := η / (12 * ((K + 2 : ℕ) : ℝ) * (K : ℝ))
  have hδ_sing : 0 < δ_sing := by positivity
  set δ_par : ℝ := min (1 / 2) (η / 24)
  have hδ_par : 0 < δ_par := lt_min (by norm_num) (by positivity)
  have hcyl_all := hasNatDensityOne_finset_forall (Finset.univ : Finset (Fin L → Fin K))
    (fun a n => reachesLe (f n) (stripTwos n) ∧
      |(cylCount (wordToList a) (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
        (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl)
    (fun a _ => tao_cylinder_freq_natDensityOne (by rw [wordToList_length]; exact hL1)
      (wordToList_pos a) hf hf_sub hδ_cyl)
  have hsing_all := hasNatDensityOne_finset_forall (Finset.range K)
    (fun v n => reachesLe (f n) (stripTwos n) ∧
      |(cylCount [v + 1] (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
        (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight [v + 1]| < δ_sing)
    (fun v _ => tao_cylinder_freq_natDensityOne (by simp : 1 ≤ ([v + 1] : List ℕ).length)
      (fun u hu => by simp at hu; omega) hf hf_sub hδ_sing)
  have hpar := tao_collatz_parity_law_natDensityOne hf hf_sub hδ_par
  have hlw := lagarias_weiss_joint_natDensityOne hf hf_sub
    (δ := 1 / (2 * Real.log (4 / 3 : ℝ))) (by positivity)
  set c_tv : ℝ := min 1 η / (48 * Real.log (4 / 3 : ℝ))
  have hmin1η : 0 < min 1 η := lt_min zero_lt_one hη
  have hctv_pos : 0 < c_tv := by positivity
  have htv_ok : HasNatDensityOne (fun n : ℕ => (twoVal n : ℝ) < c_tv * Real.log (n : ℝ)) := by
    rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
    have h1 := upperNatDensity_twoVal_ge_log_eq_zero hctv_pos
    simpa [not_lt] using h1
  -- Intersect all 5 HasNatDensityOne events
  have hall5 : HasNatDensityOne (fun n : ℕ =>
      (∀ a : Fin L → Fin K,
        |(cylCount (wordToList a) (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - wordWeight a| < δ_cyl) ∧
      (∀ v ∈ Finset.range K,
        |(cylCount [v + 1] (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| < δ_sing) ∧
      (reachesLe (f n) (stripTwos n) ∧
        collatzReachesLe (f n) n ∧
        1 ≤ firstPassageTime (f n) (stripTwos n) ∧
        1 ≤ collatzFirstPassageTime (f n) n ∧
        |(collatzFirstPassageTime (f n) n : ℝ) / (firstPassageTime (f n) (stripTwos n) : ℝ) - 3| < δ_par ∧
        |((syracuseVals (firstPassageTime (f n) (stripTwos n)) (stripTwos n)).sum : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - 2| < δ_par) ∧
      (|(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          1 / Real.log (4 / 3 : ℝ)| < 1 / (2 * Real.log (4 / 3 : ℝ)) ∧
        |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
          3 / Real.log (4 / 3 : ℝ)| < 1 / (2 * Real.log (4 / 3 : ℝ))) ∧
      (twoVal n : ℝ) < c_tv * Real.log (n : ℝ)) := by
    have h := hasNatDensityOne_finset_forall (Finset.range 5)
      (fun i n =>
        if i = 0 then (∀ a ∈ (Finset.univ : Finset (Fin L → Fin K)),
          reachesLe (f n) (stripTwos n) ∧
          |(cylCount (wordToList a) (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight (wordToList a)| < δ_cyl)
        else if i = 1 then (∀ v ∈ Finset.range K,
          reachesLe (f n) (stripTwos n) ∧
          |(cylCount [v + 1] (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight [v + 1]| < δ_sing)
        else if i = 2 then
          (reachesLe (f n) (stripTwos n) ∧
            collatzReachesLe (f n) n ∧
            1 ≤ firstPassageTime (f n) (stripTwos n) ∧
            1 ≤ collatzFirstPassageTime (f n) n ∧
            |(collatzOddSteps (collatzFirstPassageTime (f n) n) n : ℝ) /
                (collatzFirstPassageTime (f n) n : ℝ) - 1 / 3| < δ_par ∧
            |(collatzEvenSteps (collatzFirstPassageTime (f n) n) n : ℝ) /
                (collatzFirstPassageTime (f n) n : ℝ) - 2 / 3| < δ_par ∧
            |(collatzFirstPassageTime (f n) n : ℝ) /
                (firstPassageTime (f n) (stripTwos n) : ℝ) - 3| < δ_par ∧
            |((syracuseVals (firstPassageTime (f n) (stripTwos n)) (stripTwos n)).sum : ℝ) /
                (firstPassageTime (f n) (stripTwos n) : ℝ) - 2| < δ_par)
        else if i = 3 then
          (reachesLe (f n) (stripTwos n) ∧
            collatzReachesLe (f n) n ∧
            |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
              1 / Real.log (4 / 3 : ℝ)| < 1 / (2 * Real.log (4 / 3 : ℝ)) ∧
            |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
              3 / Real.log (4 / 3 : ℝ)| < 1 / (2 * Real.log (4 / 3 : ℝ)))
        else (twoVal n : ℝ) < c_tv * Real.log (n : ℝ))
      (fun i hi => by
        have hi5 : i < 5 := Finset.mem_range.mp hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · simpa using hcyl_all
        · simpa using hsing_all
        · simpa using hpar
        · simpa using hlw
        · simpa using htv_ok)
    refine hasNatDensityOne_of_eventually_imp h 0 fun n _ h5 => ?_
    have h0 := h5 0 (by simp)
    have h1 := h5 1 (by simp)
    have h2 := h5 2 (by simp)
    have h3 := h5 3 (by simp)
    have h4 := h5 4 (by simp)
    simp only [↓reduceIte] at h0 h1 h2 h3 h4
    refine ⟨fun a => ?_, fun v hv => ?_,
      ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩,
      ⟨h3.2.2.1, h3.2.2.2⟩, h4⟩
    · rw [wordWeight_eq_cylWeight]; exact (h0 a (Finset.mem_univ a)).2
    · have hcw : cylWeight [v + 1] = (1 / 2 : ℝ) ^ (v + 1) := by simp [cylWeight]
      rw [← hcw]; exact (h1 v hv).2
  set M_req : ℝ := max 2
    (24 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
      (3 * η * Real.log (b : ℝ)) + 1)
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N_M, hNM⟩ := Filter.eventually_atTop.mp (hf.eventually (Filter.eventually_ge_atTop M_req))
  set L_req : ℝ := 2 * Real.log (4 / 3 : ℝ) *
    max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) + 4
  set N₀ : ℕ := max (max 2 N_M) (⌈Real.exp L_req⌉₊ + 1)
  refine hasNatDensityOne_of_eventually_imp hall5 N₀ fun n hn ⟨hcyl, hsing, hpar_ok, hlw_ok, htv⟩ => ?_
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hM_ge : M_req ≤ f n := hNM n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hMpos : 0 < f n := lt_of_lt_of_le hM_req_pos hM_ge
  have hlogn_ge : L_req ≤ Real.log (n : ℝ) := by
    have h1 : ⌈Real.exp L_req⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp L_req ≤ (n : ℝ) := by
      have := Nat.le_ceil (Real.exp L_req)
      have h3 : (⌈Real.exp L_req⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos L_req) h2
    rwa [Real.log_exp] at h3
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set τ := firstPassageTime (f n) (stripTwos n)
  set τC := collatzFirstPassageTime (f n) n
  set N := stripTwos n
  have hτ_gt : (1 / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) < (τ : ℝ) := by
    have habs := (abs_lt.mp hlw_ok.1).1
    have h1 : 1 / (2 * Real.log (4 / 3 : ℝ)) < (τ : ℝ) / Real.log (n : ℝ) := by
      have h2 : 1 / Real.log (4 / 3 : ℝ) - 1 / (2 * Real.log (4 / 3 : ℝ)) =
          1 / (2 * Real.log (4 / 3 : ℝ)) := by ring
      linarith
    exact (lt_div_iff₀ hlogn_pos).mp h1
  have hτC_gt : (1 / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) < (τC : ℝ) := by
    have habs := (abs_lt.mp hlw_ok.2).1
    have h1 : 1 / (2 * Real.log (4 / 3 : ℝ)) < (τC : ℝ) / Real.log (n : ℝ) := by
      have h2 : 3 / Real.log (4 / 3 : ℝ) - 1 / (2 * Real.log (4 / 3 : ℝ)) =
          5 / (2 * Real.log (4 / 3 : ℝ)) := by ring
      have h3 : (1 / (2 * Real.log (4 / 3 : ℝ))) ≤ 5 / (2 * Real.log (4 / 3 : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    exact (lt_div_iff₀ hlogn_pos).mp h1
  have hτ_big : max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) < (τ : ℝ) := by
    have h1 : (1 / (2 * Real.log (4 / 3 : ℝ))) * L_req ≥
        max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) := by
      dsimp only [L_req]
      have h2 : (1 / (2 * Real.log (4 / 3 : ℝ))) *
          (2 * Real.log (4 / 3 : ℝ) * max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1)) =
          max (L : ℝ) (24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η + 1) := by field_simp [ne_of_gt h43_pos]
      have h3 : 0 ≤ (1 / (2 * Real.log (4 / 3 : ℝ))) * 4 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlogn_ge
      (show (0 : ℝ) ≤ 1 / (2 * Real.log (4 / 3 : ℝ)) by positivity)
    linarith
  have hLτ : L ≤ τ := by
    have h1 : (L : ℝ) < (τ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hτ_big
    exact_mod_cast le_of_lt h1
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτC_pos : (0 : ℝ) < (τC : ℝ) := Nat.cast_pos.mpr (by have := hpar_ok.2.2.2.1; omega)
  have htv_small : 2 * (twoVal n : ℝ) / (τC : ℝ) < min 1 η / 12 := by
    have hmin_pos : 0 < min 1 η := lt_min zero_lt_one hη
    rw [div_lt_div_iff₀ hτC_pos (by norm_num)]
    have h1 : 24 * c_tv = min 1 η * (1 / (2 * Real.log (4 / 3 : ℝ))) := by
      dsimp only [c_tv]; ring
    have h2 : 24 * (twoVal n : ℝ) < 24 * (c_tv * Real.log (n : ℝ)) := by linarith only [htv]
    have h3 : min 1 η * ((1 / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ)) <
        min 1 η * (τC : ℝ) := mul_lt_mul_of_pos_left hτC_gt hmin_pos
    have h4 : 24 * (c_tv * Real.log (n : ℝ)) =
        min 1 η * ((1 / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ)) := by
      rw [← mul_assoc, h1, mul_assoc]
    linarith only [h2, h3, h4]
  have htv_le : twoVal n ≤ τC := by
    have h1 : 2 * (twoVal n : ℝ) / (τC : ℝ) < 1 :=
      lt_of_lt_of_le htv_small (by have := min_le_left (1 : ℝ) η; linarith only [this])
    have h2 : 2 * (twoVal n : ℝ) < 1 * (τC : ℝ) := (div_lt_iff₀ hτC_pos).mp h1
    have h3 : (twoVal n : ℝ) ≤ (τC : ℝ) := by linarith only [h2, Nat.cast_nonneg (α := ℝ) (twoVal n)]
    exact_mod_cast h3
  have hτC_le := collatzFirstPassageTime_le_add_syracuseCollatzSteps hn1 hpar_ok.1
  have hdet := collatz_weyl_det_bound (n := n) (L := L) (K := K) (τ := τ) (τC := τC)
    hb h hn1 hL1 hK1 hLτ hpar_ok.2.2.2.1 htv_le hτC_le hMpos
    (fun j hj => ⟨le_of_lt (lt_firstPassageTime_imp_gt hpar_ok.1 hj),
      syracuseIter_pos_of_stripTwos hn1 j⟩)
  have hratio_le : (τ : ℝ) / (τC : ℝ) ≤ 1 / 2 := by
    have h1 : 3 - δ_par < (τC : ℝ) / (τ : ℝ) := by linarith only [(abs_lt.mp hpar_ok.2.2.2.2.1).1]
    have h2 : (2 : ℝ) < (τC : ℝ) / (τ : ℝ) := by
      have := min_le_left (1 / 2 : ℝ) (η / 24); linarith only [h1, this]
    have h3 : 2 * (τ : ℝ) < (τC : ℝ) := (lt_div_iff₀ hτpos).mp h2
    rw [div_le_div_iff₀ hτC_pos (by norm_num)]
    linarith only [h3]
  have hi1 : 1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ) < 2 * δ_par := by
    linarith only [(abs_lt.mp hpar_ok.2.2.2.2.1).1, (abs_lt.mp hpar_ok.2.2.2.2.2).2]
  have hi2 : ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2 < δ_par :=
    (abs_lt.mp hpar_ok.2.2.2.2.2).2
  have hi3 : ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
      ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K < η / 12 := by
    have h1N : (K + 3) + (K + 1) * L ≤ (K + 3) * (L + 1) := by nlinarith
    have h1 : ((K + 3 : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) * (L : ℝ) ≤
        ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) := by exact_mod_cast h1N
    have hle : ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
        ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K ≤
        ((K + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact lt_of_le_of_lt hle hK_tail
  have hi4 : ∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
      |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| ≤ η / 12 := by
    calc
      _ ≤ ∑ _v ∈ Finset.range K, ((K + 2 : ℕ) : ℝ) * δ_sing := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvK : v < K := Finset.mem_range.mp hv
        have hv_le : ((v + 2 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (show v + 2 ≤ K + 2 by omega)
        exact mul_le_mul hv_le (le_of_lt (hsing v hv)) (abs_nonneg _) (by positivity)
      _ = (K : ℝ) * (((K + 2 : ℕ) : ℝ) * δ_sing) := by simp
      _ = η / 12 := by
        dsimp only [δ_sing]; field_simp [show (K : ℝ) ≠ 0 by positivity,
          show ((K + 2 : ℕ) : ℝ) ≠ 0 by positivity]
  have hi5 : 2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) < η / 12 := by
    have h1 : 24 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / η < (τ : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hτ_big; linarith
    rw [div_lt_iff₀ hη] at h1
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hi6 : 2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
      (3 * f n * Real.log (b : ℝ)) < η / 12 := by
    have h1 : 24 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
        (3 * η * Real.log (b : ℝ)) < f n := by
      have := le_trans (le_max_right _ _) hM_ge; linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hi7 : ∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖ < η / 12 :=
    lt_of_le_of_lt (sum_wordWeight_norm_colBlockAvg_le hb hh hL1 hK1 hK_gap) hcol_sqrt
  have hi8 : (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
      |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| ≤ η / 12 := by
    have hsum : ∑ a : Fin L → Fin K,
        |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a| ≤
        ((K ^ L : ℕ) : ℝ) * δ_cyl := by
      calc
        _ ≤ ∑ _a : Fin L → Fin K, δ_cyl := Finset.sum_le_sum fun a _ => le_of_lt (hcyl a)
        _ = ((K ^ L : ℕ) : ℝ) * δ_cyl := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
    have hsimp : (2 * ((K + 1 : ℕ) : ℝ)) * (((K ^ L : ℕ) : ℝ) * δ_cyl) = η / 12 := by
      dsimp only [δ_cyl]
      field_simp [ne_of_gt hKL_pos, show ((K + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      ring
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) by positivity)
    linarith only [hmul, hsimp]
  have hpar_le : 3 * δ_par ≤ η / 8 := by
    have := min_le_right (1 / 2 : ℝ) (η / 24); linarith only [this]
  have htv_η : 2 * (twoVal n : ℝ) / (τC : ℝ) < η / 12 :=
    lt_of_lt_of_le htv_small (by have := min_le_right (1 : ℝ) η; linarith only [this])
  set E_inner : ℝ :=
      (1 + ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - (τC : ℝ) / (τ : ℝ)) +
      (((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2) +
      ((K + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K +
      (∑ v ∈ Finset.range K, ((v + 2 : ℕ) : ℝ) *
        |(cylCount [v + 1] τ N : ℝ) / (τ : ℝ) - (1 / 2 : ℝ) ^ (v + 1)|) +
      2 * (L : ℝ) * ((K + 1 : ℕ) : ℝ) / (τ : ℝ) +
      2 * Real.pi * |(h : ℝ)| * ((K + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) /
        (3 * f n * Real.log (b : ℝ)) +
      ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (1 / 2 : ℝ) ^ K +
      (∑ a : Fin L → Fin K, wordWeight a * ‖colBlockAvg b h L K a‖) +
      (2 * ((K + 1 : ℕ) : ℝ)) * ∑ a : Fin L → Fin K,
        |(cylCount (wordToList a) τ N : ℝ) / (τ : ℝ) - wordWeight a|
  have hinner_lt : E_inner < η := by
    dsimp only [E_inner]
    linarith only [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hpar_le, hη]
  have hprod_lt : ((τ : ℝ) / (τC : ℝ)) * E_inner < η / 2 := by
    have hpos_r : 0 ≤ (τ : ℝ) / (τC : ℝ) := by positivity
    by_cases hneg : E_inner ≤ 0
    · have hmul0 := mul_nonpos_of_nonneg_of_nonpos hpos_r hneg
      linarith only [hmul0, hη]
    · push Not at hneg
      have h1 : ((τ : ℝ) / (τC : ℝ)) * E_inner ≤ (1 / 2 : ℝ) * E_inner :=
        mul_le_mul_of_nonneg_right hratio_le (le_of_lt hneg)
      linarith only [h1, hinner_lt]
  have hdet' : ‖(((1 / (τC : ℝ) : ℝ) : ℂ) *
      ∑ t ∈ Finset.range τC, eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ ≤
      2 * (twoVal n : ℝ) / (τC : ℝ) + ((τ : ℝ) / (τC : ℝ)) * E_inner := hdet
  exact ⟨hpar_ok.2.1, hpar_ok.2.2.2.1, by linarith only [hdet', htv_η, hprod_lt, hη]⟩

/-- Arithmetic-progression lift of Syracuse individual-orbit Weyl equidistribution (`∀ a ≥ 1, r`). -/
theorem syracuse_weyl_ap_natDensityOne {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {η : ℝ} (hη : 0 < η) {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f (a * n + r)) (stripTwos (a * n + r)) ∧
      1 ≤ firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)) ∧
      ‖(((1 / (firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)) : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (firstPassageTime (f (a * n + r)) (stripTwos (a * n + r))),
          eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos (a * n + r)) : ℝ)))‖ < η) :=
  hasNatDensityOne_ap_of_hasNatDensityOne (syracuse_weyl_natDensityOne hb hh hf hf_sub hη) ha r

/-- Arithmetic-progression lift of Full-Collatz individual-orbit Weyl equidistribution (`∀ a ≥ 1, r`). -/
theorem collatz_weyl_ap_natDensityOne {b : ℕ} (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {η : ℝ} (hη : 0 < η) {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f (a * n + r)) (a * n + r) ∧
      1 ≤ collatzFirstPassageTime (f (a * n + r)) (a * n + r) ∧
      ‖(((1 / (collatzFirstPassageTime (f (a * n + r)) (a * n + r) : ℝ) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (collatzFirstPassageTime (f (a * n + r)) (a * n + r)),
          eUnit ((h : ℝ) * logBase b (collatzIter t (a * n + r) : ℝ)))‖ < η) :=
  hasNatDensityOne_ap_of_hasNatDensityOne (collatz_weyl_natDensityOne hb hh hf hf_sub hη) ha r

end IndividualOrbitWeyl

/-!
## 5. Elementary Discrete-Fejér Trigonometric-Polynomial Envelope

Using pure finite sums (zero integration), we construct explicit upper and lower
trigonometric-polynomial envelopes for every half-open interval `[α, β) ⊆ [0, 1]` by
convolving the discrete Fejér kernel over a uniform `M`-point grid on `ℝ / ℤ`.
-/

section DiscreteFejerEnvelope

/-- Elementary Fejér kernel `K_N(x) = (1 / N) * ‖∑_{k < N} e(k x)‖² ≥ 0`. -/
noncomputable def fejerKernel (N : ℕ) (x : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range N, eUnit ((k : ℝ) * x)‖ ^ 2

theorem fejerKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ fejerKernel N x := by
  unfold fejerKernel
  positivity

/-- Exact finite trigonometric-polynomial expansion of `fejerKernel N x`:
`K_N(x) = ∑_{|h| < N} (1 - |h| / N) * e(h x)`. -/
theorem fejerKernel_eq_trigSum {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ((fejerKernel N x : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * eUnit ((h : ℝ) * x) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  set S : ℂ := ∑ k ∈ Finset.range N, eUnit ((k : ℝ) * x)
  have hnorm_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hstarS : star S = ∑ j ∈ Finset.range N, eUnit (-((j : ℝ) * x)) := by
    dsimp only [S]
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => star_eUnit _
  have hprod : S * star S =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        eUnit ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    rw [hstarS]
    dsimp only [S]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← eUnit_add]
    congr 1
    push_cast
    ring
  have hfib : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        eUnit ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
          eUnit ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have h1' : p.1 < N := Finset.mem_range.mp h1
    have h2' : p.2 < N := Finset.mem_range.mp h2
    rw [Finset.mem_Ioo]
    omega
  unfold fejerKernel
  push_cast
  rw [show (∑ k ∈ Finset.range N, eUnit ((k : ℝ) * x)) = S from rfl]
  have hsqC : (‖S‖ : ℂ) ^ 2 = S * star S := by
    simpa [Complex.ofReal_pow] using hnorm_sq
  rw [hsqC, hprod, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh_bounds : -(N : ℤ) < h ∧ h < (N : ℤ) := Finset.mem_Ioo.mp hh
  have hnatAbs_lt : h.natAbs < N := by omega
  set F := (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)
  have hF_sum : ∑ p ∈ F, eUnit ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
      (F.card : ℂ) * eUnit ((h : ℝ) * x) := by
    have hconst : ∑ p ∈ F, eUnit ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
        ∑ _p ∈ F, eUnit ((h : ℝ) * x) :=
      Finset.sum_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hF_card : F.card = N - h.natAbs := by
    rcases le_or_gt 0 h with hge | hlt
    · have hh_eq : h = (h.natAbs : ℤ) := by omega
      have hbij : F.card = (Finset.range (N - h.natAbs)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hpD⟩
          rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
          have h1 : p.1 < N := Finset.mem_range.mp hp1
          have h2 : p.2 < N := Finset.mem_range.mp hp2
          rw [Finset.mem_range]
          omega
        · intro p hp q hq hpq
          have hpD := (Finset.mem_filter.mp hp).2
          have hqD := (Finset.mem_filter.mp hq).2
          exact Prod.ext (by omega) hpq
        · intro j hj
          have hj' : j < N - h.natAbs := Finset.mem_range.mp hj
          refine ⟨(j + h.natAbs, j), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hbij, Finset.card_range]
    · have hh_eq : h = -(h.natAbs : ℤ) := by omega
      have hbij : F.card = (Finset.range (N - h.natAbs)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hpD⟩
          rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
          have h1 : p.1 < N := Finset.mem_range.mp hp1
          have h2 : p.2 < N := Finset.mem_range.mp hp2
          rw [Finset.mem_range]
          omega
        · intro p hp q hq hpq
          have hpD := (Finset.mem_filter.mp hp).2
          have hqD := (Finset.mem_filter.mp hq).2
          exact Prod.ext hpq (by omega)
        · intro k hk
          have hk' : k < N - h.natAbs := Finset.mem_range.mp hk
          refine ⟨(k, k + h.natAbs), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hbij, Finset.card_range]
  have habs_h : (h.natAbs : ℝ) = |(h : ℝ)| := by
    cases h with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    | negSucc n =>
      simp only [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg]
      rw [abs_of_nonneg (by positivity)]
  have hcoefR : (1 / (N : ℝ)) * ((N - h.natAbs : ℕ) : ℝ) = 1 - |(h : ℝ)| / (N : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hnatAbs_lt), habs_h]
    field_simp [hNne]
  rw [hF_sum, hF_card, ← mul_assoc]
  congr 1
  have h1 : (((1 / (N : ℝ)) * ((N - h.natAbs : ℕ) : ℝ) : ℝ) : ℂ) =
      (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) := congrArg (fun r : ℝ => (r : ℂ)) hcoefR
  simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast] using h1

/-- **Exact Discrete Grid Normalization (Zero Integration)**: for every `1 ≤ N ≤ M` and
every `x : ℝ`, averaging `fejerKernel N` over the uniform `M`-point grid equals `1` identically. -/
theorem fejerKernel_grid_avg_eq_one {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (x : ℝ) :
    (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, fejerKernel N (x - (m : ℝ) / (M : ℝ)) = 1 := by
  have hM1 : 1 ≤ M := le_trans hN hNM
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  apply Complex.ofReal_injective
  push_cast
  have hrew : ∑ m ∈ Finset.range M, ((fejerKernel N (x - (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) =
      ∑ m ∈ Finset.range M, ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * eUnit ((h : ℝ) * (x - (m : ℝ) / (M : ℝ))) :=
    Finset.sum_congr rfl fun m _ => fejerKernel_eq_trigSum hN _
  rw [hrew, Finset.sum_comm]
  have hsingle : ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
      ∑ m ∈ Finset.range M,
        (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * eUnit ((h : ℝ) * (x - (m : ℝ) / (M : ℝ))) =
      (M : ℂ) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [eUnit_zero]
    · intro h hh hne0
      have hh_bounds : -(N : ℤ) < h ∧ h < (N : ℤ) := Finset.mem_Ioo.mp hh
      have hfactor : ∑ m ∈ Finset.range M,
          (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * eUnit ((h : ℝ) * (x - (m : ℝ) / (M : ℝ))) =
          (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * eUnit ((h : ℝ) * x) *
            ∑ m ∈ Finset.range M, (eUnit (-(h : ℝ) / (M : ℝ))) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc, ← eUnit_nat_mul, ← eUnit_add]
        congr 2
        ring
      rw [hfactor]
      set r : ℂ := eUnit (-(h : ℝ) / (M : ℝ))
      have hr_ne : r ≠ 1 := by
        intro hr1
        rcases (eUnit_eq_one_iff _).mp hr1 with ⟨k, hk⟩
        have hkm : -(h : ℝ) = (k : ℝ) * (M : ℝ) := by
          have := congrArg (fun t : ℝ => t * (M : ℝ)) hk
          simpa [div_mul_cancel₀ _ hMne] using this
        have hkmZ : -h = k * (M : ℤ) := by exact_mod_cast hkm
        have habs : h.natAbs = k.natAbs * M := by
          have h1 : (-h).natAbs = (k * (M : ℤ)).natAbs := congrArg Int.natAbs hkmZ
          simpa [Int.natAbs_neg, Int.natAbs_mul] using h1
        have hltM : h.natAbs < M := by omega
        have hpos : 0 < h.natAbs := by omega
        have hk0 : k.natAbs = 0 := by nlinarith
        rw [hk0, zero_mul] at habs
        omega
      have hrM : r ^ M = 1 := by
        dsimp only [r]
        rw [← eUnit_nat_mul]
        have heq : (M : ℝ) * (-(h : ℝ) / (M : ℝ)) = ((-h : ℤ) : ℝ) := by
          push_cast; field_simp [hMne]
        rw [heq]
        exact eUnit_int (-h)
      rw [geom_sum_eq hr_ne M, hrM, sub_self, zero_div, mul_zero]
    · intro h0not
      exfalso
      apply h0not
      rw [Finset.mem_Ioo]
      omega
  rw [hsingle]
  have hMneC : (M : ℂ) ≠ 0 := by exact_mod_cast hMne
  field_simp [hMneC]

/-- Pointwise tail bound for the Fejér kernel away from `ℤ`: if `η ≤ Int.fract t ≤ 1 - η`,
then `fejerKernel N t ≤ 1 / (4 * N * η²)`. -/
theorem fejerKernel_le_of_fract_bounds {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) {t : ℝ}
    (hlo : η ≤ Int.fract t) (hhi : Int.fract t ≤ 1 - η) :
    fejerKernel N t ≤ 1 / (4 * (N : ℝ) * η ^ 2) := by
  set u : ℝ := Int.fract t
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  have hsin_ge : 2 * η ≤ |Real.sin (Real.pi * u)| := by
    by_cases hhalf : u ≤ 1 / 2
    · have h1 := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * u) = 2 * u := by
        field_simp [ne_of_gt Real.pi_pos]
      rw [h2] at h1
      exact le_trans (by linarith) (le_trans h1 (le_abs_self _))
    · push Not at hhalf
      set v : ℝ := 1 - u
      have hv_lo : η ≤ v := by dsimp only [v]; linarith
      have hv_hi : v ≤ 1 / 2 := by dsimp only [v]; linarith
      have h1 := Real.mul_le_sin (x := Real.pi * v) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * v) = 2 * v := by
        field_simp [ne_of_gt Real.pi_pos]
      rw [h2] at h1
      have hsin_eq : Real.sin (Real.pi * u) = Real.sin (Real.pi * v) := by
        have : Real.pi * u = Real.pi - Real.pi * v := by dsimp only [v]; ring
        rw [this, Real.sin_pi_sub]
      rw [hsin_eq]
      exact le_trans (by linarith) (le_trans h1 (le_abs_self _))
  have hnorm_ge : 4 * η ≤ ‖1 - eUnit t‖ := by
    rw [norm_sub_rev, ← eUnit_fract t, norm_eUnit_sub_one_eq]
    dsimp only [u] at hsin_ge
    linarith
  have hne1 : eUnit t ≠ 1 := by
    intro h1
    rw [h1, sub_self, norm_zero] at hnorm_ge
    linarith
  have hsum_eq : ∑ k ∈ Finset.range N, eUnit ((k : ℝ) * t) =
      ∑ k ∈ Finset.range N, (eUnit t) ^ k :=
    Finset.sum_congr rfl fun k _ => eUnit_nat_mul k t
  have hsum_le : ‖∑ k ∈ Finset.range N, eUnit ((k : ℝ) * t)‖ ≤ 1 / (2 * η) := by
    rw [hsum_eq]
    have hg := norm_geom_sum_le (r := eUnit t) (le_of_eq (eUnit_norm t)) hne1 N
    have hdiv : 2 / ‖1 - eUnit t‖ ≤ 2 / (4 * η) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_ge
    have hsimp : 2 / (4 * η) = 1 / (2 * η) := by field_simp [ne_of_gt hη]; ring
    linarith
  unfold fejerKernel
  have hsq : ‖∑ k ∈ Finset.range N, eUnit ((k : ℝ) * t)‖ ^ 2 ≤ (1 / (2 * η)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  calc
    (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range N, eUnit ((k : ℝ) * t)‖ ^ 2
        ≤ (1 / (N : ℝ)) * (1 / (2 * η)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (N : ℝ) * η ^ 2) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hη]; ring

/-- Elementary grid-point counting bound on a closed subinterval `[a, b]`. -/
private theorem card_grid_Icc_le {M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (hab : a ≤ b) :
    (((Finset.range M).filter
      (fun m : ℕ => a ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ b)).card : ℝ) ≤
      (b - a) * (M : ℝ) + 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set S := (Finset.range M).filter
    (fun m : ℕ => a ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ b)
  by_cases hne : S.Nonempty
  · set m₁ : ℕ := S.min' hne
    set m₂ : ℕ := S.max' hne
    have hm₁ : m₁ ∈ S := Finset.min'_mem S hne
    have hm₂ : m₂ ∈ S := Finset.max'_mem S hne
    have h12 : m₁ ≤ m₂ := Finset.min'_le S m₂ hm₂
    have hsub : S ⊆ Finset.Icc m₁ m₂ := fun m hm =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
    have hcardN : S.card ≤ m₂ - m₁ + 1 := by
      calc
        S.card ≤ (Finset.Icc m₁ m₂).card := Finset.card_le_card hsub
        _ = m₂ + 1 - m₁ := Nat.card_Icc m₁ m₂
        _ = m₂ - m₁ + 1 := by omega
    have hcardR : (S.card : ℝ) ≤ ((m₂ : ℝ) - (m₁ : ℝ)) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((m₂ - m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcardN
      rw [Nat.cast_add, Nat.cast_sub h12, Nat.cast_one] at h1
      exact h1
    have ha_le : a * (M : ℝ) ≤ (m₁ : ℝ) := (le_div_iff₀ hMpos).mp (Finset.mem_filter.mp hm₁).2.1
    have hb_ge : (m₂ : ℝ) ≤ b * (M : ℝ) := (div_le_iff₀ hMpos).mp (Finset.mem_filter.mp hm₂).2.2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    nlinarith

/-- One-sided upper trigonometric-polynomial envelope for `1_{[α, β)} ∘ Int.fract`. -/
private theorem exists_trigPoly_upper_approx {α β δ : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : ℤ → ℂ), 1 ≤ N ∧
      (∀ x : ℝ, 0 ≤ (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), c h * eUnit ((h : ℝ) * x)).re) ∧
      (∀ x : ℝ, α ≤ Int.fract x → Int.fract x < β →
        1 ≤ (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), c h * eUnit ((h : ℝ) * x)).re) ∧
      (c 0).re < β - α + δ := by
  by_cases hwide : 1 < β - α + δ
  · refine ⟨1, fun h => if h = 0 then (1 : ℂ) else 0, le_refl 1, ?_, ?_, ?_⟩
    · intro x
      have hsum : ∑ h ∈ Finset.Ioo (-(1 : ℤ)) (1 : ℤ),
          (if h = 0 then (1 : ℂ) else 0) * eUnit ((h : ℝ) * x) = 1 := by
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp [eUnit_zero]
        · intro h _ hne; simp [hne]
        · intro h0; exfalso; apply h0; rw [Finset.mem_Ioo]; omega
      dsimp only
      rw [Nat.cast_one, hsum]; norm_num
    · intro x _ _
      have hsum : ∑ h ∈ Finset.Ioo (-(1 : ℤ)) (1 : ℤ),
          (if h = 0 then (1 : ℂ) else 0) * eUnit ((h : ℝ) * x) = 1 := by
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp [eUnit_zero]
        · intro h _ hne; simp [hne]
        · intro h0; exfalso; apply h0; rw [Finset.mem_Ioo]; omega
      dsimp only
      rw [Nat.cast_one, hsum]; norm_num
    · simpa using hwide
  · push Not at hwide
    set η : ℝ := min (δ / 16) (1 / 6)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_le16 : η ≤ δ / 16 := min_le_left _ _
    have hη_le6 : η ≤ 1 / 6 := min_le_right _ _
    have h1mη_pos : 0 < 1 - η := by linarith
    have hnarrow : β - α + 2 * η < 1 := by linarith
    set N : ℕ := max 1 (⌈1 / (4 * η ^ 3)⌉₊ + 1)
    set M : ℕ := max N (⌈2 / η⌉₊ + 1)
    have hN1 : 1 ≤ N := le_max_left _ _
    have hNM : N ≤ M := le_max_left _ _
    have hM1 : 1 ≤ M := le_trans hN1 hNM
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have htail_le : 1 / (4 * (N : ℝ) * η ^ 2) ≤ η := by
      have hNge : 1 / (4 * η ^ 3) ≤ (N : ℝ) := by
        have h1 : ⌈1 / (4 * η ^ 3)⌉₊ ≤ N := le_trans (Nat.le_succ _) (le_max_right _ _)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * η ^ 3)).mp hNge
      nlinarith [show 4 * (N : ℝ) * η ^ 2 * η = (N : ℝ) * (4 * η ^ 3) by ring]
    have h2M_lt : 2 / (M : ℝ) < η := by
      have hMgt : 2 / η < (M : ℝ) := by
        have h1 : ⌈2 / η⌉₊ + 1 ≤ M := le_max_right _ _
        have h2 : 2 / η ≤ (⌈2 / η⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈2 / η⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
        linarith
      exact (div_lt_iff₀ hMpos).mpr (by rwa [div_lt_iff₀ hη_pos, mul_comm] at hMgt)
    set S : Finset ℕ := (Finset.range M).filter (fun m : ℕ =>
      (α - η ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η) ∨
      (α - η + 1 ≤ (m : ℝ) / (M : ℝ)) ∨
      ((m : ℝ) / (M : ℝ) ≤ β + η - 1))
    set c : ℤ → ℂ := fun h =>
      (((1 - |(h : ℝ)| / (N : ℝ)) / ((1 - η) * (M : ℝ)) : ℝ) : ℂ) *
        ∑ m ∈ S, eUnit (-(h : ℝ) * ((m : ℝ) / (M : ℝ)))
    have hval : ∀ x : ℝ,
        ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), c h * eUnit ((h : ℝ) * x) =
        (((1 / (1 - η)) * ((1 / (M : ℝ)) *
          ∑ m ∈ S, fejerKernel N (x - (m : ℝ) / (M : ℝ))) : ℝ) : ℂ) := by
      intro x
      have hrhs : (((1 / (1 - η)) * ((1 / (M : ℝ)) *
            ∑ m ∈ S, fejerKernel N (x - (m : ℝ) / (M : ℝ))) : ℝ) : ℂ) =
          (((1 / ((1 - η) * (M : ℝ))) : ℝ) : ℂ) *
            ∑ m ∈ S, ((fejerKernel N (x - (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) := by
        rw [← mul_assoc, one_div_mul_one_div, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [hrhs]
      have hexp : ∑ m ∈ S, ((fejerKernel N (x - (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) =
          ∑ m ∈ S, ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * eUnit ((h : ℝ) * (x - (m : ℝ) / (M : ℝ))) :=
        Finset.sum_congr rfl fun m _ => fejerKernel_eq_trigSum hN1 _
      rw [hexp, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [c]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (h : ℝ) * (x - (m : ℝ) / (M : ℝ)) =
          -(h : ℝ) * ((m : ℝ) / (M : ℝ)) + (h : ℝ) * x := by ring
      rw [harg, eUnit_add]
      push_cast
      ring
    refine ⟨N, c, hN1, ?_, ?_, ?_⟩
    · intro x
      rw [hval x, Complex.ofReal_re]
      have hsum_nn : 0 ≤ ∑ m ∈ S, fejerKernel N (x - (m : ℝ) / (M : ℝ)) :=
        Finset.sum_nonneg fun m _ => fejerKernel_nonneg N _
      positivity
    · intro x hxlo hxhi
      rw [hval x, Complex.ofReal_re]
      set u : ℝ := Int.fract x
      have hS_sub : S ⊆ Finset.range M := Finset.filter_subset _ _
      have hsplit : ∑ m ∈ Finset.range M, fejerKernel N (x - (m : ℝ) / (M : ℝ)) =
          (∑ m ∈ S, fejerKernel N (x - (m : ℝ) / (M : ℝ))) +
          (∑ m ∈ (Finset.range M) \ S, fejerKernel N (x - (m : ℝ) / (M : ℝ))) :=
        (Finset.sum_sdiff hS_sub).symm.trans (add_comm _ _)
      have hcomp_le : ∑ m ∈ (Finset.range M) \ S, fejerKernel N (x - (m : ℝ) / (M : ℝ)) ≤
          (M : ℝ) * η := by
        calc
          _ ≤ ∑ _m ∈ (Finset.range M) \ S, η := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_sdiff.mp hm with ⟨hmR, hmS⟩
            have hnot : ¬ ((α - η ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η) ∨
                (α - η + 1 ≤ (m : ℝ) / (M : ℝ)) ∨
                ((m : ℝ) / (M : ℝ) ≤ β + η - 1)) := fun h =>
              hmS (Finset.mem_filter.mpr ⟨hmR, h⟩)
            push Not at hnot
            set t : ℝ := (m : ℝ) / (M : ℝ)
            have hfract_eq : Int.fract (x - t) = Int.fract (u - t) := by
              have h1 : x - t = (u - t) + ((⌊x⌋ : ℤ) : ℝ) := by
                dsimp only [u, Int.fract]; ring
              rw [h1, Int.fract_add_intCast]
            have hbounds : η ≤ Int.fract (x - t) ∧ Int.fract (x - t) ≤ 1 - η := by
              rw [hfract_eq]
              by_cases hlt : t < α - η
              · have hd_lo : η < u - t := by linarith
                have hd_hi : u - t < 1 - η := by linarith [hnot.2.2]
                rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
                exact ⟨le_of_lt hd_lo, le_of_lt hd_hi⟩
              · push Not at hlt
                have hgt : β + η < t := hnot.1 hlt
                have hd_lo : η < (u - t) + 1 := by linarith [hnot.2.1]
                have hd_hi : (u - t) + 1 < 1 - η := by linarith
                have hshift : Int.fract (u - t) = Int.fract ((u - t) + ((1 : ℤ) : ℝ)) :=
                  (Int.fract_add_intCast (u - t) 1).symm
                rw [hshift, Int.cast_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
                exact ⟨le_of_lt hd_lo, le_of_lt hd_hi⟩
            exact le_trans (fejerKernel_le_of_fract_bounds hN1 hη_pos hbounds.1 hbounds.2) htail_le
          _ = (((Finset.range M) \ S).card : ℝ) * η := by simp
          _ ≤ (M : ℝ) * η := by
            have hc : (((Finset.range M) \ S).card : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset)
                (by rw [Finset.card_range])
            exact mul_le_mul_of_nonneg_right hc (le_of_lt hη_pos)
      have hgrid := fejerKernel_grid_avg_eq_one hN1 hNM x
      have havg_ge : 1 - η ≤ (1 / (M : ℝ)) * ∑ m ∈ S, fejerKernel N (x - (m : ℝ) / (M : ℝ)) := by
        have hcomp_avg : (1 / (M : ℝ)) *
            ∑ m ∈ (Finset.range M) \ S, fejerKernel N (x - (m : ℝ) / (M : ℝ)) ≤ η := by
          have := mul_le_mul_of_nonneg_left hcomp_le (show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity)
          have hsimp : (1 / (M : ℝ)) * ((M : ℝ) * η) = η := by field_simp [ne_of_gt hMpos]
          linarith
        rw [hsplit, mul_add] at hgrid
        linarith
      have hmul := mul_le_mul_of_nonneg_left havg_ge (show (0 : ℝ) ≤ 1 / (1 - η) by positivity)
      have h1 : (1 / (1 - η)) * (1 - η) = 1 := by field_simp [ne_of_gt h1mη_pos]
      linarith
    · have hc0 : (c 0).re = (S.card : ℝ) / ((1 - η) * (M : ℝ)) := by
        dsimp only [c]
        simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, neg_zero, zero_mul, eUnit_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [show ((S.card : ℕ) : ℂ) = (((S.card : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [hc0]
      have hScard : (S.card : ℝ) ≤ (β - α + 2 * η) * (M : ℝ) + 2 := by
        by_cases hcase1 : α - η < 0
        · have hsub : S ⊆
              (Finset.range M).filter (fun m : ℕ => (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η) ∪
              (Finset.range M).filter (fun m : ℕ => α - η + 1 ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ 1) := by
            intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hmR, hmP⟩
            have hmM : (m : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast Finset.mem_range.mp hmR)
            have hm0 : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := by positivity
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases hmP with ⟨_, hhi⟩ | hhi | hlo
            · exact Or.inl ⟨hmR, hm0, hhi⟩
            · exact Or.inr ⟨hmR, hhi, le_of_lt hmM⟩
            · exfalso; linarith
          have h1 := card_grid_Icc_le hM1 (a := 0) (b := β + η) (by linarith)
          have h2 := card_grid_Icc_le hM1 (a := α - η + 1) (b := 1) (by linarith)
          have hle : (S.card : ℝ) ≤
              (((Finset.range M).filter (fun m : ℕ => (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η)).card : ℝ) +
              (((Finset.range M).filter (fun m : ℕ => α - η + 1 ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ 1)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          linarith
        · push Not at hcase1
          by_cases hcase2 : 1 ≤ β + η
          · have hsub : S ⊆
                (Finset.range M).filter (fun m : ℕ => α - η ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ 1) ∪
                (Finset.range M).filter (fun m : ℕ => (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η - 1) := by
              intro m hm
              rcases Finset.mem_filter.mp hm with ⟨hmR, hmP⟩
              have hmM : (m : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast Finset.mem_range.mp hmR)
              have hm0 : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := by positivity
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              rcases hmP with ⟨hlo, _⟩ | hhi | hlo
              · exact Or.inl ⟨hmR, hlo, le_of_lt hmM⟩
              · exfalso; linarith
              · exact Or.inr ⟨hmR, hm0, hlo⟩
            have h1 := card_grid_Icc_le hM1 (a := α - η) (b := 1) (by linarith)
            have h2 := card_grid_Icc_le hM1 (a := 0) (b := β + η - 1) (by linarith)
            have hle : (S.card : ℝ) ≤
                (((Finset.range M).filter (fun m : ℕ => α - η ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ 1)).card : ℝ) +
                (((Finset.range M).filter (fun m : ℕ => (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η - 1)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            linarith
          · push Not at hcase2
            have hsub : S ⊆
                (Finset.range M).filter (fun m : ℕ => α - η ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η) := by
              intro m hm
              rcases Finset.mem_filter.mp hm with ⟨hmR, hmP⟩
              have hmM : (m : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast Finset.mem_range.mp hmR)
              have hm0 : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := by positivity
              rw [Finset.mem_filter]
              rcases hmP with hmid | hhi | hlo
              · exact ⟨hmR, hmid⟩
              · exfalso; linarith
              · exfalso; linarith
            have h1 := card_grid_Icc_le hM1 (a := α - η) (b := β + η) (by linarith)
            have hle : (S.card : ℝ) ≤
                (((Finset.range M).filter (fun m : ℕ => α - η ≤ (m : ℝ) / (M : ℝ) ∧ (m : ℝ) / (M : ℝ) ≤ β + η)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2_lt : (2 : ℝ) < η * (M : ℝ) := (div_lt_iff₀ hMpos).mp h2M_lt
      have hScard_lt : (S.card : ℝ) < (β - α + 3 * η) * (M : ℝ) := by nlinarith
      have hba_le1 : β - α ≤ 1 := by linarith
      have hstep : β - α + 3 * η ≤ (β - α + δ) * (1 - η) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hMpos)
      linarith

/-- **Two-Sided Elementary Trigonometric-Polynomial Envelope**: for every half-open interval
`[α, β) ⊆ [0, 1]` and `δ > 0`, there exist `N ≥ 1` and coefficients `cPos, cNeg : ℤ → ℂ`
such that `T_-(x) ≤ 1_{[α, β)}(Int.fract x) ≤ T_+(x)` for all `x : ℝ`, while
`β - α - δ < (cNeg 0).re` and `(cPos 0).re < β - α + δ`. -/
theorem exists_trigPoly_interval_approx {α β δ : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (cPos cNeg : ℤ → ℂ), 1 ≤ N ∧
      (∀ x : ℝ, (if α ≤ Int.fract x ∧ Int.fract x < β then (1 : ℝ) else 0) ≤
        (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cPos h * eUnit ((h : ℝ) * x)).re) ∧
      (∀ x : ℝ, (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cNeg h * eUnit ((h : ℝ) * x)).re ≤
        (if α ≤ Int.fract x ∧ Int.fract x < β then (1 : ℝ) else 0)) ∧
      (cPos 0).re < β - α + δ ∧ β - α - δ < (cNeg 0).re := by
  obtain ⟨Np, cp, hNp1, hcp_nn, hcp_ge1, hcp0⟩ := exists_trigPoly_upper_approx hα0 hαβ hβ1 hδ
  have h1_exists : ∃ (N1 : ℕ) (c1 : ℤ → ℂ), 1 ≤ N1 ∧
      (∀ x : ℝ, 0 ≤ (∑ h ∈ Finset.Ioo (-(N1 : ℤ)) (N1 : ℤ), c1 h * eUnit ((h : ℝ) * x)).re) ∧
      (∀ x : ℝ, Int.fract x < α →
        1 ≤ (∑ h ∈ Finset.Ioo (-(N1 : ℤ)) (N1 : ℤ), c1 h * eUnit ((h : ℝ) * x)).re) ∧
      (c1 0).re < α + δ / 2 := by
    by_cases hαpos : 0 < α
    · obtain ⟨N1, c1, hN1, hnn, hge, hc0⟩ :=
        exists_trigPoly_upper_approx (le_refl 0) hαpos (le_trans (le_of_lt hαβ) hβ1) (half_pos hδ)
      exact ⟨N1, c1, hN1, hnn, fun x hx => hge x (Int.fract_nonneg x) hx, by simpa using hc0⟩
    · have hαeq : α = 0 := le_antisymm (not_lt.mp hαpos) hα0
      refine ⟨1, fun _ => 0, le_refl 1, fun _ => by simp, ?_, ?_⟩
      · intro x hx; exfalso; linarith [Int.fract_nonneg x]
      · simp [hαeq]; linarith
  have h2_exists : ∃ (N2 : ℕ) (c2 : ℤ → ℂ), 1 ≤ N2 ∧
      (∀ x : ℝ, 0 ≤ (∑ h ∈ Finset.Ioo (-(N2 : ℤ)) (N2 : ℤ), c2 h * eUnit ((h : ℝ) * x)).re) ∧
      (∀ x : ℝ, β ≤ Int.fract x →
        1 ≤ (∑ h ∈ Finset.Ioo (-(N2 : ℤ)) (N2 : ℤ), c2 h * eUnit ((h : ℝ) * x)).re) ∧
      (c2 0).re < 1 - β + δ / 2 := by
    by_cases hβlt : β < 1
    · obtain ⟨N2, c2, hN2, hnn, hge, hc0⟩ :=
        exists_trigPoly_upper_approx (le_trans hα0 (le_of_lt hαβ)) hβlt (le_refl 1) (half_pos hδ)
      exact ⟨N2, c2, hN2, hnn, fun x hx => hge x hx (Int.fract_lt_one x), hc0⟩
    · have hβeq : β = 1 := le_antisymm hβ1 (not_lt.mp hβlt)
      refine ⟨1, fun _ => 0, le_refl 1, fun _ => by simp, ?_, ?_⟩
      · intro x hx; exfalso; linarith [Int.fract_lt_one x]
      · simp [hβeq]; linarith
  obtain ⟨N1, c1, hN1, hc1_nn, hc1_ge1, hc1_0⟩ := h1_exists
  obtain ⟨N2, c2, hN2, hc2_nn, hc2_ge1, hc2_0⟩ := h2_exists
  set N : ℕ := max Np (max N1 N2)
  have hN_ge_p : Np ≤ N := le_max_left _ _
  have hN_ge_1 : N1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_ge_2 : N2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN1_le : 1 ≤ N := le_trans hNp1 hN_ge_p
  set cPos : ℤ → ℂ := fun h => if h ∈ Finset.Ioo (-(Np : ℤ)) (Np : ℤ) then cp h else 0
  set c1' : ℤ → ℂ := fun h => if h ∈ Finset.Ioo (-(N1 : ℤ)) (N1 : ℤ) then c1 h else 0
  set c2' : ℤ → ℂ := fun h => if h ∈ Finset.Ioo (-(N2 : ℤ)) (N2 : ℤ) then c2 h else 0
  set cNeg : ℤ → ℂ := fun h => (if h = 0 then (1 : ℂ) else 0) - c1' h - c2' h
  have hpad : ∀ {M : ℕ} (hMN : M ≤ N) (f : ℤ → ℂ) (x : ℝ),
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (if h ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) then f h else 0) * eUnit ((h : ℝ) * x) =
      ∑ h ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ), f h * eUnit ((h : ℝ) * x) := by
    intro M hMN f x
    have hsub : Finset.Ioo (-(M : ℤ)) (M : ℤ) ⊆ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
      intro h hh; rw [Finset.mem_Ioo] at hh ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun h hh => by simp only [hh, ↓reduceIte]
    · intro h _ hnot; simp only [hnot, ↓reduceIte, zero_mul]
  have h0_mem : ∀ {M : ℕ}, 1 ≤ M → (0 : ℤ) ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) := fun hM => by
    rw [Finset.mem_Ioo]; omega
  refine ⟨N, cPos, cNeg, hN1_le, ?_, ?_, ?_, ?_⟩
  · intro x
    have heq : ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cPos h * eUnit ((h : ℝ) * x) =
        ∑ h ∈ Finset.Ioo (-(Np : ℤ)) (Np : ℤ), cp h * eUnit ((h : ℝ) * x) := hpad hN_ge_p cp x
    rw [heq]
    by_cases hmem : α ≤ Int.fract x ∧ Int.fract x < β
    · simp only [hmem, and_self, ↓reduceIte]; exact hcp_ge1 x hmem.1 hmem.2
    · simp only [hmem, ↓reduceIte]; exact hcp_nn x
  · intro x
    have hsplit : ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cNeg h * eUnit ((h : ℝ) * x) =
        (1 : ℂ) -
        (∑ h ∈ Finset.Ioo (-(N1 : ℤ)) (N1 : ℤ), c1 h * eUnit ((h : ℝ) * x)) -
        (∑ h ∈ Finset.Ioo (-(N2 : ℤ)) (N2 : ℤ), c2 h * eUnit ((h : ℝ) * x)) := by
      have hsub_sum : ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cNeg h * eUnit ((h : ℝ) * x) =
          (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (if h = 0 then (1 : ℂ) else 0) * eUnit ((h : ℝ) * x)) -
          (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), c1' h * eUnit ((h : ℝ) * x)) -
          (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), c2' h * eUnit ((h : ℝ) * x)) := by
        simp only [cNeg, sub_mul, Finset.sum_sub_distrib]
      have h1sum : ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (if h = 0 then (1 : ℂ) else 0) * eUnit ((h : ℝ) * x) = 1 := by
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp [eUnit_zero]
        · intro h _ hne; simp [hne]
        · intro hnot; exact absurd (h0_mem hN1_le) hnot
      rw [hsub_sum, h1sum, hpad hN_ge_1 c1 x, hpad hN_ge_2 c2 x]
    rw [hsplit, Complex.sub_re, Complex.sub_re, Complex.one_re]
    have hnn1 := hc1_nn x
    have hnn2 := hc2_nn x
    by_cases hmem : α ≤ Int.fract x ∧ Int.fract x < β
    · simp only [hmem, and_self, ↓reduceIte]; linarith
    · simp only [hmem, ↓reduceIte]
      by_cases hlt : Int.fract x < α
      · linarith [hc1_ge1 x hlt]
      · have hge : β ≤ Int.fract x := by
          by_contra hlt2; push Not at hlt hlt2; exact hmem ⟨hlt, hlt2⟩
        linarith [hc2_ge1 x hge]
  · dsimp only [cPos]
    simp only [h0_mem hNp1, ↓reduceIte]
    exact hcp0
  · dsimp only [cNeg, c1', c2']
    simp only [↓reduceIte, h0_mem hN1, h0_mem hN2, Complex.sub_re, Complex.one_re]
    linarith

/-- **Elementary Weyl-to-Interval-Frequency Bridge (Zero Integration)**: for every interval
`[α, β) ⊆ [0, 1]` and `δ > 0`, there exist `N ≥ 1` and `η > 0` such that ANY finite sequence
`y : ℕ → ℝ` whose nonzero Weyl averages up to `|h| < N` are all `< η` has empirical
fractional-part frequency in `[α, β)` within `δ` of `β - α`. -/
theorem interval_freq_error_of_weyl {α β δ : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (η : ℝ), 1 ≤ N ∧ 0 < η ∧
      ∀ (T : ℕ) (y : ℕ → ℝ), 1 ≤ T →
        (∀ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          ‖(((1 / (T : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range T, eUnit ((h : ℝ) * y j))‖ < η) →
        |(((Finset.range T).filter
            (fun j => α ≤ Int.fract (y j) ∧ Int.fract (y j) < β)).card : ℝ) /
            (T : ℝ) - (β - α)| < δ := by
  obtain ⟨N, cPos, cNeg, hN1, hpos_ge, hneg_le, hcpos0, hcneg0⟩ :=
    exists_trigPoly_interval_approx hα0 hαβ hβ1 (half_pos hδ)
  set H : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  set H0 : Finset ℤ := H.erase 0
  have h0_mem : (0 : ℤ) ∈ H := by dsimp only [H]; rw [Finset.mem_Ioo]; omega
  set S_coef : ℝ := 1 + ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖)
  have hS_pos : 0 < S_coef := by
    have hnn : 0 ≤ ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  set η : ℝ := (δ / 2) / S_coef
  have hη_pos : 0 < η := by positivity
  refine ⟨N, η, hN1, hη_pos, fun T y hT1 hweyl => ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  set W : ℤ → ℂ := fun h =>
    (((1 / (T : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range T, eUnit ((h : ℝ) * y j))
  have hW0 : W 0 = 1 := by
    dsimp only [W]
    simp only [Int.cast_zero, zero_mul, eUnit_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hTneC : (T : ℂ) ≠ 0 := by exact_mod_cast hTne
    push_cast
    field_simp [hTneC]
  have havg_trig : ∀ (c : ℤ → ℂ),
      (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, (∑ h ∈ H, c h * eUnit ((h : ℝ) * y j)).re =
      (c 0).re + (∑ h ∈ H0, c h * W h).re := by
    intro c
    have h1 : (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, (∑ h ∈ H, c h * eUnit ((h : ℝ) * y j)).re =
        ((((1 / (T : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range T, ∑ h ∈ H, c h * eUnit ((h : ℝ) * y j))).re := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    have h2 : ∑ h ∈ H, (((1 / (T : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range T, c h * eUnit ((h : ℝ) * y j)) =
        ∑ h ∈ H, c h * W h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [W]
      rw [← Finset.mul_sum]
      ring
    rw [h2, ← Finset.add_sum_erase H (fun h => c h * W h) h0_mem, hW0, mul_one, Complex.add_re]
  have herr_le : ∀ (c : ℤ → ℂ), (∑ h ∈ H0, ‖c h‖) ≤ S_coef →
      |(∑ h ∈ H0, c h * W h).re| ≤ δ / 2 := by
    intro c hc_le
    calc
      |(∑ h ∈ H0, c h * W h).re| ≤ ‖∑ h ∈ H0, c h * W h‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ h ∈ H0, ‖c h * W h‖ := norm_sum_le _ _
      _ = ∑ h ∈ H0, ‖c h‖ * ‖W h‖ := Finset.sum_congr rfl fun h _ => norm_mul _ _
      _ ≤ ∑ h ∈ H0, ‖c h‖ * η :=
        Finset.sum_le_sum fun h hh =>
          mul_le_mul_of_nonneg_left (le_of_lt (hweyl h hh)) (norm_nonneg _)
      _ = (∑ h ∈ H0, ‖c h‖) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ S_coef * η := mul_le_mul_of_nonneg_right hc_le (le_of_lt hη_pos)
      _ = δ / 2 := by dsimp only [η]; field_simp [ne_of_gt hS_pos]
  have hfreq_eq : (((Finset.range T).filter
      (fun j => α ≤ Int.fract (y j) ∧ Int.fract (y j) < β)).card : ℝ) / (T : ℝ) =
      (1 / (T : ℝ)) * ∑ j ∈ Finset.range T,
        (if α ≤ Int.fract (y j) ∧ Int.fract (y j) < β then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, div_eq_inv_mul, one_div]
  have hcPos_le : ∑ h ∈ H0, ‖cPos h‖ ≤ S_coef := by
    have hle : ∑ h ∈ H0, ‖cPos h‖ ≤ ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖) :=
      Finset.sum_le_sum fun h _ => le_add_of_nonneg_right (norm_nonneg _)
    linarith
  have hcNeg_le : ∑ h ∈ H0, ‖cNeg h‖ ≤ S_coef := by
    have hle : ∑ h ∈ H0, ‖cNeg h‖ ≤ ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖) :=
      Finset.sum_le_sum fun h _ => le_add_of_nonneg_left (norm_nonneg _)
    linarith
  have hup : (((Finset.range T).filter
      (fun j => α ≤ Int.fract (y j) ∧ Int.fract (y j) < β)).card : ℝ) / (T : ℝ) <
      β - α + δ := by
    rw [hfreq_eq]
    have h1 : (1 / (T : ℝ)) * ∑ j ∈ Finset.range T,
          (if α ≤ Int.fract (y j) ∧ Int.fract (y j) < β then (1 : ℝ) else 0) ≤
        (1 / (T : ℝ)) * ∑ j ∈ Finset.range T,
          (∑ h ∈ H, cPos h * eUnit ((h : ℝ) * y j)).re :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpos_ge (y j)) (by positivity)
    rw [havg_trig cPos] at h1
    have herr := (abs_le.mp (herr_le cPos hcPos_le)).2
    linarith
  have hlo : β - α - δ < (((Finset.range T).filter
      (fun j => α ≤ Int.fract (y j) ∧ Int.fract (y j) < β)).card : ℝ) / (T : ℝ) := by
    rw [hfreq_eq]
    have h1 : (1 / (T : ℝ)) * ∑ j ∈ Finset.range T,
          (∑ h ∈ H, cNeg h * eUnit ((h : ℝ) * y j)).re ≤
        (1 / (T : ℝ)) * ∑ j ∈ Finset.range T,
          (if α ≤ Int.fract (y j) ∧ Int.fract (y j) < β then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hneg_le (y j)) (by positivity)
    rw [havg_trig cNeg] at h1
    have herr := (abs_le.mp (herr_le cNeg hcNeg_le)).1
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end DiscreteFejerEnvelope

/-!
## 6. All-Base Mantissa Equidistribution & Individual-Orbit Strong Benford's Law

Combining Section 4's individual-orbit Weyl equidistribution with Section 5's discrete-Fejér
envelope gives unconditional individual-orbit all-base mantissa equidistribution and Strong
Benford's Law (for single leading digits `1 ≤ d < b`, arbitrary `k`-digit leading prefixes
`b^(k-1) ≤ D < b^k`, and explicit decimal `b = 10` corollaries) along BOTH Syracuse and full
Collatz trajectories, down to every power cutoff `n^ε` (with superpolynomial `O_A(X / (log X)^A)`
savings) and every diverging cutoff `f(n) → ∞` (in `HasNatDensityOne` and along every
arithmetic progression `a * n + r`, `a ≥ 1`).
-/

section AllBaseMantissaAndBenford

open scoped Classical

private theorem lt_collatzFirstPassageTime_imp_gt {B : ℝ} {n t : ℕ}
    (hreach : collatzReachesLe B n) (ht : t < collatzFirstPassageTime B n) :
    B < (collatzIter t n : ℝ) := by
  unfold collatzFirstPassageTime at ht
  rw [dite_eq_left hreach] at ht
  by_contra hle
  push Not at hle
  exact Nat.find_min hreach ht hle

private theorem superpoly_lt_const (N₀ A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => n < N₀)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set C : ℝ := ((N₀ : ℝ) + 1) * ((A + 1 : ℕ) : ℝ) ^ A
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set p : ℝ := 1 / ((A + 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := by positivity
  set y : ℝ := (X : ℝ) ^ p
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 (le_of_lt hp_pos)
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlog_y : Real.log y = p * Real.log (X : ℝ) := Real.log_rpow hXpos p
  have hlog_le : Real.log y ≤ y := le_trans (Real.log_le_sub_one_of_pos hy_pos) (by linarith)
  have hlogX_le : Real.log (X : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * y := by
    have h1 : Real.log (X : ℝ) / ((A + 1 : ℕ) : ℝ) ≤ y := by
      have : p * Real.log (X : ℝ) = Real.log (X : ℝ) / ((A + 1 : ℕ) : ℝ) := by
        dsimp only [p]; ring
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((A + 1 : ℕ) : ℝ))).mp h1 |>.trans_eq (mul_comm _ _)
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ ((A + 1 : ℕ) : ℝ) ^ A * (X : ℝ) := by
    have h1 : (Real.log (X : ℝ)) ^ A ≤ (((A + 1 : ℕ) : ℝ) * y) ^ A :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlogX_le A
    rw [mul_pow] at h1
    have hyA_le : y ^ A ≤ (X : ℝ) := by
      have h2 : y ^ A ≤ y ^ (A + 1) := pow_le_pow_right₀ hy1 (Nat.le_succ A)
      have h3 : y ^ (A + 1) = (X : ℝ) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hXpos)]
        have hpA : p * ((A + 1 : ℕ) : ℝ) = 1 := by
          dsimp only [p]; field_simp [show ((A + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        rw [hpA, Real.rpow_one]
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hyA_le (by positivity))
  have hcard_le : (((Finset.Icc 2 X).filter (fun n : ℕ => n < N₀)).card : ℝ) ≤ (N₀ : ℝ) := by
    have hsub : (Finset.Icc 2 X).filter (fun n : ℕ => n < N₀) ⊆ Finset.range N₀ := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact_mod_cast le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  have hfinal : (N₀ : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    dsimp only [C]
    have hN0_le : (N₀ : ℝ) ≤ (N₀ : ℝ) + 1 := by linarith
    have h1 := mul_le_mul hN0_le hpow_le (pow_nonneg (le_of_lt hlogX_pos) A) (by positivity)
    linarith [show ((N₀ : ℝ) + 1) * (((A + 1 : ℕ) : ℝ) ^ A * (X : ℝ)) =
      ((N₀ : ℝ) + 1) * ((A + 1 : ℕ) : ℝ) ^ A * (X : ℝ) by ring]
  exact le_trans hcard_le hfinal

private theorem benford_prefix_interval {b k D : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hDlo : b ^ (k - 1) ≤ D) (hDhi : D < b ^ k) :
    let α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
    let β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
    0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ β - α = Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hDpos : 1 ≤ D := le_trans (Nat.one_le_pow _ _ (by omega)) hDlo
  have hD_posR : (0 : ℝ) < (D : ℝ) := by positivity
  have hα0 : 0 ≤ logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    have h1 : (b : ℝ) ^ (k - 1) ≤ (D : ℝ) := by exact_mod_cast hDlo
    have h2 := Real.log_le_log (pow_pos hb_pos _) h1
    rw [Real.log_pow] at h2
    have h3 : ((k - 1 : ℕ) : ℝ) ≤ logBase b (D : ℝ) := by
      unfold logBase; exact (le_div_iff₀ hlogb).mpr h2
    linarith
  have hαβ : logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ) <
      logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    have h1 : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self D
    have h2 : logBase b (D : ℝ) < logBase b ((D + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Real.log_lt_log hD_posR h1) hlogb
    linarith
  have hβ1 : logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) ≤ 1 := by
    have h1 : ((D + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast (show D + 1 ≤ b ^ k by omega)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : logBase b ((D + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      unfold logBase; exact (div_le_iff₀ hlogb).mpr h2
    have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    linarith
  have hdiff : (logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)) -
      (logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)) =
      Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ) := by
    unfold logBase
    have h1 : (Real.log ((D + 1 : ℕ) : ℝ) / Real.log (b : ℝ) - ((k - 1 : ℕ) : ℝ)) -
        (Real.log (D : ℝ) / Real.log (b : ℝ) - ((k - 1 : ℕ) : ℝ)) =
        (Real.log ((D + 1 : ℕ) : ℝ) - Real.log (D : ℝ)) / Real.log (b : ℝ) := by ring
    rw [h1, ← Real.log_div (by positivity) (ne_of_gt hD_posR)]
    congr 2
    push_cast
    field_simp [ne_of_gt hD_posR]
  exact ⟨hα0, hαβ, hβ1, hdiff⟩

/-- **Syracuse All-Base Mantissa Equidistribution at `n^ε` (Superpolynomial Savings)**:
for every base `b ≥ 2`, `[α, β) ⊆ [0, 1]`, `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, the empirical
mantissa frequency along the Syracuse orbit up to `n^ε` is within `δ` of `β - α` outside at
most `C * X / (Real.log X)^A` integers `n ∈ [2, X]`. -/
theorem syracuse_mantissa_equidist_rpow_superpoly {b : ℕ} (hb : 2 ≤ b)
    {α β ε δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
              mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - (β - α)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨N, η, hN1, hη, hbridge⟩ := interval_freq_error_of_weyl hα0 hαβ hβ1 hδ
  set S : Finset ℤ := insert (1 : ℤ) ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0)
  have hS_ne0 : ∀ h ∈ S, h ≠ 0 := fun h hh => by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · omega
    · exact (Finset.mem_erase.mp hh').1
  obtain ⟨C, hC, hbound⟩ := superpoly_finset_exists_bound S (A := A)
    (fun h n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
      ‖(((1 / (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)),
          eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos n) : ℝ)))‖ < η))
    (fun h hh => by
      obtain ⟨Ch, hCh, hbh⟩ := syracuse_weyl_rpow_superpoly hb (hS_ne0 h hh) hε0 hε1 hη A
      exact ⟨Ch, hCh, fun X hX =>
        le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hbh X hX)⟩)
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsub : (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
              mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - (β - α)| < δ)) ⊆
      (Finset.Icc 2 X).filter (fun n : ℕ => ∃ h ∈ S, ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        ‖(((1 / (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)),
            eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos n) : ℝ)))‖ < η)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    rw [Finset.mem_filter]
    refine ⟨hnI, ?_⟩
    by_contra hok
    push Not at hok
    have h1 := hok 1 (Finset.mem_insert_self _ _)
    have hfreq := hbridge (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))
      (fun j => logBase b (syracuseIter j (stripTwos n) : ℝ)) h1.2.1
      (fun h hh => (hok h (Finset.mem_insert_of_mem hh)).2.2)
    have heq_card : (((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
          (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
            mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) =
        (((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
          (fun j => α ≤ Int.fract (logBase b (syracuseIter j (stripTwos n) : ℝ)) ∧
            Int.fract (logBase b (syracuseIter j (stripTwos n) : ℝ)) < β)).card : ℝ) :=
      filter_card_eq_of_iff _ _ _ fun _ _ => Iff.rfl
    rw [← heq_card] at hfreq
    exact hbad ⟨h1.1, h1.2.1, hfreq⟩
  have hcard_le := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  exact le_trans hcard_le
    (le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl))
      (hbound X hX))

/-- **Full-Collatz All-Base Mantissa Equidistribution at `n^ε` (Superpolynomial Savings)**. -/
theorem collatz_mantissa_equidist_rpow_superpoly {b : ℕ} (hb : 2 ≤ b)
    {α β ε δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => α ≤ mantissa b (collatzIter t n) ∧
              mantissa b (collatzIter t n) < β)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - (β - α)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨N, η, hN1, hη, hbridge⟩ := interval_freq_error_of_weyl hα0 hαβ hβ1 hδ
  set S : Finset ℤ := insert (1 : ℤ) ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0)
  have hS_ne0 : ∀ h ∈ S, h ≠ 0 := fun h hh => by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · omega
    · exact (Finset.mem_erase.mp hh').1
  obtain ⟨C, hC, hbound⟩ := superpoly_finset_exists_bound S (A := A)
    (fun h n => ¬ (
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
      ‖(((1 / (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n),
          eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ < η))
    (fun h hh => by
      obtain ⟨Ch, hCh, hbh⟩ := collatz_weyl_rpow_superpoly hb (hS_ne0 h hh) hε0 hε1 hη A
      exact ⟨Ch, hCh, fun X hX =>
        le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl)) (hbh X hX)⟩)
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsub : (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => α ≤ mantissa b (collatzIter t n) ∧
              mantissa b (collatzIter t n) < β)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - (β - α)| < δ)) ⊆
      (Finset.Icc 2 X).filter (fun n : ℕ => ∃ h ∈ S, ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        ‖(((1 / (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n),
            eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ < η)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    rw [Finset.mem_filter]
    refine ⟨hnI, ?_⟩
    by_contra hok
    push Not at hok
    have h1 := hok 1 (Finset.mem_insert_self _ _)
    have hfreq := hbridge (collatzFirstPassageTime ((n : ℝ) ^ ε) n)
      (fun t => logBase b (collatzIter t n : ℝ)) h1.2.1
      (fun h hh => (hok h (Finset.mem_insert_of_mem hh)).2.2)
    have heq_card : (((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
          (fun t => α ≤ mantissa b (collatzIter t n) ∧
            mantissa b (collatzIter t n) < β)).card : ℝ) =
        (((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
          (fun t => α ≤ Int.fract (logBase b (collatzIter t n : ℝ)) ∧
            Int.fract (logBase b (collatzIter t n : ℝ)) < β)).card : ℝ) :=
      filter_card_eq_of_iff _ _ _ fun _ _ => Iff.rfl
    rw [← heq_card] at hfreq
    exact hbad ⟨h1.1, h1.2.1, hfreq⟩
  have hcard_le := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  exact le_trans hcard_le
    (le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl))
      (hbound X hX))

/-- **Syracuse All-Base Mantissa Equidistribution Down to Every Diverging Cutoff `f(n) → ∞`**
(in `HasNatDensityOne`). -/
theorem syracuse_mantissa_equidist_natDensityOne {b : ℕ} (hb : 2 ≤ b)
    {α β δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      |(((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
          (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
            mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - (β - α)| < δ) := by
  obtain ⟨N, η, _, hη, hbridge⟩ := interval_freq_error_of_weyl hα0 hαβ hβ1 hδ
  set S : Finset ℤ := insert (1 : ℤ) ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0)
  have hS_ne0 : ∀ h ∈ S, h ≠ 0 := fun h hh => by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · omega
    · exact (Finset.mem_erase.mp hh').1
  have hall := hasNatDensityOne_finset_forall S
    (fun h n =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      ‖(((1 / (firstPassageTime (f n) (stripTwos n) : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (firstPassageTime (f n) (stripTwos n)),
          eUnit ((h : ℝ) * logBase b (syracuseIter j (stripTwos n) : ℝ)))‖ < η)
    (fun h hh => syracuse_weyl_natDensityOne hb (hS_ne0 h hh) hf hf_sub hη)
  refine hasNatDensityOne_of_eventually_imp hall 0 fun n _ hok => ?_
  have h1 := hok 1 (Finset.mem_insert_self _ _)
  have hfreq := hbridge (firstPassageTime (f n) (stripTwos n))
    (fun j => logBase b (syracuseIter j (stripTwos n) : ℝ)) h1.2.1
    (fun h hh => (hok h (Finset.mem_insert_of_mem hh)).2.2)
  have heq_card : (((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
        (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
          mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) =
      (((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
        (fun j => α ≤ Int.fract (logBase b (syracuseIter j (stripTwos n) : ℝ)) ∧
          Int.fract (logBase b (syracuseIter j (stripTwos n) : ℝ)) < β)).card : ℝ) :=
    filter_card_eq_of_iff _ _ _ fun _ _ => Iff.rfl
  rw [← heq_card] at hfreq
  exact ⟨h1.1, h1.2.1, hfreq⟩

/-- **Full-Collatz All-Base Mantissa Equidistribution Down to Every Diverging Cutoff `f(n) → ∞`**
(in `HasNatDensityOne`). -/
theorem collatz_mantissa_equidist_natDensityOne {b : ℕ} (hb : 2 ≤ b)
    {α β δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      |(((Finset.range (collatzFirstPassageTime (f n) n)).filter
          (fun t => α ≤ mantissa b (collatzIter t n) ∧
            mantissa b (collatzIter t n) < β)).card : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) - (β - α)| < δ) := by
  obtain ⟨N, η, _, hη, hbridge⟩ := interval_freq_error_of_weyl hα0 hαβ hβ1 hδ
  set S : Finset ℤ := insert (1 : ℤ) ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0)
  have hS_ne0 : ∀ h ∈ S, h ≠ 0 := fun h hh => by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · omega
    · exact (Finset.mem_erase.mp hh').1
  have hall := hasNatDensityOne_finset_forall S
    (fun h n =>
      collatzReachesLe (f n) n ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      ‖(((1 / (collatzFirstPassageTime (f n) n : ℝ) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (collatzFirstPassageTime (f n) n),
          eUnit ((h : ℝ) * logBase b (collatzIter t n : ℝ)))‖ < η)
    (fun h hh => collatz_weyl_natDensityOne hb (hS_ne0 h hh) hf hf_sub hη)
  refine hasNatDensityOne_of_eventually_imp hall 0 fun n _ hok => ?_
  have h1 := hok 1 (Finset.mem_insert_self _ _)
  have hfreq := hbridge (collatzFirstPassageTime (f n) n)
    (fun t => logBase b (collatzIter t n : ℝ)) h1.2.1
    (fun h hh => (hok h (Finset.mem_insert_of_mem hh)).2.2)
  have heq_card : (((Finset.range (collatzFirstPassageTime (f n) n)).filter
        (fun t => α ≤ mantissa b (collatzIter t n) ∧
          mantissa b (collatzIter t n) < β)).card : ℝ) =
      (((Finset.range (collatzFirstPassageTime (f n) n)).filter
        (fun t => α ≤ Int.fract (logBase b (collatzIter t n : ℝ)) ∧
          Int.fract (logBase b (collatzIter t n : ℝ)) < β)).card : ℝ) :=
    filter_card_eq_of_iff _ _ _ fun _ _ => Iff.rfl
  rw [← heq_card] at hfreq
  exact ⟨h1.1, h1.2.1, hfreq⟩

/-- Arithmetic-progression lift of Syracuse all-base mantissa equidistribution (`∀ a ≥ 1, r`). -/
theorem syracuse_mantissa_equidist_ap_natDensityOne {b : ℕ} (hb : 2 ≤ b)
    {α β δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f (a * n + r)) (stripTwos (a * n + r)) ∧
      1 ≤ firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)) ∧
      |(((Finset.range (firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)))).filter
          (fun j => α ≤ mantissa b (syracuseIter j (stripTwos (a * n + r))) ∧
            mantissa b (syracuseIter j (stripTwos (a * n + r))) < β)).card : ℝ) /
          (firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)) : ℝ) - (β - α)| < δ) :=
  hasNatDensityOne_ap_of_hasNatDensityOne
    (syracuse_mantissa_equidist_natDensityOne hb hα0 hαβ hβ1 hδ hf hf_sub) ha r

/-- Arithmetic-progression lift of Full-Collatz all-base mantissa equidistribution (`∀ a ≥ 1, r`). -/
theorem collatz_mantissa_equidist_ap_natDensityOne {b : ℕ} (hb : 2 ≤ b)
    {α β δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f (a * n + r)) (a * n + r) ∧
      1 ≤ collatzFirstPassageTime (f (a * n + r)) (a * n + r) ∧
      |(((Finset.range (collatzFirstPassageTime (f (a * n + r)) (a * n + r))).filter
          (fun t => α ≤ mantissa b (collatzIter t (a * n + r)) ∧
            mantissa b (collatzIter t (a * n + r)) < β)).card : ℝ) /
          (collatzFirstPassageTime (f (a * n + r)) (a * n + r) : ℝ) - (β - α)| < δ) :=
  hasNatDensityOne_ap_of_hasNatDensityOne
    (collatz_mantissa_equidist_natDensityOne hb hα0 hαβ hβ1 hδ hf hf_sub) ha r

/-- **Syracuse Individual-Orbit Strong Benford's Law for `k`-Digit Leading Prefixes at `n^ε`**
(superpolynomial `O_A(X / (Real.log X)^A)` savings; exact density `log_b(1 + 1 / D)`). -/
theorem syracuse_strong_benford_prefix_rpow_superpoly {b k D : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hDlo : b ^ (k - 1) ≤ D) (hDhi : D < b ^ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => leadingPrefix b k (syracuseIter j (stripTwos n)) = D)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) -
          Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hint := benford_prefix_interval hb hk hDlo hDhi
  set α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  obtain ⟨hα0, hαβ, hβ1, hdiff⟩ := hint
  obtain ⟨C_m, hCm, hmant⟩ :=
    syracuse_mantissa_equidist_rpow_superpoly hb hα0 hαβ hβ1 hε0 hε1 hδ A
  set N_k : ℕ := max 2 (⌈Real.exp (Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε)⌉₊ + 1)
  obtain ⟨C_s, hCs, hsmall⟩ := superpoly_lt_const N_k A
  refine ⟨C_s + C_m, by positivity, fun X hX => ?_⟩
  have hsub : (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => leadingPrefix b k (syracuseIter j (stripTwos n)) = D)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) -
          Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ)) ⊆
      (Finset.Icc 2 X).filter (fun n : ℕ => n < N_k) ∪
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
              mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - (β - α)| < δ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hlt : n < N_k
    · exact Or.inl ⟨hnI, hlt⟩
    · refine Or.inr ⟨hnI, fun hok => hbad ?_⟩
      have hnge : N_k ≤ n := not_lt.mp hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 2 ≤ n := le_trans (le_max_left _ _) hnge; positivity
      have hpow_ge : ((b ^ (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
        have h1 : Real.exp (Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε) ≤ (n : ℝ) := by
          have h2 : ⌈Real.exp (Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε)⌉₊ ≤ n :=
            le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnge)
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
        have hlog_le : Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε ≤ Real.log (n : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at this
        have hmul_le : Real.log ((b ^ (k - 1) : ℕ) : ℝ) ≤ Real.log (n : ℝ) * ε :=
          (div_le_iff₀ hε0).mp hlog_le
        have hexp := Real.exp_le_exp.mpr hmul_le
        have hbk_pos : (0 : ℝ) < ((b ^ (k - 1) : ℕ) : ℝ) := by
          have : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega); positivity
        rw [Real.exp_log hbk_pos, ← Real.rpow_def_of_pos hn_pos] at hexp
        exact hexp
      have hcard_eq : (((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => leadingPrefix b k (syracuseIter j (stripTwos n)) = D)).card : ℝ) =
          (((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
              mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) := by
        refine filter_card_eq_of_iff _ _ _ fun j hj => ?_
        have hgt := lt_firstPassageTime_imp_gt hok.1 (Finset.mem_range.mp hj)
        have hgeN : b ^ (k - 1) ≤ syracuseIter j (stripTwos n) := by
          exact_mod_cast le_of_lt (lt_of_le_of_lt hpow_ge hgt)
        exact leadingPrefix_eq_iff_mantissa_mem hb hk hDlo hgeN
      refine ⟨hok.1, hok.2.1, ?_⟩
      rw [hcard_eq, ← hdiff]
      exact hok.2.2
  have hcard_le : (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => leadingPrefix b k (syracuseIter j (stripTwos n)) = D)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) -
          Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
      (((Finset.Icc 2 X).filter (fun n : ℕ => n < N_k)).card : ℝ) +
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
              mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - (β - α)| < δ))).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  refine le_trans hcard_le ?_
  calc
    _ ≤ C_s * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_m * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      add_le_add
        (le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl))
          (hsmall X hX))
        (le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl))
          (hmant X hX))
    _ = (C_s + C_m) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- **Full-Collatz Individual-Orbit Strong Benford's Law for `k`-Digit Leading Prefixes at `n^ε`**
(superpolynomial `O_A(X / (Real.log X)^A)` savings; exact density `log_b(1 + 1 / D)`). -/
theorem collatz_strong_benford_prefix_rpow_superpoly {b k D : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hDlo : b ^ (k - 1) ≤ D) (hDhi : D < b ^ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => leadingPrefix b k (collatzIter t n) = D)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) -
          Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hint := benford_prefix_interval hb hk hDlo hDhi
  set α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  obtain ⟨hα0, hαβ, hβ1, hdiff⟩ := hint
  obtain ⟨C_m, hCm, hmant⟩ :=
    collatz_mantissa_equidist_rpow_superpoly hb hα0 hαβ hβ1 hε0 hε1 hδ A
  set N_k : ℕ := max 2 (⌈Real.exp (Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε)⌉₊ + 1)
  obtain ⟨C_s, hCs, hsmall⟩ := superpoly_lt_const N_k A
  refine ⟨C_s + C_m, by positivity, fun X hX => ?_⟩
  have hsub : (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => leadingPrefix b k (collatzIter t n) = D)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) -
          Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ)) ⊆
      (Finset.Icc 2 X).filter (fun n : ℕ => n < N_k) ∪
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => α ≤ mantissa b (collatzIter t n) ∧
              mantissa b (collatzIter t n) < β)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - (β - α)| < δ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hbad⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hlt : n < N_k
    · exact Or.inl ⟨hnI, hlt⟩
    · refine Or.inr ⟨hnI, fun hok => hbad ?_⟩
      have hnge : N_k ≤ n := not_lt.mp hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 2 ≤ n := le_trans (le_max_left _ _) hnge; positivity
      have hpow_ge : ((b ^ (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
        have h1 : Real.exp (Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε) ≤ (n : ℝ) := by
          have h2 : ⌈Real.exp (Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε)⌉₊ ≤ n :=
            le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnge)
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
        have hlog_le : Real.log ((b ^ (k - 1) : ℕ) : ℝ) / ε ≤ Real.log (n : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at this
        have hmul_le : Real.log ((b ^ (k - 1) : ℕ) : ℝ) ≤ Real.log (n : ℝ) * ε :=
          (div_le_iff₀ hε0).mp hlog_le
        have hexp := Real.exp_le_exp.mpr hmul_le
        have hbk_pos : (0 : ℝ) < ((b ^ (k - 1) : ℕ) : ℝ) := by
          have : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega); positivity
        rw [Real.exp_log hbk_pos, ← Real.rpow_def_of_pos hn_pos] at hexp
        exact hexp
      have hcard_eq : (((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => leadingPrefix b k (collatzIter t n) = D)).card : ℝ) =
          (((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => α ≤ mantissa b (collatzIter t n) ∧
              mantissa b (collatzIter t n) < β)).card : ℝ) := by
        refine filter_card_eq_of_iff _ _ _ fun t ht => ?_
        have hgt := lt_collatzFirstPassageTime_imp_gt hok.1 (Finset.mem_range.mp ht)
        have hgeN : b ^ (k - 1) ≤ collatzIter t n := by
          exact_mod_cast le_of_lt (lt_of_le_of_lt hpow_ge hgt)
        exact leadingPrefix_eq_iff_mantissa_mem hb hk hDlo hgeN
      refine ⟨hok.1, hok.2.1, ?_⟩
      rw [hcard_eq, ← hdiff]
      exact hok.2.2
  have hcard_le : (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => leadingPrefix b k (collatzIter t n) = D)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) -
          Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
      (((Finset.Icc 2 X).filter (fun n : ℕ => n < N_k)).card : ℝ) +
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => α ≤ mantissa b (collatzIter t n) ∧
              mantissa b (collatzIter t n) < β)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - (β - α)| < δ))).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  refine le_trans hcard_le ?_
  calc
    _ ≤ C_s * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_m * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      add_le_add
        (le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl))
          (hsmall X hX))
        (le_trans (le_of_eq (filter_card_eq_of_iff (Finset.Icc 2 X) _ _ fun _ _ => Iff.rfl))
          (hmant X hX))
    _ = (C_s + C_m) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- **Syracuse Individual-Orbit Strong Benford's Law for `k`-Digit Prefixes Down to Every
Diverging Cutoff `f(n) → ∞`** (in `HasNatDensityOne`). -/
theorem syracuse_strong_benford_prefix_natDensityOne {b k D : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hDlo : b ^ (k - 1) ≤ D) (hDhi : D < b ^ k)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      |(((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
          (fun j => leadingPrefix b k (syracuseIter j (stripTwos n)) = D)).card : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) -
        Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ) := by
  have hint := benford_prefix_interval hb hk hDlo hDhi
  set α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  obtain ⟨hα0, hαβ, hβ1, hdiff⟩ := hint
  have hmant := syracuse_mantissa_equidist_natDensityOne hb hα0 hαβ hβ1 hδ hf hf_sub
  obtain ⟨N_k, hNk⟩ := Filter.eventually_atTop.mp (hf.eventually_ge_atTop ((b ^ (k - 1) : ℕ) : ℝ))
  refine hasNatDensityOne_of_eventually_imp hmant N_k fun n hn hok => ?_
  have hcard_eq : (((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
        (fun j => leadingPrefix b k (syracuseIter j (stripTwos n)) = D)).card : ℝ) =
      (((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
        (fun j => α ≤ mantissa b (syracuseIter j (stripTwos n)) ∧
          mantissa b (syracuseIter j (stripTwos n)) < β)).card : ℝ) := by
    refine filter_card_eq_of_iff _ _ _ fun j hj => ?_
    have hgt := lt_firstPassageTime_imp_gt hok.1 (Finset.mem_range.mp hj)
    have hgeN : b ^ (k - 1) ≤ syracuseIter j (stripTwos n) := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (hNk n hn) hgt)
    exact leadingPrefix_eq_iff_mantissa_mem hb hk hDlo hgeN
  refine ⟨hok.1, hok.2.1, ?_⟩
  rw [hcard_eq, ← hdiff]
  exact hok.2.2

/-- **Full-Collatz Individual-Orbit Strong Benford's Law for `k`-Digit Prefixes Down to Every
Diverging Cutoff `f(n) → ∞`** (in `HasNatDensityOne`). -/
theorem collatz_strong_benford_prefix_natDensityOne {b k D : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hDlo : b ^ (k - 1) ≤ D) (hDhi : D < b ^ k)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      |(((Finset.range (collatzFirstPassageTime (f n) n)).filter
          (fun t => leadingPrefix b k (collatzIter t n) = D)).card : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) -
        Real.log (1 + 1 / (D : ℝ)) / Real.log (b : ℝ)| < δ) := by
  have hint := benford_prefix_interval hb hk hDlo hDhi
  set α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  obtain ⟨hα0, hαβ, hβ1, hdiff⟩ := hint
  have hmant := collatz_mantissa_equidist_natDensityOne hb hα0 hαβ hβ1 hδ hf hf_sub
  obtain ⟨N_k, hNk⟩ := Filter.eventually_atTop.mp (hf.eventually_ge_atTop ((b ^ (k - 1) : ℕ) : ℝ))
  refine hasNatDensityOne_of_eventually_imp hmant N_k fun n hn hok => ?_
  have hcard_eq : (((Finset.range (collatzFirstPassageTime (f n) n)).filter
        (fun t => leadingPrefix b k (collatzIter t n) = D)).card : ℝ) =
      (((Finset.range (collatzFirstPassageTime (f n) n)).filter
        (fun t => α ≤ mantissa b (collatzIter t n) ∧
          mantissa b (collatzIter t n) < β)).card : ℝ) := by
    refine filter_card_eq_of_iff _ _ _ fun t ht => ?_
    have hgt := lt_collatzFirstPassageTime_imp_gt hok.1 (Finset.mem_range.mp ht)
    have hgeN : b ^ (k - 1) ≤ collatzIter t n := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (hNk n hn) hgt)
    exact leadingPrefix_eq_iff_mantissa_mem hb hk hDlo hgeN
  refine ⟨hok.1, hok.2.1, ?_⟩
  rw [hcard_eq, ← hdiff]
  exact hok.2.2

/-- **Syracuse Individual-Orbit Strong Benford's Law at `n^ε` (All Bases `b ≥ 2`, Leading Digit
`1 ≤ d < b`, Superpolynomial Savings)**. -/
theorem syracuse_strong_benford_rpow_superpoly {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(((Finset.range (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n))).filter
            (fun j => leadingDigit b (syracuseIter j (stripTwos n)) = d)).card : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) -
          Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  simpa [leadingPrefix_one] using
    syracuse_strong_benford_prefix_rpow_superpoly (b := b) (k := 1) (D := d)
      hb (le_refl 1) (by simpa using hd1) (by simpa using hdb) hε0 hε1 hδ A

/-- **Full-Collatz Individual-Orbit Strong Benford's Law at `n^ε` (All Bases `b ≥ 2`, Leading
Digit `1 ≤ d < b`, Superpolynomial Savings)**. -/
theorem collatz_strong_benford_rpow_superpoly {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(((Finset.range (collatzFirstPassageTime ((n : ℝ) ^ ε) n)).filter
            (fun t => leadingDigit b (collatzIter t n) = d)).card : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) -
          Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  simpa [leadingPrefix_one] using
    collatz_strong_benford_prefix_rpow_superpoly (b := b) (k := 1) (D := d)
      hb (le_refl 1) (by simpa using hd1) (by simpa using hdb) hε0 hε1 hδ A

/-- **Syracuse Individual-Orbit Strong Benford's Law Down to Every Diverging Cutoff `f(n) → ∞`**
(All Bases `b ≥ 2`, Leading Digit `1 ≤ d < b`, `HasNatDensityOne`). -/
theorem syracuse_strong_benford_natDensityOne {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      |(((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
          (fun j => leadingDigit b (syracuseIter j (stripTwos n)) = d)).card : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) -
        Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ) := by
  simpa [leadingPrefix_one] using
    syracuse_strong_benford_prefix_natDensityOne (b := b) (k := 1) (D := d)
      hb (le_refl 1) (by simpa using hd1) (by simpa using hdb) hf hf_sub hδ

/-- **Full-Collatz Individual-Orbit Strong Benford's Law Down to Every Diverging Cutoff `f(n) → ∞`**
(All Bases `b ≥ 2`, Leading Digit `1 ≤ d < b`, `HasNatDensityOne`). -/
theorem collatz_strong_benford_natDensityOne {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      |(((Finset.range (collatzFirstPassageTime (f n) n)).filter
          (fun t => leadingDigit b (collatzIter t n) = d)).card : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) -
        Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ) := by
  simpa [leadingPrefix_one] using
    collatz_strong_benford_prefix_natDensityOne (b := b) (k := 1) (D := d)
      hb (le_refl 1) (by simpa using hd1) (by simpa using hdb) hf hf_sub hδ

/-- Arithmetic-progression lift of Syracuse Strong Benford's Law (`∀ a ≥ 1, r`). -/
theorem syracuse_strong_benford_ap_natDensityOne {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f (a * n + r)) (stripTwos (a * n + r)) ∧
      1 ≤ firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)) ∧
      |(((Finset.range (firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)))).filter
          (fun j => leadingDigit b (syracuseIter j (stripTwos (a * n + r))) = d)).card : ℝ) /
          (firstPassageTime (f (a * n + r)) (stripTwos (a * n + r)) : ℝ) -
        Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ) :=
  hasNatDensityOne_ap_of_hasNatDensityOne
    (syracuse_strong_benford_natDensityOne hb hd1 hdb hf hf_sub hδ) ha r

/-- Arithmetic-progression lift of Full-Collatz Strong Benford's Law (`∀ a ≥ 1, r`). -/
theorem collatz_strong_benford_ap_natDensityOne {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f (a * n + r)) (a * n + r) ∧
      1 ≤ collatzFirstPassageTime (f (a * n + r)) (a * n + r) ∧
      |(((Finset.range (collatzFirstPassageTime (f (a * n + r)) (a * n + r))).filter
          (fun t => leadingDigit b (collatzIter t (a * n + r)) = d)).card : ℝ) /
          (collatzFirstPassageTime (f (a * n + r)) (a * n + r) : ℝ) -
        Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ) :=
  hasNatDensityOne_ap_of_hasNatDensityOne
    (collatz_strong_benford_natDensityOne hb hd1 hdb hf hf_sub hδ) ha r

/-- **Decimal (`b = 10`) Individual-Orbit Benford's Law along Syracuse Trajectories**
(`1 ≤ d ≤ 9`, density `log₁₀(1 + 1 / d)`). -/
theorem syracuse_decimal_benford_natDensityOne {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      |(((Finset.range (firstPassageTime (f n) (stripTwos n))).filter
          (fun j => leadingDigit 10 (syracuseIter j (stripTwos n)) = d)).card : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) -
        Real.log (1 + 1 / (d : ℝ)) / Real.log 10| < δ) := by
  simpa using syracuse_strong_benford_natDensityOne (b := 10) (by omega) hd1 (by omega) hf hf_sub hδ

/-- **Decimal (`b = 10`) Individual-Orbit Benford's Law along Full Collatz Trajectories**
(`1 ≤ d ≤ 9`, density `log₁₀(1 + 1 / d)`). -/
theorem collatz_decimal_benford_natDensityOne {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      |(((Finset.range (collatzFirstPassageTime (f n) n)).filter
          (fun t => leadingDigit 10 (collatzIter t n) = d)).card : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) -
        Real.log (1 + 1 / (d : ℝ)) / Real.log 10| < δ) := by
  simpa using collatz_strong_benford_natDensityOne (b := 10) (by omega) hd1 (by omega) hf hf_sub hδ

end AllBaseMantissaAndBenford

end
